# logic 第三轮返工（对应独立审查 #8 的 P1/P2）

历史保留：`direction-logic.md`、`direction-logic-r2.md`、
`results.json`（dbb2ef02…）、`results-r2.json`（a0232222…）均未覆盖；
本轮结果 `results-r3.json`。补丁基线/旧授权范围不变，未改受信规则。

## P1：评分循环中途查截止

- `_score_attempt` 每分支、每选项估计前查 `_expired(deadline)`，
  到期抛 `_Stop('deadline')`；`_branch_trivial` 入口同查（筛选与评分
  同属真实成本）。`prove_logic_cases` 在筛选循环与评分循环捕获
  `_Stop` 后以 `reason='deadline'` 正常返回（ticks/checked 留痕、
  try_goal 未被调用时 checked=0），不再整段跑完才在 tick 处抛超时。
- 行动层：qlogic 正常返回 deadline 时照常 append 记录（reason
  deadline、paid/tree/ticks 齐全）；tick 抛 `_Timeout` 且已达全局
  截止时先 append deadline 记录再上抛（先记后抛）；验后跨片同理。
  finally 经截止栈恢复父截止，`_slice_depth` 回零；未完成动作不写
  succeeded、不入失败缓存（deadline/callback_limit 不缓存）。
- 复现审查形态（32 前提 `a+i*b>0`、32 项析取 `c-i*d>0`、全局
  180ms、局部片约 61ms）：
  - 反馈：约 62–68ms 退出（旧 367ms），恰 1 条记录
    `reason=deadline, checked=0, paid=0, tree=0, ticks=17`，
    父截止与深度栈恢复。
  - 固定：约 61ms 以 `callback_limit` 退出，记录
    `checked=1, paid=1, tree=1, ticks=19`（行动内真实尝试过 1 支）。
  - 可控时钟单测（假 `_entails` 每次推进 30ms、截止 60ms）：筛选/
    评分中途即 `deadline` 返回，`try_goal` 调用 0 次。

## P2：分层记账（分支本层可加总、树合计不可加总；局部原子单列）

每条 record 统一口径（成功/失败/中断三路径同字段）：

- `checked`：本行动向回调发出的请求数（qlogic info 或 wrapper 计数）。
- `paid_callbacks`：本层直接发起的已付尝试数。分类行动由
  `_logic_branch_search(paid_counter=本层)` 精确计数（嵌套行动不计入
  父层）；局部原子尝试（`_try_atom`，qsearch:800-803）同样记入本层
  paid，但不进入分支全局计数，须单列、不与分支回调混算。
- `tree_paid_callbacks`：本行动期间分支全局计数增量（含子行动；
  父子求和会重复，禁止加总）。终局 `branch_callbacks` 只统计分支
  搜索回调（经 `_logic_branch_search`），是分支全局数。既有测试可
  出现局部原子记录 `local paid=1、tree=0、branch_callbacks=0`：
  故不作“全部记录的 `paid_callbacks` 之和恒等于 `branch_callbacks`”
  的泛化；该等式仅在记录全为分类分支回调时成立（见下例），局部
  原子部分另列。
- 例（四象限成功，全为分类记录）：父节点 `paid=2, tree=6`；两内层
  各 `paid=2, tree=2`；本层之和 2+2+2 = 6 = 分支全局。`node_budget=150`
  中断：内层 abort `checked=2, paid=2, tree=2`，父 abort
  `checked=2, paid=2, tree=6`，两模式同额（150 未完、160 足额实
  153），无偷加预算。
- `ticks` 为该行动内 qlogic 的 tick 总数。共同候选筛选对固定/反馈
  两排序每代表各 tick 一次（qlogic:455-456），是同池同额的共用节点
  开销；反馈评分循环（qlogic:473-482）只查截止、无额外 tick，其
  新增量是真实耗时而非单独节点计数，不表述为评分计入节点账。
  两排序比较仍仅限同池同额下的排序与模式选择合并比较。

## 归因口径（启发式，非必要性）

- 类名改为 `divergent`，`basis=heuristic_branch_outcome_differs_no_ref_check`：
  只看分支关闭方式（选项路径/矛盾）是否不同，未验证分支证明是否实际
  引用条件原子，不声称条件必要、也不声称一般增益。
- 终局分开列示：`final_direct_covers`（直证）、
  `final_dependent_nodes`（divergent 节点数，兼容旧名
  `final_case_contributions` 同值）、`final_dependent_conditions`
  （按无向 canon 去重的条件数）、`final_uncertain`、`truncated_actions`
  （全部记录中 deadline/callback_limit/budget_abort 数）。
- 例：已知 w 时固定臂 divergent 节点 2（x 在 w 两分支下）、去重条件
  仅 1，反馈节点/条件均为 1——差异只说明固定臂多探了 w 的三分
  （uncertain，不计功）且 x 分类在两分支各落地一次，不证明 w 有用
  或 x 的重复为必要。四象限同理节点 2、条件 1（y 内层在两父分支）。
- 诱饵例仍只支持该池下“排序+模式选择”的合并比较：固定臂
  首条件即触发量词帧上限（258 节点、4 回调、truncated 4、UNKNOWN），
  反馈 249 节点 6 回调重放通过；不作一般增益声明。

## 验证

- `python3 -B -m unittest tests.test_qlogic`：26 项通过（含假时钟评分
  截止、真实 `_Prover` 行动截止留痕+恢复、四象限纯分类记录下
  150/160 边界分层加总、SliceCache 回归）。
- `python3 -B -m unittest tests.test_qdiscovery tests.test_order_cover tests.test_qbranch tests.test_qcombine tests.test_direction_fallback tests.test_discovery_cli`：
  174 项通过（未跑全量，遵禁令）。
- `python3 -B results/directions/logic-dev/run_dev.py`：生成
  `results-r3.json`；旧两份结果摘要前后一致。

## 局限

- 截止检查粒度为分支/选项级；单次 `_entails`（至多 512 次比例比较、
  qbranch 硬顶）内部不查时，病态 gamma 下单步仍可越过片一小段。
- 固定臂在诱饵例的 258 节点含量词帧上限（256）与全局节点账叠加，
  中断原因以最后记录的 budget_abort/callback_limit 为准。
- divergent 仍可能高估（分支恰以不同选项关闭但实际未引用条件）或
  低估（同形关闭）；去重条件只按多项式 canon，不按语义等价类。
- 公开入口短时限下普通搜索可能先于 logic 耗尽时间（logic 在普通
  引入失败后才触发），端到端评分截止证据以 `_Prover` 行动级为准。

## 文件摘要（SHA-256）

- `descent/qlogic.py` a41ca1ba502542af2d6bf2b300dfa3aa3e6301e8b822c152da81cb6788dd9426
- `descent/qsearch.py` cf444369fccd69146353cc86f66ef25d45cabf3ad499fe3973ec213f9dc06b78
- `tests/test_qlogic.py` 9b801a954f68b266ac7427fe4940935d8dd50f01705b273150158c1f8c03865a
- `results/directions/logic-dev/run_dev.py` 56b9c8c6a71a49ddb788a39749ef5ead2c381c4e875a4f8ff0d1fb6c168ff701
- `results/directions/logic-dev/results-r3.json` 10a0b84d85248a99d53225665e2b1ca81787226362d757592c9e1715df2f7dc5
- 未改受信：`qcheck.py` e46373a8…（patch 基线摘要不变）
