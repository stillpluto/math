# 方向能力接入与可重放验收（direction-integration）

## 当前冻结版复测更新（#101，以此为准）

- 冻结源码 SHA-256（测量首尾复核一致）：`descent/__main__.py`
  `e4d23d280325ee31df9da51d90928633a05279c045782411181d8648dccbd169`、
  `descent/qsearch.py`
  `e5838680f52b71fc928dd776919c37baecf5a6eb64ddad689d649c9e44af19af`、
  `descent/qcheck.py`
  `e46373a81e74fc69245c7215ed80147b292c40d9561dc983dfafdce41fcaffb8`、
  `descent/whitelist.py`
  `a43253040ef7acbead0a28476a883facbc8747bfa0688dc5181a6e9ab35cb447`、
  `descent/frozen.py`
  `271cb16c85045001847fd255a897645b60b6d94534c0319ec739d0e7c0fd8e48`、
  `descent/qcombine.py`
  `be0b86f562303b4fae700e87c4f3e2ea0abb54bb2c9a4abe57d5edf79deb75a1`、
  `descent/qdirection.py`
  `a9ec93bbae637584f6ee628401b602c41ad359bf54780f56918fa3a2aae870b7`、
  `descent/qbranch.py`
  `407180986b9957221e056096ab7967df0847f3216ddecb31dd5da3c43b123fc3`。
- 复现脚本与机器记录：`results/directions/integration-regression/`
  （`bench_regression.py`、`summary.json`、`REPORT.md`；相对路径、
  无逐题逻辑）。公开 106 条三臂（5s、qrep=False、given 换行连接、
  拒收 0、非未知原题重放全过）：off 38/15/53、ablation 41/15/50、
  on 54/15/37（证/否/未知）；on 相对 off 无已证/已否退化，反例
  保留 15/15；与 #91 逐条状态差为 0，与 #75 仅新增一例真分类
  证明（E 集）。CLI 三分支命令复验通过（矛盾零支显示与前提
  矛盾、不再误示见证；verify 子命令 exit 0）。影响面 18 模块
  `Ran 356 tests OK`（精确命令见复现记录）。无待诊断失败。

以下正文为 #85 及更早快照的历史记录（SHA 与计数仅对应其标注
快照，不再作为当前结论）。

## 范围与文件所有权

- 工作树 `/Users/pluto/math-discovery`（`pluto/feat/autoplan`，基线
  `bb901e2`）；未提交、未合并、未推送，未改 STATE/CLI 与他人文件。
- 本阶段交付：`descent/qsearch.py`（起点为冻结反例修复
  `535e6674…`，行为保留）、审计版三内核原文件、
  `tests/test_qdiscovery.py`、`tests/test_order_cover.py`、本报告。
- 协作者模块只读复用、不复制算法：`qcombine.prove_atom`、
  `qbranch.local_witnesses/prove_cases`（集成期间其所有者仍在完善
  公平对照与平方列，API 未变；本报告 SHA 为集成收尾快照）。

| 文件 | SHA-256 |
|---|---|
| `descent/qsearch.py` | `2ab71426941b5199b6afd8d40198cc98b9e28a52d1a41d667a35dffcb700e5fb` |
| `descent/qcheck.py` | `e46373a81e74fc69245c7215ed80147b292c40d9561dc983dfafdce41fcaffb8` |
| `descent/whitelist.py` | `a43253040ef7acbead0a28476a883facbc8747bfa0688dc5181a6e9ab35cb447` |
| `descent/frozen.py` | `271cb16c85045001847fd255a897645b60b6d94534c0319ec739d0e7c0fd8e48` |
| `descent/qcombine.py`（只读依赖） | `be0b86f562303b4fae700e87c4f3e2ea0abb54bb2c9a4abe57d5edf79deb75a1` |
| `descent/qbranch.py`（只读依赖） | `bde76d9e4635faef43d90bb72b6ee6a377fe0bfec718a6abb9fc6cf76b3fb3f6` |
| `tests/test_qdiscovery.py` | `d7932d121f738df7c01da61c94916ec54e3ce14e717e8c6fd34e07324eb8fb53` |
| `tests/test_order_cover.py` | `a87eca5fb5c84ca2b573b72c39b52b8e2ad03d29842d58f4ba8694a2353997ab` |

快照分开记录：当前快照为上表（#85 后）；#85 前快照即 #62 交付的
`qsearch.py=3f3fbe64…`、`test_qdiscovery.py=adc8a464…`（更早依次为
#57 交付的 `9da76ca2…`/`d30501e9…` 与集成快照 `a2c76328…`/`5d1383f4…`）。

## 内核安装（order_cover E1）

本树三内核原文件先与 `bb901e2` 逐字核对（`git diff bb901e2` 为空），
再仅复制 dirchoice 审计版原件，上表三 SHA 与授权值逐字一致；
`frozen.verify_frozen('.') == []`，`KERNEL_VERSION` 为
`nt-kernel/quantified-1.8`，`whitelist.RULES['order_cover'][0]=='E1'`。
语义：同一非零多项式比例倍序叶符号并集恰覆盖正/零/负（证书仅
`rule`，核验端重算）；`qrep=False` 下独立生效。独立对抗测试
`tests/test_order_cover.py` 不导入 qsplit、不依赖历史路径，覆盖
二分/三分/重叠/缩放/翻向/改名正例与漏零、非比例、零多项式、
错误关系、额外字段、四叶、作用域外拒绝及篡改拒绝（13 例）。

## qsearch 接入设计

- 开关（`prove` 尾部关键字参数）：`discovery=False`、
  `discovery_compose=True`，均须严格 `bool`（`type(x) is bool`）；
  `discovery and qrep` 显式拒绝（`拒绝：discovery 与 qrep 不能
  同时启用`，底为 unknown）。默认关时候选池、快路径、门禁与旧
  反例通道逐项不变，不自动启用任何预设方向。
- 原子行动：`atom_proof` 缓存层在普通直接方法（`_atom_proof_inner`）
  未解后调用 `_discovery_atom`，按作用域（普通 `=`/`>=`/`>`、无模数、
  变量⊆params、非空、gamma≤32）复用 `qcombine.prove_atom`；
  同一原子至多真正尝试一次，全局 ≤16 次、累计时间 ≤ 总跨度 35%、
  单次切片 ≤1s 且不超过剩余总截止，`tick=self._tick` 与 node/量词
  子树预算共享。见证遍历内部（`_try_witness` 全程）以 `_disc_suspend`
  抑制该高代价调用，避免抢占原有证明/反例。
- 原子缓存分层（#57 修复，#62 收尾为单一缓存）：`_atom_cache` 是唯一
  缓存状态，成功证据与确定失败 None（作用域不可用、配额门控、真正
  尝试后的失败/拒绝）直接命中复用；基础已失败而发现仅因见证挂起
  （`_disc_suspend`）、分类深度（`_disc_branch_depth`）或子树超限
  中断未完成时，同键存模块私有哨兵 `_ATOM_PENDING` 表示待补试
  （不重算基础方法），外层允许上下文再遇同键仅补试发现层；全局
  节点/时间预算中断记确定失败后上抛。单次尝试由该缓存保证，不再
  另设待补试集合/已见集合。单个 `_Prover` 内 discovery 开关不切换，
  故默认关闭时基础结果（含 None）与旧实现一样直接确定缓存、不再
  每回重新分派发现层。修复前统一缓存会把「尚未试过」的 None 永久
  记为不可用，漏掉后续可试的外层动作。
- 计时与子截止（#62）：原子/分类行动各以单一 `finally` 收尾计入
  `_disc_time`（正常、拒绝、被剪枝与异常上抛均只计一次）；实际子
  截止取 `min(局部切片, 共享剩余=_disc_time_cap-_disc_time, 总截止)`，
  共享剩余耗尽即门控、不再运行任何发现行动。共享时间达阈值、或本地/
  全局候选额度已无剩余、或旧池已必然耗尽额度时，局部额外见证不可能
  被取用，不予物化（旧候选池与旧序不变），物化耗时计入共享时间。
  分类回调触发 `witness_budget` 超限时如实递增
  `budget_reasons['witness_budget']` 后上抛。行动摘要由行动配额自然
  至多 16+4 条，不另设记录上限（删除原冗余的 32 条上限）。
- 分类局部截止贯穿（#85）：分类行动期间以切片截止临时替换搜索器
  截止，使回调内 `_tick`/组合证据与最终核验后置检查都受局部片约束；
  回调前超限、搜索内超限、返回后超限与核验后超限均只退出本行动
  （`callback_limit`），最后一次跨片返回的节点丢弃、不入证；真正全局
  超时、`_Budget`/`_SubtreeBudget` 与实现错误照常上抛。`finally`
  恢复调用者原截止并统一计时，预算帧与挂起计数由既有 `finally`
  恢复，实际 node/witness 成本不退回。回调计数分列：`checked` 为
  请求数，摘要新增单次 `paid_callbacks`、全局 `branch_callbacks`
  只计真正进入见证搜索的计费尝试；本地容量/截止拒付返回
  `NotImplemented`（qbranch 据此以 `callback_limit` 停行动），拒付
  后不再补试。分类深度内原子基础可能被局部片截断，故不记待补试
  哨兵，后续以原截止重算，保护普通路径的原子缓存。
- Exists 行动：常规候选池之后追加 `qbranch.local_witnesses`
  （去重、作用域检查，域合法性仍由逐个真实尝试决定）；
  `_tried` 保存本节点真实计费尝试（含 degree/quick 预筛排除者）。
  仅 `discovery_compose=True`、单层链、未熔断且剩余额度 ≥2 时，经
  `_discovery_branch` 调 `qbranch.prove_cases`；每次回调按真实见证
  计数（全局 witness 预算 + 本节点 `exists_budget` 剩余），在新量词
  子树帧内由同一 `_try_witness` 以扩展 gamma 搜索实例并构造
  `exists_intro`，分类深度内（`_disc_branch_depth`）禁止递归分类与
  原子组合。返回节点先以原 gamma/params/goal 经
  `_Verifier(qrep=False)` 重放；最终证书再由 `prove` 以原题
  `qcheck.verify(..., qrep=False)` 复验。
- 消融：`discovery_compose=False` 保留相同局部见证、qcombine 基础
  组合与直接证据（`info.direct`），禁止联合中间事实与分类。
- 归因：行动节点与局部 `exists_intro` 节点均保留强引用（行动摘要
  至多 16+4 条、局部节点 ≤256），终局按对象身份与成功证书求交集；
  中途成功、放弃分支、失败候选只计 `explored_unused`。局部使用只绑定本节点实际
  选中的新增候选生成的节点身份（不比较 witness 字符串），实际进入
  终局时 `status` 与 `final_used` 同为 `used_in_final`；直接/联合/
  分类分别由 `final_direct`/`final_compose` 分计。
- 异常口径（#33 修正，#62 收紧）：行动层只把确有依据的拒绝/资源失败
  （`ValueError`/`ArithmeticError`，及核验器 `ValueError` 拒绝）
  降为本行动失败并记账；`RecursionError` 交还原搜索深度异常处理
  （顶层转为「搜索深度超限」），不假装动作失败；`RuntimeError` 等
  实现错误原样暴露，预算/超时/子树异常一律上抛。注入测试 pin 住
  原子/分类/核验三处（见下）。
- 预算证据：熔断（`exists_budget` 耗尽或全局 `witness_budget` 触发）
  时分类无机会进入，只增 `discovery.gated` 计数留痕，不重开预算、
  不为单题设开关；默认额度耗尽后顶层 reason 仍为
  `witness_budget`/`node_budget`，既有反例回退按原门禁继续。

## 测试命令与结果

```bash
python3 -B -m unittest tests.test_qdiscovery tests.test_order_cover
# 58 tests OK（当前快照；默认/冲突、分类组合与改名缩放三分、局部中点、
#   消融禁联合、原子联合/直接、预算、确定性、篡改、注入与身份；
#   #57 的 8 例保留为行为/计数回归，#62 的 5 例受控时钟计量保留；
#   #85 新增 7 例：回调前/搜索内/返回后跨片均退出本行动且不能入证、
#   本地拒付不计费并停止、全局超时透传恢复、分类深度不污染原子缓存、
#   旧池耗尽额度不物化局部见证）

python3 -B -m unittest tests.test_qdiscovery tests.test_order_cover \
  tests.test_qbranch tests.test_qcombine tests.test_direction_fallback \
  tests.test_frozen tests.test_whitelist tests.test_quantified \
  tests.test_qrefute tests.test_default_search tests.test_qrep \
  tests.test_qrep_kernel tests.test_prover tests.test_qroots \
  tests.test_qjoint
# 279 tests OK（修复前快照，未在 #62/#85 后重跑；定向结果见上行
# 与未验节，含关联 test_qcombine/test_qbranch 合计 122 项）
```

全部仓库的 `unittest discover` 在集成中段以较早快照启动、长时间
未结束，未作为本次验收依据（记为未验）。

## 公开集对照（统一入口，无调参）

探针在系统临时目录（不交付）：逐条 `given="\n".join(given_list)`、
`time_budget=5.0`、逐条断言 reason 不以「拒绝」开头、成功证书另以
原题 `qcheck.verify(..., qrep=False)` 独立重放。基线树由
`git archive bb901e2` 解至临时目录。四臂（拒收均为 0、坏证均为 0）：

| 输入 | bb901e2 默认 | 当前默认 | 当前 discovery | 当前消融 |
|---|---|---|---|---|
| 开发集 (22) | 13 证 / 5 否 | 13 / 5 | **16 / 5** | 15 / 5 |
| 已公开 C (20) | 4 / 0 | 4 / 0 | 4 / 0 | 4 / 0 |
| 已公开 E (24) | 3 / 2 | 3 / 2 | **5 / 2** | 4 / 2 |
| 合计 (66) | 20 / 7 | 20 / 7 | **25 / 7** | 23 / 7 |

- 当前默认与 `bb901e2` 逐条状态无差异；discovery 无回退
  （原已证仍证、原反例 7/7 保留），总耗时与默认基本持平
  （约 6.4s vs 6.4s，E 集慢例主导）。
- discovery 新增 5 例均有真实终局证据：原子联合 1、原子直接
  （乘积/平方）2、分类 1、局部见证直证 1（se 类一例，终局
  `local_used_in_final=1`、`final_used` 为空，如实归因于局部）。
- 消融新增 3 例（均为直接证据/局部见证），联合与分类贡献
  = 开 − 消融 = 2 例；无任何「开增益但终局无证据」病例。

## 未验与风险

- #85 后仅定向复跑当前快照的 `test_qdiscovery`/`test_order_cover`
  （58）及关联的 `test_qcombine`/`test_qbranch`（四者合计 122）；
  上文 279 项影响面与公开集四臂数字为修复前快照，本次未重跑（未验）。
  qbranch 侧 `NotImplemented`→`callback_limit` 契约已在本树落地并
  对齐（回调末尾同查切片截止）；若其所有者再改契约需复核本节。
- 临时局部截止内的其他缓存（联合/核验等以异常上抛为主、超时不落
  缓存）未全覆盖：个别优雅返回失败的子计算若在局部片内被截断并
  写缓存，后续路径可能复用该截断结果（本次仅原子缓存已设保护）。
- `qcombine`/`qbranch` 所有者仍在并行完善；若其后续改变
  `compose=False` 中「直接证据」口径或 `info` 字段，消融归因需
  复核（本集成只依赖既定 API 与 `direct/reason`）。
- 见证遍历内部仍抑制原子组合：实例内部首次只记待补试哨兵，同键
  原子在外层再遇可补试；仅在实例内部使用、之后不再出现的原子增益
  仍可能被错过（归 UNKNOWN 一侧，不影响已返回证书的真实性）。
- 行动时间切片（原子 ≤1s、分类 ≤2s，且不超过共享剩余与总截止）
  可能错过慢速联合求解；局部节点强引用上限 256 之后仅丢失归因计数，不影响证明。
- 异常收窄后协作者模块的非拒绝类实现错误将原样冒泡至调用方
  （按 #33 口径，为暴露而非掩盖）；评分入口若遇此类错误应视为
  实现缺陷而非 UNKNOWN，须回交对应模块所有者。
- 全仓 discover 未在时限内结束（见上）；集成期验收为 279 项影响面
  测试与公开集四臂对照（修复前快照），#62 后仅以定向测试验收。
