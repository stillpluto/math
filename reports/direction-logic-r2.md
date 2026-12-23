# logic 第二轮返工（对应独立审查 #4 的 P1/P2）

旧记录保留：`reports/direction-logic.md` 与 `results/directions/logic-dev/results.json`
（SHA dbb2ef02…）未覆盖；本轮结果在 `results-r2.json`。补丁基线与旧授权
范围不变，未改受信规则（qcheck 仍 e46373a8…）。

## 1. 归因失真修复

- 直接覆盖：目标本身满足既有 `order_cover` 接受条件（2–3 原子叶、
  同多项式比例、符号并集覆盖，`qlogic.is_direct_cover` 与核验器同条件）
  时，local/ablation/on 三模式都先走局部直证
  （`or_elim`+`order_cover`，分支由真实搜索关闭），记
  `final_direct_covers`/`final_local_used`，`final_case_contributions` 不计。
  例：`u-v>=0 or v-u>0`、双弱式、`x>=0 or -x>=0`、乘积形
  `a*c>=b*c or b*c>=a*c` 均为此类（旧版误记分类贡献 1，现纠正为 0）。
- 已知/恒真预筛（两排序共用）：候选模式若每一支相对原 gamma/域显然
  恒真（已知蕴含、平方恒真、域恒真、常数真）或恒假（与 gamma 符号
  相冲、平方否定严格形、常数假），整模式剔除。例：gamma `w>=0` 时
  w 的二分被剔（正支已知、负支矛盾），三分保留但只记 uncertain；
  平方条件 `w*w` 的二分被剔（`>=` 恒真、负支恒假）。
- 同条件去重与轮询：池中正负表述同 canon 只留首个代表；尝试名额
  先“一条件一模式”轮询、再第二模式，两排序共用同一池/预筛/硬顶，
  固定臂不再重复耗在同一判断的多种表述上。
- 保守归因（`qlogic._attribute`）：分支关闭须留下选项路径
  （`via.option_key` 为实际所选子公式）或矛盾证据才算 informative；
  至少两个 informative 分支以不同方式关闭才记 `case_dependent`
  并计 `final_case_contributions`。同形不透明分支（`or_elim` 等）、
  仅一支矛盾均记 `final_uncertain` 不计功。例：四象限外层 x 分类
  记 uncertain、内层 y 分类各选不同完整选项计 2；已知 w 例中
  w 三分记 uncertain、x 分类计功，on 模式贡献恰 1。

## 2. 缓存污染修复（切片截止不写 _atom_cache 确定失败）

- 新增统一截止栈 `_swap_deadline/_restore_deadline`（logic 两行动与
  discovery 分支行动共用），`_slice_depth>0` 表示处局部切片。
- `_discovery_atom` 时间太近门控（剩余≤10ms、子片≤10ms）改返
  `_ATOM_PENDING`；行动配额/共享时间门控仍为确定失败（单调）。
  切片内 `atom_proof` 得 PENDING/PENDING-守卫时不写缓存、不覆盖
  既有待补试；发现层在切片内耗尽子截止才判截断待补试，完整快速
  失败仍缓存（性能不回退）。成功、全局 `_Budget`、全局 `_Timeout`
  仍写确定缓存/原样上抛；切片内 `_Timeout` 记 `_ATOM_PENDING` 待补试
  （栈底为全局截止时才算全局超时），与见证挂起（`_disc_suspend`）
  同键口径一致。
- 回归（`SliceCacheTests`）：32ms 切片门控后同键缓存非 None 且外层
  重试成功；切片内 `_Timeout`（假 qcombine）后缓存为 PENDING 且重试
  成功；挂起→PENDING→恢复成功且成功后不重复付费。

## 3. 预算/回调中断记账

- 中断记录不再 `checked=0`：分类行动以动作启动时回调计数差为
  `checked/paid_callbacks`（含 abort/callback_limit/error 全路径），
  局部行动以 try_atom 调用+分支回调差计；中断条件键经
  `attempted_condition_keys` 留痕。父截止由 finally 经截止栈恢复，
  原因保留 `budget_abort/callback_limit/deadline`，且这些切片中断
  不再写入 logic 失败缓存（外层可重试），确定失败仍缓存。
- 池预检时间计入 logic 时间账（仅最外层计，防嵌套重复）；评分与
  预筛的 `_tick` 计入全局节点账并在 records 以 `ticks` 留痕。
- 边界对称性：四象限在 `node_budget=150` 时两模式均 unknown 且
  `nodes<=150`、abort 记录 `checked>=2`；`160` 时两模式均 proved
  （实际 153 节点）。即评分开销未偷偷加预算，退化如实显现于记录。

## 4. 公平比较后的结论（撤回旧强断言）

- 首轮“诱饵反馈胜过固定枚举”断言作废。新公平池下固定臂轮询先试
  平方条件的三分（其二分已被预筛），在平方诱饵例中仍 unknown：
  abort 记录显示先耗在平方条件（`attempted_condition_keys` 为平方
  canon）并因量词帧/切片中断（callback_limit/budget_abort，checked
  如实），反馈臂按覆盖率先试 x/y 二分 proved（249 节点、贡献 2、
  uncertain 1）。这是同池同额下的排序效率差，不再表述为固定臂
  结构性不可达；若子预算放宽，固定臂在名额轮询下本可达 x。
- 三分零支例（`x=0` 选项必须独立）：两模式均 proved，on 67 节点、
  ablation 233 节点——反馈收益仅为效率；该三分节点因分支经覆盖
  消去同形关闭只记 uncertain，不计贡献。
- 已知条件例：on 只计 x 的 1 个依赖贡献；ablation 多试 w 三分
  （uncertain，不计功）后仍 proved，节点 106 vs on 40。
- 只需局部步骤、无反馈收益的场景：直接覆盖类全部目标模式一致
  （local 即 proved，贡献 0）；四象限两模式节点同为 153、回调同 6，
  反馈无收益。旧报告中“一致 proved”的象限/诱饵结论以本轮为准。

## 5. 验证

- `python3 -B -m unittest tests.test_qlogic`：24 项通过（含 SliceCache 3、
  直接覆盖 3、已知条件/平方诱饵公平比较、边界记账、篡改、确定性）。
- `python3 -B -m unittest tests.test_qdiscovery tests.test_order_cover tests.test_qbranch tests.test_qcombine tests.test_direction_fallback tests.test_discovery_cli`：
  174 项通过（discovery 旧语义与缓存回归不回退；未跑全量，遵禁令）。
- `python3 -B results/directions/logic-dev/run_dev.py`：生成
  `results-r2.json`（53 行），proved 行脚本内 `qcheck.verify(qrep=False)`
  复验均为 True；首轮 `results.json` 摘要前后一致（dbb2ef02…）。

## 仍待证实/局限

- 直接覆盖仅认核验器接受的 2–3 叶同多项式形；更复杂的覆盖式
  （嵌套 And 选项）仍走分类，归因可能低估（记 uncertain）。
- 预筛“显然恒真”只认单形蕴含+平方/域恒真；两形组合才知的已知
  条件不预筛，但归因层仍保守记 uncertain。
- 估计器与筛选的 Tick 只按候选计；`_entails` 内部比例比较有硬顶
  回调（512/次，qbranch 口径），病态 gamma 下时间开销仍在切片内。
- 切片截断判定用“耗尽子截止”为信号：切片内完整搜索恰在截止附近
  返回失败会被判待补试（多一次外层重算，上界由行动配额封顶）。
- 公开入口同键重访尚未证明必然发生；本轮以 `_Prover` 级回归
  （切片→外层同键）覆盖审查探针场景。

## 文件摘要（SHA-256）

- `descent/qlogic.py` 9d85384e803134ce5cffaa97533d0ccdf4d9ed3adc925667b5fcbf0dc53a92f3
- `descent/qsearch.py` b0c5149f8a0b83b1998433596fbfd364c2ba9caf63fab0e7b8478ee36dfe5dfb
- `tests/test_qlogic.py` 63718fd81bd03aa654d6acfed2b958f06ab5d6383c329563ca0e332569b2e881
- `results/directions/logic-dev/run_dev.py` b96361fa9434ae79cbbe15d2d91a7686ab2c97790b40266fcb01e78822bfbfd3
- `results/directions/logic-dev/results-r2.json` a02322223c7b63fa350c477e1863591f4c2eb0dcea71442d10a45be9f86ad396
- 未改受信：`qcheck.py` e46373a8…（patch 基线摘要不变）
