# 方向排序机制诊断（同池重排消融，非盲）

## 结论（先行）

第一轮组合增益**部分依赖**自动选路排序，且批次间异质：

- **A 批（24 题）**：2 个第一轮组合增益例在去 residual、中性序、逆序下**状态全部存活**（逆序只换证书）。该批排序不是增益的必要条件。
- **B 批（24 题）**：2 个组合增益例中，1 例去 residual / 中性序 / 逆序**全部丢失**（原序唯一解出），另 1 例去 residual 与中性序仍解出（换证书）、仅逆序丢失。该批增益依赖原序。
- **开发集（22 题）**：四变体状态全同；但 generate 总调用仅 5 次，证据很弱，不与 A/B 混合解读。

机制解释：排序只在候选池触及每节点检查/试切上限时才可能起作用。A 批原序平均每调用候选约 2.7 个，基本不触顶；B 批决定性一例首调用即 30 个候选，逆序/去 residual 后错误候选耗尽上限、轨迹发散至 229–244 节点仍 UNKNOWN（自报时间 2.18–2.54s＜5s 上限，非墙钟超时）。

## 协议（预先固定，未改受测源）

- 目标树 `/Users/pluto/math-directions`，冻结文件核验：`descent/qsearch.py` sha256 `2fdd472eec5295843716f36cc5c273f5d678afd6a3fda05c98e80cb57cbff135`、`descent/qdirection.py` `a2e43ca98246e959bd24e70dd9ea0b5beb8803edfe271c3cbc06dac24571d92b`（运行前后一致；目标树 `descent` 全量合并散列 `172ca8a8d1195a0eedf0edbb5ae768b6534a0b5a98d8406e76b3d54a611adec3`，112 文件，HEAD `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`）。
- 输入散列门：A 题单 `96e599cc…57c`、B 题单 `8f444a1c…ae65`、开发集 `01c53019…cc9` 均与任务冻结值一致后才搜索。
- 每（题，变体）一个新子进程，串行；`PYTHONHASHSEED=0`；固定 `time_budget=5.0, directions=True, directions_compose=True, qrep=False`，不传任何整数计数预算（走库默认）。入搜索仅 `goal/given/domain/variant`（无 case_id）。
- 诊断子进程内临时包装 `qdirection.generate` 返回值后重排；每次调用断言：对象 id 多重集、规范候选键多重集与 `info` 深拷贝均不变（300 条记录中每次调用断言均通过，无 worker 错误）。冻结源未改。
- 声称解出者经独立子进程 `qcheck.verify(qrep=False)` 重放并绑定原题；结果只认重放通过的 PROVED/DISPROVED。共 300 条搜索记录（280 主跑＋20 改名复跑），状态仅 PROVED 152 / DISPROVED 68 / UNKNOWN 80，ERROR/TIMEOUT/VERIFY_FAILED/REJECTED 均为 0。

变体定义：`original` 原序；`no_residual` 仅生成内预残差结构序（score/exact/signed/div 与结构键，不用 residual 标记）；`neutral` 目标无关稳定序（source/op/规范多项式键/证明 JSON，不读任何与目标关系的评分）；`reverse` 原序精确逆序。

## 分批数据（不混合）

### A 批（24 题；第一轮组合增益：sa-08、sa-13）

| 变体 | 解出（PROVED+DISPROVED） | vs original 丢失/新增 | generate 调用/候选 | linear_solves | cuts_tried | 节点 | 序改变调用 |
|---|---|---|---|---|---|---|---|
| original | 16（10+6） | — | 52 / 139 | 144 | 94 | 675 | 0 |
| no_residual | 16 | 无 / 无 | 52 / 139 | 144 | 94 | 675 | 0 |
| neutral | 16 | 无 / 无 | 51 / 149 | 154 | 93 | 692 | 23 |
| reverse | 16 | 无 / 无 | 50 / 146 | 151 | 92 | 683 | 32 |

- 两个增益例四变体均 PROVED；reverse 对二者证书不同（但仍解出，used_count 分别仍为 2、1）。
- `no_residual` 在该批所有调用上序改变为 0：residual 重排从未改变结构序，故 A 批对 residual 本身无言论价值；neutral 改变 23 次调用亦无状态或证书变化。

### B 批（24 题；第一轮组合增益：sb-01、sb-15）

| 变体 | 解出（PROVED+DISPROVED） | vs original 丢失/新增 | generate 调用/候选 | linear_solves | cuts_tried | 节点 | 序改变调用 |
|---|---|---|---|---|---|---|---|
| original | 16（10+6） | — | 58 / 511 | 685 | 102 | 1456 | 0 |
| no_residual | 15 | 丢失 sb-01 | 64 / 682 | 810 | 120 | 1704 | 20 |
| neutral | 15 | 丢失 sb-01 | 62 / 677 | 780 | 117 | 1646 | 37 |
| reverse | 14 | 丢失 sb-01、sb-15 | 63 / 661 | 804 | 126 | 1717 | 44 |

- sb-01：原序 1 次 generate 调用、30 候选、cuts_tried=1、used=1、42 节点即 PROVED；三变体均 UNKNOWN（5 次调用、148–179 候选、cuts_tried=15、229–244 节点）。仅去掉 residual 提升（保留结构分）已足以丢失该例，故 residual 排序对该例是决定性差异（单次运行范围内）；中性序同样丢失，不能把结构分单独分离为充分条件。
- sb-15：原序 PROVED（cuts_tried=3、used=3、83 节点）；no_residual 与 neutral 仍 PROVED 但证书不同（used=2）；reverse 丢失（cuts_tried=15、160 节点、UNKNOWN）。
- 其余 22 题四变体状态与证书全同。

### 开发集（22 题）

四变体均为 20 解出（15 PROVED＋5 DISPROVED＋2 UNKNOWN），无丢失/新增；reverse 对唯一组合使用例 dev-08 证书不同（仍 PROVED）。但四变体 generate 均为 5 次调用、6 候选、linear_solves=6，cuts_tried 合计仅 3–4，排序机制几乎未被触发，本批仅作管线见证。

## 改名敏感性（仅对有真实差异的 5 题整批复跑四变体）

通用双射改名（变量按首现序映到未占用新字母、逆序分配），原题与改名题各自独立重放：

- A 的 sa-08、sa-13：改名后四变体均 PROVED（reverse 证书仍不同）——状态结论稳定。
- B 的 sb-01：改名后原序 PROVED、三变体 UNKNOWN；sb-15：改名后 reverse UNKNOWN、其余 PROVED——B 批排序模式在改名下复现，不是单次墙钟抖动或纯名称字典序伪迹（改名亦为单次运行）。
- 开发集 dev-08：改名后四变体均 PROVED。

## 局限（不得外推）

1. A/B/开发集现为公开回归题，本诊断**非盲**；增益例分组用第一轮既有 on/off 对照事后归类，不进搜索输入。
2. 生成阶段过滤（与目标相关的相关性门槛）与 `direct_candidates` 在四变体中不变，残差求解成本已在 generate 内付出：`neutral` 是对已过滤候选池的无目标序，**不能宣称关闭全部启发式或节省残差成本**。
3. 每（题，变体）单次运行；重排后轨迹发散，后续调用的候选总量是轨迹结果而非逐节点配对（逐调用等价性由断言保证）。墙钟仅作记录，不作增益依据。
4. 每批组合增益例仅 2 个，开发集实际 generate 调用仅 5 次：结论限于本协议与样本，不估计普遍比例。

## 证据与复验

- 脚本：`benchmarks/direction_ranking.py`（sha256 `be6cb8234c39a1c66fc53b956e979470d5ca66fef68f630623f398b7a7d4fca6`）
- 原始数据：`results/directions/diagnostics/ranking.json`（sha256 `0c5cb8a4b8ed64f2e3c0f38148f780c7964044bebd0a50cc1ef8bd769877da57`；含逐题逐变体状态、候选数、linear_solves、cuts_tried、节点/时间、证书规范 sha256 与证书本体、generate 聚合、改名记录；总耗时 129.1s）
- 复验命令：`python3 -B benchmarks/direction_ranking.py --out results/directions/diagnostics/ranking.json`（仓库根目录执行；耗时与墙钟字段为噪声项，状态与等价断言应可复现）
