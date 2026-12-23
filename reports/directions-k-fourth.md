# 独立实验验收 · K 组证明方向与消融（第四轮计分）

结论：**无方向错误、无伪证。联合合成与联合冲突矛盾各有真实增益，但都是单一核心机制；附加平方（products）增益为 0；discovery 有进有退、净 0。**

- 构造方向（dirconstruct 树）：`local`/`on`（joint=True）相对主干多证 2 题（sk-19、sk-22），同丢 1 题（sk-31，witness 预算耗尽，非超时）；`ablation`（joint=False、products=True）与 `off`、主干完全同集。两增益的冻结统计均为 `mode=joint、evidence=combination、squares_used=0、add_square_columns_used=0`——`local`（无 products）已得同样增益，故 products 在 K 上无作用（`on` 与 `local` 逐题状态完全相同）。两增益见证为多存在量链，实现统计 `in_pool=None` 属实；独立反事实逐层复核（`results/directions/trials/k/diagnosis.json`）证明各层见证精确命中主干原始候选池（sk-19 下标 6/0、sk-22 下标 4/0），严格池外发明计数为 **0（已确定）**。机制上联合锥确为 construct 证书的实际生成来源，能力增益只是有界选择时机（旧生成器逐层可生成、旧主干原上限内因排序与计费未达）：独立诊断单独放宽一个公开上限后主干以相同见证闭合（非正式分数），故不能断言新增闭合工具必要；触顶未达不排除其它证明方法。
- 冲突方向（dirconflict 树）：`conflict_local`（joint、无平方）在纯线性阶段多推翻 3 题（sk-04/05/06），`conflict_on`（joint+平方）再多 2 题（sk-24、sk-30，`stage=squares`、实际用平方基）。单条件两臂（`conflict_base`=purefixed 无平方、`conflict_ablation` 带平方）与 `conflict_off` 在 5 题上全部 UNKNOWN，且单臂统计显示已抵达成功 env（sk-04/05/06 的 a=0、sk-24/30 的 a=1），只是单条件子集解不出——联合必要性在同一工具池/同 env 枚举/同预算内成立（≠数学唯一性）。
- discovery 树（`discovery+compose`）：多证 sk-11、sk-25，丢 sk-01、sk-31，correct 仍 15/32。两增益的终局统计为 `local_used_in_final=1、final_compose=0、final_used=[]`——机制是局部见证生成（`local_new` 按去重构造不在旧池：sk-25 根层 cand17、sk-11 内层 depth4 cand65），仅局部臂独证两题，不是 compose/分类增益。两丢失同为共享 witness 预算（96）在内层额外尝试下触顶：sk-01 仅局部尚可证（95/96）、全开叠加分类回调 3 次失败；sk-31 仅局部已失败（+7 超余量 4）。相对 discovery，construct 为 +01/19/22 −11/25，conflict_on 为 +01/31 及 5 反例 −11/25（PROVED 侧另计反例侧）。
- 证明与反例不相加为单次成绩：constructive 增益全为 PROVED 侧，conflict 增益全为 DISPROVED 侧，分别报告。

机器评分：`results/directions/trials/k/score.json`（SHA256 `d095a152c2057ecb386c72dd8312b09e1138d4ba49dcdaea70e03fe4d4d94be6`；#139/#145 仅修正归因文本与新增诊断字段，正式分数不变）。统一入口交叉见 `reports/directions-k-reference.md`。可复现诊断为显式参数版 `diagnose.py`（无默认根/通配/覆盖），可移植命令见 §7。

## 1. 输入与冻结版本核验（读键前完成）

- 工作树 `/Users/pluto/math-dirjudge`、分支 `pluto/test/dirjudge`，基线 `bb901e2`；本轮只新增本报告、`score.json`、参照报告两文件及 #139 诊断两文件（`diagnose.py`/`diagnosis.json`），探针在系统临时目录 `/tmp/k128`，未提交、未改冻结数据/代码。
- 11 组 summary SHA256 与任务给定值逐一相等（全称见 score.json）；题单 `dir_sealed_k.json` = `b7e03eff…fec4`、键 = `38e5ed60…089ac`、归一化 problems 散列 = `140ad3c0…82b`。
- v7 测量器 `benchmarks/direction_benchmark.py` = `5bbc69db…1594`，与 11 组 summary 内 `code.benchmark_sha256` 一致（依赖 `four_transfer.py` = `d3697f9c…4344` 亦一致）；#139 只读复核副本 `/Users/pluto/math-discovery/benchmarks/direction_benchmark.py` 同为 `5bbc69db…1594`（同树现行 v8 不采信、未触碰）。已按 #129 向 lead 简报：无本地测量器临时副本。注：核验后观察到共享工作树中该文件被并行任务改动出现散列漂移（非本轮所为、未触碰）；本轮计分基于冻结 summary 记录的 v7 与临时自写探针，未依赖漂移后文件。
- 源快照：11 组全部重算一致——default/reference 主干 `/Users/pluto/math@8e7ebda`（111 个 descent py，combined `7b24aac7…`），dirconstruct（112，`6b248313…`）、dirconflict（112，`e16288a2…`）、math-discovery（114，`8e273bf7…`）；manifest `post_check_all_match=true`。
- 题面绑定：32 题（real=20、integer=10、positive=2；given 长度 2×30、3×1、4×1），`given` 以换行连接为搜索输入；11 组每题 run 内 problem 与封存题单归一结果逐字段相等、顺序一致。given 文本重复 5 处（goal+given 组合无重复），见局限。
- 参数：11 组均为 5s 硬顶、无整数预算、`qrep=False`、新进程搜索+独立新进程 `qcheck.verify(qrep=False)` 重放；组件参数与预注册逐组一致（constructive 四层、conflict 五臂含 purefixed、discovery on）。全部 run exit=0、stderr 空、problems 列表 0，无 ERROR/TIMEOUT/REJECTED；最大单题 elapsed ≤0.663s，没有一题撞 5s 上限（失败主因是 witness/量词预算触发或搜索以 UNKNOWN 结束）。

## 2. 逐题计分与分层

键：24 真 / 8 假，四层各 8（6 真 2 假）。11 组**方向错误 0**（无一 PROVED 假题或 DISPROVED 真题）。correct（与键一致数）：

| 组 | correct | 分层 A/B/C/D | vs default（PROVED 侧） | vs default（DISPROVED 侧） |
|---|---|---|---|---|
| default | 15/32 | 5/2/6/2 | — | — |
| off | 15/32 | 5/2/6/2 | ±∅ | ±∅ |
| on | 16/32 | 5/4/5/2 | +sk-19,22；−sk-31 | ±∅ |
| local | 16/32 | 5/4/5/2 | +sk-19,22；−sk-31 | ±∅ |
| ablation | 15/32 | 5/2/6/2 | ±∅ | ±∅ |
| discovery | 15/32 | 6/3/5/1 | +sk-11,25；−sk-01,31 | ±∅ |
| conflict_off | 15/32 | 5/2/6/2 | ±∅ | ±∅ |
| conflict_ablation | 15/32 | 5/2/6/2 | ±∅ | ±∅ |
| conflict_local | 18/32 | 6/3/7/2 | ±∅ | +sk-04,05,06 |
| conflict_on | 20/32 | 6/3/8/3 | ±∅ | +sk-04,05,06,24,30 |
| conflict_base | 15/32 | 5/2/6/2 | ±∅ | ±∅ |

基线已解集：default/off/ablation/conflict_off/conflict_ablation/conflict_base 共同 PROVED 14 题 + DISPROVED 1 题（sk-15）；与 discovery 再取交集为 13（12 PROVED + sk-15，discovery 缺 sk-01/31、多 sk-11/25）。有界成功（统一定义）：冻结参数/预算/工具池内、经独立重放核验的成功与差集；超出边界的放宽上限/删 cut/单因素消融只作外部观察，不计正式分数。禁止只比总数：constructive 与 discovery 的 “15→16/15” 都含丢失项，已逐题列出；`on`/`local` 丢失 sk-31 与 discovery 丢失 sk-01、sk-31 均为 witness_budget（见 §4）。

## 3. 独立重放（正式结论口径）

- 证书散列：175 份声称证书文件散列与 summary 记录全部一致（11 组 15+15+16+16+15+15+15+15+18+20+15）。
- 目标树新进程 `qcheck.verify(..., qrep=False)` 原题重放：**175/175 通过**。
- 交叉（增益与基线关键 14 份证书）：主干 qcheck 14/14、主干 proofcheck 14/14 通过——增益证书全部可用主干既有可信规则表达，无新核验规则；新意在搜索侧合成，不新增验证权限（`qconstruct.py:12-14` 亦明示附加平方无新内核规则）。
- 探针命令模式：`python3 -B /tmp/k128/replay_one.py <目标树> qcheck <cert>` 与 `search_one.py <目标树>`，均仅调用目标树 `descent.qcheck.verify/prove`，新进程、原始题面、5s 预算；结果汇总见 score.json `probes`。

## 4. 归因（因子消融 + 证书统计）

### 4.1 构造联合合成（sk-19、sk-22）
- 同树对照：`off` 两题 UNKNOWN（sk-19 全局 witness_budget=96 在第 7 个外层试用前触顶；sk-22 为量词子树节点上限剪枝：46 候选/258 节点、`reasons.quantifier_budget=1`，第 4 次内层搜索剪掉顶层节点，非自然枚举耗尽）；`ablation`（同池逐步整组固定、joint=False）两题 UNKNOWN（sk-19 只试 4 组全拒、sk-22 试 12 组全拒且均在首个外层内，未共同尝试成功元组）；`local` 与 `on` 同以 joint 锥一次解出（attempts=1、basis=3、conditions=6、共享仿射见证）。见证 sk-19：x=a、y=a+2（事实 `ineq:0/1 + offset`，严格来源 offset）；sk-22：x=2、y=a−2（`ineq:0/1`）。
- 反事实逐层成员（`diagnosis.json`，主干 `witness_candidates` 本地枚举、未喂搜索器、精确多项式相等）：sk-19 第 0/1 层池大小 15/16、下标 6/0；sk-22 池大小 12/13、下标 4/0——各层见证均为旧池原样可生成。实际顺序（独立日志探针）：两例第 0 层见证试用 0 次（排序决定需排至第 7/5 个外层试用，计数上限在到达前触发）；第 1 层见证试用 0 次是第 0 层未达的下游必然后果（内层实际在前几个外层代入下生成，公式不同），非独立筛选失败。主干既有 `_joint_witnesses` 首分量与证书不符、qjoint 元组 0。结论分开：机制上联合锥联立生成并闭合（实际算法来源）；能力边界上旧生成器不缺见证，增益为有界选择时机（排序+计数），不归因池外发明；放宽上限的独立诊断（单独 witness_budget=192 解 sk-19、单独 quantifier_budget=512 解 sk-22，均得相同见证）只说明旧工具足够，不替代正式 5 秒计数，本轮未加额重跑。
- products 的真实作用为 **0**：`on` 比 `local` 多 5 行左右列（附加平方列），但 32 题 `add_square_columns_used=0、squares_used=0`，状态逐题相同。工具口径：products 是单项式（含参数乘积单项式）为底的附加平方列，不是一般乘积事实。
- 丢失 sk-31：`on`/`local` 均 UNKNOWN（witness_budget，cand=96，0.13s），`ablation`/`off`/主干 PROVED（≤0.10s）。独立方法级诊断：联合调用 5 次全拒共计费 6（首点 chain2 non_affine 计费 2，自然试用前先扣费），自然成功需第 92 个自然候选，计费后余量不足触顶——与 discovery 丢失同属共享 witness 预算挤占（sk-01 反例：construct 开销 7 < 余量 19 故存活）；复跑稳定，非超时抖动。后续保留原型须防挤占。
- 池外但无增益的分离项：sk-20 的 joint 组件给出新见证 3+a/2（`in_pool=False`），但旧池第 4 候选常数 2 已解 PROVED，不计增益；`ablation` 在 5 道已解题上 `in_pool=True` 全为池内成功。
- 严格性/容量/fallback：锥解一次齐次化（严格标记行只参与求解、不入证书）；锥失败回落普通搜索，无错误结论。

### 4.2 discovery 局部见证（sk-11、sk-25；丢 sk-01、sk-31）
- 两增益：`local_used_in_final=1`、`final_used=[]、final_compose=0`，见证 sk-11 为 (1, a+4)、sk-25 为 **3+b/2**（多项式 `{'':'3','b':'1/2'}`）。独立单因素隔离（k135 discovery.log/disc116）：仅局部臂（abl，compose=False）独证两题（cand65/17），关局部即失；胜出见证为 `local_new` 池外新增（sk-25 根层 depth0、cand17；sk-11 内层 depth4、cand65），不是仅排序提前；主干在上限 2048/2048 下实际耗尽 631 候选仍 UNKNOWN（25 实际 15 耗尽，独立诊断、外部观察）。不归因 compose/分类（`noatom` 与全开逐项同）。
- 丢失两题的因果点是共享全局 witness_budget(96) 计账，全部额外开销实际发生在内层节点，不能都归局部候选单独：sk-01——仅局部证（95/96 勉强过），全开因局部(+18)与分类回调(3 次付费)叠加越 96 失败，`nolocal` 证 80、`nobranch` 证 95，双关 ≡off 77；sk-31——仅局部已失败（局部 +7 超余量 4），`nolocal` 亦失败（回调 6)，双关 ≡off 92。自然成功见证位于 77/92（81%/96%），在旧顺序与成功前计费不变时，任何同池新增开销超余量即翻转，与新功能是否在成功路径触发无关（atom 全程 0、量词命中 0 已证伪另两假设）。统一干预（仅关内层探索）：恢复 sk-01/31 两旧例、保留 sk-25 根层增益、失 sk-11 内层增益——关嵌入探索不能同时保全。净值 0。相对 discovery：construct +01/19/22 −11/25；conflict_on +01/31 及 5 反例 −11/25。

### 4.3 联合冲突矛盾（sk-04/05/06；extra sk-24/30）
- 因子结构（同树、同 env 枚举、同有序工具池序列、仅叶列可用性不同）：
  - `conflict_base`（单条件、无平方）：5 题 UNKNOWN，envs 已含成功 env，单条件子集 not_found（combos 7–12）；
  - `conflict_ablation`（单条件、可用平方）：5 题 UNKNOWN，同 env 抵达、not_found（pivots 187–390，大于联合布线）；
  - `conflict_local`（多条件、无平方）：sk-04/05/06 于线性阶段 1 次组合解出（used_conditions 2/3/2 个、squares=[]）；sk-24/30 同 env 抵达仍 not_found；
  - `conflict_on`：sk-24/30 第二阶段 `stage=squares` 解出（实际用平方基 2/1 个、used_conditions 3/2 个、combos=2）。其余 3 题与 local 同路径（线性阶段、squares 空）。
- 准入核对（有界模式纳入）：5 题均为多真实条件联合使用（used_conditions≥2），均为原条件投影的线性列，平方为工具池生成的附加非负列（投影的是原条件本身），非发明引理；旧参数池已有 0/1，旧裸反例入口不处理存在合取（主干 `qcheck.py:769`），同入口单条件仍失败。逐项扰动四类分列（`diagnosis.json` 逐项重放）：改引用 12/12 拒、改单个组合系数 10/12 拒（sk-05/30 首项松弛接受）、逐个删平方 3/3 拒、删 cut 并重编号独立证据全拒（k135 cuts.log，本轮未重跑该类）；**删单个组合项 12/12 仍通过**——核验器可从上下文重新匹配相斥原子（`qcheck.py:510-517`），不得声称逐项删除必拒或数学必要。单条件同池同 env 失败与同预算复跑×2、改名（冻结探针记录）另行成立；used_conditions 是“实际使用了”，necessity 只在共享工具池与预算内成立。
- 无假推翻：conflict 共尝试 12 题（含真题 UNKNOWN 侧），DISPROVED 方向错误 0；sk-08、sk-13 两假题所有臂均 UNKNOWN（如实披露）；sk-15 基线旧反例与 conflict 无关（off 臂已得）。

## 5. 复跑、改名、缩放与证书扰动（临时诊断，不进正式计数）

- 同预算搜索复跑 34 次（新进程、5s）：增益题原样复跑全部复现（构造 on×2+local×1 每题、discovery×2 每题、conflict_local×2 每题、conflict_on×2 每题）；丢失题复跑稳定 UNKNOWN。
- 捕获避让改名（未用字母一一映射）：搜索复跑 9/9 状态不变；证书改名后目标树重放 9/9 通过。
- 正比例变形两类分开记录：(a) 变量整体 `(2*v)`（实数域 7 题，#128 探针）7/7 保留；(b) 原子两边同乘 2（不动量词、不动整除类，`diagnose.py` 通用变换）9/9 完整且搜索状态保留，覆盖整数域 sk-19/sk-30（严格与域保持）。失败原样保留在 `diagnosis.json`。
- #139/#145 可复现诊断（显式参数版 `diagnose.py` schema/2，命令见 §7）：反事实逐层池成员 2 例×2 层精确命中（调用 witnesses 4 次）、冲突逐项扰动 44 次重放、变形搜索 9 次（仅核状态保留）；证书未传给搜索器，反事实与实际复现分开标记，调用计数见 `diagnosis.json`。放宽上限/删 cut/单因素消融为外部观察（`diagnosis.json` external_observations），非包内结论。
- 签名扰动（每增益 1 例可拒绝扰动，穷举首个“组合推不出”）：改/删组合项系数被核验器拒绝，如 sk-19 首组合项系数 1/3→4/3 拒绝（“该组合没有推出目标原子”）、sk-04/05/06/24/30 对应“没有推出矛盾”。原证书同口径两树均通过。sk-19 完整签名证据见 `reports/directions-k-reference.md`。
- 同形/污染：K 与旧开发集（22 题）、math-discovery 下 sealed 授权九集 a,b,c,d,e,f,g,h,j 及 #139 另引 i 集（40 题），共十集做精确、alpha-改名与 constants-erased skeleton 三类签名比对，9 个增益案例均无命中；候选三树 tests/descent 中无 `sk-` 题号。未据此推断模板独立（见局限）。

## 6. 局限与风险

- 机制独立性被高估：匿名独立核对（`/tmp/kcheck_e3WCu1/sealed_k_review_anon.md`，散列与清单一致）指出 32 题为 12 细粒度模板 / 6 机制家族，`distinct_sources=32` 不等于独立来源；10 道显式全称/蕴含题全为真、8 道假题全为纯存在式、`or` 仅 1、`not` 为 0，否定/EA 交替与析取覆盖基本未测。增益按机制计：联合见证合成 1 类、联合矛盾 1 类（平方为子类）、局部见证 1 类，后者净 0。
- given 重复 5 处、部分前提冗余/前件与 given 同文（匿名核对 9/10）——覆盖限制如实记录，不影响逐题绑定核验。
- 容量与截断：构造锥在 K 上 basis=3/conditions=6 均小规模达成，未见容量墙；`in_pool=None` 为实现统计事实，池成员结论以反事实逐层精确复核为准（已确定池内）。共享 witness 预算脆弱性：晚位见证（≥约 80% 预算位）对任何同池新增开销敏感（construct sk-31、discovery sk-01/31 同类），后续接入需新候选预算隔离/分区或逐节点子预算（不放大总额），本轮不写修复。删除单个组合项可被核验器上下文回退接受，扰动证据按类分列、不得概括全拒。
- 全部结论限于冻结参数与 5s 预算；witness-budget 型丢失提示新组件存在预算挤占风险，后续接入须保留旧路径预算份额。

## 7. 命令与交付

- 核验：`git worktree list`、`git status --short --branch`、11 组 summary/题单/键/两测量器散列、四树 descent 快照重算（python3 -B）。
- 重放：`python3 -B /tmp/k128/driver_replay.py`（175 目标树 + 14×2 主干交叉 + 15×2 参照，原始结果 `/tmp/k128/replay_results.json`）。
- 复跑探针：`/tmp/k128/driver_search.py`、`/tmp/k128/driver_certprobes.py`、缩放复跑脚本（原始结果同目录 `*_results.json`）。
- 可移植诊断命令（#145，显式输入；缺文件/散列缺项或不符/输出已存在均拒绝退出、不写输出）：
  `mkdir -p /tmp/kdiag && cp results/directions/trials/k/diagnose.py /tmp/kdiag/`
  `TK=$PWD/results/directions/trials/k; sha256sum $TK/*/summary.json $PWD/benchmarks/dir_development.json /Users/pluto/math-discovery/benchmarks/dir_sealed_{a,b,c,d,e,f,g,h,i,j}.json $TK/on/certs/on/*.json $TK/conflict_on/certs/on/*.json > /tmp/kdiag/hashes.txt`
  `python3 -B /tmp/kdiag/diagnose.py --trials-root $TK --main-tree /Users/pluto/math --constructive-tree /Users/pluto/math-dirconstruct --conflict-tree /Users/pluto/math-dirconflict --discovery-tree /Users/pluto/math-discovery --dev-file $PWD/benchmarks/dir_development.json --hash-file /tmp/kdiag/hashes.txt --out /tmp/kdiag/diagnosis.json --sealed-file /Users/pluto/math-discovery/benchmarks/dir_sealed_a.json --sealed-file .../dir_sealed_b.json ...（逐个十集）`
  本轮已验证：干净临时副本运行通过且结果与归档 `diagnosis.json`（schema/2）一致；负例（缺文件、输出已存在、散列篡改）均拒绝。放宽单个上限的外部观察公开命令模式为：在主干树新进程 `qsearch.prove(goal,given,domain,time_budget=5,qrep=False,<单个上限参数>)` 后以主干 `qcheck.verify(qrep=False)` 重放证书——本包未执行加额复跑，不写作脚本验证。
- 交付：本报告、`results/directions/trials/k/score.json`、`reports/directions-k-reference.md`、`results/directions/reference/k/comparison.json`，及 #139 追加 `results/directions/trials/k/diagnose.py`、`results/directions/trials/k/diagnosis.json`；未修改任何冻结数据、代码或其它文件，未提交。
