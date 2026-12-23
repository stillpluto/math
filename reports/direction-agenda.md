# 方向 agenda：失败反馈搜索与量化 wamgm 叶子（#6，非盲开发报告）

结论先行：**失败驱动的分阶段补充（feedback）未胜过同工具固定池（fixed）**——
60 题（自创 12 + 封印 D/F 48）五组对照中 feedback 与 fixed 逐题同分，
全部胜场发生在第一轮组合（basic/fixed_pool），进入证书的候选 100% 来自
basic 来源；targeted/residual/reduce 从未贡献胜场，反馈的唯一可测效果是
早退省时（见 §5）。真实增益来自两处与反馈无关的部件：(1) qcheck 量化
wamgm 单组叶子的表达力（必需增益：自创 1 题 + 封印 5 题）；(2) agenda
原生证据组装（cut 组合等式倍式/wamgm、正规化 slack），使普通 SOS/AM-GM
候选能被 qcheck 重放。**即：本方向尚不能自动选到能赢的新事实，只有新叶
子与早退。**

## 1. 三分法（严格分开）

- **qcheck 原有纯规则**：atom 组合证据（前提引用、平方、域事实、常数偏移）、
  eq_combination（等式倍式）、cut、forall_intro 等。本轮未放宽、未改其语义。
- **增加 wamgm 的表达力**：新增 `wamgm` 叶子（nt-kernel/quantified-wamgm-1.8），
  把 proofcheck 已冻结的 E1 加权 AM-GM 以单组形式搬进量化核验。这是
  expressiveness 增量，本身不是搜索算法收益。
- **算法收益**：agenda 的分阶段反馈相对 fixed 固定池的增量。结果：0（见 §5）。

## 2. 数学工具复用与 wamgm 叶子

qcheck 新增 `_r_wamgm`（`descent/qcheck.py`）：节点恰为
`{rule, evidence:{method, monos, weights, target, amount}}`，无乘子、无剩余、
无子树；目标须为 `>=` 多项式原子。检查：2..5 个互异规范单项式（字符在当前
params 内、按字典序规范）、真有理规范字符串权重（`str(Fraction)==raw`）、
正权、和恰为 1、amount>0、单项式总长界。随后以当前核验器导出的域
（natural→nnint、positive→posint、integer→int、real→real，绝不采信节点
自报）构造固定的 proofcheck 单组节点
`{rule:wamgm, multiplier:None, remainder_poly:{}, groups:[组]}` 并调用
`proofcheck.replay(..., '>=')`；最后要求组多项式与当前原子成正比例
（`_fact_implies`），完成原式绑定。核验器不导入搜索器，不分派其它规则；
replay 的任何拒绝一律 fail-closed。

为什么在变量可负时成立：外层单项式取值须非负（replay 按域逐项检查：
偶次单项式，或非负/正域中的变量），记其取值为 aᵢ≥0、目标单项式取值为 T。
变量可负时几何平均 Πaᵢ^wᵢ 等于 **|T|** 而非 T（指数凸组合等于目标指数
向量时乘积的绝对值即 |T|，如 x²,y² 的几何平均为 |xy|）。正有理权、权重
和为 1 时有限项加权 AM-GM 给出 Σwᵢaᵢ ≥ |T| ≥ T；某 aᵢ=0 时按正权约定
乘积为 0 且此时 |T|=0，不等式仍成立。测试覆盖：整数域奇次目标
（x²y²+y⁴−2xy³，T=xy³ 可负）被接受、指数写错被拒、自然数域奇单项式被
接受而整数域被拒、> 原子被拒、权重和/规范字符串/零负权/amount 非正/
额外字段/作用域外变量均被拒。whitelist 的 `wamgm` E1 条目同步登记该
量化叶子；`frozen.py` bump 至 `nt-kernel/quantified-wamgm-1.8` 并更新
qcheck.py/whitelist.py 哈希（见 §7）。

普通 SOS / 等式倍式 / 单项符号等在本设计中的落点：SOS 候选进 atom 平方
项；等式倍式（非常数因子）经 cut + eq_combination 叶子组合（该叶子为
qcheck 原有规则，未新增）；域单项式经 atom 的 domain 项或偶次开方进平方
项；`>=`/`>` 前提经 atom 引用（正系数）。原题本身从不作为中间公式被
冒充发现：cut 公式仅为候选多项式原子，且逐条由叶子规则证明。

## 3. 真困难反馈（lemma_cone 诊断增量）

`descent/lemma_cone.py` 可选 diag 新增 `residual_monomials`：Phase I 不可行时
给出人工变量为正的行所对应的单项式（去重保序），与已有
`artificial_positive_count/sum` 并列。只记录既有 Phase I 状态，不改变任何
旧调用的计算路径与返回值（单测锁定）。此前 `missing_monomial` 在实际
样本中从未触发（slack 列覆盖偶次单项式），故此增量信号是定向生成的
主要靶标来源；无信号时退化到多项式坏项并在 stats 中记录决策来源。

## 4. agenda 机制与 API

`descent/qagenda.py`（新，搜索模块，不入可信闭包）：只处理全称量词下
`>=` 原子结尾、gamma 全原子的形态。候选来源（动作与权重来源全部记入
stats）：basic=`lemma_search._propose`（平方发现+因子平方+AM-GM）、
targeted=按 diag 残余/缺失单项式或坏项枚举因子对二项平方（比例取自
`lemma_residual._pair_ratios` 与 {±1}）加定向 AM-GM、residual=
`lemma_residual.discover`、reduce=`lemma_reduce.discover`（仅等式前提时）。
组合一律 `solve_cone` 精确非负求解；证据原生组装后经
`qcheck.verify(..., qrep=False)` 自验，调用方按原题再验才可采用。

反馈决策（feedback=True）：basic 组合失败→按 diag 选靶（missing >
residual_monomials > 坏项回退并记录）→定向生成（added=0 则记 dead_step
跳过组合）→residual→reduce，每段重组；展平失败只许一次子池重试
（wamgm 不可用→sos 子池；slack/超限且用到倍式→去倍式列）。
feedback=False：全部来源一次生成、一次组合、一次展平，无任何失败驱动
选择或重试（同工具同上限的固定池对照）。

接线：`qsearch.prove(..., agenda=False, agenda_feedback=True,
agenda_wamgm=True)`，三者严格 bool（非 bool 抛 ValueError 并返回拒绝），
默认全关时原路径与 stats 形状不变。agenda 仅在主搜索干净穷尽（无证明）
后在总截止内切入 60% 时间片；门控（复核 #8）：显式小预算
（node<2048/witness<96/exists、quantifier 子预算低于默认）跳过 agenda
（reason=explicit_budget_small）；主搜索以 _Budget/_Timeout/递归超限/
ValueError 或内部核验失败退出时跳过（main_search_abnormal_exit）；
不使用宽泛 except——agenda 实现错误向上抛出，不静默降为 UNKNOWN
（候选 replay 仅吞预期的 InvalidProof，展平/自验仅捕获核验拒绝
ValueError）。绑定变量与 given 同名、量词链重名等捕获风险保守拒绝
（inapplicable:bound_var_in_given/duplicate/in_params，恒等 eigen）。

硬上限：候选 ≤600、组合 ≤8 次、定向 ≤64、全局截止内分段分配；
极小时间预算（0.01s）不挂起。

## 5. 对照结果（5s/题，非盲；失败原样保留）

运行器与逐题日志：`results/directions/agenda-dev/`
（problems_self.json 为 #1 已冻结的 12 题副本，D/F 只读题面）。
`self_results_stale_pre12.jsonl` / `sealed_results_stale_pre12.jsonl` 为
#6 轮旧证据（两臂版；s04/s12 为旧变量遮蔽口径），已标注过期保留；
最终验收数据在 `self_results_final.jsonl` / `sealed_results_final.jsonl`。

五组：off（原路径）/ purefixed（固定·无 wamgm）/ local（反馈·无 wamgm）/
ablation（固定·有 wamgm）/ on（反馈·有 wamgm）。fixed 与 feedback 同候选
生成器、同硬顶（600/8/64）、同总截止，仅差失败驱动选择与重试；
nowamgm 两组在入池前整体剔除 wamgm 候选（skipped_wamgm 计数：自创
purefixed 263/local 158；封印 1590/1465），不再浪费展平预算。

自创 12 题（10 真 2 负例，全部 proved 均独立复验通过）：

| 组 | proved | 备注 |
|---|---|---|
| off | 1 | 原 qsearch 主搜索仅证 s11 |
| purefixed | 7 | |
| local | 7 | 与 purefixed 逐题相同 |
| ablation | 8 | |
| on | 8 | 与 ablation 逐题相同 |

封印 D/F 48 题：off 0、purefixed 7、local 7、ablation 12、on 12，
全部 proved 均经运行器 qcheck(qrep=False) 重放通过。

归因（不把“证书使用”当“必需”；必需性只看组间差）：

- **反馈 vs 固定**（local−purefixed、on−ablation）：自创与封印均为
  0 差。胜场 win_stage 全为 basic/fixed_pool 首轮组合（combines=1），
  entered_by_source 100% 为 basic 来源（封印 on 胜场 57 个候选全来自
  basic）；targeted 在失败题上实际触发（decisions 记录在案，含
  residual_monomials 靶标与 dead_step 跳过），但从未进入胜场证书。
  反馈的唯一可测效果是**早退**：basic 胜出即停，不再生成后段候选池，
  平均耗时略低（封印 on 0.088s vs ablation 0.095s；自创 0.036 vs 0.052），
  失败题上反而多付组合次数（combines=3 vs 1）。
- **wamgm 叶子必需性**（ablation−purefixed = on−local）：自创 s05 1 题、
  封印 sd-12/sf-10/sf-11/sf-14/sf-16 共 5 题。另有胜场虽在证书中使用
  wamgm 但纯 sos 组同样可证，不计必需。
- **直证**：与原题成比例的候选不再预杀（定向测试
  4x²+9y²−12xy 一步直证、proof_kind=direct 已锁定）；最终 60 题胜场
  中 direct 数为 0（均为真实组合），stats 字段 proof_kind/direct 与
  entered_by_source 逐题记录在 final 日志。

## 6. 费用与边界

每题实测 ≤0.85s（5s 预算未绑定，生成器提前耗尽）：本批题过小，
时限分配型反馈无法在此测出，结论边界为 ≤48 项小多项式非负题；
不覆盖求和、数论谓词、多层量词交替、given 非原子前提。
控制组按相同可用候选生成器、相同候选/组合上限与同一总截止；
feedback 与 fixed 的差异仅在“是否按上一步失败选下一批/重试”。
本轮修复（#12）：wamgm 叶子显式拒绝空目标正比例绑定（单测锁定）；
目标射线候选不再预杀并区分 direct/combination（无死 cut：直证不建
cut/atom 包装）；nowamgm 入池前剔除；定向生成 raw 硬顶 64 + 内层
截止（aabbccdd 单测）；常数残余标签记为 1；nat/pos 不可表 slack
（奇次多变量单项式）直接不进列（最小保守方案，未新增核验规则，
封印题 flatten_fail 已清零）。

## 7. 受影响文件与测试

- `descent/qagenda.py`（新）sha256 8850c02d…
- `descent/qsearch.py`（薄接线+门控）5ace7bd3…
- `descent/lemma_cone.py`（仅 diag 增量）2ae5b067…
- `descent/qcheck.py`（wamgm 叶子+空目标拒绝）f3c93c7b…（冻结哈希已同步）
- `descent/whitelist.py`（E1 登记说明）c439afa4…（冻结哈希已同步）
- `descent/frozen.py`（解冻说明+1.8 版本+哈希）48dd788b…
- `tests/test_qagenda.py`（新，22 例）f9be3866…
- `results/directions/agenda-dev/run_agenda_dev.py` d87bf1c4…
- `reports/direction-agenda.md`、`results/directions/agenda-dev/*_final.jsonl`
  （旧两臂结果改名 `*_stale_pre12.jsonl` 保留标注过期）

复测（新测量命令）：
`python3 -B -m unittest tests.test_qagenda tests.test_frozen tests.test_quantified tests.test_default_search tests.test_qrefute tests.test_lemma_cone tests.test_lemma_residual` 全过（默认关时旧行为与证书不变）；
`python3 -B results/directions/agenda-dev/run_agenda_dev.py self|sealed`
重跑五组并生成 `*_final.jsonl`。
未改 proofcheck.py 与既有测试、未改核验语义；未读 D/F 答案键或其它
题库、未改 D/F 归档；D/F 与自创题均为已见题（非盲），失败样例
（eq 同名题保守拒绝、假题）原样保留在日志中。勘误（#16 复核）：
靠 wamgm 必需胜场转正的是 **sf-16**（ablation/on proved、
purefixed/local unknown，证书含 1 个 wamgm 组）；**sd-16** 五组仍全
UNKNOWN，仅其 flatten_fail（旧轮 slack_mono:abcc）因保守 slack 而
清除。§5 必需性清单中的 sf-16 无误，此处原“sd-16 转正”为笔误，已更正。

非阻塞细节：`_ingest` 以 agenda 全局截止（`self.deadline`）与 600 候选
硬顶为停机线，局部切片由各生成器自身 `dl` 约束；若某生成器不严格遵守
`dl`，入池可能越过局部切片配额，但不会越过全局截止与候选硬顶，
不影响正确性（最终仍由组合 deadline 与核验器把关）。
残余风险：叶子仅 2..5 项组、agenda 仅 `>=` 原子形态、绑定变量与 given
同名题不适用、预算未绑定时反馈价值无法测（仅早退可观测）。

## 8. 可证伪下一步

1. 在 5s 真正绑定的大题（生成器不耗尽）上重测 feedback vs fixed：
   若时限分配无价值，两臂应继续同分（本轮“简单固定池不弱于反馈”）。
2. targeted 定向若改用 Phase I 对偶价格选靶（而非仅残余单项式集合），
   预测至少在 1 道当前 UNKNOWN 封印题上产生 added>0 且进入证书；
   否则定向生成应删除。
3. eq 同名量词题（s04/s12 型）：需 qcheck 侧支持 given 变量下的全称
   引入（如 imp 包装）才可表达，本轮保守拒绝；若不补该表达力，
   agenda 对带等式前提题恒不适用。
