# 研究状态（默认搜索与表示法实验分离）

本轮统一交付基线为 `main@518dd25fbae136ed2275a6e279402f419450ef89`
（最终整合冻结于此基线之上：`qsearch.py=2febd466…a151`、
`qwitness_poly.py=f8bd2d5d…f561`）；
`main@b3f6d42522c5a1ea47a26be982ff0892b20707b5`（含 projcost 调度变更）
与下文「里程碑测量」各批、`main@8e7ebda5…` 均为更早时期的历史基线，
两时期的数字不合并、不相加。
当前代码以本树冻结文件为准：可信内核 `nt-kernel/quantified-1.8.1`
（[descent/frozen.py](descent/frozen.py)），接口版本与冻结散列见该文件。
核验采用 Python 精确算术；证明有效性与自主发现能力分别评估，
搜索失败恒为 `UNKNOWN`。

## 当前状态摘要

- 自动发现（`--discover`，`discovery=True`）与预设表示法路线
  （`qrep`/`--experimental-qrep`）明确隔离且互斥：默认两者均关，
  后者显式开启才运行。同一自动入口装入经复核的乘积/组合中间事实、
  运行时分类与见证、嵌套必要条件检查（`qproject`）、多前提冲突否证
  （`qconflict`）。用法与核验入口见
  [README 自动发现实验入口](README.md#自动发现实验入口--discover显式开关)。
- 关掉 `--discover` 不等于旧基线逐项不变：量化搜索的默认反例枚举、
  多层全称处理与回退含独立改善，与发现增益分开记账。第一版发现的
  冻结快照、整树散列与重装命令见
  [directions-replay.md](reports/directions-replay.md)。
- 相对 1.7，主干唯一新增可信叶子是 `order_cover`
  （依据 [direction-splits.md](reports/direction-splits.md)）：
  核验端从当前目标中取 2 或 3 个原子叶，各叶须为同一非零多项式
  `P` 的非零有理倍（方向按倍数翻转符号集），关系只取 `=`、`>=`、`>`
  且无模数、变量在作用域内，符号并集恰覆盖正、零、负时析取成立。
  数学依据是有序环全序三歧性；只证覆盖，不宣称互斥，严格互补二分、
  标准三分及重叠叶均可。证书仅含规则名，覆盖公式由核验端重算。
  隔离研究中的 1.9 整除覆盖未接入可信内核。
- 普通代数入口的组合（circuit）搜索已修复两项问题：
  `_circuit_on` 残差更新符号错误（将误加改为扣除，与核验端不变量
  `R = effective − Σ amount·m(a−b)^2` 一致），以及组合枚举的协作式
  截止检查（越时不启动新乘子、迟到候选丢弃）。原核验器
  `descent/proofcheck.py` 未改；搜索端只提议，逐项重放仍由核验器
  完成。见 [direction-circuit.md](reports/direction-circuit.md)
  与 [directions-replay.md](reports/directions-replay.md) 的 circuit 节。
- 缓存与预算：原子缓存只有一个。基础失败后才试发现层；发现层因子树
  预算中断记待补试（暂挂），外层退出可恢复补试，局部分支时限截断的
  结果不入缓存；全局节点/时间耗尽记确定失败。原子与分类行动的子时限
  取局部片、共享发现时间剩余与总截止三者之小；冲突反证单独按
  `min(总截止, 本次开始+2秒)`。协作截止在检查点复查，并非严格墙钟保证，
  在检查点检出的迟到候选丢弃且已付计数不退款；`qproject`
  节点数按实际 `_tick` 差记账。窄预算调度已更新（projcost）：无确认
  赋值时跳过恒通过的检查不付费（`skipped_no_env`），直达成本估计
  门控在剩余不足时跳过检查保留原搜索（`skipped_budget`），其余仍
  真实付费、无退款、不提高上限；显式小预算时冲突路线不运行。
  残余：估计低估废候选枚举（次阈值多耗 witness、状态仍未决）与
  深层嵌套未计入估计——所测三层嵌套案例在阈值处可丢 1–2 tick，
  这只是所测案例的观测，不是一般上界——不得称调度无损。
  见 [direction-scheduling.md](reports/direction-scheduling.md)、
  [direction-integration-v2.md](reports/direction-integration-v2.md)
  与 [projcost.md](reports/projcost.md)。
- 最终整合（统一树冻结散列 `qsearch.py=2febd466…a151`、
  `qwitness_poly.py=f8bd2d5d…f561`，算法未再改动）：固定十题默认
  **4/10 不变**，`--discover` **3→4**，唯一变化第 3 题 UNKNOWN→PROVED
  （显式 discovery 模桥接恢复），第 2/5/6 题仍未决且第 5 题仅单步、
  未计完全成功（见 [dioval.md](reports/dioval.md)）；12 题迁移集
  7→10、新增 3 题均为该模桥接，diotransfer 原报告中“按
  `not_triggered` 归因为基础路径”与“changed 为 0”的措辞在此更正：
  status 只跟踪行动集合，模桥接非行动记录，changed 应为 3
  （见 [diotransfer.md](reports/diotransfer.md) 集成复跑节与本页口径）；
  受控公开开发对照（非盲测）主干 0→集成版 8。I/K/N 102 本轮复跑
  39 证、16 否、47 未决（55 条新进程重放全过），逐题差异仅新增 si-12；
  si-12 一次性单独诊断（主干 UNKNOWN、本树 PROVED 且逐步核验通过）
  见 `results/dioval/si12/`，不改首跑分数。复现命令一律写
  `mktemp` 新路径，历史落盘只读，见 [README](README.md)。
- 第 2/5/6 题分解诊断（仅诊断、非完整证明，见
  [diogaps.md](reports/diogaps.md)）：完整题与自然顶层合取子目标
  各测 10 秒，第 2 题两方向均未决；第 5 题仅单步，正性与方程不变
  两支已新进程重放通过，但严格下降支 `3xy-z<z` 未证；第 6 题
  sub2/sub3 两支超时、sub1 快速穷尽。
- L、P 两组保持未测。预设表示法与用户挑战明确隔离。收尾真实复验
  （[directions-milestone-check.md](reports/directions-milestone-check.md)）中，
  第十题原串在默认入口与 `--discover` 下均为 `UNKNOWN`
  （`witness_budget`，未写证书），未启用预设路线，也未据此调整搜索器；
  复验未覆盖的其它历史题不据此断言当前结果。各批次数字按冻结实验树
  分开记录、不相加，汇总见[里程碑报告](reports/discovery-milestone.md)。

## 里程碑测量（按批次分开，不合并计数）

每行均为其冻结实验内的单次测量口径（`qrep=False`，独立重放通过
才计正式结论）；不同批次与不同原型不得相加，也不构成跨批盲测通过率。

公开验收复现（不是新盲测）：I、K、N 三组共 102 条单次串行复跑为
38 证、16 否、48 未决，非未决 54 条新进程重放 54/54 通过，与旧记录
逐题差异 0 条；这是对已公开记录的验收复现，不计为新题成绩，
也不与下表各批次相加。第十题复验与 O 组单例探针单独报告，
不计入 102 条。见
[directions-milestone-check.md](reports/directions-milestone-check.md)。

| 批次（规模） | 主干 / 普通入口 | 候选结果 | 保留决定 |
|---|---|---|---|
| I（40 题） | 主干 9 证 6 否 | 首版发现 19 证 8 否 | 乘积/组合中间事实保留在 `--discover`；新增 7 次非平凡乘积组合属同一机制，不计 7 个新方法 |
| K（32 题，公开） | 主干 14 证 1 否 | 单次调度+冲突集成 19 证 6 否 7 未决 | 只作公开集成验证，非独立增益；曾退步的两题均由预算检查恢复 |
| N（30 题，全新） | 主干与普通统一入口均 0 | 同一自动集成候选发现 2 个可重放反例、0 证 | 反例发现保留在自动入口；独立构造原型 4 证不并计、未接入 |
| M（30 题） | 主干 1 证 6 否、首版 1 证 9 否 | 固定分类 7 证 9 否、反馈 4 证 9 否 | 固定分类机制未集成；反馈相对固定少 3 证、无独有正例 |
| O（36 题） | 普通入口旧口径 9 证 8 否 1 超时 | 两项修复后公开复验 12 证 8 否 0 超时 | 时限与符号修复保留；缩维原型未启用，见下 |

- I 组：主干与普通统一入口同为 9 证 6 否，首版发现 19 证 8 否。
  7 例联合增证共用同一乘积机制，实际乘积与中间式由程序运行时
  挑选，未预设系数或路线。见
  [第三轮报告](reports/directions-wave3.md)与
  [directions-i-third.md](reports/directions-i-third.md)。
- K 组（公开）：主干 14 证 1 否。已公开的单次调度+冲突集成运行为
  19 证 6 否、7 未决（25/25 重放通过），它是在公开题上的一次
  集成验证，不是独立新题增益；此前曾退步的两题均由预算检查恢复。
  构造与冲突两条隔离原型的增益不得相加，并集只是事后统计；
  调度挤占的真实退步单列。见
  [第四轮报告](reports/directions-wave4.md)。
- N 组（30 题，全新）：主干与普通统一入口均为 0；同一自动集成
  候选发现 2 个可重放反例、0 证。独立构造原型的 4 证不并计入
  自动入口，其中两处等式投影只是潜在替代、尚未证出替代解，
  一个等价缩放结果不稳（当时记录；该不稳与固定见证帧泄漏已由
  constructfix 在隔离原型中修复，见 [constructfix.md](reports/constructfix.md)），
  故未接入；两个固定池对照异常当时待隔离。见
  [directions-n-portfolio.md](reports/directions-n-portfolio.md)。
- M 组（logic）：固定变体相对首版 +6 证，是一个目标驱动覆盖机制，
  不是 6 个发明；反馈与固定同预算比较少 3 证且无独有正例，
  未获支持。固定机制未集成。见
  [第四轮报告 M 节](reports/directions-wave4.md)。
- O 组（36 题）：缩维的独有例仅限于同预算下的参数化改变使特解
  命中，无新增证明能力；vanish 原型未启用。见
  [directions-o-vanish.md](reports/directions-o-vanish.md)。
- 普通入口 circuit 修复在公开 O 上的复验由 9 证 8 否 1 超时
  到 12 证 8 否 0 超时；时限（只止损）与残差符号（使搜索与核验
  不变量一致）是两项独立变更，不能只归因于其中一项。
  见 [direction-circuit.md](reports/direction-circuit.md)与
  [directions-o-circuit.md](reports/directions-o-circuit.md)。
- 最终候选记录见
  [directions-milestone-check.md](reports/directions-milestone-check.md)。

贡献归属分开记述：「程序运行时的发现」指搜索在运行时生成、核验并
选出中间事实，最终只计进入证书的那些；生成器、排序与预算是事先
设计的通用算法，基线规则（含可信叶子 `order_cover`）是已给定原语；
语言模型参与的是通用算法的设计并写入规划器/搜索器，不是运行时
证书的一步。预设表示法路线另行隔离，不计入自主发现。

## 历史默认搜索快照（55fe 时期）

再往前的默认搜索结论属于
`main@55fe1c3a507343f60a6f8185e41f2376107f95c0` 时期：
当时期基线为该版本，内核 `nt-kernel/quantified-1.7`，
[代码散列](results/default-search/descent_sha256.txt)覆盖
111 个 `descent/*.py` 文件。此节为该时期历史快照，不代表当前冻结
内核成绩。第十题原串的收尾复验结果单独记在当前状态摘要，
不与本节时期结论混同；其它历史题的当前结果不据此断言。
该清单只能在与之匹配的旧版（1.7 时期）上执行：
`sha256sum -c results/default-search/descent_sha256.txt`；
在当前 1.8.1 上直接执行会误报失败，当前校验见「证据与复现」。

- 第 10 题在该时期默认入口为 `UNKNOWN`，没有生成默认搜索证书；
  显式开启预设表示法实验时生成的证书与
  [历史证书](results/four/kernel-api.json) 逐字节一致并通过独立核验。
  见[复测报告](reports/default-search.md)
  与[逐次记录](results/default-search/retry.json)。
- 一元多项式非负证明可独立使用；普通全称引理的显式代换须重新核验
  证书，旧格式的表示法代换不能再自行启动规划器。详见
  [接口说明](README.md#默认搜索与表示法实验)。
- 已知题回测 25 题为 8 证、8 否、9 未决，其中 3 题依赖预设路线
  代换，开启实验后重新证出并通过核验，其余结果不变，见
  [回测结果](results/default-search/regression.json)。
- 第 9 题完整命题在该时期仍为 `UNKNOWN`；三族正整数解与非平方
  结论见 [witness-invariants.md](reports/witness-invariants.md)，
  尚缺任意非平方 `D` 的初始解。
- 第三轮量化反例交付：多层 `∃` 证书在 legacy `env` 之外携带
  反证子树，搜索生成范围与门禁、独立重放口径见
  [quantified-refutations.md](reports/quantified-refutations.md)。

## 历史三批隔离盲测（当时启用了表示法路线）

后批设计受前批经验影响，只能在批内读基线→最终；合并计数不作
盲测通过率。各批题面与答案键在解封后归档原样保留，不改写。

| 批次 | 题数 | 基线 → 最终 | 说明与证据 |
|---|---:|---|---|
| 第 1 批 | 8 | 2 → 2 | 无新路径覆盖（2 PROVED / 6 UNKNOWN，0 误判；两证由既有路线给出）。[four-holdout.md](reports/four-holdout.md) · [评分](results/four/transfer/scoring.json) · [题面](benchmarks/four_holdout.json) |
| 第 2 批 | 9 | 3 → 5 | 新增两证（类外真 2、假 2 全 UNKNOWN）。[form-specialize.md](reports/form-specialize.md) · [结构评分](results/four/structural/scoring.json) · [题面](benchmarks/representation_holdout.json) · [答案键](results/four/representation_key.json) |
| 第 3 批 | 8 | 3 → 7 | 3 真全证；5 假中 4 反例（均模穷尽）、1 项 UNKNOWN，0 误判。[量化反例报告](reports/quantified-refutations.md) · [评分](results/four/refutation/scoring.json) · [题面](benchmarks/refutation_holdout.json) · [答案键](results/four/refutation_key.json) |

第三批归档时已在交付树用独立 CLI 进程复验第 10 题、第二批两例
代换与第三批全部 final 证书（共 10 张，10/10 通过），并在交付树
重新搜索第三批 8 题：7 项判定正确（4 反例、3 证明）、1 项未决。

历史摘要勘误（归档不改）：旧摘要与
[kernel-summary.json](results/four/kernel-summary.json) 中的
`pending` 状态值是对应历史轮次的快照，已被后续独立验收覆盖，
当前结论见本页顶部的当前状态摘要与本里程碑测量表。
结构摘要的 `preregistration.sealed_input_sha256` 残留字段同理
保留原样，真实输入以其 `input.file_sha256` 与独立散列为准
（见 [form-specialize.md](reports/form-specialize.md)）。

## 第三轮历史回测（保留当时启用表示法的成绩）

| 回测 | 题数 | 结果 | 证据 |
|---|---:|---|---|
| 第三轮已知题回归 | 18 | 13 证 / 5 未知 | [summary.json](results/four/regression-refute/summary.json) · [COMPARE.md](results/four/regression-refute/COMPARE.md) |
| 旧第 1 批回测 | 8 | 3 证 / 2 否 / 3 未知 | [summary.json](results/four/retest-old8/summary.json) |
| 旧第 2 批回测 | 9 | 5 证 / 2 否 / 2 未知 | [summary.json](results/four/retest-old9/summary.json) |

旧成绩细节留在对应报告：第一轮
[four-squares.md](reports/four-squares.md) 与
[form-kernel.md](reports/form-kernel.md)、第二轮
[form-specialize.md](reports/form-specialize.md)、第三轮
[quantified-refutations.md](reports/quantified-refutations.md)。
各轮冻结清单（第一至第三份）保留为历史快照：
[第一份](results/four/descent_sha256.txt)、
[第二份](results/four/specialize_sha256.txt)、
[第三份](results/four/refute_sha256.txt)。

## 研究边界

- 正式结论只认允许的初等推理规则与独立精确重放；搜索失败恒为
  `UNKNOWN`，不作否定或存在性结论；有限实验不冒充一般证明。
- 第三轮搜索生成范围：≤1 个全称参数、至少两层 `∃`、体为
  Atom/Predicate 合取、无量词 given；单层/双参/`Or` 体等情形
  维持旧口径（核验器仍按绑定规则接受合规树证书）。
- 过时区间测试已隔离：关 `invariants` 保留原 UNKNOWN 精确断言，
  默认入口另断言 `interval_induction` 证明与独立核验
  （`tests/test_kernel_guards.py` 与
  `tests/test_arithmetic_integration.py` 对应案例，见量化反例报告
  基线核查节）。

## 保留的负结果与未解决瓶颈

- 调度挤占是真实退步：共享预算内层开销曾丢失旧路径能证的题。
  projcost 两类无收益跳过已修复无 env 纯付费与直达最后一 tick
  两类丢失，公开验收 I/K/N 102 条逐题差异 0；但估计低估次阈值
  witness 消耗、深层嵌套未计入估计的残余仍在（见当前状态摘要的
  计数口径与 [projcost.md](reports/projcost.md)）。
  修复后的复测须另行封存，不冒充原盲测。
- M 组反馈无独有正例且同预算少于固定变体；O 组独立构造的缩维
  增益只是同预算参数化命中，无新增证明能力。以上均不并入自动
  入口成绩。N 组构造原型的缩放不稳与固定见证帧泄漏是历史问题，
  已由 constructfix 在隔离原型修复（未接入）；固定池对照异常的
  当前状态见下条隔离实验条目，不再列为当前瓶颈。
- 无确认可行赋值时 `qproject` 不剪枝（以可靠性换覆盖）；
  `qconflict` 只覆盖有界参数规模内的多前提联立，一般情形的
  中间目标生成与引理组合仍是缺口。第十题原串收尾复验仍为
  `UNKNOWN`（见当前状态摘要）；第 9 题等其它历史题不据此断言结果。
- 构造/等式投影/自动提炼均为隔离实验、不接入自动入口：
  constructfix 修复帧泄漏与缩放不稳，eqcontrol 给出 sn-16/20 相对
  旧 qjoint 投影路线的有界增量分区（[constructfix.md](reports/constructfix.md)、
  [eqcontrol.md](reports/eqcontrol.md)）；autocut 最终版（run2）在
  手拟公开开发例上自动提炼路径证 8/10、相对原入口新增 7 题，但跨题
  复用独有增益 0（复用成功的 4 题空库同样可证），且样本带构造痕迹、
  不作盲测；归因已收窄——未设直接合成见证对照臂，独审手工填 E²
  证书亦可核验，故引理一般化并非必要条件（[autocut.md](reports/autocut.md)）。
- 18 题首跑（对照为旧 `main@b3f6d42`）中 `construct_local` 未通过
  采纳标准、新增机制数 0；固定臂与 local 非单因素（products 参数
  不同）、11 题原链非仿射，不能推断构造整体无效。首跑冻结后执行方
  的额外复跑不可审计、不计分，仅采信首跑（[trialjudge.md](reports/trialjudge.md) §8）。
- 下一轮建议：先利用上列已测缺口取舍（估计误差与深层嵌套记账、构造
  的适用范围隔离仍是缺口）。第 9 题已在本轮十题测量中实测未决
  （默认与 discover 均 UNKNOWN，见当前状态摘要的最终整合条），
  不再当未测题；自动提炼方向在独立新结构上对比「直接见证生成」
  与「引理提炼」两条路线，衡量复用独有增益，而不是扩大未经同额
  对照的机制并集，并推广有序乘积/严格不等式处理与一般
  因式分解子目标（[diogaps.md](reports/diogaps.md)：第 5 题单步
  严格下降支未证、第 6 题两支超时），并继续以同额对照衡量独有增益。

## 证据与复现

[复测报告](reports/default-search.md)列出原题、预算、全部测试命令和核验条件。

```bash
python3 -B -m descent verify 'exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n' results/four/kernel-api.json --domain natural
python3 -B -c "from descent.frozen import verify_frozen; assert verify_frozen('.') == []"
python3 -B -m unittest tests.test_default_search tests.test_frozen tests.test_whitelist
python3 -B -m unittest tests.test_discovery_cli tests.test_qproject tests.test_discovery_conflict tests.test_order_cover tests.test_circuit_deadline
git diff --check
```

里程碑公开验收复验（统一树冻结版）可直接复制执行，
输出显式写到 `mktemp` 新路径，不覆盖既有记录
`results/dioval/acceptance/summary.json`（只读历史；旧 projcost
调度版记录见 [directions-milestone-check.md](reports/directions-milestone-check.md)
与 [discoverycheck.md](reports/discoverycheck.md)，仅作溯源）：

```bash
TMP=$(mktemp -d)
PYTHONHASHSEED=0 python3 -B results/dioval/acceptance/run.py --out "$TMP/acceptance-summary.json"
```

旧版复现另行标注：在 `b3f6d425…` 干净归档树中运行其
`results/directions/milestone-check/run.py`（预期散列对应旧版
`qsearch.py`），不在本树运行，输出同样写新临时路径：

```bash
TMP=$(mktemp -d)
OLD=$(mktemp -d)
git archive b3f6d42522c5a1ea47a26be982ff0892b20707b5 | tar -x -C "$OLD"
PYTHONHASHSEED=0 python3 -B "$OLD/results/directions/milestone-check/run.py" --out "$TMP/milestone-check-old-summary.json"
```

方向实验各轮的冻结补丁、散列与重装命令集中在
[directions-replay.md](reports/directions-replay.md)；
本里程碑的同额结果表与保留决定见
[里程碑报告](reports/discovery-milestone.md)。
未纳入自动入口的延期项见
[directions-deferred.md](reports/directions-deferred.md)。
