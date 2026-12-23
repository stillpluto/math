# C 组第一次正式测量独立评分与诊断

## 结论（先行）

- 四组冻结散列、题面散列、键散列全部核对一致（见 §1）；14 份已证证书在原题上由
  `/Users/pluto/math` 与 `/Users/pluto/math-dircases` 两个内核以
  `qcheck.verify(..., qrep=False)` 重放，14/14 通过，题面逐字（含 given 换行拼接）
  与散列一致，无 `cut`/`order_cover`。
- **分类可用收益 = 0 增、1 减；分类引导选择收益 = 0；严格“有引导独有增解” = 0。**
  仅有的状态差异是开启分裂后的一题真实回归（原已证 → UNKNOWN），且消融与开启逐题相同。
- 误判 0、错键证据 0（已证者键真值全为真且双内核通过；无人声称 DISPROVED；
  只读复核报告对键的精确见证/反例独立核对为 0 阻塞，作为次级证据）。
- C 的输入与键哈希事先固定，但本评分已接触键：**C 不得再标为盲测**，只能作冻结回归集。

交付：`results/directions/trials/c/score.json`（逐题指标、探针原始结果副本）。

## 1. 完整性与独立重放

| 对象 | 实际 SHA256 | 与授权值 |
| --- | --- | --- |
| `trials/c/default/summary.json` | `d424d557…944` | 一致 |
| `trials/c/off/summary.json` | `e4662371…8f` | 一致 |
| `trials/c/ablation/summary.json` | `b6289a44…14099` | 一致 |
| `trials/c/on/summary.json` | `690e5763…dcf` | 一致 |
| `dir_sealed_c.json`（20 题） | `4df43267…19c` | 一致 |
| `sealed_c_key.json`（20 条） | `197fbb60…281` | 一致 |

- 题面/键逐条按原题 ID 对齐 20/20；键真值分布真 14、假 6；
  域分布 real 7、positive 6、integer 4、natural 3（复核报告同口径）。
- 独立重放（探针 `probe_verify.py`，系统临时目录，`python3 -B`，串行）：
  对 14 份证书（default 4、off 4、ablation 3、on 3，唯一证书内容 4 份）同时用
  原 `/Users/pluto/math` 内核与受测 `/Users/pluto/math-dircases` 内核
  `verify(goal, cert, given, domain, qrep=False)` 重放：14/14 × 2 内核通过；
  证书 goal/given/domain 与题面逐项一致；证书 SHA 与 summary 记录一致；
  规则统计无 `cut`、无 `order_cover`。即没有一份正式证明依赖新增分类规则。
- 原结论复核：PROVED 4 题（两内核下）键真值全真；其余 16 题 UNKNOWN（不主张真假），
  其中键假 6 题均未被误报为已证/已否证。

## 2. 两列收益（同题、同 5s、同计数预算、单次运行不择优）

冻结计数（PROVED/UNKNOWN）：default 4/16、off 4/16、ablation 3/17、on 3/17。
无超时（`timed_out` 全 0；最大 stats 时间 0.81s，远低于 5s）。

### 列一：分类可用收益（分裂启用 on∪ablation vs 关闭 off）

- 增解：0。减解：1（`sc-12`，off 已证 → on/ablation UNKNOWN）。
- on 组 `splits.chosen`/`final` 总数均为 0，45 条试错记录全部 `residual=0`：
  没有任何一支在正式预算下闭合，正式证书实际使用分类叶子的数量为 0。
- 判定：**0**。仅多了核验规则、见证池枚举、全序复述、无关分裂或耗时变化均不计，
  本组亦无此类增解可计。

### 列二：分类引导选择收益（on vs ablation，同候选同动作，仅残余排序不同）

- 状态逐题相同 20/20：无增无减。
- 两组各 45 条 records，除 `guidance` 标记与时间外逐题完全一致；
  residual 分布两组均为 `{0: 45}`（来源 gamma_atom 28、param 15、goal_atom 2）。
  排序键只在残余非零时改变顺序，残余全零 ⇒ 生成序即试错序。
- 判定：**0**。严格“有引导独有增解”五要件（原未解 ∧ 无引导未解 ∧ 有引导原题重验通过
  ∧ 实际使用经核验分类证书 ∧ 串行/改名可复验）无一题满足前三要件的合取。

附带开销：分裂启用使总 nodes 990→2590、总 candidates 576→1536，
`witness_budget` 终止由 2 题升至 15 题；总墙钟几乎不变
（off/on 约 3.4s/3.5s），绑定约束是共享计数预算而非墙钟超时。

## 3. 差异题精确原因（串行复跑 ≥2 遍 + 变量改名）

唯一状态差异题 `sc-12`。正式口径（`time_budget=5.0`、默认整数预算
node 2048 / witness 96、`qrep=False`、独立子进程串行）复跑两遍与结果完全一致，
通用标识符改名（按首次出现序映射、仅替换整词）后每模式节点/候选/状态不变：

| 模式 | 复跑×2 | 改名 | nodes/candidates |
| --- | --- | --- | --- |
| default | PROVED | PROVED | 123 / 42 |
| off | PROVED | PROVED | 123 / 42 |
| ablation | UNKNOWN (`witness_budget`) | UNKNOWN | 269 / 96 |
| on | UNKNOWN (`witness_budget`) | UNKNOWN | 269 / 96 |

且四组已证证书（default/off）规则相同、重放通过、无分类叶子；改名后重验亦通过。

机制（代码证据，`math-dircases/descent/qsearch.py`）：
普通引入失败后、分裂被置于 `cut` 之前（步骤 4.5 对 5）；分裂支内搜索与主搜索
共用全局 `witness_budget`，见证候选计数达上限时抛 `_Budget` 穿透生成器，
`prove()` 顶层捕获后只剩不适用补救与反例树尝试，未分裂的 `cut` 路径没有恢复机会。
该题分裂记录：attempts 4（同一候选在不同回溯节点重复出现）、branch_trials 11、
模式失败 5、`chosen/final` 为空、残余全 0 —— 预算在找到可闭合分裂之前耗尽，
无引导与有引导完全同路径，故回归与排序无关。

诊断（不计正式，扩预算 node 8192 / witness 1536）：该题 on 以
nodes 817 / candidates 307、branch_trials 触上限 24 后证明，证书含 2 个二分
`order_cover` 叶。即同预算下试错成本不可承受、扩预算则可由分裂闭合，
但扩预算结果不得冒充同预算增解。给定条件诊断：把首个分裂边界两侧分别作为
给定（诊断专用），off 两侧均在 123/42 证明，on 正式预算两侧仍同为 269/96 失败
（扩预算一侧可证并用分类叶子）。说明支内（未分裂）能力存在，卡点是
试错耗预算与回退失效，而非支内不会证。

## 4. 其余 UNKNOWN 归类（on 组 17 题，按原始 stats 的通用规则划分）

规则顺序：键假 → `counterexample_no_corresponding_rule`；键真且 off 在根节点
`nodes=1`、`quick_reject==candidates` → `no_candidate`；其余真题且 on 以
`witness_budget` 终止 → `direction_trial_budget_and_fallback_starvation`。

| 主类 | 题数 | 题 |
| --- | --- | --- |
| 反例无对应规则 | 6 | sc-03, 06, 10, 14, 18, 20（键假；`refute` 分别为 shape 或 params=2/4 不适用，combos=0，无 DISPROVED 主张） |
| 没有候选（根池全被 quick_reject） | 5 | sc-01, 04, 07, 13, 19（off nodes=1；扩预算诊断的区间/模代表仍同池耗尽） |
| 方向试错预算 + 回退失效 | 6 | sc-08, 09, 11, 12, 15, 17（on 以 witness_budget 终止；含 §3 回归题） |

次级属性（17/17 UNKNOWN 共有或普遍）：on 的 splits 都有试错（入口有分支，
故本组无“入口无分支”主类；off/default 无分裂入口是模式定义而非逐题失败），
但 `chosen/final` 全空、记录残余全 0，所以同时叠加“不会提出有效（残余信号）切分”
与“正式预算下支内未闭合”两项；`不会提出切分` 单独看残余即成立（45/45 为 0，
且 on 排序会把任何非零残余候选提到最前仍未出现）。
逐题 nodes/candidates/reasons/splits 记录见 `score.json` 的 `cases`。

## 5. 诊断（临时，非正式，不得计入增解）

扩预算（node 8192 / witness 1536，仍 5s 上限）代表性复跑：

- `sc-12`（自然数域、原已证回归题）：on 可证（817/307，branch_trials=24 上限，
  证书含分类叶子）→ 正式失败是同预算试错成本与回退失效。
- 区间密度代表（off 根池 20/20 quick_reject）：扩预算 off 仍 1/20 不变 →
  池中无可用见证项，非预算问题；on 扩预算触 branch 上限仍 UNKNOWN。
- 短区间模代表：扩预算 on 仍 3/36、attempts 1 不变 → 非预算，序分裂不产生
  模意义分类，池内无对应见证。
- 双存在量词代表：扩预算 on 仍 UNKNOWN（3107/528，branch 上限触顶）→
  联合见证/支内能力缺口仍在，扩预算只放大试错量。

扩预算会放大节点量（末例），未来若改任何预算须保留总截止纪律。

## 6. 为什么开发样例能提升而未见题不能（证据支持的解释）

1. **引导信号在 C 上恒零**：残余只统计“代入失败见证恰剩单一序义务（或域义务）”，
   C 上 45 条记录残余全 0，排序退化为生成序。开发样例若残余非零且排序命中，
   引导有效；该条件在 C 未出现。
2. **分类类型错位**：C 的通用候选只是前提原子、参数、参数差与目标原子构成的序方向，
   而 C 结构上多为短区间同余/整除（目标含模原子 8 题）、双量词联合见证、
   端点量依赖见证等——序符号切分不能代替同余覆盖与联合见证构造。
3. **试错与原搜索共用同一计数预算且无恢复**：分裂排在 `cut` 之前，失败试错把
   witness 预算耗尽后异常终止整轮搜索，连原可证路径也失去机会（§3 实证）。
   开发样例若分裂在预算内迅速闭合（chosen 非空）则只见收益、不暴露此成本。

以上第 1、3 点由 C 的原始 stats 与复跑直接证实；第 2 点为结构层解释，
须用新题集按预注册分层验证（见 §7），不得用 C 再调参（C 已非盲）。

## 7. 至多三条通用可证伪的新实验方向（不实现、不按单题修补）

1. **预算隔离与回退恢复**：分裂试错使用独立子预算（或为未分裂搜索保留额度），
   耗尽后恢复原 `cut` 路径。在全新未见集预注册：预测真实回归 = 0 且增解均含
   经核验分类叶子；若回归仍 >0 或增解不含分类叶子，假设被否证。
2. **残余信号有效性**：预注册记录每题残余>0 的候选占比与“残余排序命中 chosen”的
   比例，仅在残余有方差的题层比较 on vs ablation；若新集残余仍恒零或两组全同，
   则现行单义务残余定义被否证，须先改候选来源（联合残余/同余残余）再测。
3. **分类类型覆盖分层**：在预注册分层的全新题上比较纯序分类与通用同余覆盖分类
   （覆盖合法性由核验端重算）：预测同余层由同余分类增解、纯序层不增同余题；
   若分层预测不成立，则“类型错位”解释被否证。

## 8. 风险与边界

- C 已接触键，不可再作盲测；仅可作冻结回归。后续方向实验须用全新未见集，
  并继续满足：实际使用经核验分类叶子、原题重验、串行与改名复验才计增解。
- 改名复验只对唯一差异题执行（其余题 on/ablation 记录全同，不会产生引导差异，
  但未逐题另跑改名）。
- 正式运行无墙钟超时证据；扩预算诊断出现节点量放大，改预算须防爆炸与超时假象。
- 同时含 `order_cover` 叶子的新证书不能由原 `/Users/pluto/math` 内核重放
  （该内核无此叶子规则）；将来计正式增解须先独立审计该叶子规则，本次正式
  证书无此依赖（双内核全过）。
- 探针与原始日志在系统临时目录：
  `/private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/scorec_probe/`
  （`probe_verify.py`、`probe_driver.py`、`probe_given_diag.py`、
  `verify_*.json`、`rerun_results.json`、`given_diag_results.json`）。

## 9. 复现方式

```bash
python3 -B /private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/scorec_probe/probe_verify.py /Users/pluto/math
python3 -B /private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/scorec_probe/probe_verify.py /Users/pluto/math-dircases
python3 -B /private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/scorec_probe/probe_driver.py
python3 -B /private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/scorec_probe/probe_given_diag.py
```

探针只经正常入口 `descent.qsearch.prove(qrep=False)` 与
`descent.qcheck.verify(..., qrep=False)`，串行子进程，原始证据副本在 `score.json`。
本评分未修改任何既有测量记录，未提交 Git。
