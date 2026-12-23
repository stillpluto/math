# dioval 集成后回归摘要（#44）

测量对象：`/Users/pluto/math-diounify` 冻结树（HEAD `518dd25`，
`descent/qsearch.py=2febd466…`、`descent/qwitness_poly.py=f8bd2d5d…`，
题库散列与测量器期望一致）。测量器：`benchmarks/diophantine_benchmark.py`
v2（sha `657a8bfe…`），串行逐题、默认与 `--discover` 实际 CLI、
独立新进程 verify 同旗标、默认量化证书附加 `qcheck(qrep=False)` 门，
不启用 qrep。未修改任何算法代码。

## 十题：before（main@518dd25）→ after（集成冻结树）

结果：`results/dioval/after/{default,discover}`（inputs/certs/logs/meta/summary 齐全）。

| 题号 | 题名 | 默认 before→after | discover before→after |
|---:|---|---|---|
| 1 | 裴蜀定理 | PROVED→PROVED | PROVED→PROVED |
| 2 | 勾股数分类定理 | UNKNOWN→UNKNOWN | UNKNOWN→UNKNOWN |
| 3 | 模4余3型二平方和无解定理 | PROVED→PROVED | UNKNOWN→**PROVED** |
| 4 | 费马大定理 n=4 情形 | PROVED→PROVED | PROVED→PROVED |
| 5 | 马尔可夫方程（仅单步） | UNKNOWN→UNKNOWN | UNKNOWN→UNKNOWN |
| 6 | 索菲·热尔曼四次方程素数无解定理 | UNKNOWN→UNKNOWN | UNKNOWN→UNKNOWN |
| 7 | 莫德尔方程 y²=x³+7 无整数解 | PROVED→PROVED | PROVED→PROVED |
| 8 | 费马平方和定理 | UNKNOWN→UNKNOWN | UNKNOWN→UNKNOWN |
| 9 | 佩尔方程解存在性定理 | UNKNOWN→UNKNOWN | UNKNOWN→UNKNOWN |
| 10 | 拉格朗日四平方和定理 | UNKNOWN→UNKNOWN | UNKNOWN→UNKNOWN |

- 汇总：默认 4/10→4/10（正式完全成功均 4，含第5题单步限制未计）；
  discover 3/10→**4/10**，唯一变化是第3题在 discover 模式下由 UNKNOWN 转 PROVED。
  其余逐题状态与基线一致，无回退。无 REJECTED/TIMEOUT/FAILED：
  全部 PROVED 证书的 goal/domain/given 绑定一致并经独立核验
  （默认量化证书 q1、q7 另通过 `qrep=False` 附加门）。
- 可复现（写新临时路径，不覆已归档的 after 结果）：在统一树根目录执行
  `python3 -B benchmarks/diophantine_benchmark.py --repo . --out "$(mktemp -d)/default"`
  与同命令加 `--discover`、`--out "$(mktemp -d)/discover"`（输出拒覆盖；
  已落盘 `after/` 为只读历史）。

## controlled 公开对照（非盲测）

`results/dioval/controlled/after/summary.json`：10 题（仅 id/domain/goal），
每题同 4s `qsearch.prove(discovery=True, qrep=False)`，新进程主干
`qcheck(qrep=False)` 复验；主干为 `/Users/pluto/math`（qsearch `9156e5b8…`），
集成版为 `/Users/pluto/math-diounify`（qsearch `2febd466…`）。

| id | 主干 | 集成版 |
|---|---|---|
| qc-te-T1 | UNKNOWN | PROVED，核验通过 |
| qc-te-T2 | UNKNOWN | PROVED，核验通过 |
| qc-te-T3 | UNKNOWN | PROVED，核验通过 |
| qc-te-T4 | UNKNOWN | PROVED，核验通过 |
| qc-te-T5 | UNKNOWN | PROVED，核验通过 |
| qc-te-T6 | UNKNOWN | PROVED，核验通过 |
| qc-nc1 | UNKNOWN | PROVED，核验通过 |
| qc-nc2 | UNKNOWN | PROVED，核验通过 |
| qc-nc3 | UNKNOWN | UNKNOWN |
| qc-nc4 | UNKNOWN | UNKNOWN |

直接见证成功（证出+核验通过）：主干 0/10，集成版 **8/10**
（8 题为集成版新增，2 题两版均未决，无回退）。

## acceptance 102（已跑，统一树）

`results/dioval/acceptance/run.py` 两项预期散列已更新为冻结值
（qsearch `2febd466…`，qwitness_poly `f8bd2d5d…`），其余源码与 I/K/N
输入散列逐项复核一致，运行/比较逻辑不变。统一树已执行
`PYTHONHASHSEED=0 python3 -B results/dioval/acceptance/run.py --out <mktemp 新路径>`：
102 题 39 证、16 否、47 未决，非未决逐题重放全过（55/55），逐题差异仅
新增 si-12（UNKNOWN→PROVED）；首跑记录见
`results/dioval/acceptance/summary.json`（只读历史，复现时不得作
`--out` 目标）。本轮未读取 L/P。
