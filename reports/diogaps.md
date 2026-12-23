# diogaps：第2/5/6题未解原因只读分解诊断

> 仅诊断：人为顶层合取分解不是完整证明、不是针对这些题的证明路线，不计原题成功。第5题仅单步韦达替换（`formal_complete=False`），即使三支全证也只是单步。第2题 `Exists d,m,n` 的联合见证体（合取与内层析取）未拆、未改成独立见证。

## 方法（可复现）

- 被测冻结树：`/Users/pluto/math-diounify`（分支 `pluto/feat/diounify`，HEAD `518dd25` + 已集成工作树改动；`descent/**/*.py + benchmarks/diophantine.json` 散列 `f2b7e954…54247`，题库散列与测量器期望一致）。本诊断未改该树任何文件。
- 脚本：`results/diogaps/run_diogaps.py`；数据：`results/diogaps/data.json`（含每项 goal/given/domain/结论/预算计数/日志路径）、`certs/`（仅已判定项）、`logs/`。
- 命令（临时副本运行，输出写临时目录，不覆盖本树既有 `results/diogaps/`）：

  ```bash
  TMP=$(mktemp -d)
  cp results/diogaps/run_diogaps.py "$TMP/"
  python3 "$TMP/run_diogaps.py" --repo /Users/pluto/math-diounify --out "$TMP/out"
  ```
- 每项（完整原题与每个子目标分开）：新子进程 `qsearch.prove(..., time_budget=10, discovery=True, qrep=False)`，原 domain 与原 given 不变；已判定项在另一新进程以 `qcheck.verify(qrep=False)` 重放并核对 goal/domain/given 绑定。
- 拆分规则：`prepare` 的隐式全称前缀保留到每个子目标外；只在该前缀之下的顶层 `∧` 处切分（脚本断言重组无损）。第2题得 2 支（两方向蕴含），第5题得 3 个原子支，第6题得 3 支。

## 结果（每条 10 秒预算；UNKNOWN 不计成功）

汇总：11 项中 proved 2（仅第5题两个子目标，均已新进程重放通过），unknown 9。

| 题 | 项 | 结论 | 耗时/nodes/candidates | 未决记录 |
|---|---|---|---|---|
| 2 positive | full | UNKNOWN | 5.4s / 258 / 72，exists_nodes=4 | 量词子树预算剪枝 1 次；discovery branch_actions=2、callbacks=0 |
| 2 | sub1 正向：`x²+y²=z² ⇒ ∃d∃m∃n…` | UNKNOWN | 5.5s / 258 / 72 | 与 full 同计数：full 的 And 搜索实际耗在第一支上；联合见证搜索在量词预算内穷尽 |
| 2 | sub2 反向：`∃d∃m∃n… ⇒ x²+y²=z²` | UNKNOWN | 0.5s / 41 / 0 | 快速穷尽（atom_actions=6 后返回 UNKNOWN），非超时 |
| 5 positive（仅单步） | full | UNKNOWN | 3.7s / 66 / 0 | and_reuse_actions=4（配额用尽后仍失败） |
| 5 | sub1 `3xy-z>0` | **proved（重放✓）** | 0.06s / 1 / 0 | 单步正性支可证 |
| 5 | sub2 `3xy-z<z` | UNKNOWN | 0.9s / 21 / 0 | **全题单步的唯一未决合取支**（atom_actions=3 后 UNKNOWN，非超时） |
| 5 | sub3 方程仍成立 | **proved（重放✓）** | 0.04s / 1 / 0 | 单步方程不变支可证 |
| 6 positive, given `is_prime(p)` | full | UNKNOWN | 0.7s / 58 / 0 | atom_actions=9 后返回 |
| 6 | sub1 `(∃x∃y…) ⇒ p=5` | UNKNOWN | 0.7s / 39 / 0 | 快速穷尽（atom_actions=8），非超时 |
| 6 | sub2 `p=5 ⇒ ∃x∃y…` | UNKNOWN（超时） | 10.0s / 86 / 11 | reason=`超时`；atom_actions=16 配额用尽 |
| 6 | sub3 `∀x∀y…` 唯一性 | UNKNOWN（超时） | 10.0s / 118 / 0 | reason=`超时`；atom_actions=16 配额用尽 |

## 未解原因归纳

- 第2题：两方向各自独立测均 UNKNOWN，无单点瓶颈。正向支与完整题计数相同（258 nodes/72 candidates、量词预算剪枝），说明完整题的失败主要来自正向联合见证（d,m,n）搜索在预算内穷尽；反向支则是快速穷尽而非超时。两支皆未决，不能由分解得到任何一支的证明。
- 第5题（单步）：失败可定位到唯一一支——严格变小支 `3xy-z<z` 单测 UNKNOWN，而正性支与方程不变支均 proved 并经新进程重放。故完整单步题在 10 秒内的失败原因就是该支；这仍只是单步诊断，不代表原题（有限步到达 (1,1,1)）的任何结论。
- 第6题：三支全 UNKNOWN，无单点瓶颈。sub1 快速穷尽，sub2/sub3 各自跑满 10 秒超时（且 discovery 原子行动配额 16 用尽）；完整题在 0.7 秒即返回 UNKNOWN（And 首支失败后回退穷尽）。

以上 UNKNOWN 均为当前搜索在 10 秒预算内未找到经核验证书，不是命题为假的证据（失败见证不构成反例）；已判定两项的证书在 `results/diogaps/certs/q05_sub1.json`、`q05_sub3.json`，重放记录在 `data.json` 的 `replay` 字段与 `logs/*.replay.*`。
