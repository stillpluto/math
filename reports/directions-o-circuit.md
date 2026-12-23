# O 组普通入口补充复测（修复引擎）#204

## 结论先行

补充复测，不替换旧正式分数。旧组已公开，本轮如实标为**复验诊断**。

| 口径 | PROVED | DISPROVED | UNKNOWN | TIMEOUT | correct | 错误方向 |
|---|---:|---:|---:|---:|---:|---:|
| 旧冻结（保留） | 9 | 8 | 18 | 1 | 17 | 0 |
| 本轮（新引擎单臂） | 12 | 8 | 16 | 0 | 20 | 0 |

- 三题由未解变为已解，全部方向正确：`so-34` TIMEOUT(11.488s)→PROVED(0.201s)、
  `so-31` UNKNOWN(2.050s)→PROVED(0.540s)、`so-22` UNKNOWN(5.054s)→PROVED(0.131s)。
- **旧超时已恢复**：`so-34`（truth=true）旧记录为实际超额 TIMEOUT
  （墙钟 11.488s、自报 11.432s > 5s，进程正常退出、无证书），本轮 PROVED，
  证书 ordinary_proved，由新进程 `proofcheck.verify` 原题重放通过。
- 无回归：旧已解 17 题全部保持已解且方向不变；本轮无 REJECTED / ERROR / VERIFY_FAILED。
- **已知独有候选的主干地位无变化**：公开 O 报告的 reference 独有 7 题
  （`so-10/11/13/15/19/30/33`）与扣曾遇后的 6 题（除 `so-33`）本轮全部仍已解。
  与其他七组的独有性本轮未重测，不下结论。

## 绑定与校验

- 工作树 `/Users/pluto/math-dirjudge`，分支 `pluto/test/dirjudge`（本任务只读输入，
  写入仅限授权目录）。目标树 `/Users/pluto/math-dirlimit`，HEAD
  `8e7ebda59e489cab8f50604bdd6e88010f3e5e87`。
- 目标源散列与授权一致：`descent/proofengine.py` =
  `1053d8227101a7b52ff21f9df064570cb6816dd19868dd3516b07c53178e2234`，
  `descent/frozen.py` =
  `d428f8e869ad5059e0e732ce332aa62e0ccb9ff515f4d0ff341b5deb2862b237`。
  目标树 descent 合并散列 `b763c398f2d2d1c09d015cd2b302fd8f62345d4f83bba8c351eeec7e53afc5ff`。
- **快照上限核对**：与旧基线逐文件比较（各 111 个 `descent/**/*.py`），仅
  `descent/proofengine.py`（`85cd9203…`→`1053d822…`）与 `descent/frozen.py`
  （`e71ff767…`→`d428f8e8…`）不同，其余 109 文件一致。差异未超过这两个文件，
  **未触发停止**。目标树另有两个未跟踪的非 descent 文件（`reports/direction-deadline.md`、
  `tests/test_circuit_deadline.py`），不参与 descent 快照。
- 输入题单 `/Users/pluto/math-direstimates/benchmarks/dir_sealed_o.json` SHA
  `ba7aefd3fa6b96c519a024907ec4b0203b673530bb6b1758bf00e81553cd503e`，
  与 `--expect-input-sha256` 一致，主进程校验通过（problems SHA
  `f4bbd22013d129ab8110466e673b49585766d048518778eff2f4c4a761591a1b`）。
- 测量代码：`benchmarks/direction_reference.py`
  `884515c8440298c4aefc08b1a01829479145da75bc8c4fbb93d7f57a0182b7e1`，
  `benchmarks/four_transfer.py`
  `d3697f9cbf37a0d736a626f319098ad283e3a46f1161ad30823efdfb37314344`。
- 计分参照：旧 summary SHA
  `5e4e84d5c2ff38331a1d502e1b9adc42bbd308d034526905d638381cf2508cba`；
  键 SHA `fb24a3f854d2ec4fc4f43b26b14bc7b20c61e50af4a27ba86a73d0cb5f9952bb`。
  均在 36 例测量完整结束后才读取。

## 测量

单次运行，36 例，每题新搜索子进程，固定 5s 原额，全用库默认，无挑样/复跑/择优；
声称有证书者再由另一新进程以原题独立重放。

```bash
cd /Users/pluto/math-dirjudge
PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 python3 -B -m benchmarks.direction_reference \
  --worktree /Users/pluto/math-dirlimit \
  --cases /Users/pluto/math-direstimates/benchmarks/dir_sealed_o.json \
  --expect-input-sha256 ba7aefd3fa6b96c519a024907ec4b0203b673530bb6b1758bf00e81553cd503e \
  --out results/directions/reference/o_circuit
```

退出正常，`problems` 为空，总耗时 38.18s（旧 54.40s）。

## 逐题状态与计时（秒）

★ = 状态变化。truth 来自键。

| 题 | truth | 旧 | 新 | 旧s | 新s |
|---|---|---|---|---|---|
| so-18 | false | DISPROVED | DISPROVED | 0.065 | 0.108 |
| so-16 | true | UNKNOWN | UNKNOWN | 3.213 | 3.225 |
| so-05 | true | PROVED | PROVED | 0.080 | 0.134 |
| so-12 | true | UNKNOWN | UNKNOWN | 1.381 | 1.656 |
| so-11 | true | PROVED | PROVED | 0.379 | 0.276 |
| so-29 | true | UNKNOWN | UNKNOWN | 0.482 | 0.532 |
| so-30 | true | PROVED | PROVED | 1.064 | 1.096 |
| so-03 | true | UNKNOWN | UNKNOWN | 0.173 | 0.232 |
| so-23 | false | DISPROVED | DISPROVED | 0.071 | 0.125 |
| so-01 | false | DISPROVED | DISPROVED | 0.055 | 0.100 |
| so-26 | true | UNKNOWN | UNKNOWN | 0.749 | 0.972 |
| **so-34** ★ | true | TIMEOUT | PROVED | 11.488 | 0.201 |
| so-24 | false | UNKNOWN | UNKNOWN | 0.528 | 0.547 |
| so-36 | false | DISPROVED | DISPROVED | 0.060 | 0.081 |
| so-19 | true | PROVED | PROVED | 0.107 | 0.116 |
| so-14 | true | UNKNOWN | UNKNOWN | 0.543 | 0.621 |
| so-10 | false | DISPROVED | DISPROVED | 0.200 | 0.248 |
| **so-31** ★ | true | UNKNOWN | PROVED | 2.050 | 0.540 |
| so-27 | true | UNKNOWN | UNKNOWN | 5.061 | 5.097 |
| so-20 | false | DISPROVED | DISPROVED | 0.058 | 0.082 |
| so-13 | true | PROVED | PROVED | 0.074 | 0.106 |
| so-09 | true | UNKNOWN | UNKNOWN | 3.147 | 3.198 |
| so-07 | false | DISPROVED | DISPROVED | 0.073 | 0.131 |
| so-04 | true | UNKNOWN | UNKNOWN | 5.202 | 5.111 |
| so-32 | false | DISPROVED | DISPROVED | 0.066 | 0.087 |
| so-08 | true | UNKNOWN | UNKNOWN | 0.773 | 0.862 |
| so-21 | true | UNKNOWN | UNKNOWN | 5.267 | 5.335 |
| so-25 | true | PROVED | PROVED | 0.064 | 0.098 |
| so-15 | true | PROVED | PROVED | 0.374 | 0.291 |
| so-28 | true | UNKNOWN | UNKNOWN | 2.153 | 2.297 |
| so-17 | true | PROVED | PROVED | 1.097 | 1.121 |
| so-06 | true | UNKNOWN | UNKNOWN | 0.983 | 1.051 |
| so-33 | true | PROVED | PROVED | 0.157 | 0.109 |
| **so-22** ★ | true | UNKNOWN | PROVED | 5.054 | 0.131 |
| so-35 | true | UNKNOWN | UNKNOWN | 0.949 | 1.052 |
| so-02 | true | UNKNOWN | UNKNOWN | 1.164 | 1.211 |

第一次变化：按测量顺序为 `so-34`；按题号排序为 `so-22`。

## 证书与核验

- 20 个已解证书全部为**普通证书**：ordinary_proved 12、ordinary_counterexample 8。
- **kind 形（量化）证书 0**，故 `qcheck.verify(qrep=False)` 不适用（`not_required`）；
  本轮不存在量化证书，全部结论只由普通 `proofcheck.verify` 原题重放支撑。
- 全部 20 份证书由新进程重放通过（`proofcheck_verified` 12、
  `proofcheck_verified_counterexample` 8）。

## 交叉计分

- correct：17 → 20；未解：19 → 16；错误方向（伪证）：旧 0、新 0。
- 变化集合恰为 {so-34, so-31, so-22}，均为 true 命题变为 PROVED。
- 旧超时：仅 `so-34`，已恢复为已解。
- 独有候选：见“结论先行”，主干仍解出 7/7（或扣曾遇后 6/6）。

## 归因限制

- 本轮是**单臂**：时限修复与余式符号修复同时启用，无法把 `so-34/31/22` 的增益
  分别归因给两者之一。旧组事实属复验诊断，不升级为新正式分数。
- 单次运行；UNKNOWN 只表示当前未找到，不是不存在证明。仍有 16 题未解，
  其中 `so-27/04/21` 约 5.1–5.3s，是在预算截断后返回，不能当作稳定的未解对照。

## 风险与阻塞

- 旧 `so-34` TIMEOUT 为真实超额，旧记录原样保留，不改写为稳定未解。
- 无阻塞。写入仅限 `results/directions/reference/o_circuit/` 与本报告。

## 交付

- `results/directions/reference/o_circuit/summary.json`，SHA
  `4046c31388917abea1db1eb1497eb70c07937a1d3c30d6b159d888bd005834e6`
- `results/directions/reference/o_circuit/certs/`（20 份证书）
- 本报告 `reports/directions-o-circuit.md`
