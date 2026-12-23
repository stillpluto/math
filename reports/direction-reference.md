# 普通统一入口独立对照（direction-reference）

## 用途与口径

新增 `benchmarks/direction_reference.py` 只做一件事：在主干既有公开
统一入口下测一次基线，回答“普通用户不加任何实验开关时是否已能解出
这些题”。它不改旧测量器、不求解、不带任何单题逻辑；后续实验若声称
净新增，必须先减掉本对照在同一目标树、同一题面与同一 5 秒口径下的结果。

## 固定协议

- 入口：每题全新子进程加载 `--worktree` 目标树，调用
  `descent.unified.prove_unified(goal, "\n".join(given), domain,
  time_budget=5.0)`；除时间预算外全用库默认（默认层级、无引理库/
  提示/轨迹）。题单只取 goal/given/domain，答案类元数据不进入搜索。
- 无 qrep：`prove_unified` 无 qrep 参数，其量化路线取 qsearch 默认
  `qrep=False`；测量器另拒绝载入 `qrep_experiment`、拒绝 stats 中
  qrep 已尝试的结果。
- 独立重放：声称解出时证书先落盘，再由另一个全新子进程以原题恒用
  `descent.proofcheck.verify`；仅 kind 形证书（proved/counterexample/
  roots）另加 `descent.qcheck.verify(..., qrep=False)`，两者都过才计
  PROVED/DISPROVED。普通 rule 形（含 rule=counterexample 反例）不走
  qcheck，避免套用 qsearch 专用分类误判普通证书。
- 纯绑定检查（主进程，不作数学判断）：证书字段集恰
  {goal,given,domain,proof}、形状真值与 claimed 配对、goal/domain
  精确一致、given（列表拼接后）精确一致；不符记 VERIFY_FAILED。
- 状态分列：PROVED/DISPROVED（声称+独立重放过）、UNKNOWN（常规未解）、
  REJECTED（程序以“拒绝…”为由的 unknown）、ERROR（子进程异常/退出非
  0/坏输出/导入越界/协议矛盾，含依赖导入错误，子状态保留异常名）、
  TIMEOUT（搜索子进程超上限，或墙钟>7 秒、stats 自报>5.25 秒的
  overtime）、VERIFY_FAILED（绑定/配对不符或核验拒绝/超时/坏输出）、
  INVALID_CASE，以及散列类 INPUT_SHA_MISMATCH / SOURCE_SHA_MISMATCH /
  CODE_DRIFT。核验子进程超时单独记 VERIFY_FAILED/verify_timeout，
  不混入搜索 TIMEOUT。
- 隔离与散列：子进程 PYTHONPATH 仅目标树、清父路径与旧目标变量、
  `PYTHONHASHSEED=0`；全部已加载 descent 模块须源自目标树，核验
  子进程不得载入统一/搜索模块。题单解析/规范散列复用稳定的
  `benchmarks/four_transfer` 老接口；目标树 `descent/**/*.py` 合并
  散列沿用既有规范定义（相对路径+逐文件 sha 的规范 JSON 散列）但在
  本文件自带实现，避免随 direction_benchmark v5 更新漂移。每题前与
  结束时复核目标树与本文件散列，漂移记 CODE_DRIFT 并中止后续搜索。
- 输出：`--out` 须新建或空目录（禁止覆盖）；`summary.json` 逐题记录
  状态、耗时、真实命令与子进程分段、证书路径/形状/sha、两核验器
  分项结果、全部模块来源、目标树头与逐文件快照、本测量器与
  four_transfer 散列；退出码 0 为正常完成，任一 BAD 状态或散列
  问题为 2（UNKNOWN 除外）。
- 附带同口径单证书核验入口 `--verify-cert`（原题+claimed+目标树），
  供篡改复核，不进入跑分。

## 命令与证据（本阶段实跑）

开发集对照（输出在系统临时目录，未写仓库结果区）：

```
python3 -B -m benchmarks.direction_reference \
  --cases benchmarks/dir_development.json \
  --out <系统临时目录下新建目录> \
  --worktree /Users/pluto/math-dirjudge \
  --expect-input-sha256 01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9
```

实跑输出目录：`/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/direction-reference-dev-z_oojhu3/out`
（临时目录，可能被系统清理；可重放证据的散列在下表，正式跑分应在
lead 指定的留存目录重跑并封存其 summary）。

测试：`python3 -B -m unittest tests.test_direction_reference -v`
→ 21 tests OK。集成部分以通用小样例实际跑通普通证明、量化证明、
普通反例，并实际验证：真实量化证书改坏证明树后被独立核验拒绝、
构造的不成立反例证书被 proofcheck 拒绝、改题面绑定被拒绝、
输入散列不符不搜索、非空输出目录拒绝且原文件保留。用
`--verify-cert` 对开发集一张真实量化证书复核：原证退出 0/PROVED
（两核验器均 verified），proof.tree 改空（文件 sha
`b697ccc01a73e2476ffc3923ce15d637dfd3ed75ef9666`）后退出 2/
VERIFY_FAILED（proofcheck rejected）。

散列：

| 项 | sha256 |
|---|---|
| 题单文件 | `01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9` |
| 归一题目（规范） | `9c68d38377c89c28f6e8933b21cc1fe792d2d25dc63d68bed99e91d711f5fa80` |
| 目标树 descent 合并（HEAD `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`） | `7b24aac7bf100b317693681320ad267c89b8e8f6e3a3c822fde00076c56b9b12` |
| `benchmarks/direction_reference.py` | `884515c8440298c4aefc08b1a01829479145da75bc8c4fbb93d7f57a0182b7e1` |
| `benchmarks/four_transfer.py` | `d3697f9cbf37a0d736a626f319098ad283e3a46f1161ad30823efdfb37314344` |
| `tests/test_direction_reference.py` | `32b77de252eee68e66944eb95f102657c06c81274084fdd8afd1aea4f2ab63f8` |
| 开发集实跑 summary.json | `31927166b4ec1a689a9782449661505a5a3e230f1b2c5a109e8631f5564a6a5b` |

## 开发集结果（22 题，退出 0，总搜索墙钟 7.589s）

PROVED 9、DISPROVED 5、UNKNOWN 8，problems 为空。
下表耗时为搜索子进程墙钟（核验在独立子进程分段内另计，见 summary）。

| case | 状态 | 搜索s | 证书形状/核验 |
|---|---|---|---|
| dev-01 | PROVED | 0.105 | ordinary_proved / proofcheck |
| dev-02 | UNKNOWN | 1.409 | — |
| dev-03 | UNKNOWN | 0.107 | — |
| dev-04 | PROVED | 0.079 | ordinary_proved / proofcheck |
| dev-05 | PROVED | 0.107 | kind_proved / 双核验 |
| dev-06 | PROVED | 0.115 | kind_proved / 双核验 |
| dev-07 | PROVED | 0.166 | ordinary_proved / proofcheck |
| dev-08 | UNKNOWN | 0.916 | — |
| dev-09 | UNKNOWN | 1.288 | — |
| dev-10 | PROVED | 0.083 | ordinary_proved / proofcheck |
| dev-11 | DISPROVED | 0.095 | ordinary_counterexample / proofcheck |
| dev-12 | DISPROVED | 0.104 | ordinary_counterexample / proofcheck |
| dev-13 | DISPROVED | 0.105 | kind_counterexample / 双核验 |
| dev-14 | PROVED | 0.114 | kind_proved / 双核验 |
| dev-15 | UNKNOWN | 0.334 | —（子状态为程序预算类原因） |
| dev-16 | PROVED | 0.103 | ordinary_proved / proofcheck |
| dev-17 | UNKNOWN | 0.108 | — |
| dev-18 | UNKNOWN | 0.639 | — |
| dev-19 | UNKNOWN | 0.110 | — |
| dev-20 | DISPROVED | 0.126 | kind_counterexample / 双核验 |
| dev-21 | PROVED | 0.119 | kind_proved / 双核验 |
| dev-22 | DISPROVED | 0.103 | ordinary_counterexample / proofcheck |

## 解释风险

- 量化/算术 kind 形成功是统一入口内部路线的基线能力（统一入口对
  量化题本就转调既有搜索），记为“已能解”而非任何实验分量的功劳；
  净新增论断须与本对照同树同题逐题相减。
- 绑定是保守精确比较：若某路线产出仅空白/记号不同但核验器 AST
  可接受的证书，主进程会先记 VERIFY_FAILED（开发集未出现）。正式
  封存跑分时须沿用此口径，不得事后放宽。
- 5 秒只固定在代码常量（无 CLI 调整项）；进程上限 20 秒只回收挂起，
  墙钟>7 秒或 stats>5.25 秒按 TIMEOUT 且其证书不落盘计分。
- 本阶段只跑开发集与通用假真样例，未运行任何未分配题单；新题面
  须由 lead 逐次提供路径，并以 `--expect-input-sha256` /
  `--expect-source-sha256` 封存后重跑。
