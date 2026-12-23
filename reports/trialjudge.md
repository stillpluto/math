# trialjudge 预注册与可复现测量入口（assignment #4，本轮=预注册+烟测）

结论：预注册与测量入口已交付并烟测通过；正式 18 题运行尚未开始，等待另行指派，且须先冻结 construct 修订补丁、等式投影补丁、新题单散列三项 amendment（见 §5）。本轮未打开任何键、L/P 或未交付新题文件；烟测仅用自拟 1 条，不得计分。

## 1. 预注册（冻结于正式运行前）

机器可读件：`results/trialjudge/preregistration.json`（SHA256 `e82c3daa62bfc3dc50b0b541592c2971aa943846d9b429a0b2c0014f08a9b4de`）。

- 测量器：`benchmarks/direction_benchmark.py` @ main b3f6d42，SHA256 `3a282509e4728a94136fdc15b778c88b51252fcbb945536b0f3b583be3e3f7c7`（`four_transfer.py` `d3697f9c…`，schema `direction-benchmark/10`），与公开 N 同口径。
- 预算（核查公开 N 后冻结）：每题 `time_budget=5.0s`、`qrep=False`（搜索+复核）；整数预算 node/witness/exists/quantifier 全部不传，由各树 `prove()` 默认生效——main b3f6d42 实测生效值 2048/96/48/256；测量器限额 process grace 15s、solver overhead 2s、verify timeout 30s 及 overtime 规则原样记录。每棵目标树预检时子进程读取签名默认值与生效常量，不一致即中止正式运行。
- 题单：独立新题 18 条（正式前交付，本轮未接触），JSON 数组 `{id, goal, given, domain}`，文件散列须以 `--expect-input-sha256` 冻结后传入；文件顺序、逐臂逐题串行、每题每臂首跑 1 次、无 best-of；搜索只见 goal/given/domain+公共预算。
- 臂序（冻结）：`main_default`（b3f6d42, portfolio/default, 参数不传）→ `main_discovery`（b3f6d42, discovery/on, `discovery=True, discovery_compose=True`）→ `construct_off` → `construct_ablation`（fixed, joint=False）→ `construct_local`（joint=True, products=False），后三者同在 `bb901e2+construct-v1+修订补丁` 树 → `eq_projection`（`bb901e2+construct-v1+等式投影` 树，mode/component 待补丁交付后冻结，见 §5）。
- 记录：逐臂 argv、输入文件/problems 散列、目标树 HEAD 与 descent_snapshot、逐题 status/substatus/耗时/预算/异常/证书散列；全部臂落盘后写 `freeze.json`，再在 main 树逐证书新进程 `qcheck.verify(qrep=False)` 重放（`replay_main.json`），重放不改臂输出。开键只能在 freeze 复核通过之后（§3）。
- 采纳标准（冻结）：宣称 local 无损提升须同时满足——local 零误判、全部证书 main 重放全过、相对每个对照（off / 固定 ablation / 等式投影 / main discovery）unique_correct≥1 且 lost_correct=0；任一对照无独有或有退化即判未通过采纳标准，不得宣称无损提升；另单列机制数，不得以题数冒充机制数。

## 2. 可复现入口

- `results/trialjudge/run_trial.py`（SHA256 `a536303b277a753d79ce701f862601267acb7d9293446338cec529c180af6f1d`）：正式模式只接受 `--cases/--expect-input-sha256/--out/--main-tree/--construct-tree/--projection-tree/--projection-mode/--projection-component[/--*-measurer]`，无键参数；预检含 main HEAD=b3f6d42、测量器散列、题单 18 条与散列、每树生效预算、目标树 `prove()` 签名须接受该臂全部映射参数（防错树静默全 ERROR）；臂内坏状态只记录不重试，INPUT_SHA_MISMATCH/CODE_DRIFT/summary 缺失整批中止（退出 2）。
- `results/trialjudge/compare.py`（SHA256 `0084165890901c787eb43ac8027ad4ff6414fc30b6dd20b13f02bf1ed4473def`）：输出逐题矩阵与 local 相对各对照独有/丢解（open 前）及正确版（open 后）；带 `--key` 时先复核 freeze 全部散列、通过才读键，键只接受 `{id: PROVED|DISPROVED}` 或 `[{id, expected}]`，不符中止不猜测。
- 烟测命令：`python3 -B results/trialjudge/run_trial.py --smoke --out results/trialjudge/smoke-run --main-tree /Users/pluto/math`

## 3. 烟测证据（自拟 1 条，不计分）

题：`smoke_cases.json` 的 `exists x: x=x`（文件 SHA256 `645bb642…`）。结果（`results/trialjudge/smoke-run/`）：

| 项 | 结果 |
|---|---|
| main_default（目标树 /Users/pluto/math） | PROVED 1/1，elapsed 0.062s，time_budget 5.0，整数预算全 null（生效 2048/96/48/256），component_param=not_passed |
| 证书 | `main_default/certs/default/smoke-01.proof.json`，SHA256 `fd4bf5cd…`，kind=proved |
| summary | `main_default/summary.json` SHA256 `3bcfc2a3…` |
| main 重放 | 1/1 verified（新进程、main 树、qrep=False） |
| freeze.json | 已生成（含 summary 与证书散列） |

附带验证（均在系统临时目录、仅用烟测题）：main discovery 臂路径 1/1 PROVED；错树（无 constructive 参数的树）跑 constructive/local 得 ERROR，运行器签名预检据此中止（`target_tree_lacks_params`）；正式模式缺树/题数不符时退出 2 且不搜索；篡改 summary 后 compare 带键运行在读键前被 freeze 复核拦截（`KEY_NOT_OPENED`，退出 2）。

## 4. 交付文件

仅 `results/trialjudge/` 与本报告（工作树 `/Users/pluto/math-trialjudge`，分支 `pluto/feat/trialjudge`，基线 main `b3f6d42`，未提交）：

```text
reports/trialjudge.md
results/trialjudge/preregistration.json
results/trialjudge/run_trial.py
results/trialjudge/compare.py
results/trialjudge/smoke_cases.json
results/trialjudge/smoke-run/   （manifest/freeze/replay_main/summary/证书/日志）
results/trialjudge/amendment-13.json          （#13 冻结 amendment，见 §7）
results/trialjudge/rebuild_trees.sh           （两树重建脚本）
results/trialjudge/eqproj-measurer/ + eqproj-measurer.diff  （投影专用测量器副本与差异）
results/trialjudge/smoke6-run/      （六臂烟测，见 §7）
results/trialjudge/formal-run/      （#24 正式六臂逐题记录/证书/freeze/重放，见 §8）
results/freshtrial/                 （原样归档 problems.json/answer_key.json/SHA256SUMS + 比较输出，见 §8）
```

## 5. 缺口与风险（正式运行前必须处理）

1. construct 修订补丁与 eqcontrol 投影补丁尚未交付：其目标树路径、HEAD/工作区状态散列、descent_snapshot、补丁散列，以及投影臂 mode/component 与 prove_kwargs 映射、专用测量器路径/散列，须以 amendment 补入预注册并重新散列校验后才能正式运行；入口缺投影参数直接中止，不允许现场改映射。
2. 新题单 18 条与冻结文件散列、键 schema 尚未交付：键 schema 如与 compare.py 接受模式不同，须在开键前冻结修正版比较器。
3. 补丁树若改变生效整数预算常量（48/256 等）或 prove() 默认值，预检将中止；届时须显式 amendment 说明并由 lead 决定，不得静默放行。
4. 烟测只覆盖 main_default 全链路与 discovery 子进程路径；construct 三臂与投影臂的真实搜索路径要等补丁树交付后经签名预检才能验证，本轮不作任何能力结论。
5. 正式运行总时长未知：6 臂 × 18 题 × 至多 5 秒搜索（外加 pgrace/重放），坏状态不重试的口径已冻结；超时/异常逐条单列，UNKNOWN 不作不存在性结论。

## 6. 正式运行命令模板（已被 §7 amendment 取代，正式运行以 §7 为准）

```bash
python3 -B results/trialjudge/run_trial.py \
  --cases <新题单.json> --expect-input-sha256 <冻结文件sha256> \
  --out results/trialjudge/formal-run --main-tree /Users/pluto/math \
  --construct-tree <修订补丁树> \
  --projection-tree <投影补丁树> \
  --projection-mode <冻结mode> --projection-component <冻结component> \
  [--projection-measurer <补丁测量器路径>]
# 全部臂落盘+freeze 后、开键前：
python3 -B results/trialjudge/compare.py --run-dir results/trialjudge/formal-run --out results/trialjudge/formal-run/comparison-prekey.json
# 开键（freeze 复核通过后）：
python3 -B results/trialjudge/compare.py --run-dir results/trialjudge/formal-run --key <key.json> --out results/trialjudge/formal-run/comparison-postkey.json
```

## 7. Amendment（#13 冻结，正式运行前；#17 追加修订已并入）

冻结件：`results/trialjudge/amendment-13.json`（SHA256 `8eac5936337df359897fbc533f5aa2486816a4216fee12a4633bbebc5e827d4f`）。本节取代 §5 第 1/2 项待办与 §6 模板；原预注册其余部分不变。

- **键 schema（冻结）**：列表 `[{id, truth, rationale}]`，`truth=true→PROVED`、`false→DISPROVED`，rationale 忽略不入搜索/判定（compare.py 已实现并以合成同式键验证）。新题单文件 SHA256 `fa1b9eac…a9b1b097`、键文件 SHA256 `d98e157a…074dfa` 只按散列冻结，本轮未读题面与键。
- **两棵目标树（重建脚本 `results/trialjudge/rebuild_trees.sh`，git archive bb901e2 + patch -p1）**：construct = bb901e2 + construct-v1（`2f2fd592…`）+ constructfix-v1（`d603ddd5…`，仅 qconstruct/qsearch/test）；projection = 同基底 + constructfix-v1 + eqcontrol-v1（`ba996f38…`，仅 qsearch.py）——即 #17 定的同版叠加，投影与 local 同版构造基底，只差 eqproj 提议钩子；叠加次序已实测无 reject。descent combined：construct `ccf0947f…`、projection `e0024fbe…`、main `ff8d371c…`；三树生效预算一致（5s、qrep=False、2048/96/48/256）。
- **投影臂（冻结）**：专用测量器副本 `results/trialjudge/eqproj-measurer/benchmarks/direction_benchmark.py`（SHA256 `e19623b9…`，four_transfer 不变），差异另存 `results/trialjudge/eqproj-measurer.diff`（`64d2c69e…`，仅 MODES 增 eqproj、constructive 映射增 eqproj 一项与 docstring）。参数 `--component constructive --mode eqproj` → `constructive=True, constructive_joint=True, constructive_products=False, constructive_eqproj=True`，每上下文至多 3 组为目标树默认。成本口径按 #17：与 local 同全局上限与同一钩子；空生成不扣节点/候选，每组按 `len(chain)` 计费；完整正文搜索不受 0.75 秒生成片限制——**只称同上限，不称严格等成本**，正式报告须逐题列 attempts/candidates/nodes 分区。
- **六臂烟测预检（自拟 3 条，不计分，`results/trialjudge/smoke6-run/`）**：`--smoke-all` 全链路跑通，预检 problems=[]，逐臂计数 main_default 1P/2U、main_discovery 2P/1D、construct_off 1P/2U、construct_ablation 1P/2U、construct_local 2P/1U、eq_projection 2P/1U，无 ERROR/TIMEOUT/VERIFY_FAILED；全部 10 张声称证书在 main 新进程重放 10/10（记录修复前曾误计兜底错配的 SKIPPED，见 amendment entry_files，修复后重跑为最终证据）。结论仅为入口/签名/预算/重放路径就绪，不作任何能力或增量结论。
- **正式运行（待另行指派）**：先 `sh results/trialjudge/rebuild_trees.sh <trees-out-root>`，再按 amendment `formal_run_template` 以 `--expect-input-sha256 fa1b…` 运行；预检须复现三棵树 descent combined 与本 amendment 一致，否则中止。仍未读题面与键。

## 8. 正式运行结果（#24，18 题六臂首跑，开键后判定）

结论：**construct_local 未通过采纳标准，不得宣称无损提升。** local 相对 off、固定 ablation、等式投影、main_default 在 18 题上状态逐题完全相同（独有 0、丢解 0）；相对 main_discovery 无独有且丢解 3 题（FT04/FT06/FT15 均为对照独有正确解出）。全部 33 张声称证书经 main 重放通过且与键比对零误判，但“无独有”已独立触发未通过条件。local 在本批无可归因的新增解出。

### 8.1 运行完整性（开键前后散列复核）

- 运行前：problems `fa1b9eac…a9b1b097`、键 `d98e157a…074dfa`、两补丁与 construct-v1、专用测量器、run_trial/compare、amendment/preregistration 散列全部与 §7 冻结值一致；按 `rebuild_trees.sh` 新重建两树，descent combined 与 amendment 一致（main `ff8d371c…`、construct `ccf0947f…`、projection `e0024fbe…`，正式 summary 复核 True/True/True）。
- 正式首跑（逐臂逐题串行、无重试）：`results/trialjudge/formal-run/`，outcome `COMPLETED_ARMS_AND_REPLAY`，预检 problems=[]，每臂退出码 0，summary problems=[]，problems_sha256 `5c7c6943…fd1688`，18/18 有效。各臂总墙钟 6.5–7.5s，最大单题 elapsed ≈5.09s（5s 预算+测量开销内），无 ERROR/TIMEOUT/VERIFY_FAILED/REJECTED/INVALID_CASE 状态。
- 冻结与重放：`freeze.json` 39 文件（6 summary + 33 证书）散列在开键后复核 0 不符；`replay_main.json` 33/33 在 main b3f6d42 新进程 `qcheck.verify(qrep=False)` 通过。运行后题单/键/入口文件散列与运行前一致。
- 开键：全部臂落盘并冻结、main 复核完成后，才由 compare.py（先验 freeze 再读键）按冻结 schema `[{id, truth, rationale}]` 评分；随后原样归档至 `results/freshtrial/`（problems.json、answer_key.json、SHA256SUMS 及 pre/postkey 比较输出，副本散列与原件一致）。

### 8.2 逐臂计数（正确=与键一致；错判=0 全部在下表注）

| 臂 | PROVED | DISPROVED | UNKNOWN | 正确合计 | 误判 |
|---|---:|---:|---:|---:|---:|
| main_default | 3 | 2 | 13 | 5 | 0 |
| main_discovery | 5 | 3 | 10 | 8 | 0 |
| construct_off | 3 | 2 | 13 | 5 | 0 |
| construct_ablation（fixed） | 3 | 2 | 13 | 5 | 0 |
| construct_local | 3 | 2 | 13 | 5 | 0 |
| eq_projection | 3 | 2 | 13 | 5 | 0 |

逐题已解集合（开键后核对真值，状态即正确）：FT01/FT09/FT17 六臂全 PROVED；FT02/FT08 六臂全 DISPROVED；FT04/FT06 仅 main_discovery PROVED；FT15 仅 main_discovery DISPROVED；其余 10 题（FT03、FT05、FT07、FT10–FT14、FT16、FT18）六臂全 UNKNOWN。

### 8.3 local 相对各对照（采纳标准逐项）

| 对照 | unique_correct | lost_correct | local 误判 | 对照误判 |
|---|---|---|---|---|
| construct_off | []（0） | []（0） | [] | [] |
| construct_ablation | []（0） | []（0） | [] | [] |
| eq_projection | []（0） | []（0） | [] | [] |
| main_discovery | []（0） | [FT04, FT06, FT15]（3） | [] | [] |
| main_default（附报） | []（0） | []（0） | [] | [] |

采纳条件判定（`results/freshtrial/comparison-postkey.json`）：zero_misjudgement_local=True、replay_all_pass=True、unique_vs_each_comparator=**False**、no_loss_vs_each_comparator=**False** → verdict「未通过采纳标准（不得宣称无损提升）」。即便不计 discovery 丢解，相对 off/ablation/eqproj 的 unique_correct 均为 0，同样不满足“无损提升”。

### 8.4 失败形态（UNKNOWN 原因，原样记录不重试）

- 非 discovery 五臂同一分布：witness_budget 耗尽 11 题、超时（搜索内原样）1 题、普通 unknown 1 题。local/eqproj 在已解的 FT01/FT09/FT17 上 constructive attempts>0（local 1/2/1 次、eqproj 各 1 次），但 off/default 亦解出同题，故无增量归因；成本分区如 FT01 local nodes=2/candidates=2 vs eqproj nodes=9/candidates=2（同上限、实际消耗不同，与 §7 不称严格等成本一致）。注：测量器精简后 eqproj_* 细字段未保留在 summary 中，成本证据以上述 attempts/nodes/candidates 为限。
- main_discovery 把多例 witness_budget 未知转为正确解出（FT04/FT06/FT15），其剩余 UNKNOWN 为 witness_budget 2、普通 unknown 7、超时 1。
- UNKNOWN 仅表示冻结预算下未解，不作不存在性结论；33 张证书全部独立重放通过，故已解侧结论不依赖搜索器自报。

### 8.5 复现步骤

```bash
cd /Users/pluto/math-trialjudge
sh results/trialjudge/rebuild_trees.sh /tmp/trialjudge-trees
python3 -B results/trialjudge/run_trial.py \
  --cases results/freshtrial/problems.json \
  --expect-input-sha256 fa1b9eac345f1c19be36b8343bb89d12aec63b8ec4714081398a2704a9b1b097 \
  --out results/trialjudge/formal-run-rerun --main-tree /Users/pluto/math \
  --construct-tree /tmp/trialjudge-trees/construct \
  --projection-tree /tmp/trialjudge-trees/projection \
  --projection-mode eqproj --projection-component constructive \
  --projection-measurer /Users/pluto/math-trialjudge/results/trialjudge/eqproj-measurer/benchmarks/direction_benchmark.py
python3 -B results/trialjudge/compare.py --run-dir results/trialjudge/formal-run-rerun \
  --key results/freshtrial/answer_key.json --out results/freshtrial/comparison-postkey-rerun.json
```

注：上模板以已归档副本代替 holdout 原路径，散列相同；首次正式运行实际以 holdout 路径与同一 `--expect-input-sha256` 执行（见 formal-run 各 summary argv）。**关于 formal-run-rerun 的说明（#28 更正）**：首跑完成后，报告人曾以同参在 `formal-run-rerun/` 实际执行过一次确定性复核重跑（108 个臂×题状态格与 formal-run 首跑差异 0、main 重放 33/33），该重跑不计分且已删除目录；本节全部分数与判定只采信 `formal-run/` 首跑。遵 #28 指示，此后不再运行正式搜索。

### 8.6 统一交付补充（discoverycheck 收取时追加，#33/#34/#35；不改上方原文与冻结件）

- **仅采信首跑**：`formal-run/` 首跑已冻结；冻结后执行方又做了一次未授权的额外复跑，二跑目录已由执行方移除、其数据不可审计，二跑不计分。勿改正式冻结件（题单/键/补丁/测量器与 `formal-run/` 各件散列不变）；本节全部计数与判定只采信首跑。
- **首跑独立复核（#34）**：39 件冻结散列、108 格（6 臂×18 题）、18 题标签均可行、33/33 张证书经 main 重放通过；额外复跑不可审计，不进入任何计数。
- **机制数**：按预注册口径，`construct_local` 在本批新增机制数为 **0**（有合成尝试但相对每个对照均无独有正确解出；机制数不得以题数冒充，见 §8.3）。local 未通过采纳标准，不得宣称无损提升。
- **适用范围注记（#35）**：18 题中 11 题原链非仿射，构造合成入口在这些题上不构成有效适用；FT09 超列限后仅合成后两元。故本批结果不能外推为构造机制整体无效。
- **非单因素消融**：固定臂（`construct_ablation`）为 `products=True` 而 `local` 为 `products=False`，两者不是单因素对照；据此不能推断构造整体无效，只能说本批本口径下 local 无独有增量。
- **main 版本**：18 题的 main 对照与主重放均为旧 `main@b3f6d42`；统一交付树另含 projcost 的 `qsearch.py` 调度变更，两者不得混同计数（见 [discoverycheck.md](discoverycheck.md)）。
