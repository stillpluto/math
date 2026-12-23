# N 组独立实验验收 · 证明方向与消融（portfolio）

结论（有界，#211 勘误后）：冻结协议 14 臂 × 30 题、每题 5 秒、`qrep=False`、逐题首跑结果为——主干 `default` 0、首版发现 `previous` 0、独立构造原型 `constructive_off/ablation` 0、`constructive_local/on` 各 4 题正确 PROVED、独立反证 `conflict_on` 2 题正确 DISPROVED、集成 portfolio `off/ablation/no_conflict/no_conflict_joint` 0、`no_conflict_squares` 1、`no_project/on` 各 2；全部 14 臂错判为 0。**首跑分数可归档；归因按 #210/#211 收窄**：构造 4 题是同一联合机制，sn-07/sn-11 存在非自然入口的等式投影潜在替代，sn-16/sn-20 仅支持“已检生成器之外”；反证联合性是有界尝试（512 枢轴）证据而非数学最小性；调度/project 新增 0 题且空基线不能证明无损。普通统一入口对照见 `reports/directions-n-reference.md`，不得与本报告合并计分。

> #211 分区说明：本报告为勘误版。原始回放/重搜结果（diagnosis.json 原有分区）保持不变；新增诊断（修正池分析、删 cut 回放、十文件哈希比对）均在系统临时目录以定点方式完成并明确分区，未重跑整套实验。正式分数与冻结数据未改。

## 1. 基线与冻结核对（开键前完成，含 #211 更正）

- 工作树 `/Users/pluto/math-dirjudge`，分支 `pluto/test/dirjudge`，HEAD `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`。本轮仅在 #191 授权的 6 件材料内勘误，未改冻结源码/原始测量，未做 Git 操作。
- 测量器文件 `benchmarks/direction_benchmark.py` SHA256 `3a282509e4728a94136fdc15b778c88b51252fcbb945536b0f3b583be3e3f7c7`；summary 的 schema 字段实际为 **`direction-benchmark/10`**（#211 更正）。`four_transfer.py` `d3697f9c…`，`direction_reference.py` `884515c8…`；`trials/n/manifest.json` `440052e8…`。
- 14 组 summary SHA 与任务冻结表逐一一致（全量在 score.json）。420 条记录题面绑定、参数、计数与分数复核吻合（#210 复核一致）。
- 输入散列开键前核对：封存题单 `77d7c183…`、归一 `problems_sha256=4d5f28d3…`、键 `b17817a7…`、清单 `a6966c2e…`、两处来源勘误 `3ef9713b…`（真值/条件/证明未动）。五树 descent 快照与 manifest/当前树一致（主干 `7b24aac7…`、discovery `8e273bf7…`、construct `6b248313…`、conflict `e16288a2…`、portfolio `8a1363ce…`）。匿名核对报告 `/tmp/naudit.aIh1FebM/report.md` 结论与此一致（其正式状态 UNKNOWN，未作重放）。
- qrep 口径更正：420 条 `attempted=false`、未尝试路线；`stats.qrep.reason` 为 `disabled` 412 条、`not_started` 8 条（constructive_local/on 各 4 个已解题），不是全部 disabled。
- **异常 UNKNOWN 单列（#211）**：`constructive_ablation` 的 sn-19（nodes 322、candidates 63、attempts 21）与 sn-28（311、74、21）原因为“固定见证含有参数作用域外变量”，属**异常截短、非正常耗尽**（同题 off 为 467/381 nodes、96/96 candidates）。静态成因（构造树）：`descent/qsearch.py:1923-1925` 跨上下文向 `_abl_frames` 追加 `f` 帧前缀 → `descent/qconstruct.py:334-335` 抛 ValueError → `descent/qsearch.py:2693-2694` 转为 UNKNOWN reason。须在原型做帧隔离修复；本异常不影响 4 个目标题胜负（目标题 ablation 为 attempts=12 的正常 UNKNOWN），冻结分数不变，但不得把这两条记为正常耗尽。除此之外其余记录无此类异常 reason；墙钟最长 ≤0.603s、超时 0。

## 2. 逐题计分（21 真 / 9 假，三层各 7 真 3 假）

分数文件 `results/directions/trials/n/score.json`（SHA `2e070681e6f1927e7bde456c0c2e3e4a8036710846a77c123299bd7cd5a0f726`，含逐层/域/簇与逐题矩阵）：

| 组 | 正确 | 错判 | 未知 |
|---|---:|---:|---:|
| default / previous / constructive_off / constructive_ablation / off / ablation / no_conflict / no_conflict_joint | 各 0 | 0 | 30 |
| constructive_local / constructive_on | 各 4 | 0 | 26 |
| conflict_on / no_project / on | 各 2 | 0 | 28 |
| no_conflict_squares | 1 | 0 | 29 |

已解：构造 sn-07/sn-11/sn-16/sn-20（真，层 1）；反证 sn-04（假，层 1）、sn-29（假，层 2）。相对 default 及各族关闭臂无丢失。

## 3. 独立重放与真实重搜（保持不变）

- 原证书 15 条（6 唯一内容）逐条新进程原题 `qcheck.verify(...,qrep=False)` 本树+主干交叉 15/15 通过，`proofcheck` 无异常 15/15（#210 另以 order_cover 未参与方式复核一致）。
- 真实重搜（非证书改写）：6 题 ×14 臂同参复跑 84 次与冻结一致；求解臂第二次重复 15/15 成功。
- 变体：改名、前提换序真实重搜 15/15 保留；原子同乘 2 为 **13/15**（sn-07 两臂失败：见证拒 1、锥失败 3，#210 独立复现一致）。对照臂全 UNKNOWN。变体只作诊断，不改分数。

## 4. 构造臂（4 证）：单一机制，归因收窄（#211 核心更正）

四题 premise 引用集分别为 sn-07 `{1,2}`、sn-11 `{0,1,2}`、sn-16 `{0,1}`、sn-20 `{0,1}`（全部 atom 并集）；均为多变量联合仿射见证合成，**只有一个机制**。冻结 `in_pool=null`、fixed 消融、旧池成员须按下列分级（修正版 diagnose.py 的 worker_pools 已改用原始未代换链/正文；原 per-layer substituted-chain joint/qjoint 字段已被 `diagnosis.json: errata_211_partitioned` 取代，不得引用）：

- **逐层旧池（已核）**：按原序精确代换后，最外层见证在四题均不在主干 `witness_candidates` 池，sn-20 第二层也不在；#210 前缀枚举（参数 1..16 环境过滤）幸存 0（原始叶子 10817/420/411/8659）——分区证据，范围限于旧池/该环境过滤。
- **原始 joint/qjoint（已核）**：用 `prepare` 原始链与未代换混合正文调用时，主干 `_qjoint_tuples` 四题均返回 0 元组（`descent/qjoint.py:501` `_flatten_eqs` 对混合 =/>= 正文返回 None；自然调用点为主干 `qsearch.py:625` 纯等式路径、`:812` `_joint_witnesses`、`:884` `_qjoint_tuples` 包装）。原 diagnose 把已代换下一层正文当原始链，故其 qjoint 字段作废。
- **等式投影（额外分区，非自然入口）**：只取等式原子喂 `_qjoint_tuples` 后，sn-07 第 2 组恰为原证见证组，sn-11 第 3 组 `(x=a-2b, y=b)` 经直接代入满足原约束（候选分析，未另计证明）。二者均**未被原入口调用**，必须列为旧方法潜在替代（多一步投影），不得声称“无旧工具替代”。sn-16/sn-20 的投影组均不等于原证，对已检生成器池外生成的支持较强——也仅限已检生成器（逐层池、原始 joint、原始混合 qjoint、等式投影），不声明绝无其它数学解法。
- **fixed 消融的证据上限**：`constructive_ablation` 四题各 12 次，仅固定首个外层元组再枚举内层池候选；其失败本身不穷尽旧池前缀。
- `local`（无附加平方）与 `on` 证书相同、平方使用 0。建议（#210）：先保留无附加平方的受控合成，补**同限等式投影对照**后再议启用；按 lead #211 决定，构造原型**不会直接启用**，且须先修 §1 帧隔离。

## 5. 反证（2 题）：保留联合方向，收窄为有界证据

- sn-04：env `(a,b)=(6,6)`、`used_conditions=[0,1,3,4]`、stage=linear、无平方；sn-29：env `(6,1)`、`[0,1,2]`、`squares_used=[{d}, {c-1}]`、stage=squares。两 env 满足 given。
- **旧覆盖有界**：主干 legacy `_counterexample` 的 natural 池仅 `[0,1,2,3]`（`qsearch.py:1942`），从未抵达 `a=6`；主干 `_quantified_refutation` 因 `params>1` 直接跳过（`:1854-1856`），两题均为双参数。故旧路线失败首先是覆盖/门控问题。
- **单条件臂实际抵达**：`no_conflict_joint` 与 portfolio `ablation` 在两题的首 env 与首个工具池序列均与 `on` 相同（sn-29 池含平方），实际尝试后于 `pivots=512` 耗尽（pivot_budget）。因此“联合必要”仅是**该 env/工具序/512 枢轴上限内的有界尝试结论**，非数学最小性。
- **切 cut 干预（#211 定点证书回放，分区）**：按序删第 i 个 cut、删第 i 项并对后续 ref 重编号，主干重放 sn-04 4/4、sn-29 3/3 全部拒绝；仅删单项不删 cut 时仍可经 `qcheck.py:509-517` 的 gamma 配对成立（不判有误、也不判无用）。据此支持保留联合反证与可分离的平方消融（`no_conflict_squares` 保 sn-04、失 sn-29），不作最小性定理表述。
- 独立 `conflict_on` 与集成 `on/no_project` 证书逐字节一致、conflict stats 一致（portfolio 仅多截止复查与归因 meta 字段）；此一致性结论不变。

## 6. 调度（project）

- `on` 对 `no_project`：节点 +142、候选 −17、summary 总时 7.266/6.830 秒，新增/丢失均为 0；project 11 次拒绝全在 sn-12（`(a,b)=(2,1)` 代入后均为假常量），sn-08 另有一次计费中断（#210 trace，分区证据）。因已证基线为空（discovery/project 路径在 N 无一已解），**不能证明无损**，仅保留为实验开关；计分变化不记新能力。
- 一致性：#210 临时按序叠加三补丁后，10 个 descent 文件与 portfolio 逐字节吻合（#211 只读哈希比对确认）；`no_conflict` 可达搜索路径与旧调度一致。但它仍是本批单列臂（0/30），不是单独测得的 schedule 臂，不合并。

## 7. 交付文件与复现命令

仅 6 件（勘误后散列）：

```text
reports/directions-n-portfolio.md               本报告
reports/directions-n-reference.md               统一入口对照（勘误版）
results/directions/trials/n/score.json          2e070681e6f1927e7bde456c0c2e3e4a8036710846a77c123299bd7cd5a0f726
results/directions/trials/n/diagnose.py         aae7503e63ca3f029bd2243336f956030f38415a634b54ddd66124e1a84f4e21
results/directions/trials/n/diagnosis.json      b6c7c821ce5db2e550304c4060c146a6deeaf752f54ea31a17d793e0d2d7d265（原分区保持 + errata_211_partitioned）
results/directions/reference/n/comparison.json  b15436ca8002ce2a0ab534b560335c96ad44aa91eae9c626732d4dc3e70c2c09
```

完整复现（独立审查可重跑整套诊断；本轮 #211 本身未重跑，仅定点工人的调用见 diagnose.py `--worker-contexts/--worker-pools`，输入为构造证书与主干树，输出写系统临时目录）：

```bash
mkdir -p /tmp/n-diag
python3 -B - <<'PY'
import hashlib, pathlib
files = sorted(pathlib.Path("results/directions/trials/n").glob("*/summary.json"))
certs = sorted(pathlib.Path("results/directions/trials/n").rglob("certs/**/*.proof.json"))
files += certs + [pathlib.Path("benchmarks/dir_development.json")]
files += [pathlib.Path(f"/Users/pluto/math-discovery/benchmarks/dir_sealed_{c}.json") for c in "abcdefghijk"]
files += [pathlib.Path("/Users/pluto/math-dirrelations/benchmarks/dir_sealed_m.json"),
          pathlib.Path("results/directions/trials/n/manifest.json")]
pathlib.Path("/tmp/n-diag/hashes.txt").write_text(
    "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.resolve()}\n" for p in files))
PY
python3 -B results/directions/trials/n/diagnose.py \
  --trials-root /Users/pluto/math-dirjudge/results/directions/trials/n \
  --main-tree /Users/pluto/math --constructive-tree /Users/pluto/math-dirconstruct \
  --dev-file /Users/pluto/math-dirjudge/benchmarks/dir_development.json \
  --sealed-file /Users/pluto/math-discovery/benchmarks/dir_sealed_a.json \
  --sealed-file /Users/pluto/math-discovery/benchmarks/dir_sealed_b.json \
  --sealed-file /Users/pluto/math-discovery/benchmarks/dir_sealed_c.json \
  --sealed-file /Users/pluto/math-discovery/benchmarks/dir_sealed_d.json \
  --sealed-file /Users/pluto/math-discovery/benchmarks/dir_sealed_e.json \
  --sealed-file /Users/pluto/math-discovery/benchmarks/dir_sealed_f.json \
  --sealed-file /Users/pluto/math-discovery/benchmarks/dir_sealed_g.json \
  --sealed-file /Users/pluto/math-discovery/benchmarks/dir_sealed_h.json \
  --sealed-file /Users/pluto/math-discovery/benchmarks/dir_sealed_i.json \
  --sealed-file /Users/pluto/math-discovery/benchmarks/dir_sealed_j.json \
  --sealed-file /Users/pluto/math-discovery/benchmarks/dir_sealed_k.json \
  --sealed-file /Users/pluto/math-dirrelations/benchmarks/dir_sealed_m.json \
  --hash-file /tmp/n-diag/hashes.txt --out /tmp/n-diag/diagnosis.json
```

## 8. 局限与下一步

- 单批 30 题同源小样本：A–K/M 字符签名无碰撞，但 K 存在同类和式顺序题，签名不碰撞不支持独立机制外推。已解集中层 1/2，无层 3。
- 6 题 = 2 机制；构造原型未集成、不直接启用。下一步（非本轮）：修帧隔离、补同限等式投影对照、保留无附加平方的受控合成开关；反证保留联合与可消融平方开关，均不作最小性/无替代的绝对声明。
- UNKNOWN 仅为冻结预算下未解；额外诊断均为分区观察，不改正式分数。
