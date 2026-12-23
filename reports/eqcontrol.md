# 同限等式投影对照（eqcontrol）：原构造相对旧 qjoint 投影的增量分区

## 结论（先行，分区）

在 `bb901e2 + construct-v1.patch` 原版上把 `local` 的联合合成提议替换为
“混合合取只提取等式 → 原 `qjoint` 生成器 → 对完整原正文与域由原搜索证明”
后，N 组 30 题（每题 5 秒、`qrep=False`）逐题首跑：`default` 0、`off` 0、
`local` 4（sn-07/11/16/20）、等式投影自然多组臂（`eqproj`，每上下文至多
3 组、逐组按 `len(chain)` 计候选）2（sn-07/11）、同全局上限单组分区
（`eqproj1`，每上下文至多 1 组）0；全部已证证书在 baseline 树独立重放
通过（6/6 证书实例），无 disproved、无 error。

归因收窄：旧工具等式投影（原 qjoint 生成器 + 一步投影 + 原搜索证完整
正文）在自然逐组尝试下可复得 sn-07/sn-11，但在同全局上限单组尝试下复得 0；
sn-16/sn-20 的投影组全部完整正文失败（`eqproj_full_fail`），故相对
**这一条已检旧路线**，`local` 的联合锥合成在 sn-16/sn-20 上有增量。
这只是该生成器/该预算内的有界证据，不声明不存在其它旧工具或数学解法；
UNKNOWN 不作否定结论。

## 方法

三树均在临时目录由脚本从 `bb901e2` 归档重建：baseline 原样；
construct 叠加 `construct-v1.patch` 原版；eq 再叠加本补丁
`results/eqcontrol/eqcontrol-v1.patch`（仅 `descent/qsearch.py`，
未改核验器）。核验文件 `qcheck.py`/`whitelist.py`/`frozen.py` 三树
逐字节一致，`qjoint.py` 在 construct/eq 间一致（见数据 `tree_hashes`）。

`eqproj` 入口与 `local` 同处（`_constructive_at_exists` 前置钩子），
以 `prove(..., constructive=True, constructive_joint=True,
constructive_products=False, constructive_eqproj=True)` 启用：

- 只对混合合取生效：正文须同时含作用于存在链的序原子与等式原子；
  纯等式正文以 `eqproj_not_mixed` 拒收并回落原路径（原 `_joint_proof`
  已覆盖纯等式），无等式以 `eqproj_no_eq_atom` 拒收。
- 生成器只见等式子集：按原序折叠等式原子为纯等式正文，经原
  `_qjoint_tuples`/`joint_witnesses`（仅新增可选截止参数）生成元组；
  序原子不进入生成器，不给合成见证、锥证据或成功组下标等中间提示。
- 完整义务与域：每组逐见证 `domain_proof_for`，再把整组代入**完整
  原正文**由原 `search` 证明，成功按 `exists_intro` 逐层包装；终局
  仍由 `prove` 以 `qcheck.verify(qrep=False)` 复核，运行器另在
  baseline 树新子进程独立重放。
- 计费与截止：与 `local` 同一 `budget_reserve`（局部/全局各留 1 份
  回落）、同一总截止/构造累计截止/0.75 秒生成片、同一
  node/witness/exists 上限；每尝试一组计 `len(chain)` 份候选与一次
  尝试（与原 `_joint_proof` 逐组计费一致），失败回落原搜索。

**上限与实际消耗差异（必须明说，#16 审查更正）**：`eqproj` 与 `local` 同的是上限与钩子规则，
不是已解题的实际消耗。`local` 每上下文恰 1 次锥合成（sn-07/11/16/20
各 attempts=1、candidates=3/2/2/3、nodes=2）；`eqproj` 自然臂在
sn-07 试 2 组（attempts=2、candidates=6、nodes=22）、sn-11 试 3 组
（3、6、25）才成功，实际消耗超出 `local` 的实际值（但远低于同一
上限），且每组完整正文由原 `search` 证明而非 0.75 秒锥片。为此另设
`eqproj1` 分区：每上下文至多 1 组，与 `local` 同全局上限（node/
witness/exists/总截止），但**不称严格同额**——空生成时
`eqproj_no_tuple` 只记拒收、不扣节点/候选/尝试（数据中 sn-19 单组臂
空返 7 次、attempts/tried 均为 0，而 `local` 同题在求解前已 `_tick`
并计候选、attempts=7），且完整正文 `search` 不受 0.75 秒生成片的
逐调用约束。故 `eqproj1` 只称同全局上限单组对照，结果 0/30
（sn-07/11 的成功组为生成器第 2/3 组，单组尝试够不到）。

## 结果（N 组 30 题，逐题首跑；数据 `results/eqcontrol/data.json`）

| 臂 | 树 | 已证（重放通过） | 未知 | 错判* | 总耗时(s) |
|---|---|---:|---:|---:|---:|
| default | baseline | 0 | 30 | 0 | 4.36 |
| off | construct | 0 | 30 | 0 | 4.37 |
| local | construct | 4 (4) | 26 | 0 | 4.36 |
| eqproj | eq | 2 (2) | 28 | 0 | 7.02 |
| eqproj1 | eq | 0 | 30 | 0 | 5.93 |

\* 本轮未加载封存键（不读未公开题面/键）；“错判”指出现 disproved
或未经重放的已证——各臂 disproved=0、error=0，且已证全部经
baseline `qcheck` 重放为真，故已证侧的健全性不依赖键。

目标四题明细（attempts/candidates/nodes；eqproj 为生成组下标）：

| 题 | local | eqproj | eqproj1 |
|---|---|---|---|
| sn-07 | proved, 1/3/2 | proved, idx=1, 2/6/22 | unknown, full_fail×3 |
| sn-11 | proved, 1/2/2 | proved, idx=2, 3/6/25 | unknown, full_fail×4 |
| sn-16 | proved, 1/2/2 | unknown, full_fail×6 | unknown, full_fail×4 |
| sn-20 | proved, 1/3/2 | unknown, full_fail×8 | unknown, full_fail×5 |

与冻结记录交叉核对：`default` 与 `off` 在 30 题的 status/nodes/
candidates 逐题一致；本轮 `local` 已解集合与冻结 `constructive_local`
一致（sn-07/11/16/20），`eqproj` 无 `local` 之外的新增已解。

## 局限

- 单批 N 组 30 题；eqproj 的失败只限于原 qjoint 生成器组、原搜索与
  冻结预算，不能外推为“旧工具绝无替代”（§4 的 sn-16/20 结论同此）。
- construct-v1 原版保留已知消融帧隔离问题（portfolio §1，`joint=False`
  臂 sn-19/28 异常截短）；本对照三臂均走 `joint=True` 钩子，未修该
  原型问题，也未改其行为。
- `eqproj`/`eqproj1` 每组完整正文搜索无 0.75 秒子片（仅受总截止与
  节点上限），与 `local` 锥片有此差异；且空生成不扣节点/候选/尝试
  （sn-19 空返 7 次），故两投影臂均非与 `local` 严格同额，只同全局上限。
- 构造累计截止沿用原型的起算后 2 秒（与 local 同口径）；各臂每题
  最大墙钟 ≤0.96 秒，无超时。

## 交付与复现

```text
results/eqcontrol/eqcontrol-v1.patch   仅 descent/qsearch.py（sha256 ba996f38…8094）
results/eqcontrol/run_eqcontrol.py     三树重建 + 五臂测量 + 独立重放（sha256 f90a8386…ff73a）
results/eqcontrol/data.json            逐题计数/状态/重放（sha256 f1ff1144…797a；不含题面）
results/eqcontrol/certs/{local,eqproj}/sn-*.proof.json   6 份已证证书
reports/eqcontrol.md                   本报告
```

输入散列：题单 `dir_sealed_n.json`（仓库归档副本）`77d7c183…fa6f`，
`construct-v1.patch` `2f2fd592…8ff27`，基线 `bb901e245f…bfae`。
运行器只按 case_id 与计数输出，不打印题面；未改 STATE、未读键、
未用 qrep。

```bash
python3 -B results/eqcontrol/run_eqcontrol.py --self-test   # 合成混合/失败/纯等式三例 + 散列核对
python3 -B results/eqcontrol/run_eqcontrol.py               # 五臂 × 30 题串行 + baseline 重放
# 期望 summary: default 0, off 0, local 4, eqproj 2, eqproj1 0（proved 均为 sn-07/11/16/20 的子集）
```

合成自检（三例均为本报告自拟公开公式，非题库题）：混合正例 eqproj
第 0 组成功且重放真；等式见证不满足序义务的负例 unknown（完整正文
失败）；纯等式例 eqproj 拒收非混合正文后原路径 proved 且重放真。
相关旧测试在等价重建树上通过：`test_qconstruct` 25 项、
`test_qjoint + test_default_search + test_quantified` 65 项。
