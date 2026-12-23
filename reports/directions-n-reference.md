# N 组普通统一入口对照（reference，#211 勘误版）

结论：普通统一入口在 N 上解出 **0/30**（全部 UNKNOWN、无证书），与主干 `default` 逐题状态/节点/候选完全一致。相对该基线可证实的已解差集：`constructive_local/on` 各 +4 PROVED（独立构造原型、单一机制、未集成）、`conflict_on/on/no_project` 各 +2 DISPROVED、`no_conflict_squares` +1，其余 9 臂 +0，错判 0。6 个唯一已解问题只有 2 个机制；归因按 #210 收窄（见 §3），不得再表述为“无旧工具替代”。机器可读对照：`results/directions/reference/n/comparison.json`（SHA256 `b15436ca8002ce2a0ab534b560335c96ad44aa91eae9c626732d4dc3e70c2c09`）。正式分数见 score.json/主报告，禁止合并计分。

## 1. 基线核验

- reference summary SHA `e71b36e8…`、`direction_reference.py` `884515c8…` 与冻结/内嵌值一致；主干 `@8e7ebda` 快照 `7b24aac7…`。
- 入口 `prove_unified(..., time_budget=5.0)`；核验口径 `proofcheck.verify` 恒加（kind 形再加 `qcheck(qrep=False)`）。reference 无证书可重放；14 臂证书重放见主报告（15/15 本树+主干通过）。
- 30 条题面与封存题单精确绑定；与 default 逐题 status/nodes/candidates 30/30 相同。

## 2. 逐臂差集（对 reference）

| 组 | 新增正确 | 错判 | 丢失 |
|---|---:|---:|---:|
| default/previous/constructive_off/ablation/off/ablation/no_conflict/no_conflict_joint | 0 | 0 | 0 |
| constructive_local/on | 4（sn-07/11/16/20） | 0 | 0 |
| conflict_on/no_project/on | 2（sn-04/29） | 0 | 0 |
| no_conflict_squares | 1（sn-04） | 0 | 0 |

reference 解集为空，丢失恒 0；构造原型 4 题不得记入 portfolio（portfolio/on 相对 reference 为 +2）。

## 3. 扣除影响（#211 收窄后分别统计）

- **近形**：exact/alpha/skeleton 与 dev + A–K/M 对照无碰撞，计数扣除 0。但 K 存在同类和式顺序题这一事实说明：小样本同源下签名不碰撞**不支持**独立机制外推，机制数按 §4 只计 2 个。
- **曾遇**：reference/default/previous/off 未解这 6 题；跨臂重复为同一问题，唯一问题数 6。扣除 0（计数口径已注明）。
- **旧工具替代表达（核心更正，原表述撤回）**：构造的外层见证不在旧逐层池（sn-20 第二层亦然），原始混合正文 qjoint 返回 0——这些只说明**自然入口的已检路线**未抵达。等式-only 投影（额外一步、非自然入口）含 sn-07 原证组与 sn-11 候选组 `(a-2b, b)`，列为潜在替代；sn-16/sn-20 对已检生成器的支持较强。结论：新机制相对已检生成器有增益证据，不得声明绝无其它解法或旧方法绝无替代。fixed 消融仅探首个外层元组（各 12 次），证据上限同主报告。
- **反证旧覆盖**：legacy natural 池仅 0–3、量化反证跳过双参数；单条件臂同首 env/同工具序抵达后 512 枢轴耗尽。差集计数不变，归因收窄为有界尝试证据。
- **不确定/时间**：改名/换序 15/15、缩放 13/15（sn-07 失败已报），无时间截断（≤0.61s、超时 0）；不确定与时间扣除均 0。`constructive_ablation` 两条异常截短 UNKNOWN 已在 score.json 单列披露，不影响本对照差集（该臂差集仍 0）。

## 4. 跨题 ≠ 多机制

构造 4 题是一个联合机制（premise 引用集 `{1,2}/{0,1,2}/{0,1}/{0,1}`），反证是第二个机制；集成 portfolio 只含后者。统一入口 0/30、portfolio/on +2/30、独立构造原型 +4/30 分开报告。构造原型按 lead 决定不直接启用，下一步为帧隔离修复与同限投影受控对照。

## 5. 证据与复现

对照数据 `comparison.json`（含 #211 更正字段）；散列、重放与诊断分区见主报告 §1/§3/§7。reference 的 0/30 是冻结预算下未解，不证明统一入口无能力；差集限于本批与冻结工具池。
