# I 组统一入口交叉评分（补充）

结论：**普通统一入口 `prove_unified`（下称 reference）对 I 无独有增解**。reference 证 9 题、反 6 题，与主干 `qsearch` default 的逐题状态 40/40 相同；候选 discovery 的 10 例 PROVED 增益与 2 例旧反例增益在 reference 中均为 UNKNOWN，reference 已覆盖的增益为 0 例。机器比对：`results/directions/reference/i/comparison.json`。`qsearch` 四臂正式评分见 `reports/directions-i-third.md`，本补充不改变其结论。

## 1. 预检与独立重放

- 冻结散列一致：reference `summary.json` 为 `4fe0b839…`、`benchmarks/direction_reference.py` 为 `884515c8…`，与任务给定一致；封存题面与键散列沿用第三轮评分已核值且复核未变。四臂原始测量（`results/directions/trials/i/`）未改动。
- 绑定：目标树为主干 `/Users/pluto/math` @ `8e7ebda59e489cab8f50604bdd6e88010f3e5e87`，其 111 个 `descent/*.py` 源快照与现行主干逐文件一致（不一致 0、缺失 0），与 default 臂快照相同。40 条 record 的 `goal/given/domain` 与封存题逐字一致；15 份已声称证书文件散列与 record 声称一致，其 `goal/given/domain` 与原题一致（14 份 kind 形证书 `given` 为换行连接，si-36 普通形为列表原文）。`problems=[]`，搜索退出码非零 0、进程超时 0。
- 参数：单次运行、无择优、`time_budget=5.0`、无答案元数据/提示；`prove_unified` 无 qrep 参数，其 qsearch 路线默认 `qrep=False`（按冻结 preregistration）。
- 重放：以原题参数在主干新进程逐份调用 `descent.proofcheck.verify(goal, cert, "\n".join(given), domain)`（成功返回深度 1 / 抛错拒绝）：15/15 通过（9 证明 + 6 反例，含 si-36 普通形）；其中 14 份 kind 形再加 `descent.qcheck.verify(..., qrep=False)` 14/14 通过，si-36 为普通形不要求 qcheck。无真矛盾。

## 2. 逐题交集与真实差异（PROVED 集合）

reference PROVED（9）：si-06、08、11、16、21、23、25、31、38——与 default、`off` 逐题相同。DISPROVED（6）：si-10、13、24、34、35、36——与 default 逐题相同（`off/ablation/on` 另有 si-09、20）。

| I 臂（qsearch） | PROVED | 与 reference 交集 | 仅本臂有 | 仅 reference 有 |
|---|---|---|---|---|
| default / off | 9 | 9 | 0 | 0 |
| ablation | 12 | 9 | si-02、29、37 | 0 |
| on | 19 | 9 | si-02、04、05、07、15、18、28、29、37、40 | 0 |

已定集合：reference 与 default 状态 40/40 相同，15 份已定证书中 14 份散列逐字节相同（同一量化路线），仅 si-36 形式不同（reference 为 phase5 普通 `rule/values` 反例、qsearch 为 kind 形 env 反例，同为 DISPROVED 且各自重放通过）。耗时：reference 总 7.010s，单题最大 1.971s（si-14，UNKNOWN，战术耗尽非进程超时；统计耗时 1.918s 未达 5s 预算）。

## 3. 哪些增解旧普通入口已有

- 基线 9 例 PROVED 已在 reference 中（同一证书），不构成任何入口间差异。
- discovery 的 10 例 PROVED 增益（直接 3 例 si-02、29、37 与组合 7 例 si-04、05、07、15、18、28、40）在 reference 中全部 UNKNOWN：**已覆盖 0 例**，不能记为旧普通入口已有增量，也不能反向削减 discovery 归因；归因细节（直接与联合分层）以第三轮评分为准。
- 两例旧反例增益 si-09、20（候选三臂相对主干）在 reference 中亦 UNKNOWN：统一入口同样只枚举首层绑定变量的旧反例口径未覆盖该多层 ∀ 前缀扩展。
- reference 路线构成：已定 15 例中 quantified 14 例、phase5 1 例（si-36）。reference 对全部 I 臂真实独有 PROVED 为 0 例、DISPROVED 为 0 例。

## 4. 保留建议（事实层）

1. **组合发现（on）相对 reference 为真实入口级增量**：+10 PROVED；其中 7 个联合题均由程序选用乘积中间事实，余下 3 项直证含 2 个直接平方组合和 1 个直接乘积（见第三轮报告第 4、7 节），不能概括为 10 例同属一个乘积签名。按任务指示默认模式切换另行审议，此处不主张直接切换。
2. **旧反例多层前缀扩展（候选三臂共有）相对 reference 亦为真实增量**：+2 DISPROVED，应与 discovery 分开记账、独立审议其保留。
3. **reference 普通路线无 I 独有能力**：其 15 例已定全部被主干 qsearch default 覆盖（14 例同证书）；在本集上保留它作为基线入口的价值在于统一入口身份本身，而非新增解题。

## 5. 局限

单次冻结运行，本次未重跑 reference 搜索、未择优、未开启其它题；定向诊断仅限已授权的候选增益项（临时目录），不构成 reference 正式复测。UNKNOWN 不构成证伪（reference 未解 25 题）。本比对只回答入口间真实交集与归因，不改变第三轮评分的正式结论。

证据：reference summary 与 15 份证书、主干 proofcheck/qcheck 新进程重放 15/15（kind 形 qcheck 14/14）、I 四组冻结 summary 与 `results/directions/trials/i/score.json`。未改代码与原始测量，未提交。

## 6. 审核勘误（Codex Astra 独立核对后更正）

第 4 节第 1 条原表述易读作“+10 均为同一乘积签名”，已更正为：7 个联合题均由程序选用乘积中间事实，余下 3 项直证含 2 个直接平方组合和 1 个直接乘积。对照数字不变。
