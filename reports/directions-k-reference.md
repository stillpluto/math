# K 普通统一入口参照交叉（reference/k 冻结结果独立核对）

结论：**冻结参照（主干统一入口）与主干 default 的已解集合在 K 上完全相同（PROVED 14 + DISPROVED 1）；11 组相对参照的可证实差集就是第四轮归因的增益/丢失集合，无额外官方成绩。** 增益按核心机制只计 3 类：联合见证合成（constructive_joint，2 题）、联合 env 矛盾（conflict_joint 线性 3 题 + 平方子类 2 题）、discovery 局部见证（2 题，另有 2 题丢失、净 0）。跨题不等于多机制：同属一类的多题只计一次机制证据。

机器可读：`results/directions/reference/k/comparison.json`（SHA256 `ae12be611032e4427712ddd312a07e07cfb9f89259a1028b7dc11ea4b1afbe83`；#139/#145 仅修正归因，差集与分数不变）。本报告不重跑正式测量；可复现诊断为显式参数版 `diagnose.py`（schema/2，无默认根/通配/覆盖），可移植命令见第四轮报告 §7。

## 1. 输入核验（先于交叉计算）

- `benchmarks/direction_reference.py` SHA256 = `884515c8440298c4aefc08b1a01829479145da75bc8c4fbb93d7f57a0182b7e1`，与冻结值一致；其 `code_snapshot` 依赖 `four_transfer.py` = `d3697f9c…4344`，与参照 summary 内记录一致。
- 参照 summary SHA256 = `3aaceef359196339a72024aafc7859412a45dcee0653b7b66e23b27d39529a52`，与任务给定值一致；题单散列 `b7e03eff…`、problems 散列 `140ad3c0…` 一致。
- 源绑定：参照目标为主干 `/Users/pluto/math` @ `8e7ebda59e489cab8f50604bdd6e88010f3e5e87`；111 个 `descent/**/*.py` 逐文件散列与合并散列在当前树上重算完全一致。参照入口为 `descent.unified.prove_unified(goal, 换行 given, domain, time_budget=5.0)`（库默认、无 lemma bank/提示，内部 qsearch 默认 qrep=False），每题新进程。
- 绑定：参照 records 的 32 题 goal/given/domain 与封存题单归一结果逐字段相等、顺序一致；15 份证书散列与 summary 记录全部一致。

## 2. 参照证书独立重放

15 份已解证书（14 `proved` + 1 `counterexample`，全部为 kind 形）逐份新进程重放：

- 主干 `descent.proofcheck.verify(goal, cert, given, domain)`：**15/15 通过**（成功以不抛错为准，返回 1）；
- kind 形恒加主干 `descent.qcheck.verify(..., qrep=False)`：**15/15 通过**。

与 `directions-k-fourth.md` 的 175 份目标树重放、14 份增益证书主干双核验器交叉一致：所有证书可由主干既有规则核验，无新核验规则引入。

## 3. 逐组与参照交叉（只报可证实差集）

| 组 | 相对参照增益（参照 UNKNOWN） | 相对参照丢失（组内 UNKNOWN） |
|---|---|---|
| default / off / ablation / conflict_off / conflict_ablation / conflict_base | ∅ | ∅ |
| on | sk-19, sk-22（PROVED） | sk-31 |
| local | sk-19, sk-22（PROVED） | sk-31 |
| discovery | sk-11, sk-25（PROVED） | sk-01, sk-31 |
| conflict_local | sk-04, sk-05, sk-06（DISPROVED） | ∅ |
| conflict_on | sk-04, sk-05, sk-06, sk-24, sk-30（DISPROVED） | ∅ |

任一并集不作单次运行成绩；constructive 增益（PROVED 侧）与 conflict 增益（DISPROVED 侧）分别列示、同为方向性结果不可相加冒充一次运行。

## 4. 扣除影响（同形 / 曾遇 / 旧工具替代 / 不确定 / 时间）

- 同形：K 与旧开发集 `benchmarks/dir_development.json`（22 题）、math-discovery 下 sealed 授权九集 `dir_sealed_{a,b,c,d,e,f,g,h,j}.json` 及 #139 另引 i 集（40 题），共十集的精确、alpha-改名与 constants-erased skeleton 三类签名比对，9 个增益案例均无命中；候选三树 tests/descent 中无 `sk-` 题号。故同形/曾遇扣除 **0**（未据此推断模板独立：匿名核对为 12 模板/6 家族）。
- 旧工具替代表达：9 个增益证书全部通过主干 qcheck+proofcheck（旧规则可表达、验证新意为 0）；正式上限内旧搜索路径对增益题均为 UNKNOWN。独立反事实诊断（k135 budget.log，非正式分数、本轮未加额重跑）显示：主干仅单独放宽 witness_budget=192（sk-19 第 100 候选）或 quantifier_budget=512（sk-22 第 55 候选/316 节点）即以完全相同见证闭合，反向单改另一上限均失败——区分“可验证≠原上限内可达≠旧工具不足”。唯一“池外但无差集”例：sk-20 joint 新见证 3+a/2，而旧池第 4 候选常数 2 已解，已剔除。
- 不确定性已消解/转移：构造增益 `in_pool=None` 仅为实现统计事实；反事实逐层复核已确定两例见证在旧原始池内（下标 6/0、4/0），严格池外发明=0（确定），机制与能力边界分开（见 §5）。discovery 机制确定（local_new 池外见证、compose 终局 0），丢失为共享预算内层开销（单因素隔离见第四轮报告 §4.2），不再笼统归因。
- 时间：增益冻结耗时均 ≤0.29s，丢失均为 witness_budget 耗尽（≤0.14s）而非超时；参照与各组同为 5s 预算，无一题触顶。以时间差解释增益的扣除为 **0**，以超时解释丢失亦为 0（实为候选预算）。

## 5. 机制分离（跨题 ≠ 多机制）

- 联合见证合成 1 类（机制）：sk-19、sk-22 同属“共享仿射见证 + 条件锥一次求解”（products 附加列未用）。能力边界另计：各层见证在旧原始池内（反事实确定），增益仅有界选择时机（排序+上限计费），非池外发明、非新闭合工具必要性。
- 联合 env 矛盾 1 类、2 子层：sk-04/05/06 线性阶段；sk-24/30 在同一 env 枚举下需本证书平方列（逐个删平方均拒；单条件带平方臂同 env 仍失败，故平方子类仍属联合子类）。均为原合取投影，单项删除可被上下文回退接受（12/12），不作数学必要性主张。
- 局部见证生成 1 类：sk-11、sk-25 为 discovery `local_new` 池外见证（根层/内层），仅局部臂独证；分类/compose 行动终局使用 0 次。丢失源于共享预算内层开销，与增益机制同树不同路径。
- 参照集结构局限（匿名独立核对）：K 为 12 细粒度模板 / 6 机制家族，显式全称/蕴含 10 题全真、假题 8 题全为纯存在式，`or` 1、`not` 0；按题计数不等于独立机制计数，本表以类计。

## 6. 签名证据（1 例：构造联合合成）

原题（sk-19，主干与参照均 UNKNOWN，`on`/`local` PROVED）：

- goal：`exists x,y: y-x=2 and x>=a and x<=a+2 and y<=a+4 and x<y and y>=3`
- given：`a>=2`、`a<=8`；domain：`integer`。

程序发现证据（`on` 证书 SHA256 `63fe4063c02fb0178a33a7d7309ede1964d74dbc93954fdd8619515b188be954`）：

- 见证由程序联立求出：x=a、y=a+2（多项式 `{'a':'1'}`、`{'':'2','a':'1'}`）；冻结统计 `constructive={mode:joint, evidence_kind:combination, facts_used:[ineq:0:>=, ineq:1:>=, offset], strict_sources:[offset], squares_used:0, attempts:1}`；同树 `off` 为 witness_budget UNKNOWN（第 7 外层试用前触顶）、`ablation` 4 次锥拒 UNKNOWN，`local`（products=False）同样 PROVED 且见证/事实完全相同。能力边界（反事实，`diagnosis.json`）：两层见证精确命中主干原始池下标 6/0，主干 `_joint_witnesses` 首分量不符、qjoint 元组 0；独立诊断仅放宽 witness_budget=192 后主干以完全相同见证闭合（第 100 候选，非正式分数）。
- 复现：原证书经目标树 qcheck、主干 qcheck、主干 proofcheck 新进程重放均通过；同参搜索复跑×2 PROVED；改名搜索 PROVED、改名证书重放通过。
- 实际签名依赖：将其 combination 原子第 1 项系数扰动（1/3→4/3，临时副本）后，目标树 qcheck 以“该组合没有推出目标原子”拒绝——系数被改即拒、原样通过（复现命令见 §7；冲突方向四类扰动分列见 `diagnosis.json`：改引用/改系数/删平方可拒，删单项可被上下文回退接受，不概括）。另一方向签名例 sk-24（joint+平方，证书 `4eb50f84…b4c3`）：env a=1、used_conditions=[1,2,4]、squares 2 个逐删均拒，单条件同 env 同池失败。

## 7. 命令、风险与交付

- 核验/重放：`python3 -B` 散列重算（本报告 §1）；`python3 -B /tmp/k128/replay_one.py /Users/pluto/math proofcheck|qcheck <cert>` 逐份新进程（原始结果 `/tmp/k128/replay_results.json`）；交叉集合由冻结 summary 与键离线计算，未重跑正式测量。#145 诊断须显式参数运行（`--trials-root/--main-tree/--constructive-tree/--conflict-tree/--discovery-tree/--dev-file/--sealed-file×N/--hash-file/--out`，无默认；完整命令见第四轮报告 §7，干净临时副本已验证，负例均拒绝）：反事实逐层池成员、冲突逐项扰动四类、原子缩放仅核状态保留、同形含 i 集；调用计数见 `diagnosis.json`。有界成功定义：冻结参数/预算/工具池内经独立重放核验的成功与差集。放宽上限、删 cut、单因素消融为独立审查外部观察（`diagnosis.json` external_observations），非包内复现、本轮未加额重跑。
- 风险/阻塞：无阻塞。参照与 default 在 K 上同集是经验结果，不外推为一般等同；池成员结论限反事实精确比较口径。
- 交付：本报告、`results/directions/reference/k/comparison.json`（含逐组差集、扣除明细、机制聚类与签名元数据），及 `results/directions/trials/k/diagnose.py`、`results/directions/trials/k/diagnosis.json`；未改代码、冻结测量或其它文件，未提交。
