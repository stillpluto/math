# 证明方向评测说明（公平对照测量器与开发集）

## 1. 固定主比较（预先固定，三组等条件）

每题同一 **5s 时间上限**、同一**引擎原有默认计数预算**（测量器不传
node/witness/exists/quantifier 整数预算，走库默认；仅当命令行显式指定
时才原样转发，且三组必须一致）。首轮每题**一次测量**，不按题加预算，
不取多次最好值。开发集只用于调试测量器与量级，**不作正式评分来源**。

| 组 | 目标树 | 模式 | directions 参数 | qrep |
|---|---|---|---|---|
| A 基线 | `main@bb901e245fb03c52ed1dd4b73ad8a2d57221bfae` | `--mode default` | 完全不传 | False（搜索与复核） |
| B 消融对照 | 冻结实现的工作树（`--worktree` 绝对路径） | `--mode off` | `directions=False` | False |
| C 实验 | 同一冻结实现的工作树 | `--mode on` | `directions=True` | False |

组间仅允许目标树与 mode 不同；题单文件、测量器代码、每题预算必须一致
（见第 2 节散列核对）。汇报每组：**净新增**（仅基线 UNKNOWN→该组经
独立重验解出；基线错误/缺测→解出记 `recovered_from_bad_baseline`，
不算新增）、丢失（基线解出→该组未解出）、错误（VERIFY_FAILED/
ERROR/TIMEOUT 与错误结论，单列不计解出）、UNKNOWN、逐题耗时与总
耗时、证书（相对路径/kind/sha256 及独立复验结果）。

**cut 口径（#6 修正）**：证书中的 cut 只记为“出现”
（`cut_appearances`，含精确路径），出现不等于被后续使用。仅在原证书
独立重放成功后逐个干预探针（`cut_probe`）：在精确路径把公式与左证
换成封闭恒真 `0=0`+identity（`then` 不动、gamma 长度由替换保持），
再以独立子进程 `qcheck.verify(qrep=False)` 重验——仍通过只说明
“不是必要步骤”，被拒绝仅标 `rejected_sensitive_to_replacement`
（对替换敏感），不作数学必要性结论；超时/错误/坏输入/坏输出单列，
未核验的证书根本不探针。敏感性也不等同“新发现”：净新增归因另须
禁组合消融下存活、非平凡、归一化与独立人工检查；`stats.directions`
（无则 `[]`）仅作引擎自报，单独报告不混算。

另行消融（接口已定，本轮未跑）：同一批局部动作（`directions=True`）
但传 `directions_compose=False` 关掉中间命题组合，见 `--mode ablation`
与单一接缝 `prove_kwargs()`。第二实验可复用同一测量器：最小选项
`--component splits` 仅在该接缝映射 `order_splits=False/True` 与
`order_splits=True+split_guidance=False`（禁止自由透传其他参数）；
本轮仅开发集 stub 验证映射，未对任何封存题运行。

## 2. 盲法协议（封存集）

搜索前先对照：题单文件 sha256（`--expect-input-sha256`，不符则不跑
任何搜索、退出 2）与代码散列（汇总 `code` 中测量器与 four_transfer
散列、目标树 `descent_snapshot.combined_sha256`——覆盖目标树全部
`descent/**/*.py` 含未跟踪新文件——及目标 HEAD）。测量中途每题前
复算上述散列，漂移即记 CODE_DRIFT 并中止后续搜索（退出 2），实际
防止中途代码漂移。搜索结果（summary.json 与全部证书）
冻结后，才可在独立进程中加载独立答案键评分；测量器输入区永不读取
答案键、预期或 case_id，入搜索的唯一数学输入为
`goal/given/domain` + 公共预算（mode/时间/可选整数预算）。
本轮开发集为独立自拟，未复制任何既有或封存题面作为其来源，
且未以封存题做任何测量。

## 3. 开发集（运行前冻结，仅调试）

- 路径：`benchmarks/dir_development.json`，22 题；
  文件 sha256 = `01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9`
  （生成并用 `descent.qformula` 的 `compile_context/parse_formula/
  parse_given/check_domain/prepare` 全量校验通过后算得；该值在首次
  实测前已写入回归测试的冻结常量并作为 `--expect-input-sha256`
  传入核对，summary 的 `sealed_input_sha256` 与实测一致）。
  **时序标注（据实）**：该 hash 未在首次实测前单独向 lead/看板
  公布，首次向 lead 披露在实测之后；故第 5 节首轮只标为
  **非盲开发测量**（hash 事前本地冻结、事前未对外公布），不作
  盲测结论。后续正式盲测必须在搜索前先公布/登记 hash 与代码散列。
- 归一题面 sha256 = `9c68d38377c89c28f6e8933b21cc1fe792d2d25dc63d68bed99e91d711f5fa80`。
- 每题仅四字段 `case_id/goal/domain/given`；不写答案或中间提示；
  不含四平方或任何专有数学结构，仅初等多项式等式/序/量词命题。
- 覆盖：等式代换与多步等式、序链与严格序、存在见证（线性/二次/双见证/
  整除见证）、多前提、矛盾前提（空真）、乘积序、平方恒等不等式；
  域含 integer/natural/positive/real；真、假与未知难度兼有。

预期单独记录于下表（运行前按初等推理定性；本表不在搜索输入内，
测量器从不读取本报告）：

| case | 预期（运行前） | 难度标注 | 首轮默认组结果 |
|---|---|---|---|
| dev-01 | 真 | 易 | PROVED |
| dev-02 | 真 | 易（多前提序链） | PROVED |
| dev-03 | 真 | 易 | PROVED |
| dev-04 | 真 | 易 | PROVED |
| dev-05 | 真 | 易（见证） | PROVED |
| dev-06 | 真 | 易（见证） | PROVED |
| dev-07 | 真 | 易（多步等式） | PROVED |
| dev-08 | 真 | 未知难度（乘积序） | UNKNOWN |
| dev-09 | 真 | 未知难度（乘积序） | UNKNOWN |
| dev-10 | 真 | 未知难度（平方恒等） | UNKNOWN |
| dev-11 | 假 | 易（整数反例） | DISPROVED |
| dev-12 | 假 | 易 | DISPROVED |
| dev-13 | 假 | 易 | DISPROVED |
| dev-14 | 真 | 中（整除见证） | PROVED |
| dev-15 | 真 | 未知难度（双见证） | UNKNOWN |
| dev-16 | 真 | 中（多项式等式组合） | PROVED |
| dev-17 | 真 | 易（空真） | PROVED |
| dev-18 | 真 | 易（natural 域） | PROVED |
| dev-19 | 真 | 易（positive 域） | PROVED |
| dev-20 | 假 | 易（实数无见证） | DISPROVED |
| dev-21 | 真 | 易（链式见证） | PROVED |
| dev-22 | 假 | 易（缺非负前提） | DISPROVED |

## 4. 测量器

`benchmarks/direction_benchmark.py`（轻量通用，复用
`benchmarks/four_transfer.py` 的题单归一/哈希与分类辅助，主进程按
路径加载；旧文件未改；工作线程仅用标准库 + 目标树 `descent`）。
每题新搜索子进程自备隔离环境（`PYTHONPATH` 仅指定目标树、清除父
`PYTHONPATH` 与旧目标变量、`PYTHONHASHSEED=0`、不用 `-I`），严格
使用传入 `--worktree`，并核验全部已加载 `descent`/`descent.*`
源自该树、未载入 `qrep_experiment`；独立 verify 子进程另断言未
载入搜索模块。声称解出时证书落盘，由独立新子进程以目标树
`qcheck.verify(goal, cert, given, domain, qrep=False)` 重放并核对
claimed/kind 配对与原题绑定。失败/损坏/拒绝/超时单列
（VERIFY_FAILED/ERROR/REJECTED/TIMEOUT/INVALID_CASE），不当作解出。
逐题记录 `wall_s`（搜索子进程墙钟）与 `stats_time_s`；5s 为求解
时限，墙钟超限界或引擎自报时间超限记 TIMEOUT/overtime，进程宽限
只回收挂起不产生求解收益。每证至多探针 5 个 cut，超出显式
`truncated=true`；`stats` 各分量深字段（含
agenda/separation/discovery/constructive/conflict/logic/vanish，已有
directions/abstractions/splits/synthesis；portfolio 共享
`stats.discovery`，不另造 `stats.portfolio`）
以同口径深精简保留 `used_in_final.fact.poly`、
`abstractions.used_list/U/F` 等关键字段（见第 7–14 节；本节为
当前 v9 口径，此前各节为历史口径）。
支持参数：`--cases --expect-input-sha256`（空串拒绝）
`--worktree（绝对路径）--out（新建/空目录）--time-budget
--mode default|on|off|ablation|local|purefixed|basis|no_project|no_conflict|no_logic|no_conflict_joint|no_conflict_squares --component directions|splits|abstractions|choice|synthesis|agenda|separation|discovery|constructive|conflict|logic|vanish|portfolio`
（`local` 仅 choice/synthesis/agenda/constructive/conflict/logic/vanish、
`purefixed` 仅 agenda/conflict、`basis` 仅 vanish、负消融 `no_*` 仅
portfolio；separation/discovery 仅 default/off/ablation/on，见第 14 节）
及单独可选的通用整数预算 `--node-budget --witness-budget
--exists-budget --quantifier-budget`。

回归测试：`tests/test_direction_benchmark.py`，82 项通过
（上述接口/映射含各旧分量与 vanish、portfolio（含五个负消融
精确 `discovery_omit` 字符串）的 stub 转发、basis/no_*/local/
purefixed 非法组合与自由透传拒绝、入口拒绝守卫、深层各分量
精简与主入口登记、qrep=False、整数预算；
隔离：父环境旧目标变量与 PYTHONPATH 不得劫持、树外已加载模块与
`qrep_experiment` 被拒、verify 未载入搜索、答案元数据被拒；
散列空串拒绝、失配与代码漂移在下题及最后一题后均中止；
超限返回记 TIMEOUT/overtime；cut 被用/未用/嵌套/伪造与截断；
真实小题重放与伪造绑定/树/kind 被拒；`diff_records` 集合不一致、
重复、题面变更均拒绝且截断透传、净新增仅 UNKNOWN→解出；
深层 directions 精简；开发集冻结校验）。
命令：`python3 -B -m unittest tests.test_direction_benchmark`。

## 5. 最终冻结基线（组 A 新版本：main 默认行为，仅此组已跑；非盲开发测量，见第 3 节时序标注）

命令：

```
python3 -B -m benchmarks.direction_benchmark \
  --cases benchmarks/dir_development.json \
  --expect-input-sha256 01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9 \
  --worktree /Users/pluto/math-dirbench \
  --out results/directions/development/default-5s \
  --time-budget 5 --mode default
```

结果目录：`results/directions/development/default-5s/`
（`summary.json` + `certs/default/*.proof.json`，共 18 张证书）。
退出码 0。总耗时 3.634s（逐题墙钟约 0.07–0.31s，求解时限 5s）。
计数：**PROVED 13、DISPROVED 5、UNKNOWN 4**；ERROR/TIMEOUT/
VERIFY_FAILED/REJECTED/INVALID_CASE/CODE_DRIFT 均为 0。
与运行前预期逐题一致（17 真题中 13 证、4 未知；5 假题全反驳），
无错误结论。UNKNOWN 分型：dev-08/09/10 快速返回 unknown（能力
不足，非预算耗尽）；dev-15 达 witness_budget=96、nodes=198。
当前引擎无 `stats.directions` 字段，逐题 directions 记 `[]`。
cut 口径：18 张解出证书中仅 dev-14 有 1 个 cut“出现”且未截断
（`truncated=false`），替换探针为
`rejected_sensitive_to_replacement`（仅标敏感，不作必要性/新发现
结论）；其余解出证书无 cut 出现。目标树 HEAD
`bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`；目标树全部
`descent/**/*.py` 合并散列
`7b24aac7bf100b317693681320ad267c89b8e8f6e3a3c822fde00076c56b9b12`
（111 文件，逐文件见 summary `target.descent_snapshot`），测量器
代码散列 `b2a490a032c409a2df587f692b52822dbb5a131ed7d35da7582188230fbeea0e`
（与终版 summary `code.benchmark_sha256` 一致，冻结后未再改代码）、
four_transfer 散列
`d3697f9cbf37a0d736a626f319098ad283e3a46f1161ad30823efdfb37314344`。
相对上一版开发运行（保留于系统临时目录
`/private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirbench-v2-default-5s`，
可追踪、未删；更早原测量另在同目录 `dirbench-original-default-5s-v1`）：
逐题状态**零差异**（同为 13/5/4），差异仅测量器版本记录口径与耗时
噪声。暂存汇总不含本机临时路径为唯一重放方式：上列命令自含仓库根
相对 `benchmarks/` 与 `results/` 路径，可直接复制复跑
（`--worktree` 绝对路径按本机目标树替换）。

## 6. 未跑项与风险

- 组 B/C（off/on）与 ablation 消融**未跑、未虚报**：main 引擎
  `qsearch.prove` 尚无 `directions` 参数（已核签名），实验引擎集成
  后以同一开发集、同一命令仅换 `--worktree/--mode` 补跑；届时按
  第 1 节口径报告新增/丢失/错误/UNKNOWN/耗时/证书与增益归因。
- cut 探针只覆盖 `cut` 节点（每证至多 5 个）：其“敏感”可能源于
  位置/语法绑定（如后续按下标引用该公式），只标对替换敏感，不作
  数学必要性；若后续中间命题经其他规则（如余数事实、递降引理）
  引入，归因需另行设计干预，不得仅凭出现、`stats.directions`
  或敏感性宣称增益。
- 进程超时含 15s 宽限仅用于回收挂起子进程；求解时限判定见第 4 节
  （墙钟超 `time_budget+2s` 或自报时间超限即 overtime），三组必须
  一致。`--component splits` 的真实引擎参数尚未集成，本轮仅 stub
  验证映射，未在真实引擎上运行。
- 开发集样本小且经调试，只作管线与量级验证，不作泛化结论。

## 7. 本版 v2 薄扩展：`--component abstractions`（旧 v1 成果仍按旧版计）

版本与散列对照（防混淆）：任务口径称上游冻结版为 **v1**、本扩展版为
**v2**；v1 测量器内置 schema 字符串为 `direction-benchmark/2`，本版
已递增为 `direction-benchmark/3`，使新旧 summary 可区分。本节只在
v1 冻结文件上加 abstractions 受控选项，不改受测引擎与 roles/旧模式。

| 文件 | v1 冻结源散列 | 本版散列 |
|---|---|---|
| `benchmarks/direction_benchmark.py` | `b2a490a032c409a2df587f692b52822dbb5a131ed7d35da7582188230fbeea0e` | `30504fb00f59c65dfe80ced50d01a7cd9b6a8e6730a7615cdc0872fb19f498db` |
| `tests/test_direction_benchmark.py` | `f4ac1b59b8bf530eecf7ad34eea76e7b8d88f3a2ee38791947644c28cbdfa814` | `056bce3194238804cc29f9260744a9df082b68332b9a0d45dd0db44da01a6e71` |
| `benchmarks/dir_development.json` | `01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9` | 同左（拷贝后逐字不动） |
| `benchmarks/four_transfer.py` | `d3697f9cbf37a0d736a626f319098ad283e3a46f1161ad30823efdfb37314344` | 同左（两树一致，未改） |

上游源 `reports/direction-evaluation.md` 散列为
`65ba41805b041951a17d8ea344e632ded1efb847c09b15f0e31c6ce2f2bb0cdd`；
本文件在该拷贝上追加本节，故不再与源逐字一致（自引用散列不记）。
**v1 初始成果仍按旧版算**：第 5 节 13 PROVED / 5 DISPROVED / 4 UNKNOWN
系在 v1 测量器（`b2a490a0…`）下取得，不追溯改名、不与下文 v2 复跑合并计数。

新映射（`--component abstractions`，全部经同一接缝，禁止自由透传）：

| mode | 传入 `descent.qsearch.prove` 的实验参数 |
|---|---|
| `default` | 完全不传 `abstractions`，也不传 `abstraction_guidance` |
| `off` | `abstractions=False` |
| `on` | `abstractions=True` |
| `ablation` | `abstractions=True, abstraction_guidance=False` |

所有组 `qrep=False`（搜索与独立复核均然），时间预算与可选整数预算
口径不变（本轮未传整数预算，走库默认）。实现上 `prove_kwargs()` 现
统一由 `component_param_of(mode, component)` 单一映射派生（布尔简写
以分量名为参数名、字典原样并入），directions/splits 的返回形状与
旧行为不变，汇总 `preregistration` 新增 `abstractions_param`（非
abstractions 分量为 `None`，`directions_param` 语义不变）；
`_validate_control` 允许键集合不变，未知分量、自由键（如在 control
中塞 `abstractions`）一律拒绝。证据字段：`_compact_stats` 的深精简
（8 层、字典≤32/列表≤20/字符串≤500，截断口径不变）现同口径适用于
`stats.directions`、`stats.abstractions`（含 `used_list` 与其中
`U`/`F` 深层字段）与 `stats.splits`；工作线程输出与逐题记录同步
携带 `abstractions`/`splits`，`diff_records` 行新增
`final_abstractions`/`final_splits`。跨进程校验、散列/漂移中止、
截断、cut 探针与拒绝标准均未改。

验证（本轮据实）：

- 定向 stub 新增 4 项（映射单一来源全分量×全模式一致性、worker
  转发四模式且不泄漏其它分量参数、深层 abstractions/splits 精简
  与列表截断、主入口 preregistration 登记）并入全量回归：
  `python3 -B -m unittest tests.test_direction_benchmark` 共
  **42 项通过**（含 v1 既有 directions/splits、隔离、漂移、cut 与
  真实小题重放用例，旧模式行为零回归）。
- 开发集默认组等价复跑（只读目标树 `/Users/pluto/math`，
  `main@bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`；输出仅系统临时
  目录 `/private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v2-default-5s`）：

  ```
  python3 -B -m benchmarks.direction_benchmark \
    --cases benchmarks/dir_development.json \
    --expect-input-sha256 01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9 \
    --worktree /Users/pluto/math \
    --out /private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v2-default-5s \
    --time-budget 5 --mode default
  ```

  退出码 0；计数 **PROVED 13、DISPROVED 5、UNKNOWN 4**，与第 5 节
  v1 逐题状态**零差异**；`problems` 为空，18 张证书，dev-14 仍为
  1 个 cut 出现、未截断、探针仅标对替换敏感（口径同第 1/5 节，
  不作必要性结论）；总耗时 3.241s（耗时为噪声项）。summary 内
  `code.benchmark_sha256=30504fb0…`、`four_transfer_sha256=d3697f9c…`、
  目标 `descent_snapshot.combined_sha256=7b24aac7…`（111 文件，与
  第 5 节一致）。此次复跑仅验证 v2 默认行为与 v1 等价，非新的
  正式评分来源，也不替代 v1 成果归属。
- 未跑项（不虚报）：真实引擎上的 abstractions `off/on/ablation`
  本轮**未运行**，仅 stub 验证映射；下一阶段须先冻结实验引擎
  工作树/散列，再以同一题单、同一预算仅换
  `--worktree/--mode/--component abstractions` 补跑并按第 1 节口径
  报告（`default` 组仍不传新参数）。

## 8. 正式 v3：choice/synthesis 与 `--mode local`（v2/v1 已验收版可逆恢复）

版本对应（任务口径 v1/v2/v3，内置 schema 依次递增以免 summary 混淆）：

| 版本 | 内置 schema | `benchmarks/direction_benchmark.py` sha256 |
|---|---|---|
| v1（上游冻结版） | `direction-benchmark/2` | `b2a490a032c409a2df587f692b52822dbb5a131ed7d35da7582188230fbeea0e` |
| v2（第 7 节） | `direction-benchmark/3` | `30504fb00f59c65dfe80ced50d01a7cd9b6a8e6730a7615cdc0872fb19f498db` |
| v3（本节，冻结） | `direction-benchmark/4` | `b70f25de0eea7e58c683ddf4727c2d616dbd65d8bd908823f5303f88b6d32cee` |

本版 `tests/test_direction_benchmark.py` sha256 =
`f38147c68df5f5990b00c357a44193d6080803ae98e7d9c80f278814f019700c`；
`benchmarks/dir_development.json` 仍为
`01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9`
（逐字未动），`benchmarks/four_transfer.py` 仍为
`d3697f9cbf37a0d736a626f319098ad283e3a46f1161ad30823efdfb37314344`。
v3 只做预注册模式的明确映射扩展：不允许自定义引擎选项，不改
标准预算、重放、跨进程校验与旧组件行为。既有
directions/splits/abstractions 全部旧映射与返回形状不变
（布尔简写/字典），现由单一映射表 `_COMPONENT_PARAMS` 统一查表，
`prove_kwargs()` 与汇总记录共用；`qrep=False` 不变。

新组件映射（`default` 都是完全不传任何实验参数）：

| 组件 | off | local | ablation | on |
|---|---|---|---|---|
| `choice` | `order_splits=False` | `order_splits=True, split_compose=False` | `order_splits=True, split_guidance=False` | `order_splits=True` |
| `synthesis` | `abstractions=False` | `abstractions=True, synthesis=False` | `abstractions=True, synthesis=True, abstraction_guidance=False` | `abstractions=True, synthesis=True` |

`--mode local` 仅 choice/synthesis 支持；directions/splits/
abstractions 配 local 在命令行（`ap.error`，退出 2、不建输出、
不搜索）、`_validate_control`（worker 子进程）与
`component_param_of/prove_kwargs` 三处一致拒绝；未知 mode/
component 与经 control 自由透传引擎参数（白名单键集合不变）
同样拒绝。汇总 `preregistration` 新增 `choice_param`/
`synthesis_param`（非对应分量为 `None`，旧字段语义不变）。
证据深字段：`stats.synthesis` 与已有的
directions/abstractions/splits 同口径深精简（8 层，截断上限
不变），worker 输出、逐题记录与 `diff_records` 行同步携带
`synthesis`/`final_synthesis`。

可逆恢复（仅测量器源、无题面/绝对临时路径/用户信息，不保存
完整旧源）：`results/directions/repro/` 下两份 patch，均以
v3 为起点（文件头含 `from_sha256`/`to_sha256`/`target`）：

| 文件 | 方向 | patch sha256 |
|---|---|---|
| `results/directions/repro/v3-to-v2.patch` | v3 → v2（`30504fb0…`） | `12d5c0fadaadfc68ffc9af9c4128cecf7d043cc44a8d5dd3eef1ec35010ff8aa` |
| `results/directions/repro/v3-to-v1.patch` | v3 → v1（`b2a490a0…`） | `ce13630e7a45cf9539c59d3961fe7cf2c849040c2b26c946c0b542e9351b8f04` |

实测可复制命令（在仓库根目录执行；临时副本留系统临时区）：

```
TMP=$(mktemp -d)
mkdir -p "$TMP/rv2/benchmarks" "$TMP/rv1/benchmarks"
cp benchmarks/direction_benchmark.py "$TMP/rv2/benchmarks/direction_benchmark.py"
cp benchmarks/direction_benchmark.py "$TMP/rv1/benchmarks/direction_benchmark.py"
patch -p1 -d "$TMP/rv2" < results/directions/repro/v3-to-v2.patch
patch -p1 -d "$TMP/rv1" < results/directions/repro/v3-to-v1.patch
shasum -a 256 "$TMP/rv2/benchmarks/direction_benchmark.py" \
              "$TMP/rv1/benchmarks/direction_benchmark.py"
```

本轮已在系统临时副本实际还原并核对：rv2 散列 =
`30504fb00f59c65dfe80ced50d01a7cd9b6a8e6730a7615cdc0872fb19f498db`、
rv1 散列 = `b2a490a032c409a2df587f692b52822dbb5a131ed7d35da7582188230fbeea0e`，
且与只读留存的 v2 副本（及上游冻结 v1 源）逐字节 `cmp` 一致；
两 patch 为零行上下文（`-U0`）格式，各 150/202 行，纯空白行
与行尾空白均为 0、无绝对路径（第 32 号格式修正后复验两轮）。

验证（v3 前后仅开发夹具，不跑新题、不碰封存资料）：

- 新增定向 stub/拒绝/登记测试 6 项（choice/synthesis 显式映射、
  local 非法组合与自由透传污染拒绝、worker 四模式转发、深层
  synthesis 精简、choice/synthesis 主入口登记、主入口拒绝旧
  组件 local）并入全量回归：
  `python3 -B -m unittest tests.test_direction_benchmark` 共
  **48 项通过**（含全部 v1/v2 旧兼容用例）。
- 开发集默认组复跑（目标树为本树绝对路径
  `/Users/pluto/math-dirjudge`，其 `descent` 快照与第 5/7 节
  main@bb901e2 一致；输出仅系统临时目录
  `/private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v3-default-5s`）：

  ```
  python3 -B -m benchmarks.direction_benchmark \
    --cases benchmarks/dir_development.json \
    --expect-input-sha256 01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9 \
    --worktree /Users/pluto/math-dirjudge \
    --out /private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v3-default-5s \
    --time-budget 5 --mode default
  ```

  退出码 0；计数 **PROVED 13、DISPROVED 5、UNKNOWN 4**，与
  v1/v2 逐题状态零差异，`problems` 为空、18 张证书；总耗时
  3.555s（噪声项）；summary `schema=direction-benchmark/4`、
  `code.benchmark_sha256=b70f25de…`、
  `four_transfer_sha256=d3697f9c…`、目标合并散列
  `7b24aac7…`（111 文件，与此前一致）。此复跑只验证 v3 默认
  行为与旧版等价，非正式评分，不改变 v1/v2 成果归属。
- 未跑项：真实引擎上的 choice/synthesis 各模式本轮**未运行**
  （仅 stub 映射验证）；后续须先冻结实验引擎再补跑。此后
  v3 冻结：再改测量器将使上表散列与两 patch 失效，须重新
  生成并复验。

## 9. v4：`--component agenda` 六组映射（自 v3 最小增量，v4→v3 可逆）

版本对应（任务口径 v1–v4，内置 schema 依次递增）：

| 版本 | 内置 schema | `benchmarks/direction_benchmark.py` sha256 |
|---|---|---|
| v1 | `direction-benchmark/2` | `b2a490a032c409a2df587f692b52822dbb5a131ed7d35da7582188230fbeea0e` |
| v2 | `direction-benchmark/3` | `30504fb00f59c65dfe80ced50d01a7cd9b6a8e6730a7615cdc0872fb19f498db` |
| v3 | `direction-benchmark/4` | `b70f25de0eea7e58c683ddf4727c2d616dbd65d8bd908823f5303f88b6d32cee` |
| v4（本节，冻结） | `direction-benchmark/5` | `9e45387cdffe6f179c387db818521b71575885098e69eb77103cd4a3b3c9b0f1` |

本版 `tests/test_direction_benchmark.py` sha256 =
`b226f211f2ec5e5f78d8fb114e506f4f7a434588604d6f5a5a88f59079cdec9f`；
开发集与 four_transfer 散列不变（`01c53019…`/`d3697f9c…`）。
v4 在原 `_COMPONENT_PARAMS` 映射表上最小增量加入 agenda 一行，
其余组件映射、预算、独立重放与真实受测代码散列口径不变，
`qrep=False` 不变。agenda 六组：

| mode | 传入实验参数 |
|---|---|
| `default` | 完全不传（不传 `agenda`/`agenda_feedback`/`agenda_wamgm`） |
| `off` | `agenda=False` |
| `purefixed` | `agenda=True, agenda_feedback=False, agenda_wamgm=False` |
| `local` | `agenda=True, agenda_feedback=True, agenda_wamgm=False` |
| `ablation` | `agenda=True, agenda_feedback=False, agenda_wamgm=True` |
| `on` | `agenda=True, agenda_feedback=True, agenda_wamgm=True` |

模式资格：`purefixed` 仅 agenda 支持，其余五组件在命令行、
`_validate_control` 与 `component_param_of/prove_kwargs` 三处
一致拒绝（命令行退出 2、不建输出、不搜索）；`local` 支持集
由 choice/synthesis 扩为 choice/synthesis/agenda，原三旧组件
配 local/purefixed 均拒绝；未知 mode/component 与经 control
自由透传 agenda 参数（白名单键不变）拒绝。汇总新增
`agenda_param`（非 agenda 为 `None`）。深字段：
`stats.agenda` 与已有四类同口径深精简，worker 输出、逐题
记录与 `diff_records` 行同步 `agenda`/`final_agenda`。

可逆 patch（仅测量器源，`-U0` 零上下文，无纯空白行/行尾空白/
绝对临时路径；旧 v3→v1/v2 两 patch 未改动）：

| 文件 | 方向 | patch sha256 |
|---|---|---|
| `results/directions/repro/v4-to-v3.patch` | v4 → v3（`b70f25de…`） | `39c28429b04eb98d047fc6e0320ec44aa68dcdf9d6f2bb7d276613cc401b1b01` |

实测可复制命令（仓库根目录执行，临时副本留系统临时区）：

```
TMP=$(mktemp -d)
mkdir -p "$TMP/rv3/benchmarks"
cp benchmarks/direction_benchmark.py "$TMP/rv3/benchmarks/direction_benchmark.py"
patch -p1 -d "$TMP/rv3" < results/directions/repro/v4-to-v3.patch
shasum -a 256 "$TMP/rv3/benchmarks/direction_benchmark.py"
```

本轮已在系统临时副本还原并核对（两轮）：rv3 散列 =
`b70f25de0eea7e58c683ddf4727c2d616dbd65d8bd908823f5303f88b6d32cee`，
与只读留存的 v3 原件逐字节 `cmp` 一致；patch 共 96 行。

验证（仅原开发夹具与单元测试，不跑新题、不碰封存/实测资料）：

- 新增定向测试 6 项（agenda 六组显式映射、purefixed 非法组合
  与自由透传污染拒绝、worker 转发六组、深层 agenda 精简、
  主入口 agenda 登记、主入口拒绝其余组件 purefixed）并入
  全量回归：`python3 -B -m unittest tests.test_direction_benchmark`
  共 **54 项通过**（含全部 v1–v3 旧兼容用例）。
- 开发集默认组复跑（`--worktree /Users/pluto/math-dirjudge`
  绝对路径；输出仅系统临时目录
  `/private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v4-default-5s`）：

  ```
  python3 -B -m benchmarks.direction_benchmark \
    --cases benchmarks/dir_development.json \
    --expect-input-sha256 01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9 \
    --worktree /Users/pluto/math-dirjudge \
    --out /private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v4-default-5s \
    --time-budget 5 --mode default
  ```

  退出码 0；计数 **PROVED 13、DISPROVED 5、UNKNOWN 4**，与
  v1–v3 逐题零差异，`problems` 为空、18 张证书；总耗时
  3.772s（噪声项）；summary `schema=direction-benchmark/5`、
  `code.benchmark_sha256=9e45387c…`、目标合并散列
  `7b24aac7…`（111 文件，与此前一致）。仅验证默认行为等价，
  非正式评分。真实引擎 agenda 各模式本轮未运行（仅 stub）；
  v4 冻结，再改测量器须重生成 v4→v3 patch 并复验。

## 10. v5：separation/discovery 四模式与入口拒绝守卫（v5→v4 可逆）

版本对应（内置 schema 递增）：v1 `/2` `b2a490a0…`、v2 `/3`
`30504fb0…`、v3 `/4` `b70f25de…`、v4 `/5`
`9e45387cdffe6f179c387db818521b71575885098e69eb77103cd4a3b3c9b0f1`、
v5 `/6` `40d305dd5d4cafa2942354cf93854535f4951c205ba75fcde8d314d6b4a46c0e`
（本节冻结）。测试文件 sha256 =
`1fc37057c8b106d959e4f004f33ae747ce471a536d5bac478810b4ecc3a75754`；
开发集/four_transfer 散列不变。两新组件仅
`default/off/ablation/on`，复用原 `_COMPONENT_PARAMS` 统一分派，
不另设专用函数（深字段经 `_DEEP_STATS_KEYS` +
`_extract_deep_stats` 通用提取）；`qrep=False`、统一预算、独立
原题重放与真实源码快照口径不变：

| 组件 | default | off | ablation | on |
|---|---|---|---|---|
| `separation` | 不传 | `separation=False` | `separation=True, separation_feedback=False` | `separation=True, separation_feedback=True` |
| `discovery` | 不传 | `discovery=False` | `discovery=True, discovery_compose=False` | `discovery=True, discovery_compose=True` |

两组件配 `local`/`purefixed` 一律拒绝（命令行 `_validate_control`
`component_param_of/prove_kwargs` 三处一致；支持集不变：
local 仅 choice/synthesis/agenda，purefixed 仅 agenda）。
`stats.separation`/`stats.discovery` 与旧深字段同口径保留
（8 层、截断不变），worker/逐题记录/`diff_records` 同步
`separation`/`discovery`、`final_separation`/`final_discovery`，
汇总新增 `separation_param`/`discovery_param`。

测量质量守卫（`classify_worker_result` 唯一接缝）：合法记录的
`qsearch.prove` 返回 unknown 且 `stats.reason` 明确以全角
`拒绝：` 开头时，该条规范为 `ERROR` + `entry_rejected:<reason>`
单列于 summary `problems`、本批退出 2（入口/输入错误），而非
普通 `UNKNOWN`。范围据实：底层 four_transfer 对广义
`拒绝*` 已判 `REJECTED`（仍呈现问题）——本守卫只收敛精确
全角前缀一类为 ERROR，其余 `拒绝*` 保持 `REJECTED`；普通原因、
空/缺失/非字符串 reason、前缀不在开头等保持 `UNKNOWN`，
proved/disproved 与非法条目分类不变。历史正常组无此精确
拒绝未知结果，故语义不变（下方开发集默认复跑零差异佐证）。

可逆 patch（仅测量器源，`-U0` 97 行，无纯空白/行尾空白/绝对
路径；旧 patch 未改动，散列仍为 v4→v3 `39c28429…`、v3→v2
`12d5c0fa…`、v3→v1 `ce13630e…`）：

| 文件 | 方向 | patch sha256 |
|---|---|---|
| `results/directions/repro/v5-to-v4.patch` | v5 → v4（`9e45387c…`） | `1500b000d5b20c682920aa5532970970ec6ccc5a2749e84da6bffb02ea6918b8` |

实测可复制命令（仓库根目录，临时副本留系统临时区）：

```
TMP=$(mktemp -d)
mkdir -p "$TMP/rv4/benchmarks"
cp benchmarks/direction_benchmark.py "$TMP/rv4/benchmarks/direction_benchmark.py"
patch -p1 -d "$TMP/rv4" < results/directions/repro/v5-to-v4.patch
shasum -a 256 "$TMP/rv4/benchmarks/direction_benchmark.py"
```

本轮两轮临时副本还原均得
`9e45387cdffe6f179c387db818521b71575885098e69eb77103cd4a3b3c9b0f1`
并与只读留存 v4 原件逐字节 `cmp` 一致。

验证（仅本树原开发夹具与单测，不执行任何测评组、不读结果/键）：

- 新增 8 项测试（两组件显式映射、special modes 与自由透传拒绝、
  worker 转发四模式、深字段精简、守卫分类矩阵、守卫逐题+主入口
  批次呈现 stub、两组件主入口登记、主入口拒绝 special modes）
  并入全量：`python3 -B -m unittest tests.test_direction_benchmark`
  共 **62 项通过**（含 v1–v4 全部旧兼容用例）。
- 开发集默认组复跑（`--worktree /Users/pluto/math-dirjudge`；
  输出仅系统临时目录
  `/private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v5-default-5s`）：

  ```
  python3 -B -m benchmarks.direction_benchmark \
    --cases benchmarks/dir_development.json \
    --expect-input-sha256 01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9 \
    --worktree /Users/pluto/math-dirjudge \
    --out /private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v5-default-5s \
    --time-budget 5 --mode default
  ```

  退出码 0；计数 **PROVED 13、DISPROVED 5、UNKNOWN 4**，与
  v1–v4 逐题零差异（守卫对历史正常组未触发、语义不变），
  `problems` 为空、18 张证书；总耗时 3.706s（噪声项）；
  summary `schema=direction-benchmark/6`、
  `code.benchmark_sha256=40d305dd…`、目标合并散列
  `7b24aac7…`（111 文件）。仅验证默认等价，非正式评分；
  真实引擎两新组件各模式本轮未运行（仅 stub）。v5 冻结，
  再改须重生成 v5→v4 patch 并复验。

## 11. v6：constructive/conflict 五模式（v6→v5 可逆）

版本对应（内置 schema 递增）：v1 `/2` `b2a490a0…`、v2 `/3`
`30504fb0…`、v3 `/4` `b70f25de…`、v4 `/5` `9e45387c…`、v5 `/6`
`40d305dd5d4cafa2942354cf93854535f4951c205ba75fcde8d314d6b4a46c0e`、
v6 `/7` `9ce335e5c8def0cd3bdb277babcf1b133c6cd6003997898ed557ece78ceca746`
（本节冻结）。测试文件 sha256 =
`c98f17f3bd4bef56f09b6eb1e86d15f68a06b7dc85ba77e735470f013e25f77b`；
开发集/four_transfer 散列不变。两新组件仅
`default/off/ablation/local/on`，复用原 `_COMPONENT_PARAMS`
统一分派；旧分派、`qrep=False`、版本快照、统一预算、第 10 节
拒绝守卫与独立重放不变：

| 组件 | default | off | ablation | local | on |
|---|---|---|---|---|---|
| `constructive` | 不传工具选项 | `constructive=False` | `constructive=True, constructive_joint=False, constructive_products=True` | `constructive=True, constructive_joint=True, constructive_products=False` | 三项全 True |
| `conflict` | 不传工具选项 | `conflict=False` | `conflict=True, conflict_joint=False, conflict_squares=True` | `conflict=True, conflict_joint=True, conflict_squares=False` | 三项全 True |

两组件配 `purefixed` 一律拒绝（命令行 `_validate_control`
`component_param_of/prove_kwargs` 三处一致；purefixed 支持集
仍仅 agenda）；`local` 支持集扩为
choice/synthesis/agenda/constructive/conflict。未知组合与经
control 自由透传新参数（白名单不变）拒绝。深字段经旧
`_DEEP_STATS_KEYS` + `_extract_deep_stats` 通用方式记录
`stats.constructive`/`stats.conflict`（不加重复专用函数），
worker/逐题记录/`diff_records` 同步
`final_constructive`/`final_conflict`，汇总新增
`constructive_param`/`conflict_param`。

可逆 patch（仅测量器源，`-U0` 87 行，无纯空白/行尾空白/绝对
路径；旧链 patch 未改动，散列仍为 v5→v4 `1500b000…`、v4→v3
`39c28429…`、v3→v2 `12d5c0fa…`、v3→v1 `ce13630e…`）：

| 文件 | 方向 | patch sha256 |
|---|---|---|
| `results/directions/repro/v6-to-v5.patch` | v6 → v5（`40d305dd…`） | `9c083cac22124ecafc9a03044e4fc8aeb71b6d9ed8a932853dbc7e55e016bbca` |

实测可复制命令（仓库根目录，临时副本留系统临时区）：

```
TMP=$(mktemp -d)
mkdir -p "$TMP/rv5/benchmarks"
cp benchmarks/direction_benchmark.py "$TMP/rv5/benchmarks/direction_benchmark.py"
patch -p1 -d "$TMP/rv5" < results/directions/repro/v6-to-v5.patch
shasum -a 256 "$TMP/rv5/benchmarks/direction_benchmark.py"
```

本轮两轮临时副本还原均得
`40d305dd5d4cafa2942354cf93854535f4951c205ba75fcde8d314d6b4a46c0e`
并与只读留存 v5 原件逐字节 `cmp` 一致。

验证（仅原开发夹具与单测，不读题库/键/实测结果）：

- 新增 6 项测试（两组件五模式显式映射、purefixed 与自由透传
  拒绝、worker 转发五模式、深字段精简、主入口登记、主入口
  拒绝两新组件 purefixed）并入全量：
  `python3 -B -m unittest tests.test_direction_benchmark` 共
  **68 项通过**（含 v1–v5 全部旧兼容与守卫用例）。
- 开发集默认组复跑（`--worktree /Users/pluto/math-dirjudge`；
  输出仅系统临时目录
  `/private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v6-default-5s`）：

  ```
  python3 -B -m benchmarks.direction_benchmark \
    --cases benchmarks/dir_development.json \
    --expect-input-sha256 01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9 \
    --worktree /Users/pluto/math-dirjudge \
    --out /private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v6-default-5s \
    --time-budget 5 --mode default
  ```

  退出码 0；计数 **PROVED 13、DISPROVED 5、UNKNOWN 4**，与
  v1–v5 逐题零差异，`problems` 为空、18 张证书；总耗时
  4.102s（噪声项）；summary `schema=direction-benchmark/7`、
  `code.benchmark_sha256=9ce335e5…`、目标合并散列
  `7b24aac7…`（111 文件）。仅验证默认等价，非正式评分；
  真实引擎两新组件本轮未运行（仅 stub）。v6 冻结，再改须
  重生成 v6→v5 patch 并复验。

## 12. v7：conflict 新增 purefixed 消融配置（唯一增量，v7→v6 可逆）

版本对应（内置 schema 递增）：v1 `/2` `b2a490a0…`、v2 `/3`
`30504fb0…`、v3 `/4` `b70f25de…`、v4 `/5` `9e45387c…`、v5 `/6`
`40d305dd…`、v6 `/7`
`9ce335e5c8def0cd3bdb277babcf1b133c6cd6003997898ed557ece78ceca746`、
v7 `/8` `5bbc69db11d633c7fefd4087cc244e8e4087d6a54f35574cfdd45d6b07251594`
（本节冻结）。测试文件 sha256 =
`394ea9d55f6807809137edeb3246495e1477c58a080d27904110817cef3904d4`；
开发集/four_transfer 散列不变。

唯一新增配置：`--mode purefixed` 除 agenda 外也允许
`--component conflict`，传参精确为
`conflict=True, conflict_joint=False, conflict_squares=False`
（`_COMPONENT_PARAMS["conflict"]["purefixed"]`，经原
`component_param_of`/`prove_kwargs` 单一分派与汇总
`conflict_param` 登记）。agenda 的 purefixed 三元组
（`agenda=True, agenda_feedback=False, agenda_wamgm=False`）
不变；其余全部组件×模式映射不变。按新合同保留所有其它拒绝：
purefixed 对 directions/splits/abstractions/choice/synthesis/
separation/discovery/constructive 在命令行（退出 2、不建输出、
不搜索）、`_validate_control` 与 `component_param_of/
prove_kwargs` 三处一致拒绝；local 支持集不变。原题独立重放、
入参校验、统一预算/时限与真实源码快照指纹机制不变
（测量器自身代码散列因本版变更而更新，如上表）。

可逆 patch（仅测量器源，`-U0` 34 行，无纯空白/行尾空白/绝对
路径；旧链 patch 未改动，散列仍为 v6→v5 `9c083cac…`、v5→v4
`1500b000…`、v4→v3 `39c28429…`、v3→v2 `12d5c0fa…`、v3→v1
`ce13630e…`）：

| 文件 | 方向 | patch sha256 |
|---|---|---|
| `results/directions/repro/v7-to-v6.patch` | v7 → v6（`9ce335e5…`） | `f01539ddfeb2da7b255b1c9ecbd027e9567d71c81fe54ca54592607110ca53c5` |

实测可复制命令（仓库根目录，临时副本留系统临时区）：

```
TMP=$(mktemp -d)
mkdir -p "$TMP/rv6/benchmarks"
cp benchmarks/direction_benchmark.py "$TMP/rv6/benchmarks/direction_benchmark.py"
patch -p1 -d "$TMP/rv6" < results/directions/repro/v7-to-v6.patch
shasum -a 256 "$TMP/rv6/benchmarks/direction_benchmark.py"
```

本轮两轮临时副本还原均得
`9ce335e5c8def0cd3bdb277babcf1b133c6cd6003997898ed557ece78ceca746`
并与只读留存 v6 原件逐字节 `cmp` 一致。

验证（仅原开发夹具与单测，不查阅任何测量结果/答案/其它题单）：

- 新增精确映射测试 1 项并更新 4 处旧拒绝期望至新合同
  （全组合一致性中 purefixed 支持集、精确三元组含返回副本
  不污染表、agenda 三元组不变、其余八组件拒绝；conflict
  purefixed 并入显式映射表与主入口登记运行；constructive
  拒绝保留）：`python3 -B -m unittest tests.test_direction_benchmark`
  共 **69 项通过**（含 v1–v6 全部兼容与守卫用例）。
- 开发集默认组复跑（`--worktree /Users/pluto/math-dirjudge`；
  输出仅系统临时目录
  `/private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v7-default-5s`）：

  ```
  python3 -B -m benchmarks.direction_benchmark \
    --cases benchmarks/dir_development.json \
    --expect-input-sha256 01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9 \
    --worktree /Users/pluto/math-dirjudge \
    --out /private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v7-default-5s \
    --time-budget 5 --mode default
  ```

  退出码 0；计数 **PROVED 13、DISPROVED 5、UNKNOWN 4**，与
  v1–v6 逐题零差异，`problems` 为空、18 张证书；总耗时
  4.143s（噪声项）；summary `schema=direction-benchmark/8`、
  `code.benchmark_sha256=5bbc69db…`、目标合并散列
  `7b24aac7…`（111 文件）。仅验证默认等价，非正式评分；真实
  引擎 conflict purefixed 本轮未运行（仅 stub）。v7 冻结，
  再改须重生成 v7→v6 patch 并复验。

## 13. v8：仅新增 logic 组件（v8→v7 可逆）

版本对应（内置 schema 递增）：v1 `/2` `b2a490a0…`、v2 `/3`
`30504fb0…`、v3 `/4` `b70f25de…`、v4 `/5` `9e45387c…`、v5 `/6`
`40d305dd…`、v6 `/7` `9ce335e5…`、v7 `/8`
`5bbc69db11d633c7fefd4087cc244e8e4087d6a54f35574cfdd45d6b07251594`、
v8 `/9` `3e0ff6c243b427ca1278640d7840ac4ccf6afba87432883dc05c47d9e929c5e0`
（本节冻结）。测试文件 sha256 =
`14700a9a633c17fd25b5d77e01efa1ec40cbc61cd671f50b2ef78968859f55b5`；
开发集/four_transfer 散列不变。仅新增组件 `logic`（原表一行，
其余组件接口不变；`qrep=False`、原始预算、错误守卫、源快照与
独立重放不变）：

| mode | 传参（且仅此键集） |
|---|---|
| `default` | 不传任何策略项（含不传 `discovery`） |
| `off` | `discovery=True, logic=False` |
| `local` | `discovery=True, logic=True, logic_cases=False` |
| `ablation` | `discovery=True, logic=True, logic_cases=True, logic_feedback=False` |
| `on` | `discovery=True, logic=True, logic_cases=True, logic_feedback=True` |

互斥：`logic` 不支持 `purefixed`（命令行/`_validate_control`/
`component_param_of` 三处拒绝，purefixed 仍仅 agenda/conflict）；
`logic_cases` 仅 local/ablation/on 传、`logic_feedback` 仅
ablation/on 传、default/off 不传二者；经 control 自由透传
`logic*`/`discovery` 等键拒绝（白名单不变）。深字段按旧
`_DEEP_STATS_KEYS` 通用方式记录 `stats.logic`（不加重复专用
函数），worker/逐题记录/`diff_records` 同步 `logic`/
`final_logic`，汇总新增 `logic_param`。

可逆 patch（仅测量器源，`-U0` 63 行，无纯空白/行尾空白/绝对
路径；旧链 patch 未改动，散列仍为 v7→v6 `f01539dd…`、v6→v5
`9c083cac…`、v5→v4 `1500b000…`、v4→v3 `39c28429…`、v3→v2
`12d5c0fa…`、v3→v1 `ce13630e…`）：

| 文件 | 方向 | patch sha256 |
|---|---|---|
| `results/directions/repro/v8-to-v7.patch` | v8 → v7（`5bbc69db…`） | `ec02c812008da61814a92fc96f3eb380dc469c018d7cd86d9b57fc06e321b5c0` |

实测可复制命令（仓库根目录，临时文件留系统临时目录）：

```
TMP=$(mktemp -d)
mkdir -p "$TMP/rv7/benchmarks"
cp benchmarks/direction_benchmark.py "$TMP/rv7/benchmarks/direction_benchmark.py"
patch -p1 -d "$TMP/rv7" < results/directions/repro/v8-to-v7.patch
shasum -a 256 "$TMP/rv7/benchmarks/direction_benchmark.py"
```

本轮两轮临时副本还原均得
`5bbc69db11d633c7fefd4087cc244e8e4087d6a54f35574cfdd45d6b07251594`
并与只读留存 v7 原件逐字节 `cmp` 一致。

验证（仅原开发夹具与单测，不跑正式题库）：

- 新增 6 项测试（logic 五模式精确映射与键集互斥、purefixed 与
  自由透传拒绝、worker 转发五模式、深字段精简、主入口登记、
  主入口拒绝 logic purefixed）并更新全组合一致性：
  `python3 -B -m unittest tests.test_direction_benchmark` 共
  **75 项通过**（含 v1–v7 全部兼容与守卫用例）。
- 开发集默认组复核（`--worktree /Users/pluto/math-dirjudge`；
  输出仅系统临时目录
  `/private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v8-default-5s`）：

  ```
  python3 -B -m benchmarks.direction_benchmark \
    --cases benchmarks/dir_development.json \
    --expect-input-sha256 01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9 \
    --worktree /Users/pluto/math-dirjudge \
    --out /private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v8-default-5s \
    --time-budget 5 --mode default
  ```

  退出码 0；计数 **PROVED 13、DISPROVED 5、UNKNOWN 4**，与
  v1–v7 逐题零差异，`problems` 为空、18 张证书；总耗时
  3.603s（噪声项）；summary `schema=direction-benchmark/9`、
  `code.benchmark_sha256=3e0ff6c2…`、目标合并散列
  `7b24aac7…`（111 文件）。局限：真实引擎 logic 各模式本轮
  未运行（仅 stub），默认组仅验证等价、非正式评分。v8 冻结，
  再改须重生成 v8→v7 patch 并复验。

## 14. v9：vanish 与 portfolio 受限组件（v9→v8 可逆）

版本对应（内置 schema 递增）：v1 `/2` `b2a490a0…`、v2 `/3`
`30504fb0…`、v3 `/4` `b70f25de…`、v4 `/5` `9e45387c…`、v5 `/6`
`40d305dd…`、v6 `/7` `9ce335e5…`、v7 `/8` `5bbc69db…`、v8 `/9`
`3e0ff6c243b427ca1278640d7840ac4ccf6afba87432883dc05c47d9e929c5e0`、
v9 `/10` `3a282509e4728a94136fdc15b778c88b51252fcbb945536b0f3b583be3e3f7c7`
（本节冻结）。测试文件 sha256 =
`0d7767afc36d6c094225fe152410b7814ff90c2a9e302cbfd5cd1bdee9c7eac1`；
开发集/four_transfer 散列不变。仍以唯一映射表传参，保留所有
原模式与旧组件、`qrep=False`、默认预算、计时、快照、错误处理
与独立重放；禁止任意 kwargs/搜索范围透传（argparse choices、
control 白名单与映射表三处一致，CLI 不向求解器传递任何策略
之外的题目线索）：

| 组件 | default | off | ablation | local | basis | on |
|---|---|---|---|---|---|---|
| `vanish` | 不传策略 | `{vanish:False}` | `{vanish:True, vanish_constraints:False, vanish_prune:False}` | `{vanish:True, vanish_constraints:False, vanish_prune:True}` | `{vanish:True, vanish_constraints:True, vanish_prune:False}` | `{vanish:True, vanish_constraints:True, vanish_prune:True}`（记法为参数字典） |

`basis` 仅 vanish。`portfolio` 仅
`default/off/ablation/on` 加五个负消融：off/ablation/on 与原
discovery 同参（`{discovery:False}`、
`{discovery:True, discovery_compose:False}`、
`{discovery:True, discovery_compose:True}`），每个
`no_<x>` 等于 on 参数外加 `discovery_omit="<x>"` 精确字符串，
x ∈ project/conflict/logic/conflict_joint/conflict_squares。
两新分量均不支持 purefixed；portfolio 亦拒绝 local/basis，
vanish 拒绝全部 `no_*`，其余组件拒绝 basis/`no_*`——均在
命令行、`_validate_control`、`component_param_of/prove_kwargs`
三处一致（登记 `vanish_param`/`portfolio_param` 可直接核对
入参，含 `discovery_omit` 字符串）。深字段：`stats.vanish`
经 `_DEEP_STATS_KEYS` 通用保留；portfolio 与原 discovery
共享同一 `stats.discovery` 完整记录，并保留 `stats.logic`/
`stats.conflict` 深层统计，不伪造 `stats.portfolio` 字段
（worker/逐题记录亦不另造 portfolio 顶层字段）。

可逆 patch（仅测量器源，`-U0` 127 行，无纯空白/行尾空白/绝对
路径；旧链 patch 未改动，散列仍为 v8→v7 `ec02c812…`、v7→v6
`f01539dd…`、v6→v5 `9c083cac…`、v5→v4 `1500b000…`、v4→v3
`39c28429…`、v3→v2 `12d5c0fa…`、v3→v1 `ce13630e…`）：

| 文件 | 方向 | patch sha256 |
|---|---|---|
| `results/directions/repro/v9-to-v8.patch` | v9 → v8（`3e0ff6c2…`） | `9c4d0d71ed46a75759dc75c7ad81a33efb4954dea9982273427601d752cbb72f` |

实测可复制命令（仓库根目录，临时文件留系统临时目录）：

```
TMP=$(mktemp -d)
mkdir -p "$TMP/rv8/benchmarks"
cp benchmarks/direction_benchmark.py "$TMP/rv8/benchmarks/direction_benchmark.py"
patch -p1 -d "$TMP/rv8" < results/directions/repro/v9-to-v8.patch
shasum -a 256 "$TMP/rv8/benchmarks/direction_benchmark.py"
```

本轮两轮临时副本还原均得
`3e0ff6c243b427ca1278640d7840ac4ccf6afba87432883dc05c47d9e929c5e0`
并与只读留存 v8 原件逐字节 `cmp` 一致。

验证（仅原开发夹具与单测，不读真实测量/候选树/题库/键）：

- 新增 7 项测试（vanish 深字段且无伪造 portfolio 字段、vanish
  六模式显式映射、portfolio 九模式显式映射、special modes 与
  自由透传拒绝矩阵、两组件 worker 转发、主入口登记含
  `discovery_omit`、主入口拒绝不匹配组合）并更新全组合一致性：
  `python3 -B -m unittest tests.test_direction_benchmark` 共
  **82 项通过**（含 v1–v8 全部兼容与守卫用例；stub 预算键移至
  stats 顶层以避开深精简 32 键截断，测量器截断口径未改）。
- 开发集默认组复核（`--worktree /Users/pluto/math-dirjudge`；
  输出仅系统临时目录
  `/private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v9-default-5s`）：

  ```
  python3 -B -m benchmarks.direction_benchmark \
    --cases benchmarks/dir_development.json \
    --expect-input-sha256 01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9 \
    --worktree /Users/pluto/math-dirjudge \
    --out /private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/dirjudge-v9-default-5s \
    --time-budget 5 --mode default
  ```

  退出码 0；计数 **PROVED 13、DISPROVED 5、UNKNOWN 4**，与
  v1–v8 逐题零差异，`problems` 为空、18 张证书；总耗时
  3.538s（噪声项）；summary `schema=direction-benchmark/10`、
  `code.benchmark_sha256=3a282509…`、目标合并散列
  `7b24aac7…`（111 文件）。界限：真实引擎 vanish/portfolio
  各模式本轮未运行（仅 stub），默认组仅验证等价、非正式评分。
  v9 冻结，再改须重生成 v9→v8 patch 并复验。
