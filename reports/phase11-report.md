# 第十一阶段：自主证明树构造与假设管理报告

核心目标：打通 L3 自主规划（只输入原始命题）。
本阶段不要求解决费马 n=3；评价自主证明规划能力是否提升，
以可核验的部分证明树与失败分类如实呈现。

## 0. 口径

- 第十阶段基准实际 55 题（47 期望证明 + 8 期望 UNKNOWN）；
  第六阶段去重后 62 题（`--dedupe` 后唯一签名数，`test_audit` 校验）。
  两组分别如实报告，不混称。
- L3 验收新口径（`descent/proofplan.py`）：只输入原始命题
  （givens + target + 域），不给中间引理、分支条件、最小解事实。
  指标：是否自主建立最小反例、是否自主本原约化、是否发现有效
  分类条件、局部分支多步推理、覆盖全部分支的证明树、最终是否解决。
  部分树一律不计为证明成功。

## 1. 核验器健全性审计

### 1.1 模枚举过滤条件安全性（逐项）

过滤只在枚举模数能决定条件时排除剩余类，否则忽略（弱化但成立）：

| 过滤事实 | 排除条件 | 安全依据 |
|---|---|---|
| congruent(expr,m,r) | 仅 m \| E 时要求 eval≡r (mod m) | E 的倍数模数决定 m 的剩余类 |
| divides(d,expr) / not_divides | 仅 d \| E 时要求 eval≡0 / ≠0 | 同上 |
| coprime(a,b) / gcd_eq=1 | 对每个素因子 p \| E 排除 a≡b≡0 (mod p) | gcd=1 时任何素数不同时整除两式（对任意 p 成立） |
| valuation_ge(p,expr,≥1) | 仅 p \| E 时要求 p \| expr | v_p≥1 ⟺ p 整除 |
| valuation_eq(p,expr,0) | 仅 p \| E 时要求 p ∤ expr | v_p=0 且 expr≠0（赋值事实语义） |
| valuation_eq(p,expr,≥1) | 仅 p \| E 时要求 p \| expr | 同 ge |
| valuation_mod | 不过滤（剩余类不能由模 E 剩余决定） | 保守忽略 |

本轮加固：模数 ≤0 的 congruent 跳过、负界 valuation_eq 跳过、
描述子多项式变量未被枚举变量覆盖时丢弃该过滤（此前变量由
过滤事实本身补入枚举集合，所以正常路径下不会触发；
守卫防御手写证书的变量遗漏）。

### 1.2 反向测试（`tests/test_ntcheck_soundness.py`，5 例全绿）

- 不充分模数（enum=3 而过滤需 mod 9）：congruent 与 not_divides
  派生均被拒绝；伪造证书 verify 抛 InvalidProof。
- 充分模数正控制：enum=9 时派生成功（排除逻辑真实生效）。
- 互素过滤：enum=3 时 not_both 可证、无过滤时 (0,0,0) 元组使其不成立。
- 空元组语义：前提自相矛盾时模枚举结论由爆炸原理成立（记录语义，非漏洞）。

### 1.3 缓存键

- 双向 `_Solver.memo`：由 (目标) 或 (目标,深度,事实数) 改为
  (目标,深度,事实内容 SHA-256 指纹)。不同分支/不同事实内容严格隔离；
  事实只增不变时指纹按长度缓存。
- 统一调度 `_RESULT_CACHE`：键为 (goal,given,domain) 内容签名，
  只缓存已证/已反例（证书本身可独立核验，与搜索策略无关）；
  UNKNOWN 不缓存。第六阶段基准的跨模式复用为其设计本意，保留。
- 旧递降引擎失败缓存带状态内容集合与深度，预算异常不写入（原设计正确）。

### 1.4 异常分类（不再静默吞没）

- `prove_fact`：新增 `applicator_error_kinds`（applicator 名→次数/异常类型）
  与 `timed_out`；结果状态仍为 unknown 但统计可区分。
- `prove_bidir`：新增 `candidate_errors` / `candidate_error_kinds`；
  候选生成异常转为无候选但计数，节点预算异常仍向上抛。
- 规划器叶子：status 四分 — proved / unknown（饱和收敛）/
  timeout（预算耗尽）/ error（程序异常或证书核验失败），
  写入节点 status 与 stats，报告按此分类汇总（§6）。

审计中另发现并修复的健全性问题：
- `divides_of_multiple` 初版允许有理商（如 x/2），可推出假整除——
  已加整系数检查 + 回归测试（第十阶段报告已记录，本阶段复核确认）。
- `_poly_power_root` 线性扫描在大系数无根时挂死——已改二分整数根。

## 2. 通用证明树规划器（`descent/proofplan.py`）

结构：节点（goal/context 作用域/domains/状态/证书），叶子为
`prove_fact` 前向饱和（mode C）经 `ntcheck.verify` 复核的证书。
`verify_tree` 独立复核：覆盖集合、叶子 givens 与作用域逐字一致、
对称置换、最小解 discharge、递降闭合规则。根状态 proved 当且仅当
结构合法且全部叶子闭合；部分树状态为 partial，永不标 proved。

通用动作（全部由上下文派生，无目标特化）：
- 反证 + 最小反例：target=false 且等式正整数域时建
  minimal_counterexample 节点，假设只出现在该子树作用域；
  discharge 以子树全闭合为条件（良序原理），不进根 givens。
- 本原约化：对每个变量对试证 coprime（复用
  `coprime_of_minimal_solution`，形状由核验器逐单项式判定）。
- 分类拆分五种：整除二分、赋值剩余类（需非零前提复核）、
  gcd 值分类（需 gcd 界前提）、剩余类、符号三分；
  覆盖集合由 `verify_tree` 按 schema 逐项核对。
- 对称约化：变量置换保持父上下文与目标不变时，
  镜像分支标记 symmetry_reuse 不重复搜索（复核置换不变性）。
- 递降尝试（仅根层）：整除同一素数的变量子集生成像变量与商链接，
  试图以 `contradiction_minimal_smaller` 闭合；
  像方程无法由叶子导出时记录 open 原因，不伪造闭合。
- 分支矛盾：叶子在分支上下文中证出 false 即闭合（模枚举空元组、
  赋值剩余类矛盾、同余矛盾、互素公共素因子等均为叶子规则）。

## 3. 自主分支选择

叶子失败后：从上下文与派生提示生成候选分类
（结构式限定：变量、目标式、原方程单项式的分解因子；
纯派生垃圾式不作分类对象）→ 静态激活评分（规则消费计数，
分解因子赋值分类额外加成因同时激活 factored_power 与
power_allocate）→ 对前 4 名做小预算探测
（计实质闭合/平凡闭合/关键派生事实进展）→ 选优拆分递归。
已决定分支不再重复生成。无任何针对具体命题的预置分类条件。

## 4. L3 验收：费马 n=3（仅原始方程输入）

运行：`prove_tree([eq(x³+y³-z³)], false, posint, time_budget=120)`，
产物 `results/phase11-flt3-tree.json`（13 节点，JSON 往返后
`verify_tree` 复核结构合法、fully_proved=False）。

| 指标 | 结果 |
|---|---|
| 自主建立最小反例 | ✓ minimal_counterexample 节点，假设在子树内 discharge |
| 自主本原约化 | ✓ coprime(x,y)、(x,z)、(y,z) 三对全部由叶子证出 |
| 发现有效分类条件 | ✓ 两级赋值分类：先 v₂(A) mod 3、其 r=0 分支下 v₃(A) mod 3 |
| 局部分支多步推理 | ✗ 分支叶子均在预算内超时（无一闭合）；已证部分仅本原约化 |
| 覆盖全部情况的证明树 | ✗ 部分树：v₃(A) 三分支未展开（timeout 节点） |
| 解决原命题 | ✗ 未解决（如实标注 partial，不计为成功） |

停滞原因：根叶子在费马上下文中饱和成本高（单次调用远超名义预算，
模枚举元组过滤与 gcd 界扫描是主要开销）；探测消耗大部分预算，
分支叶子在小预算下超时。v₃(A)≡1 (mod 3) 分支按第十阶段诊断
应可由叶子多步链闭合（val_eq(B,1) + 赋值剩余类矛盾），
但本轮未在预算内走到该分支的叶子闭合。较第十阶段的进步：
最小反例、本原约化、赋值分类均由规划器自主完成且证书可复核；
较弱处：分支选择评分仍会被浅层平凡闭合（低模空枚举）牵引，
叶子预算分配在深链与探测之间失衡。

## 5. 实验汇总

- 分类题 20 道（`tests/ntdata4.py`，策略冻结后运行）：
  **17 道全闭合（经 verify_tree 复核）、3 道部分树**，与设计预期一致
  （mixed4 本原约化形状条件不满足记 partial；gcd_eq 与费马 n=3
  本身为部分树）。明细见 §6 与数据文件 expect 字段。
  过程中发现两处用例设计错误并修正（exactly_one 命题为假 →
  改 not_both 且互素作假设；见数据文件注释）。
- 55 题回归（`results/phase10-final-mode{X}.json`，独立进程冷缓存）：

  | 模式 | 证明 | UNKNOWN | 错误 | 耗时 | 有效事实占比 |
  |---|---|---|---|---|---|
  | A(F) 纯前向 | 47 | 8 | 0 | 30.4s | 0.0344 |
  | B 增量过滤 | 47 | 8 | 0 | 58.4s | 0.0281 |
  | C 双向 | 46 | 9 | 1 | 279.4s | 0.0042 |
  | D 双向+分类 | 46 | 9 | 1 | 290.1s | 0.0042 |

  唯一错误为 `valuation_weaken`（C/D，模板排序取舍，前向 0.1s 证出）。
  B 模式中途曾回归 `gcd_bound_const3`，定位为 gcd 界尝试预算被
  垃圾多项式对耗尽，已修复（分解因子对优先）并复测恢复 47/47。
- 62 题统一基准（`phase6_benchmark.py --dedupe`，`results/phase6-final.json`）：
  A 正确 52（43 证明 + 4 反例，15 UNKNOWN，67.9s）；
  B 正确 56（51 + 4，7 UNKNOWN，37.0s）；
  C 正确 60（55 + 4，3 UNKNOWN，34.0s）——与原第六阶段报告一致，
  无回归。C 的 3 道 UNKNOWN：`nn_vasc3`、`descent_mixed_unknown`、
  `lemma_prod_cube`。
- 既有套件：test_phase9 / test_bidir / test_ntkernel /
  test_ntcheck_soundness / test_phase10diag / test_proofplan /
  test_whitelist / test_audit 全部通过。

## 6. 结果分类汇总

| 类别 | 计数与说明 |
|---|---|
| 数学错误（被拒绝的伪造证明） | 健全性测试中伪造证书与不充分模数派生均被拒绝（5 例）；全部实验运行中未产生任何错误已证结论（55 题四模式错误仅为漏证 UNKNOWN，非误证） |
| 已核验的证明 | 55 题 A/B 各 47（同题集）、第六阶段 C 模式 59（55 证明+4 反例）；规划器分类题 17 道全闭合（`verify_tree` 复核） |
| 未解决（搜索未定） | 55 题 8 题期望 UNKNOWN 四模式均保持；第六阶段 C 模式 3 题；诊断 L3 8 例 |
| 超时 | 规划器费马树分支叶子 5 个 timeout 节点；双向 allocB3（诊断）预算耗尽 |
| 程序异常 | 最终运行零崩溃；开发中发现并修复 3 类（`_poly_power_root` 大系数挂死、字典作键哈希错误、空多项式除法）均有回归测试 |
| 未完成的部分证明 | 费马 n=3 树（13 节点）、gcd_eq 分类题树、mixed4 分类题树——结构合法可复核，但未全闭合，不计为证明 |

归属：规划器动作集合、评分与探测策略为人工/LLM 预设的通用 schemas；
具体分类条件、分支选择、中间事实与每步证书均由程序在该 schema 内
自主搜索并经独立核验器复核。费马树的最小假设 discharge 是证书内
良序规则（E2），不是外部 givens。
