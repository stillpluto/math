# 阶段 21　三核协作、独立重放与丢番图基准

**丢番图基准从 2/10 提升到 3/10。** 新证出整数方程 `y² = x³ + 7` 无解。三个入口各自产生了可重放证书。另一个新增结果是韦达变换中另一根的正性。该题的严格递降和全称合取仍为 UNKNOWN。

| 检查 | 基线 | 集成 | 结论 |
| --- | ---: | ---: | --- |
| Python 主测试 | 842 | 1,147 | 旧测试全部保留，新增 305 项，全通过 |
| 独立 Lean 适配器测试 | 22 通过，2 跳过 | 22 通过，2 跳过 | 本机缺 Lean 与 Mathlib，未验证实际编译 |
| 原版丢番图脚本 | 27.205 s | 24.846 s | 两次均无超时 |
| 丢番图附加独立重放 | 28.684 s | 28.402 s | 13/13 → 17/17，已判定子项无退化 |
| 第七阶段基准 | 56.006 s | 55.359 s | 迁移 8/8，盲测 A、B、C 各 6/12、12/12、12/12，45 个状态全部一致 |

第七阶段峰值内存从 26.3 MB 增至 30.1 MB。两轮均使用本地 Python 3.14 和同一加速扩展。耗时是各次运行实测，部分与单测并行。总耗时接近，不能据单次比较断言普遍加速。增强测量中，勾股数参数提取一项占 23.773 秒。字面 gcd 量词探针原先在解析阶段退出，现在进入 112 个搜索节点，耗时从 0.044 秒增至 1.134 秒。四次幂无解仍访问 870 个节点，耗时从 0.413 秒增至 0.516 秒。

## 从输入到核验

- [量词搜索](../descent/qsearch.py)保留已有直接证法。对尚未闭合的分支，[同余分析](../descent/ntresidue.py)从当前等式、整除、非整除与互素事实构造必要条件，测试小模数及上下文的素数幂。空集给出 `residue_clash`，唯一余数经 `residue_fact` 和 cut 回流。[qcheck](../descent/qcheck.py)从原前提重算。超时、超预算与空集分开处理。
- [递降分支](../descent/branches.py)按单个上下文累计最多 512 个赋值，只将能由现有事实类型表达的奇偶结论写入 State。矛盾写为 NTRES 记录，由旧核验链按证书声明的规则重建。普通 prove 可利用同余引导或矛盾步骤。过大、域不合或不能无损翻译的分支跳过该战术。
- [递降路由](../descent/kernel_route.py)处理全称否定、否定存在和局部矛盾。核验器重建变量作用域、等式、正性及互素来源，再调用 gdcheck。当前要求去掉公因子后适配正整数幂方程，互素事实只作来源绑定，不能给缺少正性条件的整数方程套用正整数递降。
- [公式层](../descent/qformula.py)统一编码多字符名。支持 `gcd(a,b)=d`、`gcd(a,b)|c`、`d|x`、`!(d|x)`，以及 [is_prime 的正因子定义](../descent/qprime_search.py)。旧 statement 入口保留相邻字母作乘积的语法。纯字母长名有歧义时请使用公式入口并显式写乘号。三个旧解析探针仍被拒绝。题库自带的可表达性标记和文字分析反映编题时的版本，本次按原脚本计分。
- [半和差](../descent/qhalf.py)先证明同奇偶，再取有符号的新坐标，重算带系数展开、整数内容与因子。互素只在有前提时传递。当前用归一化后的同余矛盾闭合，尚不能把任意新乘积继续交给所有递降战术。[常数偏移](../descent/qshift.py)核验平移前后的恒等式、正因子、互素和模 4 或模 8 障碍。prove 与 C 模式 nt 的 false 目标通过[适配器](../descent/qshift_bridge.py)重建各自前提。
- [DISTRIBUTE](../descent/distribution.py)按二元齐次式一次因子伪除，核对余式、公因子界和素因子指数分配。PDIVIDE 产生整除与互素两支。遇到不能唯一分配或超过枚举界的情形放弃该步。[NORM](../descent/normring.py)用整数对乘法、欧几里得除法、单位与分歧因子处理 d=1、2、3。d=3 用坐标 (x+y,2y) 转入 Eisenstein 整数，避免直接假设对角型唯一分解。[check](../descent/check.py)独立复核实例、前提和分支覆盖。
- [乘积序](../descent/qorder.py)复核等式消元、除数符号、正性和严格界。正整数域中非零单项式的平方严格为正。差的平方可能为零。仅有 C≤B² 时不能从 AB=C 和 B>0 推出 A<B。已有良序递降和参数根证书可携带并重放相应序证据。
- [规划器](../descent/proofplan.py)与[证明核验](../descent/proofcheck.py)收紧递降循环、变量引入和正性来源。回归覆盖篡改前提、删分支、重复绑定、伪正性、错误域与禁用规则。[白名单](../descent/whitelist.py)登记新增规则及依据。[冻结清单](../descent/frozen.py)更新至阶段 21，纳入跨核适配和代数核验依赖，保留会话接口 1.1。

## 模块验收

| 范围 | 正例和拒绝条件 |
| --- | --- |
| [跨核剪枝](../tests/test_kernel_branches.py)与[余数回流](../tests/test_kernel_residues.py) | 分支空集、唯一奇偶、变量除数、非整除、禁用规则、过期与超限 |
| [半和差](../tests/test_kernel_halves.py)与[跨入口偏移](../tests/test_kernel_bridges.py) | 系数约分、奇次和与差、有符号半差、外层变量避让、修改来源与偏移后拒绝 |
| [伪除分配](../tests/test_kernel_distribution.py)与[范数提取](../tests/test_kernel_norms.py) | 指数 5、7、101 的两支分配，d=1、2、3 的单位及分歧分支，缺互素证据或删分支均拒绝 |
| [乘积序](../tests/test_kernel_orders.py)与[平方和严格性](../tests/test_kernel_ordersign.py) | 严格和弱上界、零除数、差的平方、参数序链、良序递降附件 |
| [量词和多字符谓词](../tests/test_kernel_guards.py)与[核验边界](../tests/test_kernel_logicbound.py) | 正因子等式两种方向、避免变量捕获、子树熔断、有量词前提的小预算旧证明、伪同余等式 |
| [递降路由](../tests/test_kernel_route.py)、[规划器](../tests/test_kernel_planproof.py)与[非剩余障碍](../tests/test_kernel_obstacles.py) | 零解保护、禁用规则、递降循环、模 8 余数覆盖与合数因子 |

## 访问量和预算

原始脚本的 26 个子项中，PROVED 从 9 增至 13，DISPROVED 保持 4 项，UNKNOWN 从 10 降至 6，另有 3 个解析拒绝。四个反例来自故意把存在命题改为全称的探针，不能据此否定原定理。“Failed”表示原脚本未完成整题。局部检查、搜索失败和有限采样均不计作证明。

| 计数口径 | 基线 | 集成 |
| --- | ---: | ---: |
| prove 访问 / 尝试 | 1,074 / 1,923 | 1,025 / 1,855 |
| qsearch 节点 / 候选 | 237 / 192 | 295 / 288 |
| nt 生成事实数 | 1,645 | 847 |

qsearch 先保留可核验的根构造，再用次数和小赋值排除不合适的候选。默认每个存在节点最多 48 个候选，每个量词子树最多 256 个节点。把全局节点和见证预算都提高到 100,000 后，gcd 与 Pell 两个量词探针均在总节点 258 时返回 UNKNOWN。总计数包括引入量词的根节点和触发上限的那次检查。四平方探针搜索 81 个节点并结束。三项均无证明或反例证书。

## 复现与证据

基线为本地 main 的 `7b9ec03608a4ea0a7a6c6ee36fa350d2adb2cc93`。集成为从该版本建立的 `pluto/feat/kernels` 未提交工作树。两个 HEAD 相同。Swarx 调度 Muse Ember 1.1 Max 完成模块实现，Helium xhigh 独立审查，主代理集成和验收。证明均由程序搜索，人工设计规则、预算与测试，模型的审查意见不进入证明链。

[机器可读结果](../results/phase21.json)包括基准输入摘要、所有分组、对照状态、计数和证书规则。主测试用 unittest 发现集合核对各分组的用例名，未发现缺失或重复。由于主分支没有十题脚本，固定使用同一仓库 `pluto/test/diophantine-benchmark` 工作树中的脚本和数据，未改原评分和超时。复现材料目录中的 measure.py 补充独立重放和计数，paths.py 区分主入口、子证明与局部检查。

在要测的工作树根目录运行下列命令。两份工作树使用相同的输入。输出写入新的临时目录。

```sh
E=/Users/pluto/math-kernel-evidence/phase21
O=$(mktemp -d)
python3 -m unittest discover -v
python3 -m unittest -v lean_replay.test_{check,eliminate,emit,integer}
python3 phase7_benchmark.py --out "$O/phase7.json"
PYTHONPATH="$PWD" python3 "$E/diophantine_benchmark.py" --data "$E/diophantine_elementary.json" --out-json "$O/diophantine.json" --out-md "$O/diophantine.md"
python3 -B "$E/measure.py" --repo "$PWD" --out "$O/measure.json"
python3 -B "$E/paths.py" --base /Users/pluto/math --after /Users/pluto/math-kernels --out "$O/paths.json" --md "$O/paths.md"
python3 -B "$E/guard.py"
```

## 一、丢番图基准：10题概况

题级状态沿用原脚本。时间取带重放的对照运行。访问与尝试只累计 prove 的计数。

| 题目 | 层级 | 基线状态 | 集成状态 | 基线耗时(s) | 集成耗时(s) | 基线访问/尝试 | 集成访问/尝试 |
| --- | --- | --- | --- | ---: | ---: | --- | --- |
| T1_bezout_linear | 1 | Failed | Failed | 0.145 | 1.237 | 17/19 | 17/19 |
| T2_pythagorean_triples | 1 | Failed | Failed | 24.161 | 24.06 | 4/3 | 4/3 |
| T3_sum_of_two_squares_mod4 | 1 | Proved | Proved | 0.623 | 0.883 | 2/5 | 2/5 |
| T4_fermat_n4 | 2 | Proved | Proved | 0.413 | 0.516 | 870/1649 | 870/1649 |
| T5_markov_vieta_jumping | 2 | Failed | Failed | 0.698 | 0.736 | 130/167 | 83/106 |
| T6_sophie_germain_quartic | 2 | Failed | Failed | 0.106 | 0.145 | 2/1 | 2/1 |
| T7_mordell_x3_plus_7 | 2 | Failed | Proved | 2.17 | 0.469 | 4/21 | 2/14 |
| T8_fermat_two_squares | 3 | Failed | Failed | 0.108 | 0.107 | 17/26 | 17/26 |
| T9_pell_existence | 3 | Failed | Failed | 0.119 | 0.121 | 11/13 | 11/13 |
| T10_lagrange_four_squares | 3 | Failed | Failed | 0.133 | 0.122 | 17/19 | 17/19 |

## 二、丢番图基准：26子项明细

访问和尝试取自 prove，节点取自 qsearch，事实数取自 nt。路径列给出集成证书中的主要规则，顺序不代表执行顺序。

| 子项 | 内核 | 状态（基线→集成） | 耗时(s)（基线→集成） | 访问（基线→集成） | 尝试（基线→集成） | 节点（基线→集成） | 事实（基线→集成） | 证书规则摘要 | 重放（基线→集成） |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| T1_bezout_linear/parse_gcd | parse_probe | rejected→rejected | 0.042→0.036 | — | — | — | — | — | 无证书→无证书 |
| T1_bezout_linear/q_gcd_atom | qprove | unknown→unknown | 0.044→1.134 | — | — | 0→112 | — | — | 无证书→无证书 |
| T1_bezout_linear/univ_probe | prove | disproved→disproved | 0.059→0.067 | 17→17 | 19→19 | — | — | WITNESS | 通过→通过 |
| T2_pythagorean_triples/factored_identity | prove | proved→proved | 0.052→0.051 | 2→2 | 1→1 | — | — | IDENTITY | 通过→通过 |
| T2_pythagorean_triples/four_dvd_y2 | prove | proved→proved | 0.051→0.073 | 2→2 | 2→2 | — | — | RESIDUE | 通过→通过 |
| T2_pythagorean_triples/nt_pp_extract | nt | unknown→unknown | 23.889→23.773 | — | — | — | 783→783 | — | 无证书→无证书 |
| T2_pythagorean_triples/qroots_shape | qprove | proved→proved | 0.07→0.066 | — | — | 1→1 | — | roots | 通过→通过 |
| T2_pythagorean_triples/qroots_no_parity | qprove | proved→proved | 0.099→0.097 | — | — | 1→1 | — | residue_fact、roots | 通过→通过 |
| T3_sum_of_two_squares_mod4/prove_main | prove | proved→proved | 0.058→0.063 | 2→2 | 5→5 | — | — | RESIDUE | 通过→通过 |
| T3_sum_of_two_squares_mod4/nt_false | nt | proved→proved | 0.565→0.82 | — | — | — | 62→62 | valuation_eq_of_constant、mod_enum_not_divides、mod_enum_congruent、congruent_add、congruent_sub、contradiction_mod_enum_empty、valuation_eq、not_divides、congruent | 通过→通过 |
| T4_fermat_n4/prove_main | prove | proved→proved | 0.413→0.516 | 870→870 | 1649→1649 | — | — | DESCENT、SUB、FALSE、MIN、PY、CANCEL、GCD、PARITY、SCALE、SQ、COP、CASE、EQ、MOD、DIV、NTRES、POW | 通过→通过 |
| T5_markov_vieta_jumping/closure_identity | prove | proved→proved | 0.06→0.065 | 2→2 | 1→1 | — | — | IDENTITY | 通过→通过 |
| T5_markov_vieta_jumping/positivity | prove | unknown→proved | 0.091→0.086 | 64→17 | 83→22 | — | — | PRODUCT、product_order | 无证书→通过 |
| T5_markov_vieta_jumping/strict_descent | prove | unknown→unknown | 0.074→0.122 | 64→64 | 83→83 | — | — | — | 无证书→无证书 |
| T5_markov_vieta_jumping/q_full | qprove | unknown→unknown | 0.473→0.463 | — | — | 12→13 | — | — | 无证书→无证书 |
| T6_sophie_germain_quartic/identity | prove | proved→proved | 0.063→0.084 | 2→2 | 1→1 | — | — | IDENTITY | 通过→通过 |
| T6_sophie_germain_quartic/parse_prime | parse_probe | rejected→rejected | 0.043→0.061 | — | — | — | — | — | 无证书→无证书 |
| T7_mordell_x3_plus_7/prove_main | prove | unknown→proved | 0.056→0.145 | 4→2 | 21→14 | — | — | NTRES、residue_obstruction、shift | 无证书→通过 |
| T7_mordell_x3_plus_7/nt_false | nt | unknown→proved | 0.831→0.095 | — | — | — | 800→2 | residue_obstruction、shift | 无证书→通过 |
| T7_mordell_x3_plus_7/q_notexists | qprove | unknown→proved | 1.283→0.229 | — | — | 4→4 | — | exists_elim、not_intro、residue_obstruction、shift | 无证书→通过 |
| T8_fermat_two_squares/parse_prime | parse_probe | rejected→rejected | 0.051→0.043 | — | — | — | — | — | 无证书→无证书 |
| T8_fermat_two_squares/univ_probe | prove | disproved→disproved | 0.057→0.064 | 17→17 | 26→26 | — | — | WITNESS | 通过→通过 |
| T9_pell_existence/q_pell | qprove | unknown→unknown | 0.053→0.061 | — | — | 152→152 | — | — | 无证书→无证书 |
| T9_pell_existence/univ_probe | prove | disproved→disproved | 0.066→0.06 | 11→11 | 13→13 | — | — | WITNESS | 通过→通过 |
| T10_lagrange_four_squares/q_lagrange | qprove | unknown→unknown | 0.059→0.059 | — | — | 67→12 | — | — | 无证书→无证书 |
| T10_lagrange_four_squares/univ_probe | prove | disproved→disproved | 0.074→0.063 | 17→17 | 19→19 | — | — | WITNESS | 通过→通过 |

## 三、第七阶段基准（迁移、盲测与三次幂无解）

原脚本记录入口策略和时间，未记录搜索节点。

### 迁移（8例）

| 案例 | 期望 | 基线状态 | 集成状态 | 基线战术 | 集成战术 | 基线耗时(s) | 集成耗时(s) |
| --- | --- | --- | --- | --- | --- | ---: | ---: |
| rename_vars | proved | proved | proved | descent | descent | 0.083 | 0.232 |
| swap_lhs_order | proved | proved | proved | descent | descent | 0.061 | 0.221 |
| swap_sides | proved | proved | proved | descent | descent | 0.066 | 0.073 |
| expanded_squares | proved | proved | proved | descent | descent | 0.062 | 0.073 |
| scaled_equation | proved | proved | proved | descent | descent | 0.074 | 0.073 |
| rename_rhs | proved | proved | proved | descent | descent | 0.07 | 0.081 |
| direct_square | proved | proved | proved | descent | descent | 0.03 | 0.033 |
| scaling_renamed | proved | proved | proved | scaling | scaling | 0.002 | 0.002 |

### 盲测（12例×模式A/B/C）

| 案例 | 模式 | 基线状态 | 集成状态 | 基线战术 | 集成战术 | 基线耗时(s) | 集成耗时(s) |
| --- | --- | --- | --- | --- | --- | ---: | ---: |
| blind_scaling_7sum | A | unknown | unknown | — | — | 0.001 | 0.001 |
| blind_scaling_7sum | B | proved | proved | scaling | scaling | 0.002 | 0.002 |
| blind_scaling_7sum | C | proved | proved | scaling | scaling | 1.099 | 1.003 |
| blind_scaling_5 | A | unknown | unknown | — | — | 0.001 | 0 |
| blind_scaling_5 | B | proved | proved | scaling | scaling | 0.006 | 0.001 |
| blind_scaling_5 | C | proved | proved | scaling | scaling | 0.857 | 0.989 |
| blind_scaling_3y2 | A | unknown | unknown | — | — | 0 | 0 |
| blind_scaling_3y2 | B | proved | proved | scaling | scaling | 0.001 | 0 |
| blind_scaling_3y2 | C | proved | proved | scaling | scaling | 1.007 | 0.918 |
| blind_descent_rename | A | unknown | unknown | — | — | 0.002 | 0.001 |
| blind_descent_rename | B | proved | proved | descent | descent | 0.032 | 0.054 |
| blind_descent_rename | C | proved | proved | descent | descent | 1.163 | 1.068 |
| blind_swapped_sides | A | unknown | unknown | — | — | 0.003 | 0.001 |
| blind_swapped_sides | B | proved | proved | descent | descent | 0.004 | 0.002 |
| blind_swapped_sides | C | proved | proved | descent | descent | 1.268 | 1.237 |
| blind_scaled_equation | A | unknown | unknown | — | — | 0.002 | 0.002 |
| blind_scaled_equation | B | proved | proved | descent | descent | 0.002 | 0.002 |
| blind_scaled_equation | C | proved | proved | descent | descent | 1.237 | 1.237 |
| blind_mixed_unknown | A | unknown | unknown | — | — | 0.002 | 0.001 |
| blind_mixed_unknown | B | unknown | unknown | — | — | 1.712 | 1.453 |
| blind_mixed_unknown | C | unknown | unknown | — | — | 3.447 | 4.07 |
| blind_mixed_exists | A | disproved | disproved | phase5 | phase5 | 0.001 | 0.001 |
| blind_mixed_exists | B | disproved | disproved | phase5 | phase5 | 0.001 | 0.001 |
| blind_mixed_exists | C | disproved | disproved | phase5 | phase5 | 1.073 | 1.022 |
| blind_no_solution_9_unknown | A | unknown | unknown | — | — | 0.001 | 0.001 |
| blind_no_solution_9_unknown | B | unknown | unknown | — | — | 20.015 | 20.007 |
| blind_no_solution_9_unknown | C | unknown | unknown | — | — | 4.026 | 3.903 |
| blind_quartic_4y4_unknown | A | unknown | unknown | — | — | 0.002 | 0.001 |
| blind_quartic_4y4_unknown | B | unknown | unknown | — | — | 4.21 | 3.478 |
| blind_quartic_4y4_unknown | C | unknown | unknown | — | — | 3.238 | 3.404 |
| blind_false_pythagorean | A | disproved | disproved | phase5 | phase5 | 0.002 | 0.001 |
| blind_false_pythagorean | B | disproved | disproved | phase5 | phase5 | 0.001 | 0.001 |
| blind_false_pythagorean | C | disproved | disproved | phase5 | phase5 | 1.194 | 1.004 |
| blind_false_mixed | A | disproved | disproved | phase5 | phase5 | 0 | 0 |
| blind_false_mixed | B | disproved | disproved | phase5 | phase5 | 0 | 0 |
| blind_false_mixed | C | disproved | disproved | phase5 | phase5 | 1.018 | 1.003 |

### 三次幂无解

| 案例 | 期望 | 基线状态 | 集成状态 | 基线战术 | 集成战术 | 基线耗时(s) | 集成耗时(s) |
| --- | --- | --- | --- | --- | --- | ---: | ---: |
| flt3 | unknown | unknown | unknown | — | — | 8.924 | 8.7 |

## 四、协作路径补测（17例）

子证明和局部检查单列。局部检查只验证范数提取或伪除恒等式，不计入整题证明。

| 类别 | 入口 | 案例 | 基线状态 | 集成状态 | 基线耗时(s) | 集成耗时(s) | 节点（基线→集成） | 证书规则摘要 | 重放（基线→集成） |
| --- | --- | --- | --- | --- | ---: | ---: | --- | --- | --- |
| 跨核剪枝 | 主入口 | clash_prune | unknown | proved | 0.34 | 0.163 | 2→1 | false_elim、residue_clash | 无证书→通过 |
| 跨核剪枝·子证明 | 子证明 | clash_sub | missing | proved | 0.041 | 0.038 | — | residue_clash | 无证书→通过 |
| 余数回流 | 主入口 | backflow_var_divides | unknown | proved | 0.05 | 0.062 | 21→3 | cut、exists_intro、residue_fact | 无证书→通过 |
| 余数回流 | 主入口 | backflow_nondivides | unknown | proved | 0.048 | 0.047 | 39→5 | cut、exists_intro、residue_fact | 无证书→通过 |
| ¬∃递降 | 主入口 | not_exists_descent | unknown | proved | 2.616 | 0.279 | 5→1 | SUB、FALSE、MIN、PY、CANCEL、GCD、PARITY、SCALE、SQ、kernel_descent、COP、CASE、EQ、MOD、DIV、NTRES、POW | 无证书→通过 |
| ¬∃递降·子证明 | 子证明 | not_exists_route_sub | missing | proved | 0.033 | 0.274 | — | SUB、FALSE、MIN、PY、CANCEL、GCD、PARITY、SCALE、SQ、kernel_descent、COP、CASE、EQ、MOD、DIV、NTRES、POW | 无证书→通过 |
| 非整除 | 主入口 | not_divides_bang | proved | proved | 0.112 | 0.52 | 4→4 | cut、gcd_divides、not_intro、residue_obstruction | 通过→通过 |
| is_prime展开 | 主入口 | is_prime_expand | proved | proved | 0.072 | 0.073 | 11→11 | cut、and_elim_left、and_elim_right、forall_intro、and_intro、imp_intro、prime_bound、prime_split | 通过→通过 |
| 带系数半和差 | 主入口 | half_public | unknown | proved | 2.017 | 0.056 | 4→4 | cut、gcd_divides、forall_intro、half_obstruction | 无证书→通过 |
| 带系数半和差·子证明 | 子证明 | half_sub | missing | proved | 0.034 | 0.039 | — | half_obstruction | 无证书→通过 |
| 乘积序 | 主入口 | product_order_public | unknown | proved | 0.409 | 0.046 | 1→1 | product_order | 无证书→通过 |
| 乘积序·子证明 | 子证明 | product_order_sub | missing | proved | 0.038 | 0.039 | — | product_order | 无证书→通过 |
| d=2 范数提取 | 局部 | norm_d2_local | missing | 局部通过 | 0.038 | 0.039 | — | normring.build_local_proof+check.verify_norm_local | 无证书→通过 |
| d=2 非剩余障碍 | 主入口 | form2_obstacle | unknown | proved | 0.097 | 0.4 | 4→4 | cut、gcd_divides、not_intro、residue_obstruction | 无证书→通过 |
| DISTRIBUTE·局部 | 局部 | distribute_local | missing | 局部通过 | 0.032 | 0.035 | — | distribution.pseudo_division | 无记录→恒等式通过 |
| 交替量词预算 | 主入口 | alt_budget_proved | missing_api | proved | 0.037 | 0.045 | —→6 | exists_intro、and_intro、forall_intro | 无证书→通过 |
| 交替量词预算·熔断 | 主入口 | alt_budget_capped | missing_api | unknown | 0.038 | 0.046 | —→5 | — | 无证书→无证书 |
