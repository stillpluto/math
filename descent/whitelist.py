"""推理规则白名单（项目长期约束）。

每条规则标注它实际依赖的数学知识与等级：
E0 精确算术展开/代入/求值；E1 有序环基本事实（非负和乘积、平方非负、
全序）；E2 整数算术（带余除法、gcd、素因子、良序/归纳原理）；
E3 以命名定理形式进入、尚未在证书内展开的规则（必须显式标注，
不得冒充 E0–E2）。
搜索启发式（候选生成、排序、预算）不是证明规则，不在本表内。
"""

# rule -> (等级, 依赖说明)
RULES = {
    'ROOTS': ('E2', '正整数因子整性、正性、乘积、互素、逐素指数与有限支撑重建'),
    'predicate_value': ('E2', '整数整除、最大公约数与有限试除'),
    'unfold': ('E2', '数论谓词的一阶定义引入'),
    'definition': ('E2', '数论谓词的一阶定义消去'),
    'gcd_divides': ('E2', '最大公约数整除两数'),
    'prime_bound': ('E2', '素数大于一'),
    'prime_split': ('E2', '素数的正整数分解至少有一个单位因子'),
    'divides_intro': ('E2', '由整数商和乘积等式推出整除'),
    'divides_elim': ('E2', '整除定义提取商：d|c 推出商的存在式（整数域一元、自然/正域差分两元）'),
    'euclid_facts': ('E2', '带余除法+gcd 不变性+|第二分量| 良序归纳引入行约化事实 gcd(U,V)=g、g=U*s+V*t、U=g*h、V=g*k（续延规则，逐项多项式恒等式复核）'),
    'eq_combination': ('E0', '等式的多项式倍式求和'),
    'incompatible': ('E1', '正数不为零'),
    'product_order': ('E1', '非零因子符号和乘积序关系'),
    'poly_factor_order': ('E1', '非平凡因子乘积恒等式：目标等于两非平凡因子之积加等式前提的任意有理系数线性组合、序前提的正系数组合、正系数平方项与非负常数偏移（逐项重算），因子符号由符号证据重放、符号卷积推出目标序关系（见 descent/qpolyorder.py）'),
    'order_cover': ('E1', '有序环全序：同一非零多项式 P 的每个值必为正、零或负，故其比例倍序原子的符号并集覆盖三者时析取成立（二分严格互补或标准三分均可，叶可重叠，只证覆盖不宣称互斥）；证书仅含 rule，覆盖公式由目标叶在核验端重算'),
    'residue_fact': ('E2', '穷尽相容剩余类后得到唯一余数'),
    'residue_clash': ('E2', '当前整数分支必要同余条件无相容剩余类'),
    'half_obstruction': ('E2', '同奇偶整数半和差、展开约分和剩余类全覆盖'),
    'kernel_descent': ('E2', '分支中正整数方程的通用递降子证书'),
    'qrep_goal': ('E2', '透明容器（不新增推理）：仅顶层全称原题（verify_goal 强制 request=all_rep_nat 与自然数域）；内层事实图逐节点规则见下方 qrep_* 登记，等级由实际节点规则决定；核验器显式传入当前 wrapped AST、given 列表与 domain，不信任证书自报（见 descent/qcheck.py 与 descent/qrep_check.py）'),
    'compose_fact': ('E0', 'qrep 叶事实：qcompose_check 逐系数展开重算 Q(B(x,y))=Q(x)Q(y) 与 B_i(x,x)=λ_i·Q(x) 双线性恒等式'),
    'collision_fact': ('E2', 'qrep 叶事实：qcollision_check 重放素数初始倍数：平方映射单射（素整除+差分因式）、两集合鸽巢、阈值下逐素见证'),
    'prime_multiple_collision': ('E2', 'qrep 嵌套叶证书规则（qcollision_cert 的 rule 字段，pair 族）：仅当 weights 为 1..6 维正整数、恰两变坐标、固定部分 C0>0、threshold>=变坐标权最大值且不大于上限、阈值下每个素数（含 2）均有直接见证时，结论为对每个素数 p 存在整数向量 w 与 k、1<=k<p 且 Q(w)=k*p；依据为平方映射在 [0,(p-1)/2] 单射（素整除+差分因式 (x-y)(x+y)）与两集合鸽巢 |A|+|B|=p+1>p 及二次严格上界；非 pair 族（如 sumset）拒绝'),
    'balance_fact': ('E2', 'qrep 叶事实：qbalance_check 通用界 kind=qbalance_bound（实例证书拒作通用引理）：对称最小余数、正定型 4Q(u)<=A·k² 且 A<=4、k∤n 排除全半等号与 u=0'),
    'mul_closed': ('E0', 'qrep 节点：compose_fact 的代入恒等式 Q(B(x,y))=Q(x)Q(y)，整数双线性值给出表示数乘法闭合'),
    'div_quotient': ('E2', 'qrep 节点：compose 对角/反对称系数重算给出 B(u,w)≡λ·Q(w) (mod k)，商向量 z=B(u,w)/k 为整数且 Q(z)=k′·n（整除商）'),
    'k_not_dvd_prime': ('E2', 'qrep 原子节点：素数定义（正因子恰 1 与 p）给出 1<k<p 时 k∤p'),
    'strict_descent': ('E2', 'qrep 节点：deps 须逐项精确绑定 balance_bound(W)+div_quotient(W)+k_not_dvd_prime（余数缩小给 0<k′<k、整除商给 Q(z)=k′·p），良序严格递降一步'),
    'prime_rep': ('E2', 'qrep 节点：deps 须逐项绑定 collision_all(W)+strict_descent(W)；对 k 强归纳（良序：k=1 基例、1<k<p 用递降步与归纳假设）得素数表示'),
    'all_rep_int': ('E2', 'qrep 节点：deps 须逐项绑定 rep_const(W,0)+rep_const(W,1)+prime_rep_int(W)+mul_closed(W)；对自然数 n 强归纳（0/1 基例、素数用 prime_rep、合数 a·b 分解复合），见证为整数向量'),
    'const_rep': ('E0', 'qrep 基例节点：具体见证向量直接重算 Q(w)=m'),
    'zero_rep': ('E0', 'qrep 基例节点：零向量见证 Q(0)=0 直接重算'),
    'sign_return': ('E1', 'qrep 节点：all_rep_int 后逐坐标取绝对值；Q 只依赖平方且权重为正，|x|²=x² 回自然数域'),
    'embed_nat': ('E0', 'qrep 嵌入节点：子形式权重逐项等于大形式映射坐标权重、映射单射且维数严格更小，嵌入向量代入 Q_big=Q_sub'),
    'embed_int': ('E0', 'qrep 嵌入节点（整数域结论版）：同 embed_nat 的逐项权重相等与单射代入'),
    'embed_prime': ('E0', 'qrep 嵌入节点（素数结论版）：同 embed_nat 的逐项权重相等与单射代入'),
    'qspec_goal': ('E2', '通用实例化透明容器（等级由内层决定）：仅顶层全称原题、仅 natural/integer 域；核验器显式传入当前 wrapped AST、given 列表与 domain 给 qspec_check.verify_goal，内部强制全称实例化（t:=P(n)）+域包含+等式替换，基证书须恰为 all_rep_nat/all_rep_int 全称引理并经 qrep 图完整重放，positive 见证域拒绝；与 qrep_goal 同受 qrep 消融开关控制（见 descent/qcheck.py 与 descent/qspec_check.py）'),
    'poly_nonneg_nat': ('E1', '整系数一元多项式在自然数域非负：有限前缀逐点精确求值全非负 + 从移位点 S 开始按 m 的二项式展开系数全非负（m>=0 时非负单项和），见 descent/qnonneg.py'),
    'poly_nonneg_int': ('E1', '整系数一元多项式在整数域非负：正半轴同 poly_nonneg_nat，且负半轴代入 P(-m)（m>=0）同法覆盖，两半轴缺一不可，见 descent/qnonneg.py'),
    'residue_obstruction': ('E2', '互素二次型的模四或模八非剩余因子障碍'),
    'well_order': ('E2', '良序极小性、整数另一根与严格递降'),
    'recursive_witness': ('E2', '自然数良序归纳（stride 步长归纳/radix 强归纳，含 n=l 自环步）+仿射矩阵传播的精确等式线性组合与非负组合（平移非负余量、旧不等式含上界原子）；仅自然/正域，基例精确代入，步步形式证明，见 descent/qrecurrence.py'),
    'difference_induction': ('E2', '带余除法分类 n=l+k*t+r 全覆盖（k=1..12）+二项式基差分轨道：等式系数恒等判定、不等式平移后非负二项式系数（严格>用整值>=1），见 descent/qinvariant.py 与 reports/witness-invariants.md'),
    'interval_induction': ('E2', '可变宽度区间分类 n∈[P(t),P(t+1)-1] 全覆盖：P(0)=l、ΔP>=1 保证区间首尾相接无遗漏，左/右端点差分轨道逐项核验后由原子对 n 至多一次的仿射性质推出区间内成立（严格>用整值>=1），见 descent/qinterval_check.py 与 reports/witness-invariants.md'),
    'finite_collision': ('E2', '有限计数碰撞：域 [0,U] 含 U+1 个不同整数，映射 F 模 K 的像落在 K 个剩余类，前提须逐条给出 K>0 与 K<=U（严格大小差 U+1>K）；结论为两不同原像同余即 K|F(b)-F(a)。Lean 端以列表无重复长度界（对 K 归纳删去值 K 至多一项）与带余除法重证，不调用 Finset/基数鸽巢定理，见 descent/qfinite_check.py 与 lean_replay/FiniteCount.lean'),
    'atom': ('E1', '精确多项式组合、平方非负、域约束与常值判断'),
    **{rule: ('E0', '自然演绎，逐步检查假设和作用域') for rule in (
        'assumption', 'false_elim', 'and_intro', 'and_elim_left', 'and_elim_right',
        'or_intro_left', 'or_intro_right', 'or_elim', 'imp_intro', 'imp_elim',
        'not_intro', 'not_elim', 'cut', 'forall_intro', 'exists_elim')},
    'forall_elim': ('E2', '全称实例化，检查实例项的域与整除依据'),
    'exists_intro': ('E2', '存在引入，检查见证的域、整除依据与代入结果'),
    # proofcheck / proofengine
    'eq_linear_combination': ('E0', '等式有理线性组合'),
    'factor_eq': ('E0', '乘积展开恒等式'),
    'gcd_bound': ('E0', 'Bezout 恒等式 uA+vB=bound（展开复核）'),
    'gcd_reduce_coprime': ('E2', '素因子论证：gcd 整除常数×互素两因子之积且整除其和推出整除常数'),
    'coprime_of_gcd_bound': ('E2', 'gcd 界的每个素因子都不整除第一式'),
    'mod_enum_congruent': ('E2', '有限剩余类枚举（可带整除/同余/互素/赋值过滤前提）（模数整除原模数）'),
    'mod_enum_not_congruent': ('E2', '有限剩余类枚举（可带整除/同余/互素/赋值过滤前提）'),
    'mod_enum_not_divides': ('E2', '有限剩余类枚举（可带整除/同余/互素/赋值过滤前提）'),
    'mod_enum_exists': ('E2', '有限剩余类枚举（可带整除/同余/互素/赋值过滤前提）'),
    'mod_enum_not_both': ('E2', '有限剩余类枚举（可带整除/同余/互素/赋值过滤前提）'),
    'divides_of_congruent': ('E2', '同余到 0 即整除'),
    'congruent_add': ('E2', '同余可加'),
    'congruent_reduce': ('E2', '同余模数约小'),
    'divides_add': ('E2', '同除数整除可加'),
    'divides_trans': ('E2', '整除传递'),
    'divides_weaken': ('E2', '除数约小仍整除'),
    'valuation_product': ('E2', '赋值对乘积可加（素因子指数）'),
    'valuation_pow': ('E2', '赋值对幂乘倍数'),
    'valuation_sum_eq': ('E2', '不同赋值之和取小赋值（因子 p^s 提出）'),
    'valuation_ge_sum': ('E2', '相同赋值之和至少该赋值'),
    'valuation_ge_of_eq': ('E2', '赋值等式弱化为下界'),
    'perfect_power_extract': ('E2', '两两互素因子乘积为完全幂时各因子为完全幂（唯一分解）'),
    'extract_root': ('E2', '引入新整数变量满足根等式（存在性由完全幂前提）'),
    'substitute_mod': ('E2', '带余除法参数化 x=mt+r'),
    'nonzero_of_valuation_eq': ('E2', '赋值有限即非零'),
    'gcd_eq_of_bound': ('E2', '界与公约数双向确定 gcd'),
    'exactly_one_of_exists': ('E2', '至少一个且非同时全部前提的类型标注'),
    'identity': ('E0', '多项式展开后逐项比较'),
    'coeff': ('E1', '非负数之和与乘积仍非负；变量非负域假设'),
    'sos': ('E1', '平方非负、权重非负的求和'),
    'circuit': ('E1', '(A-B)^2*M 非负（平方非负×非负量）'),
    'product': ('E1', '非负因子之积非负'),
    'eliminate': ('E0', '等式代入'),
    'given_combination': ('E0', '等式的有理线性组合仍为恒等式'),
    'eq_multiply': ('E0', '已知等式两边同乘多项式仍为等式'),
    'case_split': ('E1/E2', '实数全序三分法；整数情形另用后继/前驱参数化'),
    'order_cases': ('E1', '全序性：有限变量排列覆盖所有取值'),
    'residue_divide': ('E2', '带余除法：每个整数可唯一写成 mt+r'),
    'shift': ('E2', '正整数减 1 仍是非负整数'),
    'wamgm': ('E1', '有限项加权 AM-GM（AGENTS 允许的基本不等式）；权重为非负有理数、和为 1，核验器逐项检查指数凸组合'),
    'lemma': ('E1', '仅组织证明结构；引理证明本身须过同一白名单且不许用其他引理（防循环）'),
    'lemma_combo': ('E1', '等式自由组合 + 不等式非负组合'),
    'scaling_descent': ('E2', '良序原理（最小正整数解）+ 齐次缩放'),
    'descent': ('E1/E2', '按 gdcheck 的实际动作展开，构造模式不得混用预置规则'),
    'counterexample': ('E0', '在具体有理/整数点求值'),
    'power_allocate': ('E2', '有界 gcd 下逐素数赋值剩余类唯一时提取常数×完全幂（唯一分解+模约束枚举）'),
    'extract_alloc_root': ('E2', '引入新整数变量满足分配等式'),
    'gcd_dvd_reduce_prime': ('E2', 'gcd 界去除不可能的素因子（赋值论证）'),
    'valuation_ge_of_dvd': ('E2', '常数整除给出素因子赋值下界'),
    'dvd_of_pow_dvd': ('E2', '幂整除推出底数整除（素因子指数比较）'),
    'quotient_substitute': ('E2', '整除前提下引入商变量等式'),
    'contradiction_coprime_dvd': ('E2', '互素与公共素因子矛盾'),
    'ge_of_domain': ('E1', '系数非负多项式在非负变量域上非负'),
    'ge_of_square': ('E1', '平方非负'),
    'ge_of_ge_eq': ('E1', '等式替换保持非负（P>=0 且 Q=P±E、E=0 则 Q>=0）'),
    'nt_kernel': ('E2', '内嵌 NT 内核证书（等级由内层规则决定）'),
    'contradiction_congruent': ('E2', '同表达式同模不同余矛盾'),
    'contradiction_divides': ('E2', '整除与不整除矛盾'),
    'contradiction_nonzero_eq': ('E0', '非零事实与等式为零矛盾'),
    'valuation_mod_of_eq': ('E2', '赋值等式给出剩余类'),
    'nonzero_of_posint_coeff': ('E1', '正整数变量+非负系数多项式非空则为正'),
    'case_false': ('E2', '按赋值剩余类全覆盖分支，每支推出矛盾（分支上下文隔离）'),
    'divides_mul': ('E2', '整除对多项式倍数保持'),
    'divides_sub': ('E2', '同除数整除对差保持'),
    'divides_of_multiple': ('E2', '表达式是除数的多项式倍数（展开复核）'),
    'congruent_mul': ('E2', '同余对乘积保持'),
    'congruent_sub': ('E2', '同余对差保持'),
    'not_divides_of_congruent': ('E2', '残数不被 d 整除则原式不被 d 整除'),
    'not_divides_of_coprime_add': ('E2', '互素两式之和被 d 整除时 d 不整除任一式'),
    'valuation_eq_of_constant': ('E2', '非零整数常数的素因子赋值（精确试除）'),
    'valuation_eq_zero_of_not_divides': ('E2', '非零且不被素数整除即赋值 0'),
    'valuation_eq_of_ge_not_dvd': ('E2', '赋值下界 k 且不被 p^(k+1) 整除即赋值恰为 k'),
    'valuation_ge_pow': ('E2', '赋值下界对幂乘倍数'),
    'valuation_ge_product': ('E2', '赋值下界对乘积可加'),
    'valuation_neg': ('E2', '赋值对取负不变'),
    'valuation_eq_of_ge_and_eq_sum': ('E2', '赋值下界与严格更小赋值之和取小赋值（多项式恒等式复核）'),
    'valuation_mod_of_product': ('E2', '赋值剩余类对乘积可加（前提非零）'),
    'valuation_mod_of_factored_power': ('E2', '因子乘积为完全幂时各因子赋值剩余类之和为 0（唯一分解的赋值推论）'),
    'perfect_power_of_pow': ('E2', '多项式的 k 次幂是完全 k 次幂（展开复核）'),
    'coprime_of_gcd_eq_one': ('E2', 'gcd 值为 1 即互素（定义）'),
    'gcd_dvd_of_coprime': ('E2', '互素即 gcd 整除 1（定义）'),
    'nonzero_of_pow': ('E1', '非零数的幂非零'),
    'coprime_of_minimal_solution': ('E2', '良序最小正整数解 + 齐次缩放：F 的单项式或只含 a,b 或为 +-c^e 时，最小解必有 gcd(a,b)=1（核验器逐单项式检查）；minimal_solution 声明的附加约束须全部作为前提传入且在缩放下保持'),
    'contradiction_valuation_mod': ('E2', '同素数同表达式同模的赋值剩余类冲突'),
    'contradiction_mod_enum_empty': ('E2', '有限剩余类枚举无满足元组则前提在 Z 中矛盾（过滤条件仅在模数可判定时使用）'),
    'contradiction_minimal_smaller': ('E2', '良序原理：像变量给出更小正整数解时与最小性矛盾（核验器逐项检查替换像与和差）；每条附加约束须有替换后的事实或保持该约束的共同缩放证据'),
    'nt_kernel_ge': ('E2', '内嵌 NT 内核证书（等级由内层规则决定）'),
    # 多项式同余与欧几里得约化（第九阶段补充）：伪带余除法只做多项式恒等式
    # 复核与次数检查，核验器重算首项系数幂，不信任搜索端的除法实现；
    # 符号模数须为非零整系数多项式，变量须在整数域内。
    'poly_pseudo_divmod': ('E2', '伪带余除法恒等式 scale*a=q*b+r 的展开复核（scale=lc(b)^s，不求逆）'),
    'cong_poly_add': ('E2', '符号同余在加法下传播（同模）'),
    'cong_poly_sub': ('E2', '符号同余在减法下传播（同模）'),
    'cong_poly_mul': ('E2', '符号同余在乘法下传播（同模）'),
    'cong_poly_pow': ('E2', '符号同余在乘方下传播'),
    'cong_poly_of_divides': ('E2', '整除事实改写为符号同余 expr≡0'),
    'divides_of_cong_poly': ('E2', '符号同余改写为整除事实（模整除差）'),
    'gcd_dvd_elim_coprime_factor': ('E2', 'gcd 界中与 a（或 b）互素的基底的幂因子可消去（互素整除引理）'),
    'coprime_euclid': ('E2', 'gcd 不变量 gcd(P,Q)=gcd(P,Q+qP) 保持互素性'),
    'gcd_eq_euclid': ('E2', '符号 gcd 等式 gcd(a,b)=gcd(a,±b+qa)（整数值欧几里得变形）'),
    'gcd_eq_pair_symm': ('E2', 'gcd 等式事实的对称改写（仅交换数对）'),
    'gcd_eq_pair_trans': ('E2', 'gcd 等式事实的传递（中间数对须精确匹配）'),
    'coprime_of_gcd_eq_pair': ('E2', '由 gcd 等式与右端互素推出左端互素'),
    'gcd_dvd_of_gcd_eq_pair': ('E2', '由 gcd 等式把右端 gcd 界搬到左端'),
    'gcd_eq_pair_elim_coprime': ('E2', 'gcd 等式右端中与首项互素的基底的幂因子可消去'),
    'gcd_dvd_trans': ('E2', 'gcd 界经中间表达式传递（gcd(a,b)|mid 且 gcd(a,mid)|bound）'),
    # logic（通用证明器）
    'IDENTITY': ('E0', '展开比较'),
    'COMBINE': ('E1', '等式可任意组合；不等式只能非负权重组合'),
    'COEFF': ('E1', '各项非负'),
    'OVERLAY': ('E1', '中点电路 (A-B)^2*M 与 Pólya 乘子（展开复核）'),
    'SQUARE': ('E1', '平方非负；逆向比较另需符号条件'),
    'PRODUCT': ('E0/E1', '等式乘多项式、除法消元'),
    'RESIDUE': ('E2', '带余除法与剩余类全覆盖'),
    'INDUCTION': ('E2', '归纳原理（良序）'),
    'WITNESS': ('E0', '具体点求值'),
    'FACTORIZE': ('E0/E1', '乘积展开复核 + 非负因子'),
    'SCALE_DOWN': ('E2', '同余强制公因子 + 良序递降'),
    'DESCENT': ('E2/E3', '旧递降搜索器组合规则，等级由实际用到的内层规则决定'),
    'ORDER': ('E1', '全序排列覆盖'),
    'SYMMETRY': ('E0', '变量重命名保持条件与目标'),
    'AUX': ('E1', '差变量定义与代入'),
    'LEMMA': ('E1', '按幂分组后系数分别非负'),
    'REUSE': ('E0–E3', '内嵌子证明重放；等级等于被嵌入子证明的等级（非黑盒）'),
    'ALTITUDE': ('E3', '平面几何基本事实（垂足、锐角判定）'),
    'SIMILAR': ('E3', '相似三角形对应关系（几何基本事实）'),
    # gdcheck / gdescent
    'GCD': ('E2', 'gcd 存在性（Euclidean 算法）与分支覆盖'),
    'PARITY': ('E2', '奇偶/模 4 剩余类全覆盖'),
    'CASE': ('E2', '分支覆盖声明（由各分支规则保证）'),
    'COP': ('E2', '素因子整除与和式互素传播'),
    'NTRES': ('E2', '独立核验同余矛盾或唯一余数'),
    'MOD': ('E2', '模 4 枚举'),
    'SCALE': ('E2', '同次幂整除 + 齐次缩放'),
    'SUB': ('E0', '定义式代入'),
    'CANCEL': ('E2', '同次幂整除（素因子指数比较）'),
    'SQ': ('E2', '初等数论唯一分解：两两互素正整数积为平方时各因子为平方'),
    'POWER': ('E2', '唯一分解（高次幂版本）'),
    'PY': ('E2', '勾股参数化；gdcheck 用互素+半和差+SQ 构造性复核，依赖 SQ（普通整数环）'),
    'MIN': ('E2', '最小解原理（良序）'),
    'FALSE': ('E0', '矛盾事实（互素偶数、模冲突等，冲突本身由 COP/MOD 给出）'),
    'ORD': ('E1', '正数乘加保序、平方单调'),
    'PYTHAGOREAN': ('E2', '同 PY'),
    # check / binary（旧递降，整数对机关）
    'NORM': ('E3', '二次型整数对环的欧几里得性与范数分解；实例由 check._check_norm 复核，提取依据见 normring.py'),
    'CONJ': ('E0', '平方差消项恒等式（展开复核）'),
    'ORIENT': ('E2/E3', '模 p^2 恰一项整除的方向选择，依赖剩余类枚举'),
    'VALUE': ('E0', '齐次式与原等式的系数核对'),
    'PDIVIDE': ('E2', '正整数根按素数整除或互素二分'),
    'DISTRIBUTE': ('E3', '伪除恒等式、公因子界与素因子指数分配'),
    'COMPOSE': ('E0', '代入后的多项式恒等式'),
    'ABS': ('E3', '绝对值拆分依赖整数对分解的符号结论'),
    'DIV': ('E2', '整除传递与同次幂整除'),
    'POW': ('E2', '同次幂整除 → 底数整除（素因子指数）'),
    'EQ': ('E0', '等式变形/代入'),
    'FACTOR': ('E3', '二元齐次式在整数对环中的分解'),
}


def class_of(rule):
    entry = RULES.get(rule)
    return entry[0] if entry else 'UNKNOWN'


def rules_used(node):
    """从 proofcheck 证书树收集规则名；descent 节点展开内层动作。"""
    found = set()
    if isinstance(node, dict):
        rule = node.get('rule')
        if rule is not None:
            found.add(rule)
        if node.get('kind') == 'roots':
            found.add('ROOTS')
        if rule == 'kernel_descent':
            found.update(_tree_actions(node.get('certificate', {}).get('tree', {})))
        if rule == 'descent':
            found.update(_tree_actions(node.get('cert', {}).get('tree', {})))
        if rule in ('qrep_goal', 'qspec_goal'):
            # 透明容器：内层图节点规则逐个计入（等级由内层实际规则决定）
            found.update(rules_used(node.get('cert', {})))
        if rule == 'qspec_goal':
            # poly_cert.kind 无 'rule' 字段，须在此合法路径定向采集：
            # 仅当 qspec_goal 容器、cert.domain 与 poly_cert.domain/kind
            # 三者按域精确对应时计入 poly_nonneg_nat/int，任意其他
            # 字符串（错域 kind、伪造 kind、域字段不符）一律不收。
            cert = node.get('cert', {})
            if isinstance(cert, dict):
                poly_cert = cert.get('poly_cert')
                _dom = cert.get('domain')
                want = {'natural': 'poly_nonneg_nat',
                        'integer': 'poly_nonneg_int'}.get(_dom) \
                    if type(_dom) is str else None
                if (want is not None and isinstance(poly_cert, dict)
                        and poly_cert.get('kind') == want
                        and poly_cert.get('domain') == cert.get('domain')):
                    found.add(want)
        for value in node.values():
            found.update(rules_used(value))
    elif isinstance(node, list):
        for item in node:
            found.update(rules_used(item))
    return found


def _tree_actions(tree):
    found = set()
    if isinstance(tree, dict):
        action = tree.get('action')
        if action:
            found.add(action[0])
        for child in tree.get('branches', {}).values():
            if isinstance(child, dict):
                found.update(_tree_actions(child))
    return found
