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
    # proofcheck / proofengine
    'eq_linear_combination': ('E0', '等式有理线性组合'),
    'factor_eq': ('E0', '乘积展开恒等式'),
    'gcd_bound': ('E0', 'Bezout 恒等式 uA+vB=bound（展开复核）'),
    'gcd_reduce_coprime': ('E2', '素因子论证：gcd 整除常数×互素两因子之积且整除其和推出整除常数'),
    'coprime_of_gcd_bound': ('E2', 'gcd 界的每个素因子都不整除第一式'),
    'mod_enum_congruent': ('E2', '有限剩余类枚举（模数整除原模数）'),
    'mod_enum_not_congruent': ('E2', '有限剩余类枚举'),
    'mod_enum_not_divides': ('E2', '有限剩余类枚举'),
    'mod_enum_exists': ('E2', '有限剩余类枚举'),
    'mod_enum_not_both': ('E2', '有限剩余类枚举'),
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
    'descent': ('E1/E2', '证书内含 gdcheck 的 PY/SQ/MIN（见下），等级由内层规则决定'),
    'counterexample': ('E0', '在具体有理/整数点求值'),
    'power_allocate': ('E2', '有界 gcd 下逐素数赋值剩余类唯一时提取常数×完全幂（唯一分解+模约束枚举）'),
    'extract_alloc_root': ('E2', '引入新整数变量满足分配等式'),
    'gcd_dvd_reduce_prime': ('E2', 'gcd 界去除不可能的素因子（赋值论证）'),
    'valuation_ge_of_dvd': ('E2', '常数整除给出素因子赋值下界'),
    'dvd_of_pow_dvd': ('E2', '幂整除推出底数整除（素因子指数比较）'),
    'quotient_substitute': ('E2', '整除前提下引入商变量等式'),
    'contradiction_coprime_dvd': ('E2', '互素与公共素因子矛盾'),
    'ge_of_domain': ('E1', '系数非负多项式在非负变量域上非负'),
    'nt_kernel': ('E2', '内嵌 NT 内核证书（等级由内层规则决定）'),
    'contradiction_congruent': ('E2', '同表达式同模不同余矛盾'),
    'contradiction_divides': ('E2', '整除与不整除矛盾'),
    'contradiction_nonzero_eq': ('E0', '非零事实与等式为零矛盾'),
    'valuation_mod_of_eq': ('E2', '赋值等式给出剩余类'),
    'nonzero_of_posint_coeff': ('E1', '正整数变量+非负系数多项式非空则为正'),
    'case_false': ('E2', '按赋值剩余类全覆盖分支，每支推出矛盾（分支上下文隔离）'),
    'nt_kernel_ge': ('E2', '内嵌 NT 内核证书（等级由内层规则决定）'),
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
    'NORM': ('E3', '二次型整数对环的欧几里得性与范数分解；实例由 check._check_norm 复核，定理证明见 flt3.md 附录'),
    'CONJ': ('E0', '平方差消项恒等式（展开复核）'),
    'ORIENT': ('E2/E3', '模 p^2 恰一项整除的方向选择，依赖剩余类枚举'),
    'DISTRIBUTE': ('E3', '一次因子与余因子的公因子分析（整数对分解）'),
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
        if rule == 'descent':
            found.update(_tree_actions(node.get('cert', {}).get('tree', {})))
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
