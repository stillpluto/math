"""恒等式与非负性证书的独立核验器（第五阶段）。

按证书证明树重放：每步检查规则、前提与结论，只做精确多项式
展开与代入，不调用任何搜索代码。变量域上下文由证书的分类
节点显式给出，核验器逐项检查覆盖性（符号/零值/模分类对
整数与实数域的覆盖按声明的模式构造并比对，不信任记录）。
"""
from fractions import Fraction

from .gdcheck import GENERIC_RULES
from .statement import (add, evaluate, mono, mul_unchecked, nonzero_monomial_var,
                        parse_problem, power)

# 加权 AM-GM 是核验器明示使用的标准不等式（权重为非负有理数、和为 1）；
# scaling_descent 使用良基性：最小正整数解必被迫全同除。


class InvalidProof(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidProof(message)


def decode_poly(data):
    out = {}
    for term, coeff in data.items():
        value = Fraction(coeff)
        if value:
            out[term] = value
    return out


def encode_poly(poly):
    return {k: str(Fraction(v)) for k, v in poly.items() if v}


def _exp_of(mono_str, variables):
    return tuple(mono_str.count(v) for v in variables)


def _vars_of(poly):
    return sorted({ch for term in poly for ch in term})


def _mono_poly(mono_str):
    return mono(mono_str) if mono_str else {'': Fraction(1)}


def _mono_mul(a, b):
    return ''.join(sorted(a + b))


def _substitute(poly, var, expr):
    """把 var 替换为 expr（多项式），返回新多项式。"""
    from .statement import replace
    return replace(poly, var, expr)


def _homogeneous_degree(poly):
    degrees = {len(term) for term in poly}
    return degrees.pop() if len(degrees) == 1 else None


def _multiplier_poly(node, domains):
    spec = node.get('multiplier')
    if spec is None:
        return None
    variables = spec['vars']
    # 空变量列表的 sum_power 是零多项式乘子，会把任意目标乘成零
    # 而真空通过系数检查（11.7 replay）；指数必须是整数类型且非负。
    require(isinstance(variables, list) and variables
            and all(isinstance(v, str) and len(v) == 1 for v in variables),
            '乘子变量列表必须非空')
    require(type(spec.get('power')) is int and spec['power'] >= 0,
            '乘子指数必须是非负整数')
    total = {}
    for v in variables:
        require(domains.get(v) in ('nn', 'nnint', 'pos', 'posint', 'posint'),
                f'乘子变量 {v} 非负依据不足')
        total = add(total, mono(v))
    if spec['kind'] == 'one_plus_sum_power':
        total = add(total, {'': Fraction(1)})
    elif spec['kind'] != 'sum_power':
        require(False, '未知乘子类型')
    return power(total, spec['power'])


def _check_coeff(poly, domains):
    for term, coeff in poly.items():
        require(coeff >= 0, f'系数出现负数：{term}={coeff}')
        for v in set(term):
            require(domains.get(v) in ('nn', 'nnint', 'pos', 'posint', 'posint'),
                    f'单项式 {term} 含非负依据不足的变量 {v}')


def _apply_multiplier(node, poly, domains):
    factor = _multiplier_poly(node, domains)
    if factor is None:
        return poly
    if node['multiplier']['kind'] == 'sum_power':
        degree = _homogeneous_degree(poly)
        require(degree is not None and degree > 0, 'sum_power 乘子要求齐次正次数目标')
    return mul_unchecked(poly, factor)


def _expected_subst(pattern, var, new_var, residue=0, modulus=0):
    if pattern == 'pos':
        return mono(new_var)
    if pattern == 'neg':
        return _neg_shift(new_var)
    if pattern == 'neg_real':
        return add({}, mono(new_var), -1)
    if pattern == 'zero':
        return {}
    if pattern == 'shift_pos':
        return _shift(new_var, 1)
    if pattern == 'mod':
        return add(_scale(mono(new_var), modulus), {'': Fraction(residue)})
    raise InvalidProof(f'未知分类模式 {pattern}')


def _shift(new_var, amount):
    return add(mono(new_var), {'': Fraction(amount)})


def _neg_shift(new_var):
    return add(_scale(mono(new_var), -1), {'': Fraction(-1)})


def _scale(poly, factor):
    return {k: v * factor for k, v in poly.items() if v * factor}


_DOMAIN_LATTICE = {'real': (False, 0), 'nn': (False, 1), 'pos': (False, 2),
                   'int': (True, 0), 'nnint': (True, 1), 'posint': (True, 2)}
_DOMAIN_NAMES = {value: key for key, value in _DOMAIN_LATTICE.items()}
_INT_KINDS = ('int', 'nnint', 'posint')


# 按 (分类, 模式) 统一重建新变量域，不信任证书声明、不得收紧：
# sign_int 的 pos 支 x=t 覆盖 0 故 t=nnint（声明 posint 会漏 x=0），
# neg 支 x=-t-1 同样 t=nnint；sign_real 两支覆盖 0 故 t=nn；
# mod_int 的商 x=mt+r 在整数下可为负故 t=int。
_CASE_SPLIT_DOMAINS = {
    ('sign_int', 'pos'): 'nnint',
    ('sign_int', 'neg'): 'nnint',
    ('zero_int', 'shift_pos'): 'nnint',
    ('zero_int', 'neg'): 'nnint',
    ('mod_int', 'mod'): 'int',
    ('sign_real', 'pos'): 'nn',
    ('sign_real', 'neg_real'): 'nn',
}


def _scope(domains, poly, givens, lemmas):
    names = set(domains)
    for p in (poly, *givens, *lemmas):
        names.update(_vars_of(p))
    return names


def _fresh(name, scope):
    # 空串表示常数，多字符键表示乘积，都不能用作单个新变量。
    return isinstance(name, str) and len(name) == 1 and name not in scope


def _eliminate_implied(var, expr, givens):
    """某个已知等式须为 var-expr 的非零常数倍，因而每个解都满足代换。"""
    diff = add(mono(var), expr, -1)
    return any(g.get(var) and g == _scale(diff, g[var]) for g in givens)


def domain_after_bound(kind, op, threshold):
    """单变量下界约束与当前域取交集（域交集语义，第十一阶段补充第 1 项）。

    约束形如 x >= t 或 x > t（t 为 Fraction）。负下界（如 x >= -5）
    不得把 int/real 提升为非负域；整数性只来自问题域本身。
    返回交集后的域种类（只能在格上变强或保持，绝不凭空变强）。"""
    import math
    is_int, level = _DOMAIN_LATTICE[kind]
    if op == '>=':
        if is_int:
            cand = 2 if math.ceil(threshold) >= 1 else 1 if math.ceil(threshold) == 0 else 0
        else:
            cand = 2 if threshold > 0 else 1 if threshold == 0 else 0
    elif op == '>':
        if is_int:
            lo = math.floor(threshold) + 1
            cand = 2 if lo >= 1 else 1 if lo == 0 else 0
        else:
            cand = 2 if threshold >= 0 else 0
    else:
        return kind
    return _DOMAIN_NAMES[(is_int, max(level, cand))]


def _is_prime_small(n):
    n = int(n)
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def _require_nt_givens_legal(givens, nt_allowed):
    """NT 子证书的每个前提必须可由原题合法获得（补充第 5 项）：
    允许集 = 原题等式/下界语句编码成的 NT 事实 + 目标方程（由调用方
    的分支检查另行要求存在）。nt_allowed 为 None 时不做此项绑定
    （仅内部重放调用）。"""
    if nt_allowed is None:
        return
    import json as _json
    for given in givens:
        require(_json.dumps(given, sort_keys=True) in nt_allowed,
                'NT 子证书前提不在原题合法前提集合内')


def _check_case_coverage(split, var, domains, cases):
    kind = domains.get(var)
    if split == 'sign_int':
        require(kind in ('int', 'nnint', 'posint'), 'sign_int 要求整数变量')
        require([c['pattern'] for c in cases] == ['pos', 'neg'],
                'sign_int 必须恰含 pos/neg 两支')
    elif split == 'zero_int':
        require(kind in ('int', 'nnint', 'posint'), 'zero_int 要求整数变量')
        require([c['pattern'] for c in cases] == ['zero', 'shift_pos', 'neg'],
                'zero_int 必须恰含 zero/shift_pos/neg 三支')
    elif split == 'mod_int':
        require(kind in ('int', 'nnint', 'posint'), 'mod_int 要求整数变量')
        residues = [c.get('residue') for c in cases]
        modulus = cases[0].get('modulus') if cases else None
        require(type(modulus) is int and modulus > 0
                and all(type(r) is int for r in residues)
                and len(residues) == modulus and residues == list(range(modulus)),
                'mod_int 的剩余类必须完整覆盖')
        require(all(type(c.get('modulus')) is int and c.get('modulus') == modulus
                    for c in cases), 'mod_int 模数不一致')
        require(all(c.get('pattern') == 'mod' for c in cases),
                'mod_int 每支必须是 mod 代换')
    elif split == 'sign_real':
        require(kind in ('real', 'int', 'nnint', 'nn', 'pos'), 'sign_real 要求实变量')
        require([c['pattern'] for c in cases] == ['pos', 'neg_real'],
                'sign_real 必须恰含 pos/neg_real 两支')
    else:
        require(False, f'未知分类类型 {split}')


def replay(node, poly, domains, givens, goal_op, lemmas=(), nt_allowed=None,
           goal_modulus=None, descent_rules=GENERIC_RULES):
    """按当前关系重放。整除目标的除数由原题指定，不能从证明节点推断。"""
    rule = node.get('rule')
    if rule == 'nt_kernel_ge':
        require(goal_op == '>=', 'nt_kernel_ge 只用于非负目标')
        from . import ntcheck as _ntcheck
        kcert = node['kernel_cert']
        target_idx = _ntcheck.verify(kcert, expected_domains=dict(domains))
        givens = kcert['givens']
        _require_nt_givens_legal(givens, nt_allowed)
        target_fact = (givens[target_idx] if target_idx < len(givens)
                       else kcert['steps'][target_idx - len(givens)]['fact'])
        require(target_fact.get('kind') == 'ge'
                and decode_poly(target_fact['poly']) == poly,
                'NT 证书目标与当前目标不等')
        return
    if rule == 'nt_kernel':
        require(goal_op == '!=', 'nt_kernel 只用于非等号整数目标')
        from . import ntcheck as _ntcheck
        kcert = node['kernel_cert']
        target_idx = _ntcheck.verify(kcert, expected_domains=dict(domains))
        givens = kcert['givens']
        if nt_allowed is not None:
            import json as _json2
            _goal_eq = _json2.dumps(
                {'kind': 'eq', 'poly': encode_poly(poly)}, sort_keys=True)
            _require_nt_givens_legal(givens, nt_allowed | {_goal_eq})
        target_fact = (givens[target_idx] if target_idx < len(givens)
                       else kcert['steps'][target_idx - len(givens)]['fact'])
        require(target_fact.get('kind') == 'false', 'NT 证书目标必须是 false')
        require(any(g.get('kind') == 'eq' and decode_poly(g['poly']) == poly
                    for g in givens), 'NT 证书的方程前提与目标不等')
        return
    if rule == 'lemma':
        lemma_poly = decode_poly(node['lemma_poly'])
        lemma_op = node['lemma_op']
        # 引理只准等式或非负两类：!= 引理被 lemma_combo 当 >= 引理
        # 使用会把非等号误作非负（11.7 replay）。
        require(lemma_op in ('=', '>='), '引理类型只准 = 或 >=')

        # 引理证明不许使用其他引理（lemmas=()），禁止循环论证
        replay(node['lemma_proof'], lemma_poly, domains, givens, lemma_op, (), nt_allowed, goal_modulus, descent_rules)
        if lemma_op == '=':
            replay(node['child'], poly, domains, givens + [lemma_poly], goal_op, lemmas, nt_allowed, goal_modulus, descent_rules)
        else:
            replay(node['child'], poly, domains, givens, goal_op, lemmas + (lemma_poly,), nt_allowed, goal_modulus, descent_rules)
        return
    if rule == 'lemma_combo':
        require(goal_op == '>=', 'lemma_combo 只用于非负目标')
        eq_coeffs = [Fraction(c) for c in node.get('eq_coeffs', [])]
        ge_coeffs = [Fraction(c) for c in node.get('ge_coeffs', [])]
        require(len(eq_coeffs) == len(givens), '等式组合系数个数不符')
        require(len(ge_coeffs) == len(lemmas), '引理组合系数个数不符')
        require(all(c >= 0 for c in ge_coeffs), '不等式引理系数必须非负')
        total = decode_poly(node['remainder_poly'])
        for coeff, given in zip(eq_coeffs, givens):
            total = add(total, given, coeff)
        for coeff, lemma in zip(ge_coeffs, lemmas):
            total = add(total, lemma, coeff)
        require(total == poly, '引理组合与目标不等')
        replay(node['remainder_cert'], decode_poly(node['remainder_poly']),
               domains, givens, '>=', lemmas, nt_allowed, goal_modulus, descent_rules)
        return
    if rule == 'wamgm':
        require(goal_op == '>=', 'wamgm 只用于非负目标')
        effective = _apply_multiplier(node, poly, domains)
        total = decode_poly(node['remainder_poly'])
        for group in node['groups']:
            weights = [Fraction(w) for w in group['weights']]
            # 权重数必须与单项式数一致且非空：zip 截断会让多余权重
            # 不入账（11.7 replay），权重和=1 的检查也随之失真。
            require(isinstance(group.get('monos'), list) and group['monos']
                    and len(weights) == len(group['monos']),
                    '加权 AM-GM 权重与单项式数量不一致')
            amount = Fraction(group['amount'])
            require(amount > 0 and all(w > 0 for w in weights)
                    and sum(weights) == 1, '权重和必须为 1 且为正')
            variables = sorted({ch for m in group['monos'] for ch in m} | set(group['target']))
            exp_target = _exp_of(group['target'], variables)
            combo = [Fraction(0)] * len(variables)
            for weight, mono_str in zip(weights, group['monos']):
                for v in set(mono_str):
                    require(domains.get(v) in ('nn', 'nnint', 'pos', 'posint')
                            or mono_str.count(v) % 2 == 0,
                            '加权 AM-GM 单项式必须非负')
                mono_exp = _exp_of(mono_str, variables)
                combo = [c + weight * e for c, e in zip(combo, mono_exp)]
                total = add(total, mono(mono_str) if mono_str else {'': Fraction(1)},
                            amount * weight)
            require(all(Fraction(e) == t for e, t in zip(combo, exp_target)),
                    '指数凸组合不等于目标指数')
            total = add(total, mono(group['target']) if group['target'] else {'': Fraction(1)},
                        -amount)
        require(total == effective, '加权 AM-GM 分解与目标不等')
        _check_coeff(decode_poly(node['remainder_poly']), domains)
        return
    if rule == 'scaling_descent':
        require(goal_op == '!=', 'scaling_descent 只用于非等号整数目标')
        modulus, prime = node['modulus'], node['prime']
        require(isinstance(modulus, int) and modulus >= 2
                and _is_prime_small(prime), '缩放模数/素数参数不合法')
        require(decode_poly(node['equation']) == poly, '缩放方程与目标不等')
        degrees = {len(t) for t in poly}
        require(len(degrees) == 1 and degrees.pop() >= 1, '缩放要求齐次方程')
        variables = _vars_of(poly)
        require(all(domains.get(v) == 'posint' for v in variables),
                '缩放要求正整数变量（允许零时齐次方程有零解，不等式为假）')
        require(modulus ** len(variables) <= 300000, '缩放枚举规模过大')
        from itertools import product as _residue_product
        for residues in _residue_product(range(modulus), repeat=len(variables)):
            value = 0
            for term, coeff in poly.items():
                require(coeff.denominator == 1, '缩放要求整系数')
                prod = int(coeff)
                for v, r in zip(variables, residues):
                    prod *= r ** term.count(v)
                value += prod
            if value % modulus == 0:
                require(all(r % prime == 0 for r in residues),
                        '存在不全整除的剩余类，缩放无效')
        return
    if rule == 'descent':
        require(goal_op == '!=', 'descent 只用于非等号整数目标')
        # 通用递降的最小解语义以正整数解为前提；整数域（含零解）不得使用
        require(all(domains.get(v) == 'posint' for v in _vars_of(poly)),
                'descent 要求目标变量均为正整数域')
        from .algebra import parse as _parse_equation
        from .gdcheck import verify as _gd_verify
        equation = _parse_equation(node['equation'])
        require(all(len(x) == 1 for x in equation.names), '统一入口的递降变量必须为单字母')
        converted = {}
        for factors, coeff in equation.polynomial().items():
            mono_str = ''.join(v * e for v, e in factors)
            converted[mono_str] = Fraction(coeff)
        factor = Fraction(node.get('factor', '1'))
        require(factor != 0 and converted,
                '递降整体因子不得为零、方程不得为空')
        require({k: v * factor for k, v in converted.items() if v * factor} == poly,
                '递降方程与目标不等（差一个允许的整体因子）')
        _gd_verify(node['equation'], node['cert'], descent_rules)
        return
    if rule == 'eq_multiply':
        require(goal_op == '=', 'eq_multiply 只用于等式目标')
        factor = decode_poly(node['factor'])
        index = node['given_index']
        require(0 <= index < len(givens), 'eq_multiply 的等式编号越界')
        require(mul_unchecked(factor, givens[index]) == poly,
                'eq_multiply 乘积与目标不等')
        return
    if rule == 'given_combination':
        require(goal_op == '=', 'given_combination 只用于等式目标')
        coeffs = [Fraction(c) for c in node['coeffs']]
        require(len(coeffs) == len(givens), '组合系数与等式个数不符')
        total = {}
        for coeff, given in zip(coeffs, givens):
            total = add(total, given, coeff)
        require(total == poly, '已知等式的组合不等于目标')
        return
    if rule == 'coeff':
        require(goal_op == '>=', 'coeff 节点只用于非负目标')
        effective = _apply_multiplier(node, poly, domains)
        _check_coeff(effective, domains)
        return
    if rule == 'sos':
        require(goal_op == '>=', 'sos 节点只用于非负目标')
        effective = _apply_multiplier(node, poly, domains)
        total = {}
        for square in node['squares']:
            weight = Fraction(square['weight'])
            require(weight >= 0, '平方和权重必须非负')
            body = decode_poly(square['poly'])
            total = add(total, mul_unchecked(body, body), weight)
        remainder = add(effective, total, -1)
        _check_coeff(remainder, domains)
        return
    if rule == 'circuit':
        require(goal_op == '>=', 'circuit 节点只用于非负目标')
        effective = _apply_multiplier(node, poly, domains)
        total = {}
        for circ in node['circuits']:
            amount = Fraction(circ['amount'])
            require(amount > 0, '电路量必须为正')
            # 电路项 amount*(a-b)^2*m 非负的前提是 m 在域内非负：
            # m 的每个变量须域非负或在 m 中偶次出现（11.7 replay）。
            require(isinstance(circ.get('m'), str), '电路因子 m 必须是单项式')
            for v in set(circ['m']):
                require(domains.get(v) in ('nn', 'nnint', 'pos', 'posint')
                        or circ['m'].count(v) % 2 == 0,
                        '电路因子 m 有变量在域内非负依据不足')
            a, b, m = (_mono_poly(circ[k]) for k in ('a', 'b', 'm'))
            diff = add(mul_unchecked(a, a), mul_unchecked(b, b))
            diff = add(diff, mul_unchecked(a, b), -2)
            total = add(total, mul_unchecked(diff, m), amount)
        _check_coeff(add(effective, total, -1), domains)
        return
    if rule == 'identity':
        require(goal_op == '=', 'identity 节点只用于等式目标')
        require(not poly, '展开后不为零多项式')
        return
    if rule == 'product':
        require(goal_op == '>=', 'product 节点只用于非负目标')
        factor = decode_poly(node['factor'])
        quotient = decode_poly(node['quotient'])
        require(mul_unchecked(factor, quotient) == poly, '乘积与目标不等')
        replay(node['factor_cert'], factor, domains, givens, '>=', (), nt_allowed, goal_modulus, descent_rules)
        replay(node['child'], quotient, domains, givens, '>=', lemmas, nt_allowed, goal_modulus, descent_rules)
        return
    if rule == 'eliminate':
        var = node['var']
        expr = decode_poly(node['expr'])
        require(var in domains, '消元变量必须已在域中声明')
        require(not any(var in term for term in expr),
                '消元表达式任一项不能含被消变量')
        require(all(ch in domains for term in expr for ch in term),
                '消元表达式只能含域内变量')
        # 代换必须被某个原始等式直接蕴含（唯一判据见 _eliminate_implied）：
        # 仅某个等式在该代入下化零远远不够——x^2=1 时代入 x=1 同样化零，
        # 却任取了单根（另一根可使结论为假，如自然数域 x^2-3x+2=0 漏 x=1）。
        require(_eliminate_implied(var, expr, givens),
                '消元代换未被原始等式恒等蕴含')
        new_domains = {k: v for k, v in domains.items() if k != var}
        replay(node['child'], _substitute(poly, var, expr), new_domains,
               [_substitute(g, var, expr) for g in givens], goal_op,
               tuple(_substitute(lemma, var, expr) for lemma in lemmas), nt_allowed, goal_modulus, descent_rules)
        return
    if rule == 'shift':
        var = node['var']
        require(domains.get(var) == 'posint', 'shift 只用于整数正变量')
        new_var = node['new_var']
        require(_fresh(new_var, _scope(domains, poly, givens, lemmas)), '平移变量不合法或重名')
        new_domains = {k: v for k, v in domains.items() if k != var}
        new_domains[new_var] = 'nnint'
        replay(node['child'], _substitute(poly, var, _shift(new_var, 1)),
               new_domains, [_substitute(g, var, _shift(new_var, 1)) for g in givens],
               goal_op, tuple(_substitute(lemma, var, _shift(new_var, 1)) for lemma in lemmas), nt_allowed, goal_modulus, descent_rules)
        return
    if rule == 'case_split':
        var = node['var']
        cases = node['cases']
        split = node['split']
        _check_case_coverage(split, var, domains, cases)
        scope = _scope(domains, poly, givens, lemmas)
        for case in cases:
            pattern, name = case['pattern'], case.get('new_var')
            if pattern == 'zero':
                require(name is None, '零分支不得声明新变量')
                expected = {}
            else:
                require(_fresh(name, scope), '分类新变量在作用域内不新鲜')
                expected = {name: _CASE_SPLIT_DOMAINS[split, pattern]}
            require(case.get('domains', expected) == expected, '分类分支新变量域与规则重建不一致')
            subst = _expected_subst(pattern, var, name,
                                    case.get('residue', 0), case.get('modulus', 0))
            require(decode_poly(case['subst']) == subst, '分类代入与模式不一致')
            new_domains = {k: v for k, v in domains.items() if k != var}
            new_domains.update(expected)
            replay(case['child'], _substitute(poly, var, subst), new_domains,
                   [_substitute(g, var, subst) for g in givens], goal_op,
                   tuple(_substitute(lemma, var, subst) for lemma in lemmas), nt_allowed, goal_modulus, descent_rules)
        return
    if rule == 'order_cases':
        variables = node['vars']
        domains = dict(domains)
        require(isinstance(variables, list) and variables
                and len(set(variables)) == len(variables)
                and all(v in domains for v in variables),
                '大小分类变量须互不重复且都在作用域内')
        expected_orders = set(node['branches'])
        from itertools import permutations
        require(expected_orders == {''.join(p) for p in permutations(variables)},
                '大小分类分支不完整')
        scope_vars = _scope(domains, poly, givens, lemmas)
        for perm_str, branch in node['branches'].items():
            perm = list(perm_str)
            gaps = branch['gaps']
            require(len(gaps) == len(perm) - 1, '间隙变量个数不对')
            # 间隙变量须在整个作用域新鲜且两两不同：与已有变量/被排
            # 变量重名会让顺序代入自相覆盖，重复还会使差分参数化失效。
            require(isinstance(gaps, list) and all(_fresh(g, scope_vars) for g in gaps)
                    and len(set(gaps)) == len(gaps), '间隙变量不新鲜或重复')
            new_domains = {k: v for k, v in domains.items() if k not in variables}
            env = {}
            for i, var in enumerate(perm):
                expr = {perm[-1]: Fraction(1)} if i == len(perm) - 1 else None
                if expr is None:
                    expr = {perm[-1]: Fraction(1)}
                    for gap in gaps[i:]:
                        expr = add(expr, mono(gap))
                env[var] = expr
                if i == len(perm) - 1:
                    new_domains[var] = domains[var]
            for gap in gaps:
                new_domains[gap] = 'nnint' if domains[perm[-1]] in ('int', 'nnint', 'posint') else 'nn'
            substituted = poly
            substituted_givens = list(givens)
            substituted_lemmas = list(lemmas)
            for var in perm:
                substituted = _substitute(substituted, var, env[var])
                substituted_givens = [_substitute(g, var, env[var])
                                      for g in substituted_givens]
                substituted_lemmas = [_substitute(lemma, var, env[var])
                                      for lemma in substituted_lemmas]
            replay(branch['child'], substituted, new_domains,
                   substituted_givens, goal_op, tuple(substituted_lemmas),
                   nt_allowed, goal_modulus, descent_rules)
        return
    if rule == 'residue_divide':
        require(goal_op == '|', 'residue_divide 只用于整除目标')
        modulus = node['modulus']
        require(type(modulus) is int and modulus > 0, '模数必须为正整数')
        # 必须绑定原题除数：节点自选小除数（如原题 4|x 而节点用 2）
        # 时按小除数剩余类验证推不出原结论。
        require(modulus == goal_modulus, '剩余类模数与原题除数不符')
        var = node['var']
        require(domains.get(var) in _INT_KINDS,
                'residue_divide 要求整数变量')
        declared = node.get('residues')
        require(isinstance(declared, list)
                and len(declared) == modulus
                and all(type(r) is int for r in declared)
                and len(set(declared)) == modulus
                and set(declared) == set(range(modulus)),
                '剩余类声明不完整或重复')
        cases = node['cases']
        require(isinstance(cases, list) and len(cases) == modulus,
                '剩余分类支数与模数不符')
        actual = [case.get('residue') for case in cases]
        require(all(type(r) is int for r in actual)
                and len(set(actual)) == modulus
                and set(actual) == set(range(modulus)),
                '剩余分类实际代换不完整或重复')
        scope = _scope(domains, poly, givens, lemmas)
        for case in cases:
            require(case.get('modulus', modulus) == modulus,
                    '剩余分类支模数与原题除数不符')
            new_var = case['new_var']
            require(_fresh(new_var, scope), '带余除法新变量在作用域内不新鲜')
            subst = _expected_subst('mod', var, new_var,
                                    case['residue'], modulus)
            require(decode_poly(case['subst']) == subst, '同余代入与模式不一致')
            substituted = _substitute(poly, var, subst)
            for term, coeff in substituted.items():
                require(coeff.denominator == 1 and int(coeff) % modulus == 0,
                        f'代入后系数 {coeff} 不被 {modulus} 整除')
        return
    require(False, f'未知规则 {rule}')


def verify(goal, certificate, given='', domain='real', *, descent_rules=GENERIC_RULES):
    """按原题独立重放证书。返回最长分支深度（计数见 replay 的节点数由调用方另行统计时可忽略）。"""
    try:
        from .qformula import arithmetic_context, quantified_context
        context = quantified_context(goal, given)
        if context is not None:
            from .qcheck import verify as verify_quantified
            require(verify_quantified(goal, certificate, context, domain,
                                      descent_rules=descent_rules), '量化证明无效')
            # 量化子证明在统一核验树中占一个节点。
            return 1
        # given 列表按换行拼成文本后与字符串同义；仅 qcheck 形状证书
        # （proof 带 kind）走算术路径，旧 proofcheck 证书语义不变。
        given_text = '\n'.join(given) if isinstance(given, (list, tuple)) else given
        if (arithmetic_context(goal, given, domain)
                and isinstance(certificate, dict)
                and set(certificate) == {'goal', 'given', 'domain', 'proof'}
                and isinstance(certificate.get('proof'), dict)
                and certificate['proof'].get('kind') in ('proved', 'counterexample', 'roots')):
            from .qcheck import verify as verify_arithmetic
            require(verify_arithmetic(goal, certificate, given_text, domain,
                                      descent_rules=descent_rules), '算术证明无效')
            return 1
        problem = parse_problem(goal, given, domain)
        require(set(certificate) == {'goal', 'given', 'domain', 'proof'},
                '证书字段不完整')
        require(certificate['goal'] == problem.goal.source
                and certificate['given'] == problem.header()['given']
                and certificate['domain'] == problem.domain,
                '证书与原题不符')
        node = certificate['proof']
        if node.get('rule') == 'counterexample':
            values = {k: Fraction(v) for k, v in node['values'].items()}
            require(set(values) == set(problem.names), '反例变量不完整')
            # 反例必须落在问题声明的变量域内且满足整数性（补充第 4 项）
            for name, value in values.items():
                if problem.domain == 'integer':
                    require(value.denominator == 1, '反例不满足整数域')
                elif problem.domain == 'positive':
                    require(value.denominator == 1 and value > 0,
                            '反例不满足正整数域')
                elif problem.domain == 'natural':
                    require(value.denominator == 1 and value >= 0,
                            '反例不满足自然数域')
            env = {x: values.get(x, Fraction(0)) for x in problem.names}
            # 反例须落在原式定义域内：分母为零点上原式无意义，
            # 通分后的 fact 在该点为假也不能据此否证（x/x>0 在 x=0）。
            require(problem.defined(env), '反例不在原式定义域内')
            for statement in problem.given:
                require(statement.fact.holds(env), '反例不满足已知条件')
            require(not problem.goal.fact.holds(env), '反例未推翻结论')
            return 1
        domains = {}
        initial = {'real': 'real', 'integer': 'int',
                   'natural': 'nnint', 'positive': 'posint'}[problem.domain]
        for name in problem.names:
            domains[name] = initial
        # 多条单变量下界约束逐条与当前域取交集（不得覆盖、不得凭空变强）
        for statement in problem.given:
            fact = statement.fact
            var_terms = [(t, c) for t, c in fact.p.items() if len(t) == 1]
            const = fact.p.get('', Fraction(0))
            if len(var_terms) == 1 and var_terms[0][1] == 1 and \
                    set(fact.p) <= {var_terms[0][0], ''} and fact.op in ('>=', '>'):
                term = var_terms[0][0]
                domains[term] = domain_after_bound(domains[term], fact.op, -const)
        # 与搜索侧 _initial_domains 同口径：显式非零前提与原式定义域
        # 中的单变量单项非零条件在非负域上把域收紧为正域。
        assumed_nonzero = [s.fact.p for s in problem.given if s.fact.op == '!=']
        for statement in (*problem.given, problem.goal):
            assumed_nonzero.extend(statement.nonzero)
        for poly in assumed_nonzero:
            nz_var = nonzero_monomial_var(poly)
            if nz_var in domains:
                if domains[nz_var] == 'nnint':
                    domains[nz_var] = 'posint'
                elif domains[nz_var] == 'nn':
                    domains[nz_var] = 'pos'
        givens = [s.fact.p for s in problem.given if s.fact.op == '=']
        import json as _json3
        nt_allowed = set()
        for _statement in problem.given:
            if _statement.fact.op == '=':
                _nt_fact = {'kind': 'eq',
                            'poly': encode_poly(_statement.fact.p)}
            elif _statement.fact.op in ('>=', '>'):
                _nt_fact = {'kind': 'ge',
                            'poly': encode_poly(_statement.fact.p)}
            else:
                continue
            nt_allowed.add(_json3.dumps(_nt_fact, sort_keys=True))
        replay(node, problem.goal.fact.p, domains, givens, problem.goal.fact.op,
               nt_allowed=nt_allowed,
               goal_modulus=problem.goal.fact.modulus or None, descent_rules=descent_rules)
        return 1
    except InvalidProof:
        raise
    except (ValueError, TypeError, KeyError, AttributeError) as error:
        raise InvalidProof(f'证书格式错误：{error}') from error
