"""初等数论事实证书的独立核验器（第八阶段）。

事实语言：任意整数多项式之间的等式/不等式、整除、互素、gcd 界、
同余、素因子赋值、完全幂、非零。每条规则只做三件事：
检查前提事实的形状、精确展开恒等式、有限剩余类枚举。
不调用搜索代码；有限枚举只用于同余类规则，枚举范围由
证书中的模数和变量数决定且有上限。
"""
from fractions import Fraction
from itertools import product

from .proofcheck import decode_poly, encode_poly
from .statement import add, mul_unchecked, power


class InvalidProof(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidProof(message)


def _poly_sum(polys, coeffs=None):
    total = {}
    for i, p in enumerate(polys):
        total = add(total, p, Fraction(1) if coeffs is None else coeffs[i])
    return total


def _poly_prod(polys):
    out = {'': Fraction(1)}
    for p in polys:
        out = mul_unchecked(out, p)
    return out


def _exp_of(term, variables):
    return tuple(term.count(v) for v in variables)


def _residue_tuples(eq_polys, variables, modulus):
    for residues in product(range(modulus), repeat=len(variables)):
        env = dict(zip(variables, residues))
        ok = True
        for poly in eq_polys:
            value = 0
            for term, coeff in poly.items():
                if coeff.denominator != 1:
                    return
                prod = int(coeff)
                for var, residue in env.items():
                    prod *= residue ** term.count(var)
                value += prod
            if value % modulus != 0:
                ok = False
                break
        if ok:
            yield env


def _prime_factors(n):
    n = abs(int(n))
    out = []
    d = 2
    while d * d <= n and n > 1:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def _pair_key(a_json, b_json):
    import json as _json
    return tuple(sorted([_json.dumps(a_json, sort_keys=True),
                         _json.dumps(b_json, sort_keys=True)]))


def _const_value(poly):
    if set(poly) <= {''}:
        return poly.get('', Fraction(0))
    return None


def derive(rule, premises, aux, domains):
    """由前提事实与辅助数据构造结论事实；规则不适用时返回 None。"""
    try:
        return _derive(rule, premises, aux, domains)
    except (InvalidProof, KeyError, TypeError, ValueError, ZeroDivisionError):
        return None


def _derive(rule, premises, aux, domains):
    if rule == 'eq_multiply':
        require(len(premises) == 1 and premises[0]['kind'] == 'eq', '前提必须是等式')
        factor = decode_poly(aux['factor'])
        return {'kind': 'eq', 'poly': encode_poly(mul_unchecked(decode_poly(premises[0]['poly']), factor))}
    if rule == 'eq_linear_combination':
        require(all(p['kind'] == 'eq' for p in premises), '前提必须是等式')
        coeffs = [Fraction(c) for c in aux['coeffs']]
        require(len(coeffs) == len(premises), '组合系数个数不符')
        total = {}
        for coeff, premise in zip(coeffs, premises):
            total = add(total, decode_poly(premise['poly']), coeff)
        return {'kind': 'eq', 'poly': encode_poly(total)}
    if rule == 'factor_eq':
        factors = [decode_poly(f) for f in aux['factors']]
        expr = decode_poly(aux['expr'])
        product = _poly_prod(factors)
        if premises:
            require(len(premises) == 1 and premises[0]['kind'] == 'eq', '前提必须是等式')
            require(add(product, expr, -1) == decode_poly(premises[0]['poly']),
                    '分解与等式前提不匹配')
        else:
            require(product == expr, '分解乘积不等于表达式')
        return {'kind': 'eq_factored',
                'factors': [encode_poly(f) for f in factors], 'expr': encode_poly(expr)}
    if rule == 'gcd_bound':
        a = decode_poly(aux['a'])
        b = decode_poly(aux['b'])
        bound = decode_poly(aux['bound'])
        u = decode_poly(aux['u'])
        v = decode_poly(aux['v'])
        require(add(mul_unchecked(u, a), mul_unchecked(v, b)) == bound,
                'Bezout 恒等式不成立')
        return {'kind': 'gcd_dvd', 'a': encode_poly(a), 'b': encode_poly(b),
                'bound': encode_poly(bound)}
    if rule == 'gcd_reduce_coprime':
        require(len(premises) == 2, '需要 gcd 界与互素前提')
        bound_fact, coprime_fact = premises
        require(bound_fact['kind'] == 'gcd_dvd' and coprime_fact['kind'] == 'coprime',
                '前提类型不符')
        const = int(aux['const'])
        u = decode_poly(aux['u'])
        v = decode_poly(aux['v'])
        a = decode_poly(aux['a'])
        b = decode_poly(aux['b'])
        require(decode_poly(bound_fact['bound'])
                == _poly_prod([{'' : Fraction(const)}, u, v]), '界的分解不符')
        require(add(u, v) == a
                and _pair_key(encode_poly(u), encode_poly(v))
                == _pair_key(coprime_fact['a'], coprime_fact['b']), '互素前提不匹配')
        return {'kind': 'gcd_dvd', 'a': encode_poly(a), 'b': encode_poly(b),
                'bound': encode_poly({'': Fraction(const)})}
    if rule == 'coprime_of_gcd_bound':
        require(premises and premises[0]['kind'] == 'gcd_dvd', '前提必须是 gcd 界')
        bound = _const_value(decode_poly(premises[0]['bound']))
        require(bound is not None and bound.denominator == 1 and int(bound) != 0,
                'gcd 界必须是非零整数常数')
        primes = _prime_factors(int(bound))
        a = decode_poly(premises[0]['a'])
        b = decode_poly(premises[0]['b'])
        for prime in primes:
            require(any(p['kind'] == 'not_divides'
                        and decode_poly(p['divisor']) == {'': Fraction(prime)}
                        and decode_poly(p['expr']) == a for p in premises[1:]),
                    f'缺素数 {prime} 的不整除前提')
        return {'kind': 'coprime', 'a': encode_poly(a), 'b': encode_poly(b)}
    if rule in ('mod_enum_congruent', 'mod_enum_not_congruent', 'mod_enum_not_divides',
                'mod_enum_exists', 'mod_enum_not_both'):
        return _derive_mod_enum(rule, premises, aux, domains)
    if rule == 'congruent_reduce':
        require(premises[0]['kind'] == 'congruent', '前提必须是同余')
        modulus = int(aux['modulus'])
        require(premises[0]['modulus'] % modulus == 0, '新模数必须整除原模数')
        return {'kind': 'congruent', 'expr': premises[0]['expr'],
                'modulus': modulus, 'residue': premises[0]['residue'] % modulus}
    if rule == 'divides_weaken':
        require(premises[0]['kind'] == 'divides', '前提必须是整除')
        big = _const_value(decode_poly(premises[0]['divisor']))
        small = _const_value(decode_poly(aux['divisor']))
        require(big is not None and small is not None and small != 0
                and int(big) % int(small) == 0, '新除数必须整除原除数')
        return {'kind': 'divides', 'divisor': aux['divisor'], 'expr': premises[0]['expr']}
    if rule == 'divides_of_congruent':
        require(premises[0]['kind'] == 'congruent' and premises[0]['residue'] == 0,
                '前提必须为同余到 0')
        return {'kind': 'divides', 'divisor': encode_poly({'': Fraction(premises[0]['modulus'])}),
                'expr': premises[0]['expr']}
    if rule == 'congruent_add':
        require(len(premises) == 2 and all(p['kind'] == 'congruent' for p in premises),
                '前提必须是同余')
        require(premises[0]['modulus'] == premises[1]['modulus'], '模数必须相同')
        expr = add(decode_poly(premises[0]['expr']), decode_poly(premises[1]['expr']))
        modulus = premises[0]['modulus']
        residue = (premises[0]['residue'] + premises[1]['residue']) % modulus
        return {'kind': 'congruent', 'expr': encode_poly(expr), 'modulus': modulus,
                'residue': residue}
    if rule == 'divides_add':
        require(len(premises) == 2 and all(p['kind'] == 'divides' for p in premises)
                and premises[0]['divisor'] == premises[1]['divisor'], '前提必须是同除数整除')
        expr = add(decode_poly(premises[0]['expr']), decode_poly(premises[1]['expr']))
        return {'kind': 'divides', 'divisor': premises[0]['divisor'],
                'expr': encode_poly(expr)}
    if rule == 'divides_trans':
        require(len(premises) == 2 and all(p['kind'] == 'divides' for p in premises)
                and premises[0]['expr'] == premises[1]['divisor'], '前提链不匹配')
        return {'kind': 'divides', 'divisor': premises[0]['divisor'],
                'expr': premises[1]['expr']}
    if rule == 'valuation_product':
        require(len(premises) == 2 and all(p['kind'] == 'valuation_eq' for p in premises)
                and premises[0]['prime'] == premises[1]['prime'], '前提必须是同素数赋值')
        expr = mul_unchecked(decode_poly(premises[0]['expr']), decode_poly(premises[1]['expr']))
        return {'kind': 'valuation_eq', 'prime': premises[0]['prime'],
                'expr': encode_poly(expr),
                'bound': premises[0]['bound'] + premises[1]['bound']}
    if rule == 'valuation_pow':
        require(premises[0]['kind'] == 'valuation_eq', '前提必须是赋值等式')
        k = int(aux['power'])
        expr = power(decode_poly(premises[0]['expr']), k)
        return {'kind': 'valuation_eq', 'prime': premises[0]['prime'],
                'expr': encode_poly(expr), 'bound': premises[0]['bound'] * k}
    if rule == 'valuation_sum_eq':
        require(len(premises) == 3 and premises[0]['kind'] == 'valuation_eq'
                and premises[1]['kind'] == 'valuation_eq' and premises[2]['kind'] == 'eq',
                '前提类型不符')
        s, t = premises[0]['bound'], premises[1]['bound']
        require(s < t, '求和赋值公式要求两赋值不同')
        c_poly = add(decode_poly(premises[2]['poly']), decode_poly(premises[0]['expr']),
                     1)
        c_poly = add(c_poly, decode_poly(premises[1]['expr']), 1)
        return {'kind': 'valuation_eq', 'prime': premises[0]['prime'],
                'expr': encode_poly(c_poly), 'bound': s}
    if rule == 'valuation_ge_sum':
        require(len(premises) == 3 and premises[0]['kind'] == 'valuation_eq'
                and premises[1]['kind'] == 'valuation_eq' and premises[2]['kind'] == 'eq'
                and premises[0]['bound'] == premises[1]['bound'], '前提类型不符')
        c_poly = add(decode_poly(premises[2]['poly']), decode_poly(premises[0]['expr']), 1)
        c_poly = add(c_poly, decode_poly(premises[1]['expr']), 1)
        return {'kind': 'valuation_ge', 'prime': premises[0]['prime'],
                'expr': encode_poly(c_poly), 'bound': premises[0]['bound']}
    if rule == 'valuation_ge_of_eq':
        require(premises[0]['kind'] == 'valuation_eq', '前提必须是赋值等式')
        bound = int(aux.get('bound', premises[0]['bound']))
        require(bound <= premises[0]['bound'], '弱化界不能超过原界')
        return {'kind': 'valuation_ge', 'prime': premises[0]['prime'],
                'expr': premises[0]['expr'], 'bound': bound}
    if rule == 'perfect_power_extract':
        require(premises and premises[0]['kind'] == 'eq_factored'
                and any(p['kind'] == 'perfect_power' for p in premises), '前提类型不符')
        factored = premises[0]
        power_fact = next(p for p in premises if p['kind'] == 'perfect_power')
        require(power_fact['expr'] == factored['expr'], '完全幂前提与分解表达式不符')
        index = int(aux['factor_index'])
        factors = factored['factors']
        require(0 <= index < len(factors), '因子编号越界')
        for j in range(len(factors)):
            if j == index:
                continue
            require(any(p['kind'] == 'coprime'
                        and _pair_key(p['a'], p['b'])
                        == _pair_key(factors[index], factors[j])
                        for p in premises), '缺因子互素前提')
        return {'kind': 'perfect_power', 'expr': factors[index],
                'power': power_fact['power']}
    if rule == 'extract_root':
        require(premises[0]['kind'] == 'perfect_power', '前提必须是完全幂')
        k = premises[0]['power']
        new_var = aux['new_var']
        body = power({new_var: Fraction(1)}, k)
        poly = add(decode_poly(premises[0]['expr']), body, -1)
        return {'kind': 'eq', 'poly': encode_poly(poly)}
    if rule == 'substitute_mod':
        require(premises[0]['kind'] == 'congruent', '前提必须为同余')
        cong = premises[0]
        var = cong['expr']
        require(len(var) == 1 and Fraction(list(var.values())[0]) == 1 and len(next(iter(var))) == 1,
                'substitute_mod 要求单变量同余')
        name = next(iter(var))
        modulus, residue = cong['modulus'], cong['residue']
        new_var = aux['new_var']
        body = add({name: Fraction(1)},
                   add({new_var: Fraction(modulus)}, {'': Fraction(residue)}), -1)
        return {'kind': 'eq', 'poly': encode_poly(body)}
    if rule == 'nonzero_of_valuation_eq':
        require(premises[0]['kind'] == 'valuation_eq', '前提必须是赋值等式')
        return {'kind': 'nonzero', 'poly': premises[0]['expr']}
    if rule == 'gcd_eq_of_bound':
        require(len(premises) == 3 and premises[0]['kind'] == 'gcd_dvd', '前提类型不符')
        bound = _const_value(decode_poly(premises[0]['bound']))
        g = int(aux['value'])
        require(bound is not None and bound.denominator == 1 and g != 0
                and int(bound) % g == 0, 'gcd 值必须整除界')
        for premise in premises[1:]:
            require(premise['kind'] == 'divides'
                    and decode_poly(premise['divisor']) == {'': Fraction(g)}, '缺整除前提')
        return {'kind': 'gcd_eq', 'a': premises[0]['a'], 'b': premises[0]['b'],
                'value': encode_poly({'': Fraction(g)})}
    if rule == 'exactly_one_of_exists':
        require(len(premises) == 2 and premises[0]['kind'] == 'exists_divides'
                and premises[1]['kind'] == 'not_both_divides'
                and premises[0]['prime'] == premises[1]['prime']
                and premises[0]['exprs'] == premises[1]['exprs'], '前提不匹配')
        return {'kind': 'exactly_one_divides', 'prime': premises[0]['prime'],
                'exprs': premises[0]['exprs']}
    raise InvalidProof(f'未知规则 {rule}')


def _derive_mod_enum(rule, premises, aux, domains):
    eq_polys = []
    variables = set(aux.get('variables', []))
    for premise in premises:
        require(premise['kind'] == 'eq', '模枚举前提必须是等式')
        poly = decode_poly(premise['poly'])
        require(all(c.denominator == 1 for c in poly.values()), '模枚举要求整系数')
        eq_polys.append(poly)
        variables.update(ch for term in poly for ch in term)
    exprs = []
    if rule == 'mod_enum_congruent':
        exprs = [decode_poly(aux['expr'])]
        claimed_modulus = int(aux['modulus'])
    elif rule == 'mod_enum_not_congruent':
        exprs = [decode_poly(aux['expr'])]
        claimed_modulus = int(aux['modulus'])
    elif rule == 'mod_enum_not_divides':
        exprs = [decode_poly(aux['expr'])]
        claimed_modulus = int(aux['prime'])
    elif rule == 'mod_enum_exists':
        exprs = [decode_poly(e) for e in aux['exprs']]
        claimed_modulus = int(aux['prime'])
    elif rule == 'mod_enum_not_both':
        exprs = [decode_poly(e) for e in aux['exprs']]
        claimed_modulus = int(aux['prime'])
    for expr in exprs:
        require(all(c.denominator == 1 for c in expr.values()),
                '模枚举要求整系数表达式')
        variables.update(ch for term in expr for ch in term)
    variables = sorted(variables)
    require(all(domains.get(v) in ('int', 'nnint', 'pos', 'posint') for v in variables),
            '模枚举要求整数变量')
    enum_modulus = int(aux['enum_modulus'])
    require(enum_modulus % claimed_modulus == 0, '枚举模数必须是声明模数的倍数')
    require(enum_modulus ** len(variables) <= 300000, '模枚举规模过大')
    tuples = list(_residue_tuples(eq_polys, variables, enum_modulus))
    if rule == 'mod_enum_congruent':
        residues = set()
        expr = decode_poly(aux['expr'])
        for env in tuples:
            total = 0
            for term, coeff in expr.items():
                prod = int(coeff)
                for var, residue in env.items():
                    prod *= residue ** term.count(var)
                total += prod
            residues.add(total % claimed_modulus)
        require(len(residues) == 1, '同余值不唯一')
        residue = residues.pop()
        require(residue == int(aux['residue']), '同余残数不符')
        return {'kind': 'congruent', 'expr': aux['expr'],
                'modulus': claimed_modulus, 'residue': residue}
    if rule == 'mod_enum_not_congruent':
        expr = decode_poly(aux['expr'])
        residues = set()
        for env in tuples:
            total = 0
            for term, coeff in expr.items():
                prod = int(coeff)
                for var, residue in env.items():
                    prod *= residue ** term.count(var)
                total += prod
            residues.add(total % claimed_modulus)
        require(int(aux['residue']) not in residues, '该残数实际出现')
        return {'kind': 'not_congruent', 'expr': aux['expr'],
                'modulus': claimed_modulus, 'residue': int(aux['residue'])}
    if rule == 'mod_enum_not_divides':
        expr = decode_poly(aux['expr'])
        prime = claimed_modulus
        for env in tuples:
            total = 0
            for term, coeff in expr.items():
                prod = int(coeff)
                for var, residue in env.items():
                    prod *= residue ** term.count(var)
                total += prod
            require(total % prime != 0, '存在被整除的剩余类')
        return {'kind': 'not_divides', 'divisor': encode_poly({'': Fraction(prime)}),
                'expr': aux['expr']}
    if rule == 'mod_enum_exists':
        prime = claimed_modulus
        for env in tuples:
            values = []
            for expr in exprs:
                total = 0
                for term, coeff in expr.items():
                    prod = int(coeff)
                    for var, residue in env.items():
                        prod *= residue ** term.count(var)
                    total += prod
                values.append(total)
            require(any(v % prime == 0 for v in values), '存在无一整除的剩余类')
        return {'kind': 'exists_divides', 'prime': prime,
                'exprs': [encode_poly(e) for e in exprs]}
    # not_both
    prime = claimed_modulus
    require(len(exprs) == 2, 'not_both 需要两个表达式')
    for env in tuples:
        values = []
        for expr in exprs:
            total = 0
            for term, coeff in expr.items():
                prod = int(coeff)
                for var, residue in env.items():
                    prod *= residue ** term.count(var)
                total += prod
            values.append(total)
        require(not all(v % prime == 0 for v in values), '存在两者皆整除的剩余类')
    return {'kind': 'not_both_divides', 'prime': prime,
            'exprs': [encode_poly(e) for e in exprs]}


def _eval_residue(term, env):
    value = 1
    for var, residue in env.items():
        value *= residue ** term.count(var)
    return value


def verify(cert):
    """重放证书。cert = {givens, domains, steps, target}，返回目标下标。"""
    try:
        facts = [dict(f) for f in cert['givens']]
        domains = dict(cert['domains'])
        for step in cert['steps']:
            premises = []
            for index in step['premises']:
                require(isinstance(index, int) and 0 <= index < len(facts),
                        '前提编号越界')
                premises.append(facts[index])
            derived = derive(step['rule'], premises, step.get('aux', {}), domains)
            require(derived is not None, f"规则 {step['rule']} 不适用")
            require(derived == step['fact'], f"规则 {step['rule']} 结论与记录不符")
            if step['rule'] in ('extract_root', 'substitute_mod'):
                new_var = step.get('aux', {}).get('new_var')
                if new_var:
                    domains[new_var] = 'int'
            facts.append(derived)
        target = cert['target']
        require(isinstance(target, int) and 0 <= target < len(facts), '目标下标越界')
        return target
    except InvalidProof:
        raise
    except (ValueError, TypeError, KeyError, AttributeError) as error:
        raise InvalidProof(f'NT 证书格式错误：{error}') from error
