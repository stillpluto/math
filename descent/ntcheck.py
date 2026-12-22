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
from .statement import add, degree_in, leading_coeff_in, mul_unchecked, power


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


def _prime_power_factors(n):
    out = {}
    d = 2
    n = abs(int(n))
    while d * d <= n and n > 1:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def _vp_int(n, prime):
    if n == 0 or prime < 2:
        return None
    n = abs(int(n))
    count = 0
    while n % prime == 0:
        n //= prime
        count += 1
    return count


def _is_prime(n):
    n = int(n)
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def _const_int(poly):
    value = _const_value(poly)
    require(value is not None and value.denominator == 1, '须为整数常数多项式')
    return int(value)


def _require_nonzero_poly(poly):
    require(bool(poly), '模数/因子不得为零多项式')


def _eval_poly_mod(poly, env, modulus):
    total = 0
    for term, coeff in poly.items():
        if coeff.denominator != 1:
            return None
        prod = int(coeff)
        for var, residue in env.items():
            prod *= residue ** term.count(var)
        total += prod
    return total % modulus


def _alloc_feasible_residues(factors_count, power, pair_bounds, val_eq, val_ge, prime, val_mod=None):
    """枚举 (r_0..r_{n-1}) 满足: 和 ≡0 (mod k), 每对不同时超过界, 赋值前提。"""
    feasible = []
    for residues in product(range(power), repeat=factors_count):
        if sum(residues) % power:
            continue
        ok = True
        for (i, j), bound in pair_bounds.items():
            if residues[i] > bound and residues[j] > bound:
                ok = False
                break
            if val_ge.get(i, -1) > bound and residues[j] > bound:
                ok = False
                break
            if val_ge.get(j, -1) > bound and residues[i] > bound:
                ok = False
                break
        if not ok:
            continue
        for i, bound in val_eq.items():
            if residues[i] != bound % power:
                ok = False
                break
        if val_mod:
            for i, residue in val_mod.items():
                if residues[i] != residue % power:
                    ok = False
                    break
        if ok:
            feasible.append(residues)
    return feasible


def _derive_power_allocate(premises, aux, domains):
    factored = next((p for p in premises if p['kind'] == 'eq_factored'), None)
    power_fact = next((p for p in premises if p['kind'] == 'perfect_power'), None)
    require(factored is not None and power_fact is not None, '缺分解或完全幂前提')
    require(power_fact['expr'] == factored['expr'], '完全幂对象与分解右端不符')
    k = _require_int_power(power_fact['power'])
    factors = factored['factors']
    index = aux['factor_index']
    constant = aux['constant']
    require(type(index) is int and 0 <= index < len(factors), '分配因子下标越界')
    require(type(constant) is int, '分配常数须为整数')
    for factor in factors:
        _require_int_poly(decode_poly(factor), domains, '完全幂因子')
    require(constant > 0, '分配常数须为正')
    if k % 2 == 0:
        require(any(p['kind'] == 'ge' and p['poly'] == factors[index] for p in premises),
                '偶次幂分配需要因子非负前提')
    bound_by_pair = {}
    bad_primes = set()
    for premise in premises:
        if premise['kind'] != 'gcd_dvd':
            continue
        bound = _const_value(decode_poly(premise['bound']))
        require(bound is not None and bound.denominator == 1 and bound != 0,
                'gcd 界必须是常数')
        # 以下边界按因子在 factors 中的位置匹配
        idx_a = factors.index(premise['a']) if premise['a'] in factors else None
        idx_b = factors.index(premise['b']) if premise['b'] in factors else None
        if idx_a is None or idx_b is None:
            continue
        bad_primes.update(_prime_factors(int(bound)))
        bound_by_pair[(idx_a, idx_b)] = int(bound)
    for i in range(len(factors)):
        for j in range(i + 1, len(factors)):
            require((i, j) in bound_by_pair or (j, i) in bound_by_pair,
                    '缺因子对的 gcd 界前提')
    for prime in _prime_factors(constant):
        require(prime in bad_primes, '常数的素因子必须来自 gcd 界')
    for prime in bad_primes:
        pair_bounds = {}
        for (i, j), bound in bound_by_pair.items():
            pair_bounds[(i, j)] = _vp_int(bound, prime)
            pair_bounds[(j, i)] = _vp_int(bound, prime)
        val_eq = {}
        val_ge = {}
        val_mod = {}
        for premise in premises:
            if premise.get('kind') == 'valuation_mod' and premise.get('prime') == prime \
                    and premise.get('expr') in factors:
                # v ≡ r (mod m) 只有在 k | m 时才能确定 v mod k。
                modulus = premise['modulus']
                require(type(modulus) is int and modulus > 0 and modulus % k == 0,
                        '赋值剩余类模数不足以确定幂次剩余类')
                val_mod[factors.index(premise['expr'])] = premise['residue']
            if premise.get('prime') != prime:
                continue
            if premise['kind'] == 'valuation_eq' and premise['expr'] in factors:
                val_eq[factors.index(premise['expr'])] = premise['bound']
            if premise['kind'] == 'valuation_ge' and premise['expr'] in factors:
                val_ge[factors.index(premise['expr'])] = premise['bound']
        feasible = _alloc_feasible_residues(len(factors), k, pair_bounds,
                                            val_eq, val_ge, prime, val_mod)
        require(feasible, '剩余类约束无可行分配')
        possible = {t[index] for t in feasible}
        require(len(possible) == 1, '该因子的赋值剩余类不唯一')
        require(_vp_int(constant, prime) == possible.pop(),
                '分配常数与剩余类不符')
    return {'kind': 'alloc_power', 'expr': factors[index], 'power': k,
            'constant': encode_poly({'': Fraction(constant)})}


def _canon_fact(fact):
    import json
    return json.dumps(fact, sort_keys=True)


def _fact_vars(fact):
    vars_ = set()
    for constraint in fact.get('constraints') or []:
        vars_.update(_fact_vars(constraint))
    for key in ('poly', 'expr', 'a', 'b', 'c', 'd', 'bound', 'divisor', 'value', 'modpoly'):
        value = fact.get(key)
        if isinstance(value, dict):
            vars_.update(ch for term in value for ch in term)
    if fact.get('kind') == 'eq_factored':
        for factor in fact.get('factors', []):
            if isinstance(factor, dict):
                vars_.update(ch for term in factor for ch in term)
    if fact.get('kind') in ('exists_divides', 'not_both_divides'):
        for expr in fact.get('exprs', []):
            if isinstance(expr, dict):
                vars_.update(ch for term in expr for ch in term)
    return vars_


def _is_homogeneous(poly):
    return len({len(term) for term in poly}) <= 1


def _substituted_fact(fact, mapping):
    """把事实中全部多项式按 mapping（原变量->像变量，其余变量不变）替换。

    非缩放参数保持不变；结果可直接与前提列表中的像约束事实比对。
    """
    import copy
    poly_keys = ('poly', 'expr', 'a', 'b', 'c', 'd', 'bound', 'divisor', 'value', 'modpoly')

    def sub_poly(data):
        out = {}
        for term, coeff in decode_poly(data).items():
            new_term = ''.join(mapping.get(ch, ch) for ch in term)
            out[new_term] = out.get(new_term, Fraction(0)) + coeff
        return encode_poly({t: c for t, c in out.items() if c})

    def rec(value, key=None):
        if key in poly_keys and isinstance(value, dict):
            return sub_poly(value)
        if key in ('factors', 'exprs') and isinstance(value, list):
            return [sub_poly(v) if isinstance(v, dict) else rec(v)
                    for v in value]
        if isinstance(value, dict):
            return {k: rec(v, k) for k, v in value.items()}
        if isinstance(value, list):
            return [rec(v) for v in value]
        return copy.deepcopy(value)

    return rec(fact)


def _link_ratios(premises, mapping):
    """前提中等式 var = p*image 给出的比率集合（按原变量索引）。

    链接等式须恰为两项 c*var - c*p*image（c 非零），p 为正有理数；
    同一缩放证据要求各变量共用同一整数 p>=2（在调用处筛选）。
    """
    ratios = {}
    for fact in premises:
        if not isinstance(fact, dict) or fact.get('kind') != 'eq':
            continue
        try:
            poly = decode_poly(fact['poly'])
        except Exception:
            continue
        if len(poly) != 2:
            continue
        for var, image in mapping.items():
            if set(poly) == {var, image} and poly[var] != 0:
                ratio = -poly[image] / poly[var]
                if ratio > 0:
                    ratios.setdefault(var, set()).add(ratio)
    return ratios


def _scaling_preserving(fact, scaled_vars):
    """附加约束在缩放下是否保持（缩放 = 被缩放变量全体同除以素数，
    或以像变量经链接等式替换）。只接受逐项可证保持的种类：
    齐次等式/不等式/非零、齐次多项式间的互素关系、常数界 gcd 界、
    平凡同余/赋值下界；整除、同余、赋值、完全幂等条件在缩放后一般
    不保持，一律拒绝。恒等式类 eq_factored 作为多项式恒等式
    对任何赋值保持（须逐项核对乘积恒等）。"""
    kind = fact.get('kind')
    if kind == 'eq_factored':
        try:
            prod = _poly_prod([decode_poly(f) for f in fact['factors']])
            return prod == decode_poly(fact['expr'])
        except Exception:
            return False
    if not _fact_vars(fact) <= set(scaled_vars):
        return False
    if kind in ('eq', 'ge', 'le', 'nonzero'):
        return _is_homogeneous(decode_poly(fact['poly']))
    if kind in ('coprime', 'gcd_eq', 'gcd_dvd'):
        # a, b 须齐次：此时缩放后 a' 整除原 a（差一个 p 的幂因子），
        # 公约数关系只会变强；非齐次多项式无此性质。
        if not (_is_homogeneous(decode_poly(fact['a']))
                and _is_homogeneous(decode_poly(fact['b']))):
            return False
        if kind == 'coprime':
            return True
        if kind == 'gcd_eq':
            value = decode_poly(fact['value'])
            return set(value) <= {''} and value.get('', Fraction(0)) == 1
        bound = decode_poly(fact['bound'])
        return set(bound) <= {''}
    if kind in ('congruent', 'not_congruent'):
        try:
            return int(fact.get('modulus', 0)) == 1
        except (TypeError, ValueError):
            return False
    if kind == 'valuation_ge':
        try:
            return int(fact.get('bound', 1)) <= 0
        except (TypeError, ValueError):
            return False
    return False


def derive(rule, premises, aux, domains):
    """由前提事实与辅助数据构造结论事实；规则不适用时返回 None。"""
    try:
        return _derive(rule, premises, aux, domains)
    except (InvalidProof, KeyError, TypeError, ValueError, ZeroDivisionError):
        return None


_INT_DOMAIN_KINDS = ('int', 'nnint', 'posint')


def _require_modulus(fact):
    modulus = int(fact['modulus'])
    require(modulus > 0, '同余模数必须为正')
    return modulus


def _require_int_poly(poly, domains, what='多项式'):
    require(all(c.denominator == 1 for c in poly.values()),
            f'{what}须为整系数多项式')
    for term in poly:
        for var in set(term):
            require(domains.get(var) in _INT_DOMAIN_KINDS,
                    f'{what}的变量须为整数域')


def _require_int_power(value):
    require(isinstance(value, int) and not isinstance(value, bool) and value >= 2,
            '幂次须为至少 2 的整数')
    return value


def _fresh_introduced_var(aux, premises, domains):
    """引入变量只能是当前作用域之外的新整数见证。

    aux['domain'] 不被信任：出现时必须恰为 'int'，缺省也只给 'int'，
    任何加强（posint/nnint 等）一律拒绝，因为存在性前提只给出整数根/商。
    """
    require(isinstance(aux, dict), '引入规则须带辅助数据')
    new_var = aux.get('new_var')
    require(isinstance(new_var, str) and len(new_var) == 1,
            '引入变量名须为单个字符')
    require(aux.get('domain', 'int') == 'int',
            '引入变量只能声明整数域，不得自行加强')
    require(new_var not in domains, '引入变量与已有域变量重名')
    for premise in premises:
        require(new_var not in _fact_vars(premise),
                '引入变量与前提变量重名')
    return new_var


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
        # Bézout 整除界要求整数线性组合，不能用分数系数约掉公因子。
        for poly in (a, b, bound, u, v):
            _require_int_poly(poly, domains)
        require(add(mul_unchecked(u, a), mul_unchecked(v, b)) == bound,
                'Bezout 恒等式不成立')
        return {'kind': 'gcd_dvd', 'a': encode_poly(a), 'b': encode_poly(b),
                'bound': encode_poly(bound)}
    if rule == 'gcd_reduce_coprime':
        require(len(premises) == 2, '需要 gcd 界与互素前提')
        bound_fact, coprime_fact = premises
        require(bound_fact['kind'] == 'gcd_dvd' and coprime_fact['kind'] == 'coprime',
                '前提类型不符')
        const = aux['const']
        require(type(const) is int, '整除界常数须为整数')
        u = decode_poly(aux['u'])
        v = decode_poly(aux['v'])
        a = decode_poly(aux['a'])
        b = decode_poly(aux['b'])
        require(a == decode_poly(bound_fact['a']) and b == decode_poly(bound_fact['b']),
                '待约化的 gcd 数对与前提不符')
        for poly in (a, b, u, v):
            _require_int_poly(poly, domains)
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
    if rule == 'ge_of_square':
        require(not premises, 'ge_of_square 无前提')
        root = decode_poly(aux['root'])
        return {'kind': 'ge', 'poly': encode_poly(power(root, 2))}
    if rule == 'ge_of_ge_eq':
        ge_fact = next((p for p in premises if p['kind'] == 'ge'), None)
        eq_fact = next((p for p in premises if p['kind'] == 'eq'), None)
        require(ge_fact is not None and eq_fact is not None and len(premises) == 2,
                '前提须为非负式与等式')
        sign = int(aux.get('sign', 1))
        require(sign in (1, -1), 'sign 须为 1 或 -1')
        result_poly = add(decode_poly(ge_fact['poly']),
                          decode_poly(eq_fact['poly']), sign)
        return {'kind': 'ge', 'poly': encode_poly(result_poly)}
    if rule == 'ge_of_domain':
        poly = decode_poly(aux['poly'])
        for term, coeff in poly.items():
            require(coeff >= 0, '系数必须非负')
            for var in set(term):
                require(domains.get(var) in ('nn', 'nnint', 'pos', 'posint'),
                        '变量非负依据不足')
        return {'kind': 'ge', 'poly': encode_poly(poly)}
    if rule == 'power_allocate':
        return _derive_power_allocate(premises, aux, domains)
    if rule == 'extract_alloc_root':
        require(len(premises) == 1 and premises[0]['kind'] == 'alloc_power',
                '前提必须是分配完全幂')
        alloc = premises[0]
        k = _require_int_power(alloc['power'])
        new_var = _fresh_introduced_var(aux, premises, domains)
        _require_int_poly(decode_poly(alloc['expr']), domains, '分配幂表达式')
        scale_factor = decode_poly(alloc['constant'])
        const = _const_value(scale_factor)
        require(const is not None and const.denominator == 1 and int(const) > 0,
                '分配常数须为正整数常数')
        body = power({new_var: Fraction(1)}, k)
        scaled = {k2: v for k2, v in mul_unchecked(body, scale_factor).items()}
        poly = add(decode_poly(alloc['expr']), scaled, -1)
        return {'kind': 'eq', 'poly': encode_poly(poly)}
    if rule == 'gcd_dvd_reduce_prime':
        require(len(premises) == 2 and premises[0]['kind'] == 'gcd_dvd'
                and premises[1]['kind'] == 'not_divides', '前提类型不符')
        bound = _const_value(decode_poly(premises[0]['bound']))
        prime = int(aux['prime'])
        require(_is_prime(prime), 'gcd_dvd_reduce_prime 的参数须为素数')
        require(bound is not None and bound.denominator == 1 and int(bound) % prime == 0,
                '界常数必须被该素数整除')
        require(decode_poly(premises[1]['divisor']) == {'': Fraction(prime)}
                and premises[1]['expr'] == premises[0]['a'], '不整除前提不匹配')
        new_bound = abs(int(bound))
        while new_bound % prime == 0:
            new_bound //= prime
        return {'kind': 'gcd_dvd', 'a': premises[0]['a'], 'b': premises[0]['b'],
                'bound': encode_poly({'': Fraction(new_bound)})}
    if rule == 'valuation_ge_of_dvd':
        require(premises[0]['kind'] == 'divides', '前提必须是整除')
        divisor = _const_value(decode_poly(premises[0]['divisor']))
        prime = int(aux['prime'])
        require(_is_prime(prime), 'valuation_ge_of_dvd 的参数须为素数')
        require(divisor is not None and divisor.denominator == 1,
                'valuation_ge_of_dvd 要求常数除数')
        require(_vp_int(int(divisor), prime) >= int(aux['bound']),
                '除数的素因子赋值不足')
        return {'kind': 'valuation_ge', 'prime': prime,
                'expr': premises[0]['expr'], 'bound': int(aux['bound'])}
    if rule == 'dvd_of_pow_dvd':
        require(premises[0]['kind'] == 'divides', '前提必须是整除')
        k = int(aux['power'])
        require(k >= 1, 'dvd_of_pow_dvd 的幂须为正')
        divisor = decode_poly(aux['divisor'])
        expr = decode_poly(aux['expr'])
        require(decode_poly(premises[0]['divisor']) == power(divisor, k)
                and decode_poly(premises[0]['expr']) == power(expr, k),
                '幂整除前提不匹配')
        return {'kind': 'divides', 'divisor': encode_poly(divisor),
                'expr': encode_poly(expr)}
    if rule == 'quotient_substitute':
        require(len(premises) == 1 and premises[0]['kind'] == 'divides',
                '前提必须是整除')
        divisor = decode_poly(premises[0]['divisor'])
        require(divisor != {}, '整除前提的除数不得为零多项式')
        _require_int_poly(divisor, domains, '整除除数')
        _require_int_poly(decode_poly(premises[0]['expr']), domains, '被整除式')
        new_var = _fresh_introduced_var(aux, premises, domains)
        body = mul_unchecked(divisor, {new_var: Fraction(1)})
        poly = add(decode_poly(premises[0]['expr']), body, -1)
        return {'kind': 'eq', 'poly': encode_poly(poly)}
    if rule == 'contradiction_coprime_dvd':
        require(len(premises) == 3 and premises[0]['kind'] == 'coprime', '前提类型不符')
        prime = decode_poly(premises[1]['divisor'])
        _const = _const_value(prime)
        require(_const is not None and _const.denominator == 1
                and abs(int(_const)) >= 2
                and all(p['kind'] == 'divides' and p['divisor'] == premises[1]['divisor']
                        for p in premises[1:])
                and _pair_key(premises[1]['expr'], premises[2]['expr'])
                == _pair_key(premises[0]['a'], premises[0]['b']), '矛盾前提不匹配')
        return {'kind': 'false'}
    if rule == 'contradiction_congruent':
        require(len(premises) == 2 and all(p['kind'] == 'congruent' for p in premises)
                and premises[0]['expr'] == premises[1]['expr']
                and premises[0]['modulus'] == premises[1]['modulus']
                and premises[0]['residue'] != premises[1]['residue'], '同余矛盾前提不符')
        _m = _require_modulus(premises[0])
        require(all(0 <= int(p['residue']) < _m for p in premises),
                '同余残数须规范化（0<=r<modulus）')
        return {'kind': 'false'}
    if rule == 'contradiction_divides':
        require(len(premises) == 2
                and {premises[0]['kind'], premises[1]['kind']}
                == {'divides', 'not_divides'}
                and premises[0]['divisor'] == premises[1]['divisor']
                and premises[0]['expr'] == premises[1]['expr'], '整除矛盾前提不符')
        return {'kind': 'false'}
    if rule == 'contradiction_nonzero_eq':
        require(len(premises) == 2
                and {premises[0]['kind'], premises[1]['kind']} == {'nonzero', 'eq'}
                and decode_poly(next(p for p in premises if p['kind'] == 'nonzero')['poly'])
                == decode_poly(next(p for p in premises if p['kind'] == 'eq')['poly']),
                '非零与等式矛盾前提不符')
        return {'kind': 'false'}
    if rule == 'valuation_mod_of_eq':
        require(premises[0]['kind'] == 'valuation_eq', '前提必须是赋值等式')
        require(_is_prime(int(premises[0]['prime'])), '前提素数不合法')
        modulus = int(aux['modulus'])
        require(modulus >= 1, '赋值剩余类模数须为正')
        return {'kind': 'valuation_mod', 'prime': premises[0]['prime'],
                'expr': premises[0]['expr'], 'modulus': modulus,
                'residue': premises[0]['bound'] % modulus}
    if rule == 'nonzero_of_posint_coeff':
        poly = decode_poly(aux['poly'])
        require(poly and all(c >= 0 for c in poly.values()), '系数必须非负且多项式非空')
        require(all(domains.get(v) == 'posint' for term in poly for v in set(term)),
                '变量必须均为正整数域')
        return {'kind': 'nonzero', 'poly': encode_poly(poly)}
    if rule == 'residue_obstruction':
        return _derive_residue_obstruction(premises, aux, domains)
    if rule in ('mod_enum_congruent', 'mod_enum_not_congruent', 'mod_enum_not_divides',
                'mod_enum_exists', 'mod_enum_not_both'):
        return _derive_mod_enum(rule, premises, aux, domains)
    if rule == 'congruent_reduce':
        require(premises[0]['kind'] == 'congruent', '前提必须是同余')
        modulus = int(aux['modulus'])
        require(modulus >= 1 and int(premises[0]['modulus']) % modulus == 0,
                '新模数必须为正且整除原模数')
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
        _require_modulus(premises[0])
        return {'kind': 'divides', 'divisor': encode_poly({'': Fraction(premises[0]['modulus'])}),
                'expr': premises[0]['expr']}
    if rule == 'congruent_add':
        require(len(premises) == 2 and all(p['kind'] == 'congruent' for p in premises),
                '前提必须是同余')
        require(premises[0]['modulus'] == premises[1]['modulus'], '模数必须相同')
        expr = add(decode_poly(premises[0]['expr']), decode_poly(premises[1]['expr']))
        modulus = _require_modulus(premises[0])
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
                and premises[0]['prime'] == premises[1]['prime']
                and _is_prime(int(premises[0]['prime'])), '前提必须是同素数赋值')
        expr = mul_unchecked(decode_poly(premises[0]['expr']), decode_poly(premises[1]['expr']))
        return {'kind': 'valuation_eq', 'prime': premises[0]['prime'],
                'expr': encode_poly(expr),
                'bound': premises[0]['bound'] + premises[1]['bound']}
    if rule == 'valuation_pow':
        require(premises[0]['kind'] == 'valuation_eq', '前提必须是赋值等式')
        require(_is_prime(int(premises[0]['prime'])), '前提素数不合法')
        k = int(aux['power'])
        require(k >= 1, 'valuation_pow 的幂须为正')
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
        _k = int(power_fact['power'])
        require(_k >= 2, '完全幂指数至少 2')
        if _k % 2 == 0:
            require(any(p['kind'] == 'ge'
                        and decode_poly(p['poly']) == decode_poly(factors[index])
                        for p in premises),
                    '偶次幂提取需要目标因子非负前提')
        return {'kind': 'perfect_power', 'expr': factors[index],
                'power': power_fact['power']}
    if rule == 'extract_root':
        require(len(premises) == 1 and premises[0]['kind'] == 'perfect_power',
                '前提必须是完全幂')
        k = _require_int_power(premises[0]['power'])
        _require_int_poly(decode_poly(premises[0]['expr']), domains, '完全幂表达式')
        new_var = _fresh_introduced_var(aux, premises, domains)
        body = power({new_var: Fraction(1)}, k)
        poly = add(decode_poly(premises[0]['expr']), body, -1)
        return {'kind': 'eq', 'poly': encode_poly(poly)}
    if rule == 'substitute_mod':
        require(len(premises) == 1 and premises[0]['kind'] == 'congruent',
                '前提必须为同余')
        cong = premises[0]
        var = cong['expr']
        require(len(var) == 1 and Fraction(list(var.values())[0]) == 1 and len(next(iter(var))) == 1,
                'substitute_mod 要求单变量同余')
        name = next(iter(var))
        require(domains.get(name) in _INT_DOMAIN_KINDS,
                'substitute_mod 的变量须为整数域')
        modulus, residue = cong['modulus'], cong['residue']
        require(isinstance(modulus, int) and not isinstance(modulus, bool)
                and modulus > 0, 'substitute_mod 模数须为正整数')
        require(isinstance(residue, int) and not isinstance(residue, bool),
                'substitute_mod 残数须为整数')
        new_var = _fresh_introduced_var(aux, premises, domains)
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
        require(bound is not None and bound.denominator == 1 and g >= 1
                and int(bound) == g, 'gcd 界必须恰为待证 gcd 值')
        _div_exprs = set()
        for premise in premises[1:]:
            require(premise['kind'] == 'divides'
                    and decode_poly(premise['divisor']) == {'': Fraction(g)}, '缺整除前提')
            _div_exprs.add(_canon_fact(premise['expr']))
        _need = {_canon_fact(premises[0]['a']),
                 _canon_fact(premises[0]['b'])}
        require(_need <= _div_exprs, '缺 a、b 两式的整除前提')
        return {'kind': 'gcd_eq', 'a': premises[0]['a'], 'b': premises[0]['b'],
                'value': encode_poly({'': Fraction(g)})}
    if rule == 'exactly_one_of_exists':
        require(len(premises) == 2 and premises[0]['kind'] == 'exists_divides'
                and premises[1]['kind'] == 'not_both_divides'
                and premises[0]['prime'] == premises[1]['prime']
                and premises[0]['exprs'] == premises[1]['exprs'], '前提不匹配')
        return {'kind': 'exactly_one_divides', 'prime': premises[0]['prime'],
                'exprs': premises[0]['exprs']}
    if rule == 'divides_mul':
        require(len(premises) == 1 and premises[0]['kind'] == 'divides', '前提必须是整除')
        factor = decode_poly(aux['factor'])
        require(all(c.denominator == 1 for c in factor.values()),
                '乘数必须是整系数多项式')
        return {'kind': 'divides', 'divisor': premises[0]['divisor'],
                'expr': encode_poly(mul_unchecked(decode_poly(premises[0]['expr']), factor))}
    if rule == 'divides_sub':
        require(len(premises) == 2 and all(p['kind'] == 'divides' for p in premises)
                and decode_poly(premises[0]['divisor']) == decode_poly(premises[1]['divisor']),
                '前提必须是同除数整除')
        expr = add(decode_poly(premises[0]['expr']), decode_poly(premises[1]['expr']), -1)
        return {'kind': 'divides', 'divisor': premises[0]['divisor'],
                'expr': encode_poly(expr)}
    if rule == 'divides_of_multiple':
        require(not premises, 'divides_of_multiple 无前提')
        divisor = decode_poly(aux['divisor'])
        expr = decode_poly(aux['expr'])
        factor = decode_poly(aux['factor'])
        require(all(c.denominator == 1 for c in factor.values()),
                '商必须是整系数多项式（有理商不推出整除）')
        require(expr == mul_unchecked(divisor, factor), '表达式不是除数的多项式倍数')
        return {'kind': 'divides', 'divisor': aux['divisor'], 'expr': aux['expr']}
    if rule == 'congruent_mul':
        require(len(premises) == 2 and all(p['kind'] == 'congruent' for p in premises)
                and premises[0]['modulus'] == premises[1]['modulus'], '前提必须是同模同余')
        modulus = _require_modulus(premises[0])
        expr = mul_unchecked(decode_poly(premises[0]['expr']), decode_poly(premises[1]['expr']))
        return {'kind': 'congruent', 'expr': encode_poly(expr), 'modulus': modulus,
                'residue': (premises[0]['residue'] * premises[1]['residue']) % modulus}
    if rule == 'congruent_sub':
        require(len(premises) == 2 and all(p['kind'] == 'congruent' for p in premises)
                and premises[0]['modulus'] == premises[1]['modulus'], '前提必须是同模同余')
        modulus = _require_modulus(premises[0])
        expr = add(decode_poly(premises[0]['expr']), decode_poly(premises[1]['expr']), -1)
        return {'kind': 'congruent', 'expr': encode_poly(expr), 'modulus': modulus,
                'residue': (premises[0]['residue'] - premises[1]['residue']) % modulus}
    if rule == 'not_divides_of_congruent':
        require(len(premises) == 1 and premises[0]['kind'] == 'congruent', '前提必须为同余')
        d = int(aux['prime'])
        require(d > 1 and premises[0]['modulus'] % d == 0
                and premises[0]['residue'] % d != 0, '同余残数被 d 整除时不能推出不整除')
        return {'kind': 'not_divides', 'divisor': encode_poly({'': Fraction(d)}),
                'expr': premises[0]['expr']}
    if rule == 'not_divides_of_coprime_add':
        require(len(premises) == 2 and premises[0]['kind'] == 'coprime'
                and premises[1]['kind'] == 'divides', '前提必须是互素与整除')
        a = decode_poly(premises[0]['a'])
        b = decode_poly(premises[0]['b'])
        d = _const_int(decode_poly(premises[1]['divisor']))
        require(d > 1 and decode_poly(premises[1]['expr']) == add(a, b),
                '整除前提必须是两式之和')
        which = int(aux['which'])
        require(which in (0, 1), 'which 须为 0 或 1')
        return {'kind': 'not_divides', 'divisor': encode_poly({'': Fraction(d)}),
                'expr': encode_poly(a if which == 0 else b)}
    if rule == 'valuation_eq_of_constant':
        require(not premises, 'valuation_eq_of_constant 无前提')
        prime = int(aux['prime'])
        value = int(aux['value'])
        require(_is_prime(prime) and value != 0, '须为素数与非零整数')
        return {'kind': 'valuation_eq', 'prime': prime,
                'expr': encode_poly({'': Fraction(value)}), 'bound': _vp_int(value, prime)}
    if rule == 'valuation_eq_zero_of_not_divides':
        nd = next((p for p in premises if p['kind'] == 'not_divides'), None)
        nz = next((p for p in premises if p['kind'] == 'nonzero'), None)
        require(nd is not None and nz is not None and len(premises) == 2, '缺前提')
        d = _const_int(decode_poly(nd['divisor']))
        require(_is_prime(d) and decode_poly(nz['poly']) == decode_poly(nd['expr']),
                '不整除与非零前提不匹配')
        return {'kind': 'valuation_eq', 'prime': d, 'expr': nd['expr'], 'bound': 0}
    if rule == 'valuation_eq_of_ge_not_dvd':
        ge = next((p for p in premises if p['kind'] == 'valuation_ge'), None)
        nd = next((p for p in premises if p['kind'] == 'not_divides'), None)
        require(ge is not None and nd is not None and len(premises) == 2, '缺前提')
        prime = int(ge['prime'])
        require(int(ge['bound']) >= 0, '赋值下界须为非负')
        require(_const_int(decode_poly(nd['divisor'])) == prime ** (int(ge['bound']) + 1)
                and nd['expr'] == ge['expr'] and _is_prime(prime), '界与不整除前提不匹配')
        return {'kind': 'valuation_eq', 'prime': prime, 'expr': ge['expr'],
                'bound': int(ge['bound'])}
    if rule == 'valuation_ge_pow':
        require(len(premises) == 1 and premises[0]['kind'] == 'valuation_ge', '前提必须是赋值下界')
        require(_is_prime(int(premises[0]['prime'])), '前提素数不合法')
        k = int(aux['power'])
        require(k >= 2, '幂至少为 2')
        return {'kind': 'valuation_ge', 'prime': premises[0]['prime'],
                'expr': encode_poly(power(decode_poly(premises[0]['expr']), k)),
                'bound': int(premises[0]['bound']) * k}
    if rule == 'valuation_ge_product':
        require(len(premises) == 2 and all(p['kind'] == 'valuation_ge' for p in premises)
                and premises[0]['prime'] == premises[1]['prime']
                and _is_prime(int(premises[0]['prime'])), '前提必须是同素数赋值下界')
        expr = mul_unchecked(decode_poly(premises[0]['expr']), decode_poly(premises[1]['expr']))
        return {'kind': 'valuation_ge', 'prime': premises[0]['prime'],
                'expr': encode_poly(expr),
                'bound': int(premises[0]['bound']) + int(premises[1]['bound'])}
    if rule == 'valuation_neg':
        require(len(premises) == 1 and premises[0]['kind'] == 'valuation_eq', '前提必须是赋值等式')
        require(_is_prime(int(premises[0]['prime'])), '前提素数不合法')
        neg = {t: -c for t, c in decode_poly(premises[0]['expr']).items()}
        return {'kind': 'valuation_eq', 'prime': premises[0]['prime'],
                'expr': encode_poly(neg), 'bound': int(premises[0]['bound'])}
    if rule == 'valuation_eq_of_ge_and_eq_sum':
        ge = next((p for p in premises if p['kind'] == 'valuation_ge'), None)
        eqf = next((p for p in premises if p['kind'] == 'valuation_eq'), None)
        require(ge is not None and eqf is not None and len(premises) == 2
                and ge['prime'] == eqf['prime'] and _is_prime(int(ge['prime']))
                and int(ge['bound']) > int(eqf['bound']), '下界须严格大于等式的赋值')
        claimed = decode_poly(aux['expr'])
        require(claimed == add(decode_poly(ge['expr']), decode_poly(eqf['expr'])),
                '和式恒等式不成立')
        return {'kind': 'valuation_eq', 'prime': int(ge['prime']),
                'expr': aux['expr'], 'bound': int(eqf['bound'])}
    if rule == 'valuation_mod_of_product':
        mods = [p for p in premises if p['kind'] == 'valuation_mod']
        require(len(premises) == 4 and len(mods) == 2
                and mods[0]['prime'] == mods[1]['prime']
                and mods[0]['modulus'] == mods[1]['modulus'], '前提类型不符')
        for mod_fact in mods:
            require(any(p['kind'] == 'nonzero'
                        and decode_poly(p['poly']) == decode_poly(mod_fact['expr'])
                        for p in premises), '赋值剩余类需要非零前提')
        require(_is_prime(int(mods[0]['prime'])), '前提素数不合法')
        modulus = int(mods[0]['modulus'])
        require(modulus > 0, '赋值剩余类模数须为正')
        expr = mul_unchecked(decode_poly(mods[0]['expr']), decode_poly(mods[1]['expr']))
        return {'kind': 'valuation_mod', 'prime': int(mods[0]['prime']),
                'expr': encode_poly(expr), 'modulus': modulus,
                'residue': (int(mods[0]['residue']) + int(mods[1]['residue'])) % modulus}
    if rule == 'valuation_mod_of_factored_power':
        factored = next((p for p in premises if p['kind'] == 'eq_factored'), None)
        power_fact = next((p for p in premises if p['kind'] == 'perfect_power'), None)
        require(factored is not None and power_fact is not None, '缺分解或完全幂前提')
        require(power_fact['expr'] == factored['expr'], '完全幂对象与分解右端不符')
        factors = [decode_poly(f) for f in factored['factors']]
        # eq_factored 事实的语义即"各因子之积在上下文等式下等于 expr"
        # (factor_eq 规则的两种情形)，与 perfect_power_extract 的信任方式一致，
        # 不在此重复验证乘积恒等式。
        k = int(power_fact['power'])
        prime = int(aux['prime'])
        modulus = int(aux['modulus'])
        index = int(aux['factor_index'])
        require(_is_prime(prime) and modulus > 0 and k % modulus == 0
                and 0 <= index < len(factors), '参数不合法')
        require(any(p['kind'] == 'nonzero'
                    and decode_poly(p['poly']) == factors[index] for p in premises),
                '目标因子需要非零前提')
        residue_sum = 0
        for j, other in enumerate(factors):
            if j == index:
                continue
            require(any(p['kind'] == 'nonzero' and decode_poly(p['poly']) == other
                        for p in premises), '其他因子需要非零前提')
            match = next((p for p in premises
                          if p.get('prime') == prime
                          and p['kind'] in ('valuation_mod', 'valuation_eq')
                          and decode_poly(p['expr']) == other), None)
            require(match is not None, '缺其他因子的赋值前提')
            if match['kind'] == 'valuation_mod':
                require(int(match['modulus']) == modulus, '赋值模数不符')
                residue_sum += int(match['residue'])
            else:
                residue_sum += int(match['bound'])
        return {'kind': 'valuation_mod', 'prime': prime,
                'expr': factored['factors'][index], 'modulus': modulus,
                'residue': (-residue_sum) % modulus}
    if rule == 'perfect_power_of_pow':
        require(not premises, 'perfect_power_of_pow 无前提')
        k = int(aux['power'])
        require(k >= 2, '幂至少为 2')
        root = decode_poly(aux['root'])
        return {'kind': 'perfect_power',
                'expr': encode_poly(power(root, k)), 'power': k}
    if rule == 'coprime_of_gcd_eq_one':
        require(len(premises) >= 1 and premises[0]['kind'] == 'gcd_eq', '前提必须是 gcd 等值')
        require(_const_int(decode_poly(premises[0]['value'])) == 1, 'gcd 值必须为 1')
        return {'kind': 'coprime', 'a': premises[0]['a'], 'b': premises[0]['b']}
    if rule == 'gcd_dvd_of_coprime':
        require(len(premises) == 1 and premises[0]['kind'] == 'coprime', '前提必须为互素')
        return {'kind': 'gcd_dvd', 'a': premises[0]['a'], 'b': premises[0]['b'],
                'bound': encode_poly({'': Fraction(1)})}
    if rule == 'nonzero_of_pow':
        require(len(premises) == 1 and premises[0]['kind'] == 'nonzero', '前提必须为非零')
        k = int(aux['power'])
        require(k >= 2, '幂至少为 2')
        root = decode_poly(premises[0]['poly'])
        return {'kind': 'nonzero', 'poly': encode_poly(power(root, k))}
    if rule == 'coprime_of_minimal_solution':
        eq_fact = next((p for p in premises if p['kind'] == 'eq'), None)
        min_fact = next((p for p in premises if p['kind'] == 'minimal_solution'), None)
        require(eq_fact is not None and min_fact is not None and len(premises) >= 2, '缺前提')
        poly = decode_poly(eq_fact['poly'])
        require(decode_poly(min_fact['poly']) == poly, '最小解前提与方程不符')
        a, b, c = aux['a'], aux['b'], aux['c']
        e = int(aux['exponent'])
        require(len({a, b, c}) == 3 and all(len(v) == 1 for v in (a, b, c))
                and e >= 2, '变量参数不合法')
        require(all(domains.get(v) == 'posint' for v in (a, b, c)),
                '变量须为正整数（正实数域无最小元，良序不适用）')
        require(all(coeff.denominator == 1 for coeff in poly.values()), '须为整系数')
        require(poly and all(len(t) == e for t in poly), '须为 e 次齐次式')
        c_term = c * e
        require(c_term in poly and poly[c_term] in (Fraction(1), Fraction(-1)),
                '须含恰一次项 +-c^e')
        f1_terms = [t for t in poly if t != c_term]
        require(f1_terms and all(set(t) <= {a, b} for t in f1_terms),
                '其余单项式须只含 a,b 且次数为 e')
        require(any(a in t for t in f1_terms) and any(b in t for t in f1_terms),
                'a,b 须都出现在其余部分')
        # 附加约束（第十一阶段补充）：minimal_solution 可声明 constraints
        # （最小性所针对的全部附加约束，规划器生成时写入）。声明后每个
        # 约束事实必须同时出现在前提中，且在缩放（全体变量同除以 p）下
        # 保持，否则缩小后的解可能违反约束、与最小性不矛盾，规则拒绝。
        # 未声明 constraints 是旧证书的全局最小语义（只对主方程最小）。
        constraints = min_fact.get('constraints') or []
        if constraints:
            premise_keys = {_canon_fact(p) for p in premises}
            scaled_vars = {ch for term in poly for ch in term}
            for constraint in constraints:
                require(_canon_fact(constraint) in premise_keys,
                        '最小解附加约束未作为前提传入')
                require(_scaling_preserving(constraint, scaled_vars),
                        '最小解附加约束在缩放下不保持')
        return {'kind': 'coprime', 'a': encode_poly({a: Fraction(1)}),
                'b': encode_poly({b: Fraction(1)})}
    if rule == 'contradiction_mod_enum_empty':
        # 前提（等式+过滤事实）在该模数下无剩余类满足 → 在 Z 中无解
        eq_polys = []
        filter_facts = []
        variables = set(aux.get('variables', []))
        for premise in premises:
            if premise['kind'] == 'eq':
                poly = decode_poly(premise['poly'])
                require(all(c.denominator == 1 for c in poly.values()), '模枚举要求整系数')
                eq_polys.append(poly)
                variables.update(ch for term in poly for ch in term)
            elif premise['kind'] in _FILTER_KINDS:
                filter_facts.append(premise)
                for key in ('expr', 'a', 'b'):
                    if key in premise and isinstance(premise[key], dict):
                        variables.update(ch for term in premise[key] for ch in term)
            else:
                require(False, '模枚举矛盾前提类型不符')
        variables = sorted(variables)
        # 有限剩余类枚举只对整数赋值成立：实数域变量（如 2x=1 在实数域有解）
        # 剩余类为空不能推出矛盾，混合域/缺失域同样拒绝（与 _derive_mod_enum 同口径）。
        require(all(domains.get(v) in ('int', 'nnint', 'posint') for v in variables),
                '模枚举矛盾要求全部变量为整数域')
        enum_modulus = int(aux['enum_modulus'])
        require(enum_modulus >= 2 and enum_modulus ** len(variables) <= 300000,
                '模枚举规模过大')
        descriptors = _make_filter_descriptors(filter_facts, enum_modulus)
        _varset = set(variables)

        def _desc_ok(desc):
            kind_d, poly_d, third_d, _t = desc
            if {ch for term in poly_d for ch in term} - _varset:
                return False
            if kind_d == 'coprime' and {ch for term in third_d for ch in term} - _varset:
                return False
            return True

        descriptors = [d for d in descriptors if _desc_ok(d)]
        for env in _residue_tuples(eq_polys, variables, enum_modulus):
            if _env_ok_descriptors(env, descriptors):
                require(False, '剩余类非空，不能推出矛盾')
        return {'kind': 'false'}
    if rule == 'contradiction_valuation_mod':
        require(len(premises) == 2 and all(p['kind'] == 'valuation_mod' for p in premises)
                and premises[0]['prime'] == premises[1]['prime']
                and premises[0]['expr'] == premises[1]['expr']
                and premises[0]['modulus'] == premises[1]['modulus']
                and int(premises[0]['modulus']) > 0
                and int(premises[0]['residue']) % int(premises[0]['modulus'])
                != int(premises[1]['residue']) % int(premises[1]['modulus']),
                '赋值剩余类矛盾前提不符')
        return {'kind': 'false'}
    if rule == 'contradiction_minimal_smaller':
        min_fact = next((p for p in premises if p['kind'] == 'minimal_solution'), None)
        eq_facts = [p for p in premises if p['kind'] == 'eq']
        ge_fact = next((p for p in premises if p['kind'] == 'ge'), None)
        require(min_fact is not None and ge_fact is not None
                and len(premises) >= 4, '缺最小解/等式/大小前提')
        poly = decode_poly(aux['poly'])
        require(decode_poly(min_fact['poly']) == poly, '最小解前提与方程不符')
        require(any(decode_poly(f['poly']) == poly for f in eq_facts),
                '缺原方程等式前提')
        vars_ = list(aux['vars'])
        image_vars = list(aux['image_vars'])
        require(len(vars_) == len(image_vars) and vars_ and len(set(vars_)) == len(vars_)
                and len(set(image_vars)) == len(image_vars)
                and not set(vars_) & set(image_vars)
                and all(len(v) == 1 for v in vars_ + image_vars), '变量参数不合法')
        require(all(domains.get(v) == 'posint' for v in vars_ + image_vars),
                '原变量与像变量须为正整数（正实数域无最小元，良序不适用）')
        # 最小性度量取主方程变量之和：被替换变量必须是方程变量，
        # 方程外参数不得冒充递降维度（其减小不构成更小的方程解）。
        poly_vars = {ch for term in poly for ch in term}
        require(set(vars_) <= poly_vars, '递降变量须为主方程变量')
        mapping = dict(zip(vars_, image_vars))
        image_poly = {}
        for term, coeff in poly.items():
            new_term = ''.join(mapping.get(ch, ch) for ch in term)
            image_poly[new_term] = image_poly.get(new_term, Fraction(0)) + coeff
        image_poly = {t: c for t, c in image_poly.items() if c}
        require(any(decode_poly(f['poly']) == image_poly for f in eq_facts),
                '缺像变量方程前提（须为原方程的变量替换像）')
        expected_diff = {'': Fraction(-1)}
        for v in vars_:
            expected_diff[v] = expected_diff.get(v, Fraction(0)) + 1
        for v in image_vars:
            expected_diff[v] = expected_diff.get(v, Fraction(0)) - 1
        require(any(decode_poly(f['poly']) == expected_diff
                    for f in premises if f['kind'] == 'ge'),
                '大小前提须为和之差减一的非负式')
        # 附加约束：像解须满足最小性针对的全部附加约束才与最小性矛盾。
        # 仅有原约束与齐次性不能推出像满足约束（像可与原解不共缩放，
        # 如原 (8,6,10) 与像 (3,4,5) 同为勾股解但 3x-4y=0 不传递）。
        # 每条约束须二选一有证据：(A) 像约束事实（原约束按变量映射
        # 替换、非缩放参数不变）本身作为前提出现；或 (B) 原约束作为
        # 前提出现，且约束的每个变量都有同除数 p（整数>=2）的链接
        # 等式 var=p*image，并满足 _scaling_preserving 在该共同缩放下
        # 的保持性。未声明 constraints 时维持旧语义（只对主方程最小）。
        constraints = min_fact.get('constraints') or []
        if constraints:
            premise_keys = {_canon_fact(p) for p in premises}
            link_ratios = _link_ratios(premises, mapping)
            for constraint in constraints:
                try:
                    image_fact = _substituted_fact(constraint, mapping)
                    if _canon_fact(image_fact) in premise_keys:
                        continue
                except Exception:
                    pass
                require(_canon_fact(constraint) in premise_keys,
                        '最小解附加约束未作为前提传入且无像约束前提')
                constraint_vars = _fact_vars(constraint)
                common = None
                for var in constraint_vars:
                    ratios = link_ratios.get(var, set())
                    common = set(ratios) if common is None else common & ratios
                require(common is not None
                        and any(r.denominator == 1 and r >= 2 for r in common)
                        and constraint_vars <= set(mapping)
                        and _scaling_preserving(constraint, constraint_vars),
                        '最小解附加约束须有像约束前提或同一缩放关系证据')
        return {'kind': 'false'}
    return _derive_euclid(rule, premises, aux, domains)


# 这些规则也能直接消费外部给定的事实，不能假定其已经过某条生成规则检查。
_EUCLID_FIELDS = {
    'cong_poly': ('a', 'b', 'modpoly'),
    'divides': ('divisor', 'expr'),
    'coprime': ('a', 'b'),
    'gcd_dvd': ('a', 'b', 'bound'),
    'gcd_eq_pair': ('a', 'b', 'c', 'd'),
}


def _derive_euclid(rule, premises, aux, domains):
    require(isinstance(aux, dict), '辅助数据须为字典')
    for fact in premises:
        for field in _EUCLID_FIELDS[fact['kind']]:
            require(isinstance(fact[field], dict), '前提多项式格式错误')
            _require_int_poly(decode_poly(fact[field]), domains, field)
    for key, value in aux.items():
        if key in ('power', 'sign', 'exponent'):
            require(type(value) is int, '幂次与符号须为整数')
        elif key != 'var':
            require(isinstance(value, dict), '辅助多项式格式错误')
            _require_int_poly(decode_poly(value), domains, key)
    if rule == 'poly_pseudo_divmod':
        # 符号模数伪带余除法：scale*dividend = quotient*divisor + remainder，
        # 其中 scale = lc(divisor)^exponent（不要求除式首一、不做任何求逆），
        # remainder 在主元中的次数小于除式。核验器只复核恒等式与次数条件，
        # 不信任生成算法。结论 cong_poly 语义：modpoly 整除 a-b（整数值）。
        require(not premises, 'poly_pseudo_divmod 无前提（纯多项式恒等式）')
        dividend = decode_poly(aux['dividend'])
        divisor = decode_poly(aux['divisor'])
        quotient = decode_poly(aux['quotient'])
        remainder = decode_poly(aux['remainder'])
        scale = decode_poly(aux['scale'])
        exponent = aux['exponent']
        var = aux['var']
        require(isinstance(var, str) and len(var) == 1, '主元须为单个变量')
        _require_nonzero_poly(divisor)
        deg_div = degree_in(divisor, var)
        require(deg_div >= 1, '除式在主元中的次数须至少为 1')
        require(0 <= exponent <= max(0, degree_in(dividend, var) - deg_div + 1),
                '伪除法指数超出次数界')
        require(scale == power(leading_coeff_in(divisor, var), exponent),
                'scale 须等于首项系数的指定幂（伪除法缩放）')
        require(not remainder or degree_in(remainder, var) < deg_div,
                '余式次数须小于除式次数')
        lhs = mul_unchecked(scale, dividend)
        require(lhs == add(mul_unchecked(quotient, divisor), remainder),
                '伪带余除法恒等式不成立')
        return {'kind': 'cong_poly', 'a': encode_poly(lhs),
                'b': encode_poly(remainder), 'modpoly': encode_poly(divisor)}
    if rule in ('cong_poly_add', 'cong_poly_sub', 'cong_poly_mul'):
        require(len(premises) == 2
                and all(p['kind'] == 'cong_poly' for p in premises),
                '前提须为两条符号同余事实')
        mods = [decode_poly(p['modpoly']) for p in premises]
        require(mods[0] == mods[1], '符号模数必须相同')
        _require_nonzero_poly(mods[0])
        a1, b1 = decode_poly(premises[0]['a']), decode_poly(premises[0]['b'])
        a2, b2 = decode_poly(premises[1]['a']), decode_poly(premises[1]['b'])
        if rule == 'cong_poly_add':
            a_out, b_out = add(a1, a2), add(b1, b2)
        elif rule == 'cong_poly_sub':
            a_out, b_out = add(a1, a2, -1), add(b1, b2, -1)
        else:
            a_out, b_out = mul_unchecked(a1, a2), mul_unchecked(b1, b2)
        return {'kind': 'cong_poly', 'a': encode_poly(a_out),
                'b': encode_poly(b_out), 'modpoly': encode_poly(mods[0])}
    if rule == 'cong_poly_pow':
        require(len(premises) == 1 and premises[0]['kind'] == 'cong_poly',
                '前提须为符号同余事实')
        k = aux['power']
        require(0 <= k <= 64, '幂指数须在 0 至 64 之间')
        mod = decode_poly(premises[0]['modpoly'])
        _require_nonzero_poly(mod)
        return {'kind': 'cong_poly',
                'a': encode_poly(power(decode_poly(premises[0]['a']), k)),
                'b': encode_poly(power(decode_poly(premises[0]['b']), k)),
                'modpoly': encode_poly(mod)}
    if rule == 'cong_poly_of_divides':
        require(len(premises) == 1 and premises[0]['kind'] == 'divides',
                '前提须为整除事实')
        mod = decode_poly(premises[0]['divisor'])
        _require_nonzero_poly(mod)
        a_out = decode_poly(aux['a'])
        require(a_out == decode_poly(premises[0]['expr']) and not decode_poly(aux['b']),
                '结论须为 expr ≡ 0（符号模数）')
        return {'kind': 'cong_poly', 'a': encode_poly(a_out),
                'b': encode_poly({}), 'modpoly': encode_poly(mod)}
    if rule == 'divides_of_cong_poly':
        require(len(premises) == 1 and premises[0]['kind'] == 'cong_poly',
                '前提须为符号同余事实')
        mod = decode_poly(premises[0]['modpoly'])
        _require_nonzero_poly(mod)
        expr = add(decode_poly(premises[0]['a']), decode_poly(premises[0]['b']), -1)
        return {'kind': 'divides', 'divisor': encode_poly(mod),
                'expr': encode_poly(expr)}
    if rule == 'gcd_dvd_elim_coprime_factor':
        # gcd(a,b) | bound = factor*rest 且 gcd(a,factor)=1（或 gcd(b,factor)=1）
        # 蕴涵 gcd(a,b) | rest：冗余因子的消除只用互素整除引理与展开恒等式。
        require(len(premises) == 2 and premises[0]['kind'] == 'gcd_dvd'
                and premises[1]['kind'] == 'coprime', '前提类型不符')
        a = decode_poly(premises[0]['a'])
        b = decode_poly(premises[0]['b'])
        bound = decode_poly(premises[0]['bound'])
        factor = decode_poly(aux['factor'])
        rest = decode_poly(aux['rest'])
        _require_nonzero_poly(bound)
        _require_nonzero_poly(factor)
        _require_nonzero_poly(rest)
        require(bound == mul_unchecked(factor, rest), '界的因子分解恒等式不成立')
        # 被消因子须为互素基底的幂 base^power（power=1 时即基底本身）：
        # 若素数整除 gcd(a,b) 且整除 a，则不整除 base，故在界中的赋值贡献为 0。
        base = decode_poly(aux.get('base', aux['factor']))
        power_k = aux.get('power', 1)
        require(power_k >= 1, '幂指数须为正')
        _require_nonzero_poly(base)
        require(power(base, power_k) == factor, '被消因子须等于基底的幂')
        pair = _pair_key(premises[1]['a'], premises[1]['b'])
        ok = (pair == _pair_key(encode_poly(a), encode_poly(base))
              or pair == _pair_key(encode_poly(b), encode_poly(base)))
        require(ok, '缺与因子基底互素的前提')
        return {'kind': 'gcd_dvd', 'a': encode_poly(a), 'b': encode_poly(b),
                'bound': encode_poly(rest)}
    if rule == 'coprime_euclid':
        # gcd 不变量：gcd(P,Q)=1 蕴涵 gcd(P,Q+qP)=1 等四种欧几里得变体。
        require(len(premises) == 1 and premises[0]['kind'] == 'coprime',
                '前提须为互素事实')
        p_poly = decode_poly(premises[0]['a'])
        q_poly = decode_poly(premises[0]['b'])
        a_out = decode_poly(aux['a'])
        b_out = decode_poly(aux['b'])
        mult = decode_poly(aux['mult'])
        cand1 = add(q_poly, mul_unchecked(mult, p_poly))
        cand2 = add(p_poly, mul_unchecked(mult, q_poly))
        require((a_out, b_out) in ((p_poly, cand1), (q_poly, cand2),
                                   (cand1, p_poly), (cand2, q_poly)),
                '结论不是欧几里得变体（gcd(a,b)=gcd(a,b+qa) 型）')
        return {'kind': 'coprime', 'a': encode_poly(a_out), 'b': encode_poly(b_out)}
    if rule == 'gcd_eq_euclid':
        # 无条件符号 gcd 等式：gcd(a,b) = gcd(a, sign*b + q*a)，sign 为 ±1。
        require(not premises, 'gcd_eq_euclid 无前提（整数值恒等变形）')
        a = decode_poly(aux['a'])
        b = decode_poly(aux['b'])
        mult = decode_poly(aux['mult'])
        sign = aux['sign']
        require(sign in (1, -1), 'sign 须为 1 或 -1')
        require(a or b, 'a、b 不得同时为零多项式')
        b2 = add(mul_unchecked(mult, a), b, sign)
        return {'kind': 'gcd_eq_pair', 'a': encode_poly(a), 'b': encode_poly(b),
                'c': encode_poly(a), 'd': encode_poly(b2)}
    if rule == 'gcd_eq_pair_symm':
        require(len(premises) == 1 and premises[0]['kind'] == 'gcd_eq_pair',
                '前提须为 gcd 等式事实')
        f = premises[0]
        return {'kind': 'gcd_eq_pair', 'a': f['c'], 'b': f['d'],
                'c': f['a'], 'd': f['b']}
    if rule == 'gcd_eq_pair_trans':
        require(len(premises) == 2
                and all(p['kind'] == 'gcd_eq_pair' for p in premises),
                '前提须为两条 gcd 等式事实')
        require(decode_poly(premises[0]['c']) == decode_poly(premises[1]['a'])
                and decode_poly(premises[0]['d']) == decode_poly(premises[1]['b']),
                '中间数对不匹配')
        return {'kind': 'gcd_eq_pair', 'a': premises[0]['a'], 'b': premises[0]['b'],
                'c': premises[1]['c'], 'd': premises[1]['d']}
    if rule == 'coprime_of_gcd_eq_pair':
        require(len(premises) == 2 and premises[0]['kind'] == 'gcd_eq_pair'
                and premises[1]['kind'] == 'coprime', '前提类型不符')
        require(_pair_key(premises[1]['a'], premises[1]['b'])
                == _pair_key(premises[0]['c'], premises[0]['d']),
                '互素前提须对应等式右端数对')
        return {'kind': 'coprime', 'a': premises[0]['a'], 'b': premises[0]['b']}
    if rule == 'gcd_dvd_of_gcd_eq_pair':
        require(len(premises) == 2 and premises[0]['kind'] == 'gcd_eq_pair'
                and premises[1]['kind'] == 'gcd_dvd', '前提类型不符')
        require(decode_poly(premises[1]['a']) == decode_poly(premises[0]['c'])
                and decode_poly(premises[1]['b']) == decode_poly(premises[0]['d']),
                '界前提须对应等式右端数对')
        bound = decode_poly(premises[1]['bound'])
        _require_nonzero_poly(bound)
        return {'kind': 'gcd_dvd', 'a': premises[0]['a'], 'b': premises[0]['b'],
                'bound': premises[1]['bound']}
    if rule == 'gcd_eq_pair_elim_coprime':
        # gcd(c,d)=gcd(c,rest)（d=factor*rest 且 gcd(c,factor)=1）传递到等式左端。
        require(len(premises) == 2 and premises[0]['kind'] == 'gcd_eq_pair'
                and premises[1]['kind'] == 'coprime', '前提类型不符')
        c_poly = decode_poly(premises[0]['c'])
        d_poly = decode_poly(premises[0]['d'])
        factor = decode_poly(aux['factor'])
        rest = decode_poly(aux['rest'])
        _require_nonzero_poly(factor)
        _require_nonzero_poly(rest)
        require(d_poly == mul_unchecked(factor, rest), '右端表达式的因子分解不符')
        base = decode_poly(aux.get('base', aux['factor']))
        power_k = aux.get('power', 1)
        require(power_k >= 1, '幂指数须为正')
        _require_nonzero_poly(base)
        require(power(base, power_k) == factor, '被消因子须等于基底的幂')
        require(_pair_key(premises[1]['a'], premises[1]['b'])
                == _pair_key(encode_poly(c_poly), encode_poly(base)),
                '缺与被消因子基底互素的前提')
        return {'kind': 'gcd_eq_pair', 'a': premises[0]['a'], 'b': premises[0]['b'],
                'c': premises[0]['c'], 'd': encode_poly(rest)}
    if rule == 'gcd_dvd_trans':
        # gcd(a,b)|mid 且 gcd(a,mid)|bound 蕴涵 gcd(a,b)|bound
        # （gcd(a,b) 整除 a 与 mid 之 gcd，从而整除 bound）。
        require(len(premises) == 2
                and all(p['kind'] == 'gcd_dvd' for p in premises), '前提类型不符')
        require(decode_poly(premises[0]['a']) == decode_poly(premises[1]['a'])
                and decode_poly(premises[0]['bound']) == decode_poly(premises[1]['b']),
                '中间表达式不匹配')
        bound = decode_poly(premises[1]['bound'])
        _require_nonzero_poly(bound)
        return {'kind': 'gcd_dvd', 'a': premises[0]['a'], 'b': premises[0]['b'],
                'bound': premises[1]['bound']}
    raise InvalidProof(f'未知规则 {rule}')


def _derive_residue_obstruction(premises, aux, domains):
    """二次型非剩余障碍 -> false（C 模式目标 false 的桥接规则）。

    独立重放：从所引前提事实按原顺序重建 gamma与作用域（域取最弱
    整数类映射），再调用 qshift.verify 核验 residue_obstruction
    节点，不运行搜索。数学依据与适用条件见 qshift_bridge 文档。
    """
    require(isinstance(aux, dict) and set(aux) == {'node'}, '障碍规则须只带 node 证据')
    require(bool(premises) and all(isinstance(p, dict) for p in premises),
            '障碍规则缺少前提事实')
    from . import qshift_bridge as bridge
    from .qformula import FalseF, free_vars as _free_vars
    translated = bridge.gamma_from_nt_facts(premises, strict=True)
    require(translated is not None, '障碍前提无法重建作用域')
    gamma, _indices = translated
    variables = sorted({v for f in gamma for v in _free_vars(f)})
    domain = bridge.nt_domain(domains, variables)
    require(domain is not None, '障碍规则要求全部变量为整数类域')
    require(bridge.applicable(gamma, FalseF(), domain), '障碍前提不满足适用条件')
    try:
        bridge.verify(aux['node'], gamma, domain, FalseF())
    except Exception as error:
        raise InvalidProof(f'二次型障碍证据无法核验：{error}') from error
    return {'kind': 'false'}


_FILTER_KINDS = ('congruent', 'divides', 'not_divides', 'coprime', 'gcd_eq',
                 'valuation_ge', 'valuation_eq', 'valuation_mod')


def _bounded_prime(p):
    """valuation 素数防护：假定 p 已是 int；p<2（含 0/-2）或超过有界
    试除范围（>10^8，试除至多 10000）一律弱化跳过，绝不除零/无界试除。"""
    return type(p) is int and 2 <= p <= 10 ** 8 and _is_prime(p)


def _make_filter_descriptors(filter_facts, enum_modulus):
    """把附加事实预编译为 (kind, poly, mod, target) 描述子（解码只做一次）：
    仅当枚举模数能决定该条件时保留，否则忽略（弱化但仍成立）。"""
    descriptors = []
    for fact in filter_facts:
        kind = fact['kind']
        if kind == 'congruent':
            m = int(fact['modulus'])
            if m > 0 and enum_modulus % m == 0:
                descriptors.append(('cong', decode_poly(fact['expr']), m,
                                    int(fact['residue']) % m))
        elif kind in ('divides', 'not_divides'):
            dval = _const_value(decode_poly(fact['divisor']))
            if dval is None or dval.denominator != 1 or dval == 0:
                continue
            d = abs(int(dval))
            if enum_modulus % d == 0:
                descriptors.append((kind, decode_poly(fact['expr']), d, 0))
        elif kind in ('coprime', 'gcd_eq'):
            if kind == 'gcd_eq' and _const_value(decode_poly(fact['value'])) != 1:
                continue
            primes = tuple(_prime_factors(enum_modulus))
            if primes:
                descriptors.append(('coprime', decode_poly(fact['a']),
                                    decode_poly(fact['b']), primes))
        elif kind == 'valuation_ge':
            p = fact['prime']
            if _bounded_prime(p) and int(fact['bound']) >= 1 and enum_modulus % p == 0:
                descriptors.append(('vge1', decode_poly(fact['expr']), p, 0))
        elif kind == 'valuation_eq':
            p = fact['prime']
            if _bounded_prime(p) and int(fact['bound']) >= 0 and enum_modulus % p == 0:
                descriptors.append(('veq0' if int(fact['bound']) == 0 else 'veqge',
                                    decode_poly(fact['expr']), p, 0))
        elif kind == 'valuation_mod':
            continue
    return descriptors


def _env_ok_descriptors(env, descriptors):
    for kind, poly, mod, target in descriptors:
        if kind == 'coprime':
            for p in target:
                if _eval_poly_mod(poly, env, p) == 0 \
                        and _eval_poly_mod(mod, env, p) == 0:
                    return False
            continue
        value = _eval_poly_mod(poly, env, mod)
        if value is None:
            continue
        if kind == 'cong':
            if value != target:
                return False
        elif kind == 'divides':
            if value != 0:
                return False
        elif kind == 'not_divides':
            if value == 0:
                return False
        elif kind == 'vge1':
            if value != 0:
                return False
        elif kind == 'veqge':
            if value != 0:
                return False
        elif kind == 'veq0':
            if value == 0:
                return False
    return True


def _tuple_filters_ok(env, enum_modulus, filter_facts):
    return _env_ok_descriptors(env, _make_filter_descriptors(filter_facts, enum_modulus))


def _derive_mod_enum(rule, premises, aux, domains):
    eq_polys = []
    filter_facts = []
    variables = set(aux.get('variables', []))
    for premise in premises:
        if premise['kind'] == 'eq':
            poly = decode_poly(premise['poly'])
            require(all(c.denominator == 1 for c in poly.values()), '模枚举要求整系数')
            eq_polys.append(poly)
            variables.update(ch for term in poly for ch in term)
        elif premise['kind'] in _FILTER_KINDS:
            filter_facts.append(premise)
            for key in ('expr', 'a', 'b'):
                if key in premise and isinstance(premise[key], dict):
                    variables.update(ch for term in premise[key] for ch in term)
        else:
            require(False, '模枚举前提类型不符')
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
    require(all(domains.get(v) in ('int', 'nnint', 'posint') for v in variables),
            '模枚举要求整数变量')
    enum_modulus = int(aux['enum_modulus'])
    require(claimed_modulus >= 1, '声明模数须为正')
    if rule in ('mod_enum_not_divides', 'mod_enum_exists', 'mod_enum_not_both'):
        require(_is_prime(claimed_modulus), '声明素数须为素数')
    require(enum_modulus >= 2 and enum_modulus % claimed_modulus == 0,
            '枚举模数必须是声明模数的倍数且至少为 2')
    require(enum_modulus ** len(variables) <= 300000, '模枚举规模过大')
    _descriptors = _make_filter_descriptors(filter_facts, enum_modulus)
    # 变量未被枚举覆盖的过滤条件无法安全判定，丢弃（弱化但仍成立）
    _varset = set(variables)

    def _descriptor_vars_ok(desc):
        kind_d, poly_d, third_d, _t = desc
        if {ch for term in poly_d for ch in term} - _varset:
            return False
        if kind_d == 'coprime' and {ch for term in third_d for ch in term} - _varset:
            return False
        return True

    _descriptors = [d for d in _descriptors if _descriptor_vars_ok(d)]
    tuples = [env for env in _residue_tuples(eq_polys, variables, enum_modulus)
              if _env_ok_descriptors(env, _descriptors)]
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
        require(0 <= int(aux['residue']) < claimed_modulus, '残数须规范化')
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


_INTRODUCING_RULES = ('extract_root', 'substitute_mod', 'extract_alloc_root',
                       'quotient_substitute')
_DOMAIN_KINDS = ('real', 'int', 'nn', 'nnint', 'pos', 'posint')


def verify(cert, expected_domains=None):
    """返回目标下标。调用方指定的变量一律是外层参数，不能被局部见证绑定。

    独立重放时，含新见证的目标只陈述分支内的存在关系。
    兼容提取器将局部见证以 int 写回 domains，但不得提前使用或加强它的域。
    """
    return _verify(cert, expected_domains, set(expected_domains or {}))


def _verify(cert, expected_domains, outer_vars):
    try:
        facts = [dict(f) for f in cert['givens']]
        declared_domains = dict(cert['domains'])
        givens_vars = set()
        for fact in facts:
            givens_vars.update(_fact_vars(fact))
        for var in givens_vars:
            require(var in declared_domains, f'前提变量 {var} 缺少域声明')
            require(declared_domains[var] in _DOMAIN_KINDS, f'变量 {var} 域种类不合法')
        if expected_domains is not None:
            for var, kind in expected_domains.items():
                if var in declared_domains:
                    require(declared_domains[var] == kind,
                            f'变量 {var} 域与外部上下文不一致')
        # 尚未被引入步解释的见证变量不进入当前作用域：预声明（如提取证书
        # 把已引入变量写回 domains）不得在引入之前被当作已有变量使用。
        future_vars = {
            step.get('aux', {}).get('new_var')
            for step in cert['steps']
            if isinstance(step, dict) and step.get('rule') in _INTRODUCING_RULES
            and isinstance(step.get('aux', {}), dict)
        }
        domains = {k: v for k, v in declared_domains.items() if k not in future_vars}
        seen_vars = set(givens_vars)
        introduced_vars = set()
        step_vars = set()
        for step in cert['steps']:
            premises = []
            for index in step['premises']:
                require(isinstance(index, int) and 0 <= index < len(facts),
                        '前提编号越界')
                premises.append(facts[index])
            if step['rule'] == 'case_false':
                aux = step.get('aux', {})
                require(len(premises) == 1 and premises[0]['kind'] == 'nonzero'
                        and premises[0]['poly'] == aux['expr'], 'case_false 缺非零前提')
                prime = int(aux['prime'])
                modulus = int(aux['modulus'])
                require(_is_prime(prime) and modulus >= 1,
                        'case_false 素数/模数参数不合法（空划分不覆盖任何剩余类）')
                require(set(aux['branches']) == {str(r) for r in range(modulus)},
                        'case_false 分支不完整')
                for residue in range(modulus):
                    branch = aux['branches'][str(residue)]
                    expected_given = {'kind': 'valuation_mod', 'prime': prime,
                                      'expr': aux['expr'], 'modulus': modulus,
                                      'residue': residue}
                    require(branch['givens'][:-1] == cert['givens']
                            and branch['givens'][-1] == expected_given,
                            '分支上下文与主证明不一致')
                    # 分支可以从头重放已引入的见证，不能占用外层参数。
                    branch_outer = (outer_vars | set(declared_domains)) - introduced_vars
                    target_idx = _verify(branch, domains, branch_outer)
                    branch_facts = branch['givens'] + [s['fact'] for s in branch['steps']]
                    require(branch_facts[target_idx].get('kind') == 'false',
                            '分支未推出矛盾')
                derived = {'kind': 'false'}
                require(derived == step['fact'], 'case_false 结论与记录不符')
                facts.append(derived)
                continue
            derived = derive(step['rule'], premises, step.get('aux', {}), domains)
            require(derived is not None, f"规则 {step['rule']} 不适用")
            require(derived == step['fact'], f"规则 {step['rule']} 结论与记录不符")
            if step['rule'] in _INTRODUCING_RULES:
                new_var = step.get('aux', {}).get('new_var')
                require(isinstance(new_var, str) and len(new_var) == 1,
                        '引入变量名不合法')
                require(new_var not in outer_vars,
                        '引入变量与外层已有变量重名')
                require(new_var not in seen_vars, '引入变量与已有变量重名')
                require(new_var not in step_vars,
                        '引入变量已在此前步骤中出现，不得冒充新见证')
                if new_var in declared_domains:
                    require(declared_domains[new_var] == 'int',
                            '引入变量的预声明域不得强于整数域')
                domains[new_var] = 'int'
                seen_vars.add(new_var)
                introduced_vars.add(new_var)
            step_vars.update(_fact_vars(step['fact']))
            facts.append(derived)
        # 步骤结论中出现的变量只能来自 givens、引入步或外部上下文；
        # 独立重放（无外部域）时以证书自身声明的变量域为限
        if expected_domains is not None:
            allowed_vars = seen_vars | set(expected_domains)
        else:
            allowed_vars = seen_vars | set(declared_domains)
        require(step_vars <= allowed_vars,
                '证书步骤出现未获合法域来源的变量')
        target = cert['target']
        require(isinstance(target, int) and 0 <= target < len(facts), '目标下标越界')
        return target
    except InvalidProof:
        raise
    except (ValueError, TypeError, KeyError, AttributeError) as error:
        raise InvalidProof(f'NT 证书格式错误：{error}') from error
