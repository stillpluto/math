"""正整数幂见证的独立重放核验。

使用 EQ、COP、POW、ORD 和素指数算术；分母大于 1 时另需 DIV、MOD。不导入搜索端：
调用方给出的 JSON 证据会被逐项重算，包括多项式恒等式、整除与
正性证书、两两互素证书，以及按素数支撑分类得到的指数同余。
"""
from fractions import Fraction
from itertools import combinations
from math import gcd
import re

from .algebra import Equation, Term
from .facts import Coprime, InvalidProof, Parity, require

_NAME = re.compile(r'[A-Za-z][A-Za-z0-9]*\Z')
_MAX_TERMS = 64
_MAX_COEFF = 10 ** 9
_MAX_EXP = 256


def _is_int(value):
    return type(value) is int


def _check_factors_data(data):
    require(isinstance(data, list), '单项式因子格式错误')
    out = []
    last = None
    for item in data:
        require(isinstance(item, list) and len(item) == 2, '单项式因子格式错误')
        name, exp = item
        require(isinstance(name, str) and _NAME.match(name), '变量名不合法')
        require(_is_int(exp) and 1 <= exp <= _MAX_EXP, '变量指数不合法')
        key = (name, exp)
        require(last is None or name > last, '单项式变量名未严格排序或重复')
        last = name
        out.append(key)
    return tuple(out)


def _decode_term(data):
    require(isinstance(data, dict) and set(data) == {'coeff', 'factors'}, '项格式错误')
    coeff = data['coeff']
    require(_is_int(coeff) and abs(coeff) <= _MAX_COEFF, '项系数不合法')
    require(coeff > 0, '项系数必须为正')
    return _check_factors_data(data['factors']), coeff


def _decode_coeff(data, *, rational=False):
    if _is_int(data):
        require(abs(data) <= _MAX_COEFF, '多项式系数过大')
        return Fraction(data)
    if rational:
        require(isinstance(data, list) and len(data) == 2, '有理系数格式错误')
        num, den = data
        require(_is_int(num) and _is_int(den) and den > 0, '有理系数格式错误')
        require(abs(num) <= _MAX_COEFF and den <= _MAX_COEFF, '有理系数过大')
        require(gcd(abs(num), den) == 1, '有理系数未约分')
        return Fraction(num, den)
    require(False, '多项式系数必须是整数')


def _decode_poly(data, *, rational=False, integer=False):
    require(isinstance(data, dict) and set(data) == {'terms'}, '多项式格式错误')
    items = data['terms']
    require(isinstance(items, list) and len(items) <= _MAX_TERMS, '多项式项数不合法')
    out = {}
    last = None
    for item in items:
        require(isinstance(item, list) and len(item) == 2, '多项式项格式错误')
        mono = _check_factors_data(item[0])
        require(last is None or mono > last, '多项式项未严格排序或重复')
        last = mono
        coeff = _decode_coeff(item[1], rational=rational)
        if integer:
            require(coeff.denominator == 1, '多项式系数必须是整数')
        require(coeff != 0, '多项式不得含零系数项')
        out[mono] = coeff
    return out


def _add(a, b, scale=1):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fraction(0)) + scale * v
        if not out[k]:
            del out[k]
    return out


def _mul(a, b):
    require(len(a) * len(b) <= 4096, '多项式乘积过大')
    out = {}
    for ma, ca in a.items():
        da = dict(ma)
        for mb, cb in b.items():
            merged = dict(da)
            for name, exp in mb:
                if name in merged and merged[name] + exp > 4 * _MAX_EXP:
                    require(False, '多项式指数过大')
                merged[name] = merged.get(name, 0) + exp
            key = tuple(sorted(merged.items()))
            out[key] = out.get(key, Fraction(0)) + ca * cb
    return {k: v for k, v in out.items() if v}


def _pow_poly(a, k):
    out = {(): Fraction(1)}
    for _ in range(k):
        out = _mul(out, a)
    return out


def _scale_poly(a, c):
    return {k: c * v for k, v in a.items() if c * v}


def _eq_poly(eq):
    return {tuple(factors): Fraction(coeff) for factors, coeff in eq.polynomial().items()}


def _term_poly(mono, coeff):
    return {mono: Fraction(coeff)}


def _names_of(poly):
    return {name for mono in poly for name, _exp in mono}


def _int_root(value, k):
    if value < 0:
        return None
    if value in (0, 1):
        return value
    lo, hi = 1, 1 << (value.bit_length() // k + 2)
    while lo <= hi:
        mid = (lo + hi) // 2
        got = mid ** k
        if got == value:
            return mid
        if got < value:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def _canonical(mono_coeffs):
    """把混合符号的等式多项式写成正系数左项减单个右项，不成功返回 None。

    若有多个写法，优先右端为单个变量的一次项（如根的幂等于原变量），
    其次右端为单个变量的幂项。
    """
    items = sorted(mono_coeffs.items())
    require(items and all(c.denominator == 1 for _m, c in items), '等式系数必须是整数')
    best = None
    for sign in (1, -1):
        for idx, (mono, coeff) in enumerate(items):
            rhs_coeff = -sign * coeff
            if rhs_coeff <= 0:
                continue
            lhs = []
            ok = True
            for j, (m2, c2) in enumerate(items):
                if j == idx:
                    continue
                value = sign * c2
                if value <= 0:
                    ok = False
                    break
                lhs.append(Term(m2, int(value)))
            if not (ok and lhs):
                continue
            if len(mono) == 1 and mono[0][1] == 1:
                score = 0
            elif len(mono) == 1:
                score = 1
            else:
                score = 2
            candidate = (score, 0 if sign == 1 else 1, idx,
                         Equation(tuple(lhs), Term(mono, int(rhs_coeff))))
            if best is None or candidate[:3] < best[:3]:
                best = candidate
    return best[3] if best else None


def valuation_problem(roots, k, p, q, coefficient, monomial, pairs):
    """对已验恒等式 q^k ∏F_j = (p·coefficient·∏x_i^a_i)^k 逐项取任意素数的指数。

    符号标明来源，不能把尚未证实的根或用户变量冒充因子。对同一底数合并指数，
    1 的素指数恒为 0。下面只生成线性等式及待证目标，不对可整除性作推断。
    """
    require(set(roots).isdisjoint(name for name, _ in monomial), '根名占用乘积的底数')
    factors = [f'factor_{j}' for j in range(len(roots))]
    balance = {f: 1 for f in factors}
    for value, exp in ((q, k), (p, -k), (coefficient, -k)):
        if value != 1:
            name = f'constant_{value}'
            balance[name] = balance.get(name, 0) + exp
    for name, exp in monomial:
        balance[f'variable_{name}'] = -k * exp
    edges = [(factors[a], factors[b]) for a, b in pairs]
    goals = {f: (k, root) for f, root in zip(factors, roots)}
    return {x: c for x, c in balance.items() if c}, edges, goals


def _validate(state, i, evidence):
    require(type(i) is int and 1 <= i <= len(state.records), '前提编号不合法')
    eq = state.at(i)
    require(isinstance(evidence, dict), '证据必须是对象')
    require(set(evidence) == {'version', 'source', 'exponent', 'factors',
                               'integrality', 'positivity', 'identity',
                               'coprime_pairs', 'valuations', 'recoveries'},
            '证据字段不完整或有多余字段')
    require(_is_int(evidence['version']) and evidence['version'] == 1, '证据版本不合法')
    require(_is_int(evidence['source']) and evidence['source'] == i, '证据来源编号不符')
    k = evidence['exponent']
    require(_is_int(k) and 2 <= k <= 6, '幂次不合法')

    raw_factors = evidence['factors']
    require(isinstance(raw_factors, list) and 2 <= len(raw_factors) <= 6, '因子数量不合法')
    n = len(raw_factors)
    polys, dens, roots = [], [], []
    for entry in raw_factors:
        require(isinstance(entry, dict) and set(entry) == {'coeffs', 'denominator', 'root'},
                '因子字段不合法')
        coeffs = entry['coeffs']
        require(isinstance(coeffs, list) and 1 <= len(coeffs) <= 8, '因子系数不合法')
        poly = {}
        last = None
        for item in coeffs:
            require(isinstance(item, list) and len(item) == 3, '因子系数格式错误')
            name, exp, coeff = item
            require(isinstance(name, str) and _NAME.match(name), '因子变量名不合法')
            require(_is_int(exp) and 1 <= exp <= _MAX_EXP, '因子指数不合法')
            require(_is_int(coeff) and coeff != 0 and abs(coeff) <= _MAX_COEFF,
                    '因子系数不合法')
            require(last is None or name > last, '因子变量未严格排序或重复')
            last = name
            poly[((name, exp),)] = Fraction(coeff)
        require(poly, '因子不能为空')
        require(_names_of(poly) <= eq.names, '因子含来源等式外的变量')
        den = entry['denominator']
        require(_is_int(den) and 1 <= den <= 1000, '因子分母不合法')
        root = entry['root']
        require(isinstance(root, str) and _NAME.match(root), '新根名称不合法')
        require(root not in state.names and root not in eq.names, '新根名称不新鲜')
        require(root not in roots, '新根名称重复')
        roots.append(root)
        polys.append(poly)
        dens.append(den)

    if any(d > 1 for d in dens):
        state.needs('DIV', 'MOD')
    state.needs('EQ', 'COP', 'POW', 'ORD')

    # 整除性：分母 1 平凡；分母 2 由全部相关变量的奇偶事实按模 2 复核。
    integrality = evidence['integrality']
    require(isinstance(integrality, list) and len(integrality) == n, '整除性记录不完整')
    integ_refs = []
    for j, entry in enumerate(integrality):
        require(isinstance(entry, dict) and set(entry) == {'factor', 'divisor', 'refs'},
                '整除性字段不合法')
        require(_is_int(entry['factor']) and entry['factor'] == j, '整除性次序不符')
        require(_is_int(entry['divisor']) and entry['divisor'] == dens[j], '整除性分母不符')
        refs = entry['refs']
        require(isinstance(refs, list) and all(_is_int(r) for r in refs), '整除性引用不合法')
        require(refs == sorted(set(refs)), '整除性引用未排序或重复')
        for r in refs:
            state.at(r, Parity)
        if dens[j] == 1:
            require(not refs, '分母为 1 时不得引用奇偶事实')
            integ_refs.append(())
            continue
        require(dens[j] == 2, '本核验只接受分母 1 或由奇偶性证明的分母 2')
        names = sorted(_names_of(polys[j]))
        bits = []
        expect = []
        for name in names:
            bit = state.parity(name)
            require(bit is not None, '缺少证明整除性所需的奇偶事实')
            bits.append((name, bit))
            expect.append(state.ref(Parity(name, bit)))
        require(refs == sorted(expect), '整除性引用与所需奇偶事实不符')
        value = 0
        bit_of = dict(bits)
        for mono, coeff in polys[j].items():
            term_bit = int(coeff) % 2
            for name, _exp in mono:
                term_bit = term_bit * bit_of[name] % 2
            value = (value + term_bit) % 2
        require(value == 0, '线性形式不能被分母整除')
        integ_refs.append(tuple(refs))

    peq = _eq_poly(eq)
    # 正性：Q 的系数全正且变量为正整数，故 Q>0；Q*P-M*Peq=target 且 target 全正，
    # 而 Peq 在本分支取值为 0，于是 P>0。同理 target 只须全正系数。
    positivity = evidence['positivity']
    require(isinstance(positivity, list) and len(positivity) == n, '正性记录不完整')
    for j, entry in enumerate(positivity):
        require(isinstance(entry, dict)
                and set(entry) == {'factor', 'multiplier', 'multiple', 'target'},
                '正性字段不合法')
        require(_is_int(entry['factor']) and entry['factor'] == j, '正性次序不符')
        q = _decode_poly(entry['multiplier'], integer=True)
        mult = _decode_poly(entry['multiple'], integer=True)
        target = _decode_poly(entry['target'], integer=True)
        require(q and target, '正性乘子与目标不能为空')
        require(all(c > 0 for c in q.values()), '正性乘子系数必须全正')
        require(all(c > 0 for c in target.values()), '正性目标系数必须全正')
        require(_names_of(q) <= eq.names and _names_of(mult) <= eq.names
                and _names_of(target) <= eq.names, '正性证书含等式外变量')
        got = _add(_add(_mul(q, polys[j]), _mul(mult, peq), -1), target, -1)
        require(not got, '正性恒等式不成立')

    # 乘积恒等式以因子值之比 R 表述。设 Dprod=prod(d_j)、L 为 prod(P_j) 的系数，
    # 则 prod(v_j) = prod(P_j)/Dprod = (L/Dprod)*W^k，其中每个 v_j=P_j/d_j。
    # 证据给出的 value 是既约分数 R=L/Dprod（恒等式中恢复 L=R*Dprod）；
    # 只有 R 的分子、分母本身都是完整 k 次幂时，素数指数论证才成立。
    # 例如数值上 2*8=4^2，若只除以 2 则剩 8 并非平方——必须用 R 而非 L 或 Dprod。
    ident = evidence['identity']
    require(isinstance(ident, dict) and set(ident) == {'value', 'resultant_term', 'multiple'},
            '乘积恒等式字段不合法')
    raw_value = ident['value']
    require(isinstance(raw_value, list) and len(raw_value) == 2, '恒等式系数格式错误')
    rnum, rden = raw_value
    require(_is_int(rnum) and _is_int(rden) and 0 < rnum <= _MAX_COEFF and 0 < rden <= _MAX_COEFF,
            '恒等式系数必须为正且不超界')
    require(gcd(rnum, rden) == 1, '恒等式系数未约分')
    p_root, q_root = _int_root(rnum, k), _int_root(rden, k)
    require(p_root is not None and q_root is not None,
            'R 的分子与分母都必须是完整的 k 次幂')
    d_product = 1
    for den in dens:
        d_product *= den
    ratio_r = Fraction(rnum, rden)
    ident_coeff = ratio_r * d_product  # L = R * prod(dens)
    w_mono, w_coeff = _decode_term(ident['resultant_term'])
    require(_names_of({w_mono: 1}) <= eq.names, '恒等式结果项含等式外变量')
    multiple = _decode_poly(ident['multiple'], rational=True)
    require(_names_of(multiple) <= eq.names, '恒等式倍式含等式外变量')
    prod = {(): Fraction(1)}
    for poly in polys:
        prod = _mul(prod, poly)
    w_poly = _pow_poly(_term_poly(w_mono, w_coeff), k)
    got = _add(_add(prod, _scale_poly(w_poly, ident_coeff), -1),
               _mul(multiple, peq), -1)
    require(not got, '乘积恒等式不成立')

    # 两两互素：每个组合的数值须等于一个单变量单项式（或常数 1），
    # 且成对的两个单变量值其底数在当前状态中互素。
    pair_refs = {}
    pairs_raw = evidence['coprime_pairs']
    expected_pairs = list(combinations(range(n), 2))
    require(isinstance(pairs_raw, list) and len(pairs_raw) == len(expected_pairs),
            '互素记录不完整')
    for entry, (a, b) in zip(pairs_raw, expected_pairs):
        require(isinstance(entry, dict) and set(entry) == {'pair', 'combinations', 'values'},
                '互素记录字段不合法')
        require(entry['pair'] == [a, b], '互素记录次序不符')
        combos, values = entry['combinations'], entry['values']
        require(isinstance(combos, list) and len(combos) == 2
                and isinstance(values, list) and len(values) == 2, '互素组合不完整')
        decoded_values = []
        refs = []
        for combo, raw_value_term in zip(combos, values):
            require(isinstance(combo, list) and len(combo) == 2
                    and all(_is_int(c) and abs(c) <= _MAX_COEFF for c in combo),
                    '互素组合系数不合法')
            require(combo != [0, 0], '互素组合不能全为零')
            mono, coeff = _decode_term(raw_value_term)
            require(coeff == 1, '互素组合值系数必须为 1')
            got_poly = _add(_scale_poly(polys[a], Fraction(combo[0], dens[a])),
                            _scale_poly(polys[b], Fraction(combo[1], dens[b])))
            require(got_poly == _term_poly(mono, 1), '互素组合恒等式不成立')
            decoded_values.append(mono)
        const_idx = [t for t, mono in enumerate(decoded_values) if not mono]
        if const_idx:
            pair_refs[(a, b)] = ()
        else:
            require(all(len(mono) == 1 for mono in decoded_values),
                    '互素组合值必须是单变量单项式或常数')
            x, y = decoded_values[0][0][0], decoded_values[1][0][0]
            require(x != y, '互素组合不能给出同一变量')
            refs.append(state.ref(Coprime(x, y)))
            pair_refs[(a, b)] = tuple(refs)

    # 只传入已经核对的乘积等式和互素边，以实际素指数推导给出每一个根。
    from .valuation_proof import verify as verify_valuations
    problem = valuation_problem(roots, k, p_root, q_root, w_coeff, w_mono, pair_refs)
    require(verify_valuations(*problem, evidence['valuations']), '缺少根的指数构造')

    # 线性恢复：sum(c_j * P_j/d_j) 须恒等于给出的单项式值。
    recoveries_raw = evidence['recoveries']
    require(isinstance(recoveries_raw, list) and len(recoveries_raw) <= 32, '恢复记录不合法')
    recoveries = []
    seen_combos = set()
    for entry in recoveries_raw:
        require(isinstance(entry, dict) and set(entry) == {'coeffs', 'value'}, '恢复字段不合法')
        coeffs = entry['coeffs']
        require(isinstance(coeffs, list) and len(coeffs) == n
                and all(_is_int(c) and abs(c) <= _MAX_COEFF for c in coeffs), '恢复系数不合法')
        require(any(coeffs), '恢复系数不能全为零')
        require(tuple(coeffs) not in seen_combos, '恢复记录重复')
        seen_combos.add(tuple(coeffs))
        mono, coeff = _decode_term(entry['value'])
        require(_names_of({mono: 1}) <= eq.names, '恢复值含等式外变量')
        total = {}
        for c, poly, den in zip(coeffs, polys, dens):
            if c:
                total = _add(total, _scale_poly(poly, Fraction(c, den)))
        require(total == _term_poly(mono, coeff), '恢复恒等式不成立')
        recoveries.append((tuple(coeffs), mono, coeff))

    return {
        'k': k, 'polys': polys, 'dens': dens, 'roots': roots,
        'integ_refs': integ_refs, 'pair_refs': pair_refs,
        'w_mono': w_mono, 'w_coeff': w_coeff, 'p_root': p_root, 'q_root': q_root,
        'recoveries': recoveries,
    }


def realize(state, i, evidence):
    """独立重放证据，在 state 的子状态上加入新根关系；不饱和、不标记已用。"""
    try:
        info = _validate(state, i, evidence)
    except InvalidProof:
        raise
    except (ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as error:
        raise InvalidProof(f'幂见证证据无法核验：{error}') from error

    k = info['k']
    polys, dens, roots = info['polys'], info['dens'], info['roots']
    n = len(roots)
    root_terms = [Term(((r, 1),)) for r in roots]

    planned = []
    base = len(state.records)
    # 任一根都依赖整个乘积的整性和排他性。跨因子的奇偶、互素依据不可丢失。
    refs = [i]
    for group in (*info['integ_refs'], *info['pair_refs'].values()):
        refs.extend(group)
    dependencies = tuple(dict.fromkeys(refs))

    def fid(j):
        return base + j + 1

    for j in range(n):
        expr = dict(polys[j])
        expr = _add(expr, _term_poly(((roots[j], k),), dens[j]), -1)
        # expr 有理转整数：P_j 与 d_j*w^k 均为整数系数。
        fact = _canonical(expr)
        require(fact is not None, '因子等式不能写成正系数形式')
        planned.append((fact, 'POW', dependencies))

    for coeffs, mono, coeff in info['recoveries']:
        # 按 c_j*w_j^k - value 构造恢复等式。
        expr = {}
        for c, rname in zip(coeffs, roots):
            if c:
                expr = _add(expr, {((rname, k),): Fraction(c)})
        expr = _add(expr, _term_poly(mono, coeff), -1)
        fact = _canonical(expr)
        require(fact is not None, '恢复等式不能写成正系数形式')
        refs_recovery = tuple(dict.fromkeys(
            [i] + [fid(j) for j, c in enumerate(coeffs) if c]))
        planned.append((fact, 'EQ', refs_recovery))

    # 乘积恢复：prod(w_j)^k = R*W^k = (p_root/q_root)^k * W^k，
    # 正整数同幂消去给出 prod(w_j)*q_root = p_root*W；
    # 其中 p_root/q_root 是既约分数 R 的根（R 已含除以分母乘积）。
    prod_term = Term((), info['q_root'])
    for rt in root_terms:
        prod_term = prod_term * rt
    rhs_term = Term(info['w_mono'], info['p_root'] * info['w_coeff'])
    product_fact = Equation((prod_term,), rhs_term)
    planned.append((product_fact, 'POW', tuple(dict.fromkeys([i] + [fid(j) for j in range(n)]))))

    for a, b in combinations(range(n), 2):
        refs_cop = tuple(dict.fromkeys(
            [fid(a), fid(b)] + list(info['pair_refs'].get((a, b), ()))))
        planned.append((Coprime(roots[a], roots[b]), 'COP', refs_cop))

    require(len({fact for fact, _r, _refs in planned}) == len(planned), '生成事实重复')
    for fact, _rule, _refs in planned:
        require(fact not in state.index, '生成事实不是新的事实')

    child = state.child()
    child.names.update(roots)
    for pos, (fact, rule, refs) in enumerate(planned, 1):
        got = child.add(fact, rule, *refs)
        require(got == base + pos, '新事实编号与预定编号不符')
    return child
