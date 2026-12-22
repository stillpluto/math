"""证明记录的独立入口。只用推理内核，不调用搜索器或信任它报告的结论。"""
from collections import Counter
from itertools import product
from math import gcd, isqrt

from .algebra import Equation, Term, parse, var
from .distribution import ENUMERATION_WORK_LIMIT, DistributionEvidence
from .facts import RULES, Conflict, Coprime, InvalidProof, Parity, State, require, saturate
from .forms import Form, Multiple, ONE, PrimeTo, RING_COEFFS, Representation, Value, X, Y, factor, multiply
from .rules import apply, order_edges


def _polynomial(terms):
    p = Counter()
    for term in terms:
        p[term.factors] += term.coeff
    return p


def _check_parameters(parent, i, child):
    """独立检查勾股引理的逆向构造。只验证参数代回原式成立不足以证明存在性。"""
    eq = parent.at(i)
    a, b, c = (var(name, e//2) for name, e in eq.powers)
    if parent.parity(b.atom[0]) == 1:
        a, b = b, a
    parent.ref(Coprime(a.atom[0], c.atom[0]))
    for t, parity in ((a, 1), (b, 0), (c, 1)):
        parent.ref(Parity(t.atom[0], parity))
    require(eq.polynomial() == Equation((a**2, b**2), c**2).polynomial(),
            '无法证明斜边严格大于直角边')

    # c²=a²+b² 且 b>0，故 c>a。两数同奇，以下分别为 2U、2V，U,V 是正整数。
    twice_u, twice_v = (c, a), (c, Term(a.factors, -a.coeff))
    two = Term((), 2)
    # 验证 U+V=c、U-V=a。U,V 的公因子必整除 a,c，故两者互素。
    require(_polynomial(twice_u + twice_v) == _polynomial([two*c])
            and _polynomial(twice_v + (two*a,)) == _polynomial(twice_u),
            '半和差的互素依据不成立')
    # 检查 4UV-b² 正是输入等式的相反数，故 UV=(b/2)²。
    expanded = _polynomial(x*y for x in twice_u for y in twice_v)
    expanded.subtract(_polynomial([b**2]))
    require(expanded == Counter({k: -v for k, v in eq.polynomial().items()}),
            '半和差的乘积不是所需平方')
    # SQ 给出互素正根 m,n。检验搜索器给出的三个关系正是这两个根的和、差、积。
    rows = [r.fact for r in child.records[child.start:] if r.rule == 'PY']
    require(len(rows) == 4, '勾股参数化记录不完整')
    difference, even, hypotenuse, coprime = rows
    m, n = difference.rhs.atom[0], next(x for x in even.lhs[0].names if x != difference.rhs.atom[0])
    require({m, n} == child.names - parent.names and coprime == Coprime(m, n)
            and difference == Equation((a, var(n, 2)), var(m, 2))
            and even == Equation((two*var(m)*var(n),), b)
            and hypotenuse == Equation((var(m, 2), var(n, 2)), c), '勾股参数化结论不符')


def _check_conjugate(parent, difference_id, sum_id, child):
    """独立按原等式的多项式线性组合复核消项，不调用配对匹配器。"""
    first, second = parent.at(difference_id), parent.at(sum_id)
    result = child.at(child.start + 1)
    # 若两式的残差为 P=S+V-U、Q=U+V-T，新等式的残差应为 TP+(V-U)Q。
    u, t = first.rhs, second.rhs
    summands = list(second.lhs)
    require(len(summands) == 2 and u in summands, '缺少用于消项的公共项')
    summands.remove(u)
    v, = summands

    def multiple(eq, term):
        return _polynomial(term * Term(powers, c) for powers, c in eq.polynomial().items())

    expected = multiple(first, t)
    expected.update(multiple(second, v))
    expected.subtract(multiple(second, u))
    require(expected == Counter(result.polynomial()), '平方差消项不保持等式')


def _check_minimum(state, i, chain):
    state.needs('MIN', 'ORD')
    eq = state.at(i)
    witnesses = eq.witnesses(state.goal)
    require(witnesses and state.goal.replace(witnesses).polynomial() == eq.polynomial(),
            '新解代回后与当前最小解的方程不同')
    end = state.goal.rhs.atom[0]
    current = str(witnesses[end])
    edges = set(order_edges(state))
    strict = False
    for edge in chain:
        require(tuple(edge) in edges and edge[0] == current, f'大小关系无依据或不连续：{edge}')
        strict |= edge[1] == '<'
        current = edge[2]
    require(current == end and strict, '未证明下降量严格变小')


def _norm_q(coeffs, a, b):
    A, B, C = coeffs
    return A*a*a + B*a*b + C*b*b


def _norm_mul_int(coeffs, left, right):
    _, B, C = coeffs
    a, b = left
    c, d = right
    return a*c - C*b*d, a*d + b*c + B*b*d


_EIS = (1, -1, 1)
_RING_DISC = {(1, 0, 1): 4, (1, 0, 2): 8, (1, -1, 1): 3, (1, 1, 1): 3, (1, 0, 3): 3}


def _norm_ring_coeffs(coeffs):
    return _EIS if coeffs == (1, 0, 3) else coeffs


def _norm_elems(coeffs, size):
    bound = isqrt(2*size)
    return [(a, b) for a, b in product(range(-bound, bound+1), repeat=2)
            if _norm_q(coeffs, a, b) == size]


def _sign_collapse(elems, k):
    if k % 2:
        return {(a, b) if (a, b) > (0, 0) else (-a, -b) for a, b in elems}
    return set(elems)


def _norm_expected(coeffs, p, k):
    """独立穷举环范数 p 的系数。范数型均有 Q>=(a²+b²)/2，故界 sqrt(2p) 完整；
    奇次幂吸收总负号，偶次幂保留全部单位倍系数。"""
    return _sign_collapse(_norm_elems(coeffs, p), k)


def _norm_expected_for(coeffs, p, k):
    if coeffs == (1, 0, 3):
        elems = [e for e in _norm_elems(_EIS, p) if e[0] % 2 == 1 and e[1] % 2 == 0]
        return _sign_collapse(elems, k)
    return _norm_expected(coeffs, p, k)


def _norm_divisor_ok(coeffs, p, divisor):
    r, s = divisor
    if _norm_q(coeffs, r, s) != p:
        return False
    conj = (r + coeffs[1]*s, -s)
    return all(all(v % p == 0 for v in _norm_mul_int(coeffs, xy, conj))
               for xy in product(range(p), repeat=2) if _norm_q(coeffs, *xy) % p == 0)


def _norm_images_expected(coeffs, coeff, k):
    _, B, C = coeffs
    image = coeff[0]*ONE, coeff[1]*ONE
    for _ in range(k):
        f, g = image
        image = f*X - C*(g*Y), f*Y + g*X + B*(g*Y)
    return image


def _diag_images_expected(coeff, k):
    def mul_pair(left, right):
        f1, g1 = left
        f2, g2 = right
        return f1*f2 - g1*g2, f1*g2 + f2*g1 - g1*g2

    base = Form((1, 1)), Form((0, 2))            # H=(U+V, 2V) 的 Eisenstein 对
    pair = base
    for _ in range(1, k):
        pair = mul_pair(pair, base)
    A, B = mul_pair((coeff[0]*ONE, coeff[1]*ONE), pair)
    if any(c % 2 for c in B.coeffs):
        return None
    y_form = Form(tuple(c // 2 for c in B.coeffs))
    return A + (-1)*y_form, y_form


def _norm_images_expected_for(coeffs, coeff, k):
    if coeffs == (1, 0, 3):
        return _diag_images_expected(coeff, k)
    return _norm_images_expected(coeffs, coeff, k)


def _norm_identity_ok(coeffs, images, p, k):
    A, B, C = coeffs
    f, g = images
    return A*(f*f) + B*(f*g) + C*(g*g) == p * (Form(coeffs) ** k)


def _norm_mode(coeffs, p):
    """先限制类型与范围再判分歧：s=1 走单位模式，s>1 时 p<=|环判别式| 才试除。"""
    require(coeffs in RING_COEFFS, '尚未证明该二次型有带余除法')
    require(type(p) is int and p >= 1, '参数不合法')
    d = RING_COEFFS[coeffs]
    if p == 1:
        return d
    disc = _RING_DISC[coeffs]
    require(p <= disc and all(p % j for j in range(2, isqrt(p) + 1)),
            '未排除判别式的素因子')
    v = disc
    while v % p == 0:
        v //= p
    require(v == 1, '未排除判别式的素因子')
    return d


def _small_prime_factors(n):
    out, m, q = [], n, 2
    while q * q <= m:
        if m % q == 0:
            out.append(q)
            while m % q == 0:
                m //= q
        q += 1
    return out + ([m] if m > 1 else [])


def _norm_premises_ok(parent, coeffs, p, root):
    if coeffs == (1, 0, 3):
        modulus, primes = 6, [2, 3]
    elif p == 1:
        modulus = 2 * RING_COEFFS[coeffs]
        primes = _small_prime_factors(modulus)
    else:
        return PrimeTo(root, p) in parent.index
    return PrimeTo(root, modulus) in parent.index or \
        all(PrimeTo(root, q) in parent.index for q in primes)


def _norm_stmt_from_fact(parent, i):
    fact = parent.at(i, (Value, Equation))
    if isinstance(fact, Value):
        require(fact.form.degree == 2, '需要二次型')
        return fact.axes, fact.form.coeffs, fact.scale, fact.root, fact.exponent
    require(len(fact.rhs.factors) == 1 and fact.rhs.coeff > 0, '需要正定型等式')
    (root, k), = fact.rhs.factors
    quad, names = {}, set()
    for term in fact.lhs:
        require(sum(e for _, e in term.factors) == 2, '需要正定型等式')
        quad[term.factors] = quad.get(term.factors, 0) + term.coeff
        names.update(term.names)
    require(len(names) == 2 and root not in names, '需要正定型等式')
    a, b = sorted(names)
    coeffs = (quad.get(((a, 2),), 0), quad.get(((a, 1), (b, 1)), 0), quad.get(((b, 2),), 0))
    axes = (a, b)
    if coeffs not in RING_COEFFS and (coeffs[2], coeffs[1], coeffs[0]) in RING_COEFFS:
        axes, coeffs = (b, a), (coeffs[2], coeffs[1], coeffs[0])
    return axes, coeffs, fact.rhs.coeff, root, k


def _check_norm(parent, i, children):
    """不用生成器的单位列表：独立穷举范数系数、前提、整除性、幂展开与范数恒等式。"""
    axes, coeffs, p, root, k = _norm_stmt_from_fact(parent, i)
    require(isinstance(axes, tuple) and len(axes) == 2 and axes[0] != axes[1]
            and all(type(x) is str and x for x in axes)
            and isinstance(coeffs, tuple) and len(coeffs) == 3
            and all(type(x) is int for x in coeffs)
            and isinstance(root, str) and root and root not in axes
            and type(k) is int and k >= 1, '参数不合法')
    d = _norm_mode(coeffs, p)
    parent.ref(Coprime(*axes))
    require(_norm_premises_ok(parent, coeffs, p, root), '缺少根互素前提')
    expected = _norm_expected_for(coeffs, p, k)
    require(set(children) == {f'({a},{b})' for a, b in expected}, '整数对系数分支不完整')
    form = Form(coeffs)
    for a, b in expected:
        child = children[f'({a},{b})']
        reps = [rec.fact for rec in child.records[child.start:] if isinstance(rec.fact, Representation)]
        require(reps, '整数对参数坐标不符')
        rep = reps[0]
        require(rep.source == axes and rep.root == root and rep.prime == p and rep.t == coeffs[1]
                and rep.ring_d == d, '整数对参数坐标不符')
        if p == 1:
            require(rep.divisor == (1, 0), '除数的范数不符')
        else:
            require(_norm_divisor_ok(_norm_ring_coeffs(coeffs), p, rep.divisor),
                    '除数的范数不符或整数对未必整除')
        images = _norm_images_expected_for(coeffs, (a, b), k)
        require(images is not None and rep.images == images
                and _norm_identity_ok(coeffs, rep.images, p, k)
                and set(rep.axes) == child.names - parent.names, '整数对参数坐标不符')
        child.ref(Coprime(*rep.axes))
        child.ref(Value(rep.axes, form, 1, root, 1))


def verify_norm_local(proof):
    """独立核验 normring.build_local_proof 的局部证明字典；任一篡改均拒绝。"""
    require(isinstance(proof, dict)
            and set(proof) == {'statement', 'premises', 'divisor', 'axes', 'branches'},
            '局部证明字段不完整')
    stmt = proof['statement']
    require(isinstance(stmt, dict)
            and set(stmt) == {'axes', 'coeffs', 'prime', 'root', 'exponent', 'd', 'text'},
            '局部证明陈述不完整')
    axes, coeffs = stmt['axes'], stmt['coeffs']
    p, root, k = stmt['prime'], stmt['root'], stmt['exponent']
    require(isinstance(axes, list) and len(axes) == 2
            and all(isinstance(x, str) and x for x in axes) and len(set(axes)) == 2
            and isinstance(coeffs, list) and len(coeffs) == 3 and all(type(x) is int for x in coeffs)
            and type(p) is int and isinstance(root, str) and root and root not in axes
            and type(k) is int and type(stmt['d']) is int and isinstance(stmt['text'], str),
            '局部证明陈述不完整')
    coeffs = tuple(coeffs)
    d = _norm_mode(coeffs, p)
    require(stmt['d'] == d and k >= 1, '局部证明陈述不完整')
    scale = '' if p == 1 else f'{p}*'
    require(stmt['text'] == f'{Form(coeffs).text(tuple(axes))} = {scale}{root}^{k}',
            '局部证明陈述不完整')
    if coeffs == (1, 0, 3):
        prime_to = [[root, 2], [root, 3]]
    elif p == 1:
        prime_to = [[root, q] for q in _small_prime_factors(2 * d)]
    else:
        prime_to = [[root, p]]
    require(proof['premises'] == {'coprime': axes, 'prime_to': prime_to}, '局部证明前提不符')
    divisor = proof['divisor']
    divisor_ok = divisor == [1, 0] if p == 1 else (
        isinstance(divisor, list) and len(divisor) == 2 and all(type(x) is int for x in divisor)
        and _norm_divisor_ok(_norm_ring_coeffs(coeffs), p, tuple(divisor)))
    require(divisor_ok, '除数的范数不符或整数对未必整除')
    new_axes = proof['axes']
    require(isinstance(new_axes, list) and len(new_axes) == 2
            and all(isinstance(x, str) and x for x in new_axes) and len(set(new_axes)) == 2
            and not (set(new_axes) & (set(axes) | {root})), '局部证明参数命名不符')
    branches = proof['branches']
    require(isinstance(branches, list) and branches, '整数对系数分支不完整')
    expected = _norm_expected_for(coeffs, p, k)
    seen = set()
    for branch in branches:
        require(isinstance(branch, dict) and set(branch) == {'coeff', 'images'}, '局部证明分支不完整')
        coeff = branch['coeff']
        require(isinstance(coeff, list) and len(coeff) == 2 and all(type(x) is int for x in coeff),
                '整数对系数分支不完整')
        coeff = tuple(coeff)
        require(coeff in expected and coeff not in seen, '整数对系数分支不完整')
        seen.add(coeff)
        raw = branch['images']
        require(isinstance(raw, list) and len(raw) == 2
                and all(isinstance(im, list) and len(im) == k + 1 and all(type(x) is int for x in im)
                        for im in raw), '整数对参数坐标不符')
        images = tuple(Form(tuple(im)) for im in raw)
        wanted = _norm_images_expected_for(coeffs, coeff, k)
        require(wanted is not None and images == wanted
                and _norm_identity_ok(coeffs, images, p, k), '整数对参数坐标不符')
    require(seen == expected, '整数对系数分支不完整')
    return True


def _factors(n):
    result, d = {}, 2
    n = abs(n)
    while d * d <= n:
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def _vp(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def _is_prime(n):
    if not isinstance(n, int) or n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def _value_from_equation(eq):
    names = set()
    for term in eq.lhs:
        names.update(term.names)
    if len(names) != 2:
        return None
    axes = tuple(sorted(names))
    degree, coeffs = None, None
    for term in eq.lhs:
        factors = dict(term.factors)
        term_degree = sum(factors.values())
        if degree is None:
            degree = term_degree
            if degree < 1:
                return None
            coeffs = [0] * (degree + 1)
        elif term_degree != degree:
            return None
        coeffs[factors.get(axes[1], 0)] += term.coeff
    if coeffs is None or not any(coeffs) or len(eq.rhs.factors) != 1 or eq.rhs.coeff <= 0:
        return None
    root, exponent = eq.rhs.factors[0]
    return Value(axes, Form(tuple(coeffs)), eq.rhs.coeff, root, exponent)


def _check_value(parent, i, child):
    """不调用生成器：由原等式逐项重建齐次式，再与新增 Value 比较。"""
    eq = parent.at(i)
    expected = _value_from_equation(eq)
    require(expected is not None and expected.exponent >= 2, 'VALUE 的齐次式重建不符')
    added = [r.fact for r in child.records[child.start:] if isinstance(r.fact, Value)]
    require(added == [expected], 'VALUE 结论不符')


def _known_divisibility(parent, name):
    """按素因子展开 Multiple/PrimeTo 的（可能合数）模数；自带因子分解。"""
    known, conflict = {}, False
    for _, fact in parent.facts(Multiple):
        if fact.name == name:
            for prime in _factors(fact.prime):
                if known.get(prime) is False:
                    conflict = True
                known[prime] = True
    for _, fact in parent.facts(PrimeTo):
        if fact.name == name:
            for prime in _factors(fact.prime):
                if known.get(prime) is True:
                    conflict = True
                known[prime] = False
    return known, conflict


def _check_pdivide(parent, i, p, children):
    value = parent.at(i, Value)
    require(_is_prime(p), 'PDIVIDE 的 p 不是素数')
    known, conflict = _known_divisibility(parent, value.root)
    require(not conflict and p not in known, 'PDIVIDE 前整除性已知')
    require(set(children) == {f'{p}∤{value.root}', f'{p}|{value.root}'}, 'PDIVIDE 分支不完整')
    for label, fact in ((f'{p}∤{value.root}', PrimeTo(value.root, p)),
                        (f'{p}|{value.root}', Multiple(value.root, p, value.root))):
        child = children[label]
        require(any(r.fact == fact for r in child.records[child.start:]), f'PDIVIDE 分支 {label} 不符')


def _positive_sign(form, content, linear, quotient):
    for sign in (1, -1):
        qpos = sign * quotient
        lpos = sign * (1 if content > 0 else -1) * linear
        if qpos.degree == 2:
            a, b, c = qpos.coeffs
            if a > 0 and b * b < 4 * a * c:
                return sign
        if qpos.degree % 2 == 0 and qpos.coeffs[0] > 0 and qpos.coeffs[-1] > 0 \
                and all(v >= 0 for v in qpos.coeffs) \
                and all(v == 0 or i % 2 == 0 for i, v in enumerate(qpos.coeffs)):
            return sign
        d = form.degree
        a, b = lpos.coeffs
        if d % 2 == 1 and qpos.degree >= 2 and a and b \
                and Form((a, 0))**d + Form((0, b))**d == form:
            return sign
    return None


def _capped(value, prime, modulus):
    return None if value % modulus == 0 else _vp(abs(value), prime)


def _allocation(form, content, linear, quotient, scale, exponent, ell, mu,
                divisible):
    d = form.degree
    if scale == 1 and abs(content) == 1 and ell == d and d % 2 == 1 and _is_prime(d) \
            and linear == X + Y and form.coeffs[0] == 1 and form.coeffs[-1] == 1 \
            and all(v == 0 for v in form.coeffs[1:-1]) \
            and abs(content) * (linear * quotient) == form:
        # 奇素数幂和的 LTE 结论（独立于生成器的枚举）：见 distribution.py。
        if divisible is False:
            return (0, 0), 0
        if divisible is True:
            return ((exponent - 1) % exponent, 1 % exponent), 1
        return None
    s = _vp(scale, ell)
    target = s - _vp(abs(content), ell)
    cap = mu + 1
    modulus = ell**cap
    if (modulus + modulus // ell) * (form.degree + 1) > ENUMERATION_WORK_LIMIT:
        return None
    lower = s + (exponent if divisible else 0)
    imposed = min(lower, cap)
    exact = divisible is False
    representatives = [(1, v) for v in range(modulus)] + [(u, 1) for u in range(0, modulus, ell)]
    pairs, quotient_exact, all_exact = set(), set(), True
    for u, v in representatives:
        f_value = form.value(u, v)
        if imposed and f_value % (ell**imposed):
            continue
        if exact and s < cap and f_value % (ell**(s + 1)) == 0:
            continue
        beta = _capped(linear.value(u, v), ell, modulus)
        gamma = _capped(quotient.value(u, v), ell, modulus)
        if beta is not None and gamma is not None:
            if (beta + gamma - target) % exponent:
                continue
            pairs.add((beta % exponent, gamma % exponent))
            quotient_exact.add(gamma)
        elif beta is not None:
            pairs.add((beta % exponent, (target - beta) % exponent))
            all_exact = False
        elif gamma is not None:
            pairs.add(((target - gamma) % exponent, gamma % exponent))
            quotient_exact.add(gamma)
        else:
            return None
        if len(pairs) > 1:
            return None
    if len(pairs) != 1:
        return None
    exact_value = quotient_exact.pop() if all_exact and len(quotient_exact) == 1 else None
    return pairs.pop(), exact_value


def _check_distribute(parent, i, ref_id, child):
    """独立复核因子分配：伪除恒等式、恒号、例外素数赋值余数与旧路径条件。

    生成器只给出结论记录；本函数从父 Value 出发重新分组、重新求余式并
    重新枚举赋值，逐项比较缩放、根与乘积关系，不信任生成器的计划。
    """
    value = parent.at(i, Value)
    ref = parent.at(ref_id, (Multiple, PrimeTo))
    divisible = isinstance(ref, Multiple)
    require(ref.name == value.root and value.scale > 0 and value.exponent >= 2
            and type(ref.prime) is int and ref.prime >= 2
            and (not divisible or _is_prime(ref.prime)), 'DISTRIBUTE 前提不符')
    parent.ref(Coprime(*value.axes))
    p, k = ref.prime, value.exponent
    added = [r.fact for r in child.records[child.start:]]
    values = [f for f in added if isinstance(f, Value)]
    equations = [f for f in added if isinstance(f, Equation)]
    require(len(values) == 2, 'DISTRIBUTE 结论不完整')
    evidences = [f for f in added if isinstance(f, DistributionEvidence)]
    require(len(evidences) <= 1, '伪除证据重复')
    if evidences:
        ev, = evidences
        content, lines, rest = factor(value.form)
        require(ev.content == content and ev.linear in lines and ev.prime == p
                and ev.divisible == divisible, '伪除证据的分组不符')
        idx = lines.index(ev.linear)
        expected_q = rest
        for j, line in enumerate(lines):
            if j != idx:
                expected_q = line * expected_q
        require(ev.quotient == expected_q and content * (ev.linear * ev.quotient) == value.form,
                '伪除证据的余因子不符')
        m = ev.quotient.degree
        a, b = ev.linear.coeffs
        g0 = gcd(a, b)
        primitive = Form((a // g0, b // g0))
        pa, pb = primitive.coeffs
        require(m >= 1 and ev.pseudo_quotient.degree == m - 1, '伪除商次数不符')
        if ev.axis == 'Y':
            require(pa and ev.remainder == ev.quotient.value(-pb, pa)
                    and pa**m * ev.quotient == primitive * ev.pseudo_quotient
                    + ev.remainder * (Y**m), '伪除恒等式不符')
        else:
            require(ev.axis == 'X' and pb and ev.remainder == ev.quotient.value(pb, -pa)
                    and pb**m * ev.quotient == primitive * ev.pseudo_quotient
                    + ev.remainder * (X**m), '伪除恒等式不符')
        require(ev.bound == abs(g0 * ev.quotient.value(-pb, pa)) and ev.bound > 0,
                '余式界不符')
        sign = _positive_sign(value.form, content, ev.linear, ev.quotient)
        require(sign is not None and sign == ev.sign, '余因子的恒号不符')
        bound_factors = _factors(ev.bound)
        exceptional = sorted(set(bound_factors) | set(_factors(value.scale))
                               | set(_factors(abs(content))))
        known, conflict = _known_divisibility(parent, value.root)
        require(not conflict, '根在同一素数处整除事实矛盾')
        scale_left = scale_right = 1
        num = den = 1
        quotient_exact = None
        for ell in exceptional:
            allocated = _allocation(value.form, content, ev.linear, ev.quotient,
                                     value.scale, k, ell, bound_factors.get(ell, 0),
                                     known.get(ell))
            require(allocated is not None, f'例外素数 {ell} 的赋值分配可疑')
            (left_exp, right_exp), exact_value = allocated
            scale_left *= ell**left_exp
            scale_right *= ell**right_exp
            if ell == p:
                quotient_exact = exact_value
            diff = _vp(abs(content), ell) + left_exp + right_exp - _vp(value.scale, ell)
            require(diff % k == 0, '赋值余数与右侧系数不符')
            if diff > 0:
                num *= ell**(diff // k)
            else:
                den *= ell**(-diff // k)
        linear_pos = sign * (1 if content > 0 else -1) * ev.linear
        quotient_pos = sign * ev.quotient
        expected_prime_to = quotient_exact is not None \
            and quotient_exact == _vp(scale_right, p)
    else:
        require(divisible, '无伪除证据时只能走旧路径')
        content, lines, q = factor(value.form)
        require(content == 1 and len(lines) == 1 and q.degree > 0
                and lines[0] * q == value.form, '旧路径的因子分组不符')
        line, = lines
        a, b = line.coeffs
        pure = abs(q.value(b, -a))
        require(gcd(a, b) == 1 and pure > 1, '旧路径的余式不符')
        while pure % p == 0:
            pure //= p
        require(pure == 1, '旧路径的余式不是纯 p 幂')
        definite = q.degree == 2 and q.coeffs[0] > 0 \
            and q.coeffs[1]**2 < 4 * q.coeffs[0] * q.coeffs[2]
        odd_sum = k % 2 and value.form == X**k + Y**k and line == X + Y
        require(definite or odd_sum, '旧路径的恒号不符')
        if not (odd_sum and k == p and _is_prime(k)):
            # 非奇素数幂和的代数情形才枚举，且受总工作量上限约束。
            require((p * p) ** 2 * (value.form.degree + 1) <= ENUMERATION_WORK_LIMIT,
                    '旧路径的枚举工作量超限')
            modulus = p * p
            residues = {q.value(u, v) % modulus for u, v in product(range(modulus), repeat=2)
                        if gcd(u, v, p) == 1 and value.form.value(u, v) % modulus == 0}
            require(residues and all(r and r % p == 0 for r in residues),
                    '旧路径的模 p² 条件不符')
        linear_pos, quotient_pos = line, q
        scale_left, scale_right, num, den = p**(k - 1), p, p, 1
        expected_prime_to = True
    s, t = values[0].root, values[1].root
    require(values[0] == Value(value.axes, linear_pos, scale_left, s, k)
            and values[1] == Value(value.axes, quotient_pos, scale_right, t, k),
            'DISTRIBUTE 的因子结论不符')
    require({s, t} == child.names - parent.names and s not in parent.names
            and t not in parent.names, 'DISTRIBUTE 的新变量不符')
    expected_eq = Equation((Term((), num) * var(s) * var(t),), Term((), den) * var(value.root))
    require(equations == [expected_eq], 'DISTRIBUTE 的乘积关系不符')
    require((PrimeTo(t, p) in added) == expected_prime_to, 'DISTRIBUTE 的互素结论不符')


def _replay(state, node, path):
    require(isinstance(node, dict) and set(node) == {'facts', 'action', 'branches'},
            f'{path} 证明节点不完整')
    require(node['facts'] == state.trace(), f'{path} 事实或前提编号与推导不符')
    action, branches = node['action'], node['branches']
    require(isinstance(action, list) and action and isinstance(branches, dict), f'{path} 动作格式错误')
    op, *args = action
    if op in ('MIN', 'FALSE'):
        require(not branches, f'{path} 结束节点不能带分支')
        if op == 'MIN':
            require(len(args) == 2, '最小性证明缺少方程或不等链')
            _check_minimum(state, *args)
        else:
            require(len(args) == 1, '矛盾依据数量错误')
            state.at(args[0], Conflict)
        return 0
    try:
        children = apply(state, action)
    except InvalidProof as error:
        raise InvalidProof(f'{path} {op}：{error}') from error
    require(set(branches) == set(children), f'{path} {op} 分支未全部覆盖')
    if op == 'PY':
        _check_parameters(state, args[0], children['next'])
    if op == 'NORM':
        _check_norm(state, args[0], children)
    if op == 'CONJ':
        _check_conjugate(state, *args, children['next'])
    if op == 'VALUE':
        _check_value(state, args[0], children['next'])
    if op == 'PDIVIDE':
        _check_pdivide(state, *args, children)
    if op == 'DISTRIBUTE':
        _check_distribute(state, *args, children['next'])
    depths = []
    for label, child in children.items():
        proof = branches[label]
        if isinstance(child, str):
            require(proof == {'mirror': child}, '对称分支指向不符')
        else:
            depths.append(_replay(child, proof, f'{path}/{op}[{label}]'))
    require(depths, '分支没有实际证明')
    return 1 + max(depths)


def verify(source, certificate, *, rules=RULES):
    """调用者给出预期原题和允许使用的规则。返回核实过的最大分支深度。"""
    try:
        original = parse(source)
        require(set(certificate) == {'goal', 'candidate', 'map', 'rules', 'tree'}, '证明文件字段不完整')
        require(str(original) == certificate['goal'], '证明与指定原题不一致')
        declared = certificate['rules']
        require(isinstance(declared, list) and set(declared) <= RULES, '证明使用了未知规则')
        target = parse(certificate['candidate'])
        name, e = target.rhs.atom
        old, k = original.rhs.atom
        require(name not in original.names and target.lhs == original.lhs and k % e == 0,
                '候选方程不能由原题映射得到')
        replacement = var(old, k // e)
        require(certificate['map'] == {name: str(replacement)}
                and target.replace({name: replacement}).polynomial() == original.polynomial(),
                '原题到候选方程的映射错误')
        # 这里只假设候选方程有最小解。不得把这个映射当作最小解的前提。
        state = saturate(State(target, rules.intersection(declared), original.names))
        return _replay(state, certificate['tree'], '根')
    except InvalidProof:
        raise
    except (ValueError, TypeError, IndexError, KeyError, AttributeError) as error:
        raise InvalidProof(f'证明记录格式错误：{error}') from error
