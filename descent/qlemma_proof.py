"""在原前提中为已试用的引理找证据，不发明下一条猜想。

只搜索 atom、eq_combination、poly_factor_order 等已有规则的参数。
中间 cut 是计算得到的等式或符号事实。没有完整证据时回到原搜索。
"""
from fractions import Fraction
from itertools import combinations

from . import qnonneg_search
from .lemma_residual import _half, _prod
from .qdirection import _product_evidence, _sign_evidence
from .qformula import Atom, atom, formula_to_json, poly_from_json, poly_to_json, poly_vars
from .qlemma_gap import _square_parts
from .qlinear import solve
from .qshift_search import _divide
from .statement import TooLarge, add, mono, mul, power, scale


def _ref(index, coeff=1):
    return dict(ref=index, coeff=str(coeff))


def _square(base, coeff):
    return dict(poly=poly_to_json(base), coeff=str(coeff))


def _combination(terms, squares, offset):
    return dict(rule='atom', evidence=dict(method='combination', terms=terms,
                                          squares=squares, offset=str(offset)))


def _cut(fact, proof, tail):
    return dict(rule='cut', formula=formula_to_json(fact), proof=proof, then=tail)


def _factor(p, left, right, *, terms=(), squares=(), offset=0, strict=False):
    rest = add(p, mul(poly_from_json(left['poly']), poly_from_json(right['poly'])), -1)
    return dict(rule='poly_factor_order', goal_poly=poly_to_json(p),
                factors=[left['poly'], right['poly']], factor_signs=[left, right],
                remainder_terms=list(terms), remainder_poly=poly_to_json(rest),
                remainder_strict=strict or offset > 0, squares=list(squares), offset=str(offset))


def _squares(p):
    """非负系数的偶单项式和。常数留作偏移。"""
    squares = []
    for m, c in p.items():
        root = _half(m)
        if c < 0 or root is None:
            return None
        if m:
            squares.append(_square(mono(root), c))
    return squares, p.get('', 0)


def _quadratic(p, equations, strict):
    # 先求等式约束下的驻点，以其乘子消掉前提，再逐项配方。
    # 驻点只用来猜系数。余项若不能完全配成平方和，不能据此断言最小值。
    vs = sorted(set(poly_vars(p)).union(*(poly_vars(e) for _, e in equations)))
    rows, rhs = [], []
    for x in vs:
        rows.append([(2 if x == y else 1) * p.get(_prod(x, y), Fraction(0)) for y in vs]
                    + [-e.get(x, Fraction(0)) for _, e in equations])
        rhs.append(-p.get(x, Fraction(0)))
    for _, e in equations:
        rows.append([e.get(x, Fraction(0)) for x in vs] + [Fraction(0)] * len(equations))
        rhs.append(-e.get('', Fraction(0)))
    sol = solve(rows, rhs)
    if sol is None:
        return None
    terms, squares = [], []
    for (i, e), w in zip(equations, sol[len(vs):]):
        if w:
            terms.append(_ref(i, w))
            p = add(p, e, -w)
    for x in vs:
        w = p.get(x+x, 0)
        if w <= 0:
            continue
        base = {x: Fraction(1)}
        for m, c in p.items():
            if x in m and m != x+x:
                base[m.replace(x, '', 1)] = c / (2*w)
        squares.append(_square(base, w))
        p = add(p, power(base, 2), -w)
    offset = p.get('', 0)
    if set(p) <= {''} and (offset > 0 or offset == 0 and not strict):
        return _combination(terms, squares, offset)
    return None


def _complete(gamma, goal, tick):
    eqs = [(i, g.p) for i, g in enumerate(gamma) if isinstance(g, Atom)
           and g.op == '=' and g.poly and all(len(m) <= 1 for m, _ in g.poly)]
    high = [(m, c) for m, c in goal.poly if len(m) > 2]
    if high and (not eqs or any(c < 0 or len(m) != 4 or _half(m) is None for m, c in high)):
        return None
    # 对正四次项用 U² = (U-t)² + 2tU - t²，留下一个二次型。
    for t in ((1, 2, 4, 8) if high else (0,)):
        tick()
        p, extra = goal.p, []
        for m, c in high:
            base = {_half(m): Fraction(1), '': Fraction(-t)}
            extra.append(_square(base, c))
            p = add(p, power(base, 2), -c)
        node = _quadratic(p, eqs, goal.op == '>')
        if node:
            node['evidence']['squares'].extend(extra)
            return node
    return None


def _power_equality(gamma, goal, tick):
    """若已知 U=c，尝试用 U^n=c^n 消去高次项，乘子按差幂恒等式重算。"""
    p = goal.p
    if not p.get('') or goal.op != '>=':
        return None
    for i, g in enumerate(gamma):
        # eq_combination 在整数域会把带分母的乘子输出为整数除法。
        # 这里只扩展整系数等式，得到的差幂乘子也一定是整系数。
        if (not isinstance(g, Atom) or g.op != '=' or not g.p.get('')
                or any(v.denominator != 1 for _, v in g.poly)):
            continue
        u = g.p
        c = -u.pop('')
        if not u or len(u) > 3:
            continue
        n, rem = divmod(max(map(len, p)), max(map(len, u)))
        if rem or not 2 <= n <= 8:
            continue
        tick()
        diff = add(power(u, n), {'': -c**n})
        weight = -p['']/c**n
        rest = _squares(add(p, diff, -weight))
        if not rest or len(rest[0]) > 32:
            continue
        multiplier = _divide(diff, g.p)
        if multiplier:
            proof = dict(rule='eq_combination', terms=[dict(ref=i, multiplier=poly_to_json(multiplier))])
            return _cut(atom(diff, '='), proof, _combination([_ref(len(gamma), weight)], *rest))
    return None


def _bounds(x, gamma):
    """返回正向或反向的一元界及归一化系数。"""
    for i, g in enumerate(gamma):
        if not isinstance(g, Atom) or g.op not in ('>', '>=') or len(g.poly) > 2:
            continue
        p = g.p
        if x not in p or set(p) - {'', x}:
            continue
        value = -p.get('', 0)/p[x]
        if value >= 0 and value.denominator == 1:
            yield p[x] > 0, value, g.op == '>', i, 1/abs(p[x])


def _product_bound(gamma, goal, tick):
    """逐个乘因子。上下界都用 D_next = x D + B d，其中 B 是旧常数界。"""
    p = goal.p
    if len(p) != 2 or '' not in p:
        return None
    m = next(k for k in p if k)
    if not 2 <= len(m) <= 12 or p[m] * p[''] >= 0:
        return None
    lower = p[m] > 0
    target = -p['']/p[m]
    factors = {}
    for x in sorted(set(m)):
        options = list(_bounds(x, gamma))
        lows = [t for t in options if t[0]]
        if not lows:
            return None
        _, lo, strict, i, k = max(lows)
        sign = _sign_evidence(mono(x), strict or lo > 0, [_ref(i, k)])
        sign['evidence']['offset'] = str(lo)
        bounds = [t for t in options if t[0] == lower and t[1] > 0]
        if not bounds:
            return None
        _, b, strong, j, w = max(bounds, key=lambda t: (t[1] if lower else -t[1], t[2]))
        factors[x] = b, strong, j, w, sign

    bound, strict, ref, w, _ = factors[m[0]]
    prev = scale(gamma[ref].p, w)
    steps = []
    for x in m[1:]:
        tick()
        b, strong, j, k, sign = factors[x]
        left = _sign_evidence(prev, strict, [_ref(ref, w)])
        term = _ref(j, bound*k)
        prev = add(mul(prev, mono(x)), gamma[j].p, bound*k)
        proof = _factor(prev, left, sign, terms=[term], strict=strong)
        strict = strong or (strict and sign['op'] == '>')
        ref, w = len(gamma) + len(steps), 1
        bound *= b
        steps.append((atom(prev, '>' if strict else '>='), proof))
    margin = p[m] * (bound - target)
    if margin < 0 or (goal.op == '>' and not strict and not margin):
        return None
    if prev == p:
        _, node = steps.pop()
    else:
        node = _combination([_ref(ref, abs(p[m]))], [], margin)
    for f, proof in reversed(steps):
        tick()
        node = _cut(f, proof, node)
    return node


def _paired_factors(gamma, goal, tick):
    """用两个已知符号的因子试除目标。商为正权偶次项之和时可直接核验。"""
    if len(goal.poly) != 2 or goal.op != '>=':
        return None
    facts = [(i, g) for i, g in enumerate(gamma) if isinstance(g, Atom)
             and g.op in ('>', '>=') and len(g.poly) == 2
             and all(c.denominator == 1 for _, c in g.poly)]
    for (i, a), (j, b) in combinations(facts[:6], 2):
        if set(a.p) != set(b.p):
            continue
        tick()
        prod = mul(a.p, b.p)
        if len(prod) != 2:
            continue
        quotient = _divide(goal.p, prod)
        if not quotient or len(quotient) > 16 or any(c.denominator != 1 for c in quotient.values()):
            continue
        rest = _squares(quotient)
        if not rest or not rest[0]:
            continue
        left = _product_evidence(_sign_evidence(a.p, False, [_ref(i)]),
                                 _sign_evidence(b.p, False, [_ref(j)]), prod)
        right = _sign_evidence(quotient, False, [])
        right['evidence'].update(squares=rest[0], offset=str(rest[1]))
        return _factor(goal.p, left, right)
    return None


def _reduce_degree(gamma, goal, domain, deadline, tick):
    """从一元多项式提出偶次因子，余下部分仍须有既有移位证书。"""
    if domain not in ('natural', 'integer') or goal.op != '>=':
        return None
    p = goal.p
    vs = poly_vars(p)
    if len(vs) != 1:
        return None
    for n in range(2, min(map(len, p)) + 1, 2):
        tick()
        rest = atom({m[n:]: c for m, c in p.items()}, '>=')
        proof = qnonneg_search.propose(rest, vs, domain, deadline)
        if proof:
            left = dict(poly={vs[0]*n: '1'}, op='>=', evidence=dict(kind='even'))
            right = _sign_evidence(rest.p, False, [_ref(len(gamma))])
            return _cut(rest, proof, _factor(p, left, right))
    return None


def _natural_product(goal, deadline, tick):
    """自然数域中抽取一个积，余项用平方证据覆盖。"""
    if goal.op != '>=':
        return None
    p = goal.p
    for m, c in goal.poly:
        if c <= 0 or len(m) < 2 or _half(m) is not None:
            continue
        odd = sorted(x for x in set(m) if m.count(x) % 2)
        if len(odd) > 2:
            continue
        tick()
        left = _sign_evidence(scale(mono(odd[0]), c), False,
                              [dict(domain=odd[0], coeff=str(c))])
        rest = m.replace(odd[0], '', 1)
        if len(odd) == 1:
            right = dict(poly={rest: '1'}, op='>=', evidence=dict(kind='even'))
        else:
            right = _sign_evidence(mono(odd[1]), False, [dict(domain=odd[1], coeff='1')])
            even = rest.replace(odd[1], '', 1)
            if even:
                factor = dict(poly={even: '1'}, op='>=', evidence=dict(kind='even'))
                right = _product_evidence(right, factor, mono(rest))
        rem = {key: a for key, a in p.items() if key != m}
        squares = _squares(rem)
        if squares and len(squares[0]) <= 8:
            return _factor(p, left, right, squares=squares[0], offset=squares[1])
        for reduced, square in _square_parts(rem, deadline):
            squares = _squares(reduced)
            if squares and len(squares[0]) < 8:
                return _factor(p, left, right, squares=[square, *squares[0]], offset=squares[1])
    return None


def propose(prover, gamma, goal):
    """仅在引理自证时调用。原子证据在 lemma_step 中按原上下文重放。"""
    if (not isinstance(goal, Atom) or goal.op not in ('>', '>=') or not goal.poly
            or len(goal.poly) > 24 or len(gamma) > 16 or len(poly_vars(goal.p)) > 8):
        return None, None
    tick = prover._tick
    actions = [(_complete, (gamma, goal, tick)), (_power_equality, (gamma, goal, tick))]
    if all(c.denominator == 1 for _, c in goal.poly):
        if prover.poly_order:
            actions.append((_product_bound, (gamma, goal, tick)))
        if prover.poly_factor:
            actions.append((_paired_factors, (gamma, goal, tick)))
            actions.append((_reduce_degree, (gamma, goal, prover.domain, prover.deadline, tick)))
            if prover.domain == 'natural':
                actions.append((_natural_product, (goal, prover.deadline, tick)))
    for action, args in actions:
        try:
            proof = action(*args)
        except TooLarge:
            continue
        if proof is not None:
            return proof, action.__name__.lstrip('_')
    return None, None
