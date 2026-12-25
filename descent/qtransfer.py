"""把历史参数实例化到新的单项式及和差，联立求非负组合。

只传递系数，不移植原定理。求出组合后，从空前提证明每个一元规律，
再实例化为 cut。证书仍只含原有规则，重放不需要经验文件。
"""
from fractions import Fraction
from itertools import combinations
import time

from . import qcheck, qnonneg_search
from .lemma_bank import ray
from .lemma_cone import solve_cone
from .lemma_residual import _half, _prod
from .qformula import Atom, ForAll, atom, formula_to_json, poly_to_json
from .qshift_search import _mono_root
from .statement import ONE, TooLarge, add, mono, power, scale


def _roots(p):
    parts = set()
    for m in p:
        if not m:
            continue
        for n in range(1, min(8, len(m)) + 1):
            if len(m) % n == 0:
                root = _mono_root(m, n)
                if root:
                    parts.add(root)
    return sorted(parts, key=lambda m: (len(m), m))[:24]


def _bases(roots, p, signed):
    for m in roots:
        yield mono(m)
    for m, n in combinations(roots, 2):
        if _prod(m, n) not in p or _prod(m, m) not in p or _prod(n, n) not in p:
            continue
        yield add(mono(m), mono(n))
        if signed:
            yield add(mono(m), mono(n), -1)
            yield add(mono(n), mono(m), -1)


def _instances(goal, roots, domain, model, deadline):
    # 仅考虑确实能解释原式部分系数的实例。跨项允许由不同引理相消。
    if domain not in ('integer', 'natural'):
        return
    p = goal.p
    cost = sum(len(m)+1 for m in p)
    degree = max(map(len, p))
    for term in _bases(roots, p, domain == 'integer'):
        if time.monotonic() >= deadline:
            return
        powers = {0: ONE, 1: term}
        for i, row in enumerate(getattr(model, domain)):
            n = len(row)-1
            if n * max(map(len, term)) > degree:
                continue
            if 1 + sum(j+1 for j,c in enumerate(row) if c) >= cost:
                continue
            try:
                q = {}
                for j,c in enumerate(row):
                    if c:
                        if j not in powers:
                            powers[j] = power(term, j)
                        q = add(q, powers[j], c)
            except TooLarge:
                continue
            if not q or sum(len(m)+1 for m in q) >= cost:
                continue
            if any(c > 0 and p.get(m, 0) > 0 and m for m, c in q.items()):
                yield q, term, row, i


def _columns(prover, gamma, params, goal, model, deadline, report):
    p = goal.p
    roots = _roots(p)
    cols = {}
    def push(poly, kind, payload):
        if poly:
            cols.setdefault(ray(poly), (poly, kind, payload))

    push(ONE, 'offset', None)
    for i, g in enumerate(gamma):
        if isinstance(g, Atom) and g.op in ('>=', '>', '=') and len(g.poly) <= 32:
            push(g.p, 'ref', (i, 1))
            if g.op == '=':
                push(scale(g.p, -1), 'ref', (i, -1))
    if prover.domain in ('natural', 'positive'):
        for v in params:
            push(mono(v), 'domain', v)
    for m, c in p.items():
        root = _half(m)
        if root and c > 0:
            push(mono(m), 'square', mono(root))

    # 先匹配历史平方中观察到的相对权重。相反方向和整体缩放都不需要记忆。
    pairs = [(m, n) for m, n in combinations(roots, 2) if _prod(m, n) in p]
    ratios = 0
    for a, b in model.squares:
        for m, n in pairs:
            if ratios >= 64 or time.monotonic() >= deadline:
                break
            if p.get(_prod(m, m), 0) <= 0 and p.get(_prod(n, n), 0) <= 0:
                continue
            sign = 1 if p[_prod(m, n)] > 0 else -1
            for x, y in ((a, b), (b, a)):
                base = {m: Fraction(x), n: Fraction(sign*y)}
                poly = power(base, 2)
                if all(key in p for key in poly) or a == b:
                    push(poly, 'ratio', base)
                    ratios += 1
                if a == b:
                    break
        if ratios >= 64:
            break

    # 同一幂可能需要在目标项和缺失的交叉项之间搭桥，优先保留完全匹配。
    pending = []
    for poly, term, row, index in _instances(goal, roots, prover.domain, model, deadline):
        hits = sum(c < 0 and p.get(m, 0) < 0 for m, c in poly.items())
        absent = len(poly.keys()-p.keys())
        if absent > 2:
            continue
        pending.append(((-hits, absent, index), poly, term, row))
    known = {ray(goal.p)}
    for g in gamma:
        if isinstance(g, Atom):
            known.add(ray(g.p))
    count = 0
    for _, poly, term, row in sorted(pending, key=lambda x: x[0]):
        key = ray(poly)
        if key in cols or key in known:
            continue
        push(poly, 'instance', (term, row))
        count += 1
        if count == 32:
            break
    report.update(instances=count, columns=len(cols))
    return list(cols.values())


def _multiplier(m, domain):
    """给出非负乘子的证据。偶次部分和自然数域中的单因子分别证明。"""
    from .qdirection import _product_evidence, _sign_evidence

    odd = [x for x in sorted(set(m)) if m.count(x) % 2]
    if odd and domain != 'natural':
        return None
    even = m
    factors = []
    for x in odd:
        even = even.replace(x, '', 1)
        factors.append((x, _sign_evidence(mono(x), False, [dict(domain=x, coeff='1')])))
    if even:
        factors.append((even, dict(poly={even: '1'}, op='>=', evidence=dict(kind='even'))))
    if not factors or len(factors) > 8:
        return None
    # 保持已有符号证据的深度上限。短乘积沿用从左到右的顺序。
    while len(factors) > 5:
        out = []
        for i in range(0, len(factors), 2):
            if i+1 == len(factors):
                out.append(factors[i])
                continue
            x, left = factors[i]
            y, right = factors[i+1]
            key = _prod(x, y)
            out.append((key, _product_evidence(left, right, mono(key))))
        factors = out
    key, ev = factors[0]
    for x, fact in factors[1:]:
        key = _prod(key, x)
        ev = _product_evidence(ev, fact, mono(key))
    return ev


def _weighted(p, gaps, domain, model, deadline):
    """若两个待匹配项相差一个幂，反求替换项和非负乘子。"""
    if domain not in ('integer', 'natural'):
        return
    for high, a in p.items():
        if a <= 0:
            continue
        for low, b in p.items():
            if b >= 0 or len(high) <= len(low) or not gaps.intersection((high, low)):
                continue
            delta = _quotient(high, low)
            if not delta:
                continue
            for row in getattr(model, domain):
                if time.monotonic() >= deadline:
                    return
                degree = len(row)-1
                for i, c in enumerate(row):
                    if c >= 0:
                        continue
                    base = _mono_root(delta, degree - i)
                    if not base:
                        continue
                    weight = _quotient(low, base*i)
                    if not weight:
                        continue
                    ev = _multiplier(weight, domain)
                    if not ev:
                        continue
                    body = {_prod(weight, base*j): Fraction(v) for j, v in enumerate(row) if v}
                    if not body.keys() <= p.keys() or (body != p and ray(body) == ray(p)):
                        continue
                    if any(p[m]*v <= 0 for m,v in body.items()):
                        continue
                    if 1+sum(j+1 for j, x in enumerate(row) if x) >= sum(len(m)+1 for m in p):
                        continue
                    yield body, (mono(base), row, ev)


def _quotient(product, divisor):
    for x in divisor:
        if x not in product:
            return None
        product = product.replace(x, '', 1)
    return product


def _complete(columns, goal, prover, model, deadline, report):
    """只在精确组合指出缺项后补列。不把新平方引出的项留给数值近似。"""
    p = goal.p
    missing = set(p).difference(*(col.keys() for col, _, _ in columns))
    report['missing'] = sorted(missing)
    seen = {ray(col) for col, _, _ in columns}
    if prover.poly_factor and report['instances'] < 32:
        for col, data in _weighted(p, missing, prover.domain, model, deadline):
            key = ray(col)
            if key in seen:
                continue
            seen.add(key)
            columns.append((col, 'weighted', data))
            report['instances'] += 1
            if report['instances'] == 32:
                break
    # 未出现的对角项可与其他引理的负项抵消。先查能否解释它们。
    available = {m for col, _, _ in columns for m, c in col.items() if c < 0}
    available.update(m for m, c in p.items() if c > 0)
    roots = sorted({_half(m) for m in available if _half(m)})
    pairs = [(a, b) for a, b in combinations(roots, 2) if _prod(a, b) in missing]
    remaining = 64 - sum(k == 'ratio' for _, k, _ in columns)
    for a, b in model.squares:
        for u, v in pairs:
            if time.monotonic() >= deadline or not remaining:
                return
            sign = 1 if p[_prod(u, v)] > 0 else -1
            for x, y in ((a, b),(b, a)):
                base = {u: Fraction(x), v: Fraction(sign*y)}
                col = power(base, 2)
                if ray(col) not in seen:
                    columns.append((col, 'ratio', base))
                    seen.add(ray(col))
                    remaining -= 1
                if a == b or not remaining:
                    break


def _lift_product(proof, term, row, multiplier, p, ref):
    from .qdirection import _sign_evidence
    from .qlemma_proof import _factor

    x, = term
    poly = {''.join(sorted(x*i)): Fraction(c) for i, c in enumerate(row) if c}
    fact = atom(poly, '>=')
    ev = _sign_evidence(poly, False, [dict(ref=ref, coeff='1')])
    return dict(rule='cut', formula=formula_to_json(fact), proof=proof,
                then=_factor(p, ev, multiplier))


def _instantiate(prover, gamma, params, goal, term, row, deadline):
    # 不允许任意加载的系数获得证明权限。每次使用都重算完整半轴证据。
    v = prover.fresh(gamma, params, goal)
    if v is None:
        return None
    body = atom({v*i: Fraction(c) for i, c in enumerate(row) if c}, '>=')
    leaf = qnonneg_search.propose(body, (v,), prover.domain, deadline)
    if leaf is None or any(side['shift'] > 12 for side in leaf['cert']['sides']):
        return None
    proof = dict(rule='forall_intro', eigen=v, proof=leaf)
    universal = ForAll(v, body)
    qcheck._Verifier(prover.domain, prover.descent_rules, qrep=False).verify_node(
        proof, (), (), universal)
    return dict(rule='forall_elim', formula=formula_to_json(universal),
                proof=proof, term=poly_to_json(term))


def propose(prover, gamma, params, goal, model, report):
    """只为完整的弱不等式生成一个组合方案。任一步失败都不提交部分结果。"""
    if (not isinstance(goal, Atom) or goal.op != '>=' or not 1 < len(goal.poly) <= 32
            or len(gamma) > 16 or len(params) > 8):
        return None
    prover._tick()
    deadline = min(prover.deadline, time.monotonic()+0.6)
    columns = _columns(prover, gamma, params, goal, model, deadline, report)
    diag = {}
    weights = solve_cone(goal.p, [p for p, _, _ in columns], deadline=deadline, diag=diag)
    if weights is None and diag.get('reason') == 'missing_monomial':
        _complete(columns, goal, prover, model, deadline, report)
        if len(columns) > report['columns'] and time.monotonic() < deadline:
            report['added'] = len(columns)-report['columns']
            weights = solve_cone(goal.p, [p for p, _, _ in columns], deadline=deadline, diag=diag)
    report['cone'] = diag.get('reason')
    if weights is None:
        return None
    terms, squares, cuts, used = [], [], [], []
    offset = Fraction(0)
    for w, (p, kind, payload) in zip(weights, columns):
        if not w:
            continue
        if time.monotonic() >= deadline:
            return None
        if kind in ('instance', 'weighted'):
            if len(cuts) >= 6:
                return None
            prover._tick()
            term, row = payload[:2]
            proof = _instantiate(prover, gamma, params, goal, term, row, deadline)
            if proof is None:
                report['invalid_hint'] = True
                return None
            if kind == 'weighted':
                proof = _lift_product(proof, term, row, payload[2], p, len(gamma)+len(cuts))
                report.setdefault('multipliers', []).append(payload[2]['poly'])
                if p == goal.p:
                    report.update(used=[dict(coeffs=list(row), term=poly_to_json(term))], cuts=1)
                    qcheck._Verifier(prover.domain, prover.descent_rules, qrep=False).verify_node(
                        proof, gamma, params, goal)
                    return proof if time.monotonic() < deadline else None
            fact = atom(p, '>=')
            terms.append(dict(ref=len(gamma)+len(cuts), coeff=str(w)))
            cuts.append((fact, proof))
            used.append(dict(coeffs=list(row), term=poly_to_json(term)))
        elif kind == 'ref':
            i, sign = payload
            terms.append(dict(ref=i, coeff=str(w*sign)))
        elif kind == 'domain':
            terms.append(dict(domain=payload, coeff=str(w)))
        elif kind == 'offset':
            offset = w
        else:
            squares.append(dict(poly=poly_to_json(payload), coeff=str(w)))
            if kind == 'ratio':
                used.append(dict(square=poly_to_json(payload)))
    if len(terms) > 32 or len(squares) > 32:
        return None
    node = dict(rule='atom', evidence=dict(method='combination', terms=terms,
                                           squares=squares, offset=str(offset)))
    for fact, proof in reversed(cuts):
        node = dict(rule='cut', formula=formula_to_json(fact), proof=proof, then=node)
    qcheck._Verifier(prover.domain, prover.descent_rules, qrep=False).verify_node(
        node, gamma, params, goal)
    if time.monotonic() >= deadline:
        return None
    report.update(used=used, cuts=len(cuts))
    return node
