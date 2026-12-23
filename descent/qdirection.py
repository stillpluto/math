"""精简的方向候选生成（搜索侧，只产出候选，不拥有证明权限）。

从旧方向原型保留有效的小部分：三类有证据的中间原子来源、缩放等价
去重、目标相关性过滤与“候选已蕴含目标则只算直证”的分离。不做任何
下游搜索；候选最终是否可用由调用方（qcombine）用 qcheck 重放决定。

来源：
- product_sign：有序/等式/域符号因子的乘积（两两及有限三重），
  证明节点为既有 product_order（cut 时常数因子 Y=1）。
- eq_multiple：等式前提乘单项式，证明节点为既有 eq_combination。
- forall_instance：全称原子前提以显式项实例化，证明节点为 forall_elim。

缩放语义与核验器一致：等式允许任意非零倍式（反号同类），序原子
仅正倍式同类。
"""
from __future__ import annotations

import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement

from .qcheck import _fact_implies, _ratio
from .qformula import (Atom, ForAll, atom as _make_atom, formula_to_json,
                       free_vars, poly_to_json, poly_vars, subst)
from .statement import add, mono, mul, scale

SOURCE_ORDER = ('product_sign', 'eq_multiple', 'forall_instance')
_MAX_DEGREE = 6
_MAX_TERMS = 16
_MAX_CANDIDATES = 48
_MAX_DIRECT = 6
_MAX_EQ_REFS = 6
_MAX_FORALL_PREMISES = 3
_MAX_FACTORS = 14
_MAX_MONOMIALS = 20
_MAX_COEFF_BITS = 512


def _norm(p):
    return {k: Fraction(v) for k, v in p.items() if v}


def _poly_key(p):
    return tuple(sorted(_norm(p).items()))


def _vars_of(p):
    return set(poly_vars(p))


def _degree(p):
    return max((len(k) for k in p), default=0)


def _expired(deadline):
    return deadline is not None and time.monotonic() >= deadline


def _huge(p):
    return any(Fraction(v).numerator.bit_length() > _MAX_COEFF_BITS
               or Fraction(v).denominator.bit_length() > _MAX_COEFF_BITS
               for v in p.values())


def _equiv_key(poly, op):
    p = _norm(poly)
    if not p:
        return ('zero', op)
    if op not in ('=', '!=', '>=', '>', '<=', '<') or op == '|':
        return (op, _poly_key(p))
    first = sorted(p)[0]
    fc = p[first]
    if op in ('=', '!='):
        return (op, tuple(sorted((m, c / fc) for m, c in p.items())))
    return (op, tuple(sorted((m, c / abs(fc)) for m, c in p.items())))


def _monomial_divides(a, b):
    ca, cb = Counter(a), Counter(b)
    return all(cb[ch] >= n for ch, n in ca.items())


def _var_distances(seed_vars, var_sets):
    """目标变量在多项式共现图上的连通距离（种子为 0）。"""
    dist = {v: 0 for v in seed_vars}
    changed = True
    while changed:
        changed = False
        for vs in var_sets:
            known = [dist[v] for v in vs if v in dist]
            if not known:
                continue
            nd = min(known) + 1
            for v in vs:
                if v not in dist or nd < dist[v]:
                    dist[v] = nd
                    changed = True
    return dist


def _dist_of(dist, var_set):
    return min((dist.get(v, 10 ** 9) for v in var_set), default=10 ** 9)


def _ordered_vars(dist, variables):
    return sorted(variables, key=lambda v: (dist.get(v, 10 ** 9), v))


def _support_score(poly, goal_monos):
    score = 0
    for m in poly:
        rel = m in goal_monos or any(
            _monomial_divides(m, g) or _monomial_divides(g, m)
            for g in goal_monos)
        score += 1 if rel else -1
    return score


def _score(poly, goal_monos, goal_vars, goal_signed, op):
    exact = sum(1 for m in poly if m in goal_monos)
    if op == '=':
        signed = sum(1 for m in poly if goal_signed.get(m))
    else:
        signed = sum(1 for m, c in poly.items()
                     if m in goal_signed and c * goal_signed[m] > 0)
    div = sum(1 for m in poly if m not in goal_monos
              and any(_monomial_divides(m, g) for g in goal_monos))
    bonus = 1 if (_vars_of(poly) and _vars_of(poly) <= goal_vars) else 0
    penalty = max(0, len(poly) - 3) * 2
    return exact * 4 + signed * 4 + div * 2 + bonus - penalty


def _acceptable(poly, op, gamma_keys, gamma_facts, goal, params,
                goal_monos, goal_vars, goal_signed, dist):
    """非平凡性过滤：返回 None（可用 cut）、'direct'（已蕴含目标）或拒绝原因。"""
    poly = _norm(poly)
    if not poly:
        return 'empty'
    vs = _vars_of(poly)
    if not vs:
        return 'constant'
    if not vs <= set(params):
        return 'scope'
    if dist and not (vs & set(dist)):
        return 'disconnected'
    if _degree(poly) > _MAX_DEGREE or len(poly) > _MAX_TERMS or _huge(poly):
        return 'too_large'
    if (op, _poly_key(poly)) in gamma_keys:
        return 'in_gamma'
    cand = _make_atom(poly, op)
    for gp, gop in gamma_facts:
        if gop in ('=', '!=', '>=', '>') and _ratio(gp, poly) is not None \
                and _fact_implies(gp, gop, cand):
            return 'premise_implied'
    if _fact_implies(poly, op, goal):
        return 'direct'
    if _score(poly, goal_monos, goal_vars, goal_signed, op) < 2:
        return 'low_relevance'
    return None


# ---------------- 符号因子池与乘积候选 ----------------

def _sign_evidence(poly, strict, terms):
    return {'poly': poly_to_json(poly), 'op': '>' if strict else '>=',
            'evidence': {'kind': 'combination', 'terms': terms,
                         'squares': [], 'offset': '0'}}


def _product_evidence(left_ev, right_ev, poly):
    return {'poly': poly_to_json(poly), 'op': left_ev['op']
            if left_ev['op'] == '>' and right_ev['op'] == '>' else '>=',
            'evidence': {'kind': 'product', 'left': left_ev, 'right': right_ev}}


def _factor_pool(gamma, params, domain, goal_vars, goal_monos, dist):
    pset = set(params)
    refs = []
    for i, g in enumerate(gamma):
        if isinstance(g, Atom) and g.op in ('=', '>=', '>') and g.modulus == 0:
            p = _norm(g.p)
            if p and _vars_of(p) <= pset and (not dist or _vars_of(p) & set(dist)):
                refs.append(i)
    refs.sort(key=lambda i: (-_support_score(_norm(gamma[i].p), goal_monos),
                             _dist_of(dist, _vars_of(gamma[i].p)),
                             -len(_vars_of(gamma[i].p) & goal_vars), i))
    factors = []  # (poly, strict, terms, desc)
    for i in refs[:7]:
        g, p = gamma[i], _norm(gamma[i].p)
        if g.op == '=':
            factors.append((p, False, [{'ref': i, 'coeff': '1'}], f'ref{i}'))
            factors.append((scale(p, -1), False,
                            [{'ref': i, 'coeff': '-1'}], f'-ref{i}'))
        elif g.op == '>':
            factors.append((p, True, [{'ref': i, 'coeff': '1'}], f'ref{i}'))
        else:
            factors.append((p, False, [{'ref': i, 'coeff': '1'}], f'ref{i}'))
    ordered = _ordered_vars(dist, pset) if dist else sorted(pset)
    if dist:
        ordered = [v for v in ordered if v in dist]
    if domain == 'natural':
        for v in ordered:
            factors.append((mono(v), False, [{'domain': v, 'coeff': '1'}],
                            f'dom({v})'))
    elif domain == 'positive':
        for v in ordered:
            factors.append((mono(v), True, [{'domain': v, 'coeff': '1'}],
                            f'dom({v})'))
            factors.append((add(mono(v), {'': Fraction(1)}, -1), False,
                            [{'domain1': v, 'coeff': '1'}], f'dom1({v})'))
    return factors[:_MAX_FACTORS]


def _product_node(factors):
    """product_order 节点：目标为因子之积、常数因子 Y=1（cut 候选）。"""
    poly = _norm(factors[0][0])
    ev = _sign_evidence(*factors[0][:3])
    strict = factors[0][1]
    for f in factors[1:]:
        poly = _norm(mul(poly, f[0]))
        ev = _product_evidence(ev, _sign_evidence(*f[:3]), poly)
        strict = strict and f[1]
    op = '>' if strict else '>='
    ev = dict(ev)
    ev['op'] = op
    y_json = poly_to_json({'': Fraction(1)})
    return {'rule': 'product_order', 'y': y_json, 'z': poly_to_json(poly),
            'product_terms': [],
            'y_sign': {'poly': y_json, 'op': '>',
                       'evidence': {'kind': 'combination', 'terms': [],
                                    'squares': [], 'offset': '1'}},
            'z_sign': ev}, poly, op


def _product_candidates(gamma, params, domain, goal_vars, goal_monos, dist,
                        deadline):
    factors = _factor_pool(gamma, params, domain, goal_vars, goal_monos, dist)
    out, truncated = [], False
    combos = []
    combos.extend(combinations(factors, 2))
    combos.extend((f, f) for f in factors)
    combos.extend(combinations_with_replacement(factors[:9], 3))
    for idx, combo in enumerate(combos):
        if idx % 32 == 0 and _expired(deadline):
            truncated = True
            break
        node, poly, op = _product_node(combo)
        if not poly or _degree(poly) > _MAX_DEGREE or len(poly) > _MAX_TERMS:
            continue
        desc = '*'.join(f[3] for f in combo)
        out.append({'source': 'product_sign', 'poly': poly, 'op': op,
                    'proof': node, 'reason': f'product_sign({desc})'})
    return out, truncated


# ---------------- 等式倍式候选 ----------------

def _eq_refs_ranked(gamma, params, goal_vars, goal_monos, dist):
    pset = set(params)
    refs = [(i, _norm(g.p)) for i, g in enumerate(gamma)
            if isinstance(g, Atom) and g.op == '=' and g.modulus == 0
            and _norm(g.p) and _vars_of(g.p) <= pset]
    refs.sort(key=lambda it: (-_support_score(it[1], goal_monos),
                              _dist_of(dist, _vars_of(it[1])),
                              -len(_vars_of(it[1]) & goal_vars), it[0]))
    return refs[:_MAX_EQ_REFS]


def _eq_monomials(refs, goal_monos, goal_vars, dist):
    out = []

    def push(m):
        if m is not None and m not in out:
            out.append(m)

    for m in sorted(goal_monos):
        if len(m) <= 4:
            push(m)
    push('')
    universe = {v for _, e in refs for v in _vars_of(e)} | set(goal_vars)
    ordered = _ordered_vars(dist, sorted(universe))
    for v in ordered:
        push(v)
    for i, a in enumerate(ordered):
        for b in ordered[i:]:
            push(''.join(sorted(a + b)))
    for _, e in refs:
        for m in sorted(e):
            push(m)
    return out[:_MAX_MONOMIALS]


def _eq_candidates(gamma, params, goal_monos, goal_vars, dist, deadline):
    refs = _eq_refs_ranked(gamma, params, goal_vars, goal_monos, dist)
    if not refs:
        return [], False
    monomials = _eq_monomials(refs, goal_monos, goal_vars, dist)
    out, truncated = [], False
    for idx, (i, e) in enumerate(refs):
        if idx % 8 == 0 and _expired(deadline):
            truncated = True
            break
        for m in monomials:
            poly = _norm(mul(e, {m: Fraction(1)}))
            if not poly or _degree(poly) > _MAX_DEGREE or len(poly) > _MAX_TERMS:
                continue
            node = {'rule': 'eq_combination',
                    'terms': [{'ref': i, 'multiplier': {m: '1'}}]}
            out.append({'source': 'eq_multiple', 'poly': poly, 'op': '=',
                        'proof': node, 'reason': f'eq_multiple(ref{i}*{m})'})
    return out, truncated


# ---------------- 全称实例候选 ----------------

def _half_monomial(m):
    cnt = Counter(m)
    if cnt and all(n % 2 == 0 for n in cnt.values()):
        return ''.join(ch * (n // 2) for ch, n in sorted(cnt.items()))
    return None


def _term_domain_obvious(term, domain):
    if domain == 'natural':
        return all(c >= 0 for c in term.values())
    if domain == 'positive':
        return bool(term) and all(c >= 0 for c in term.values()) \
            and any(c > 0 for c in term.values())
    return True


def _forall_terms(params, goal_monos, gamma_monos, domain, dist):
    pset = set(params)
    gms = sorted(m for m in goal_monos if m and set(m) <= pset)
    novel = [m for m in gms if m not in gamma_monos]
    base = novel or gms
    pool = []

    def push_pool(m):
        if m and set(m) <= pset and m not in pool:
            pool.append(m)

    for m in base[:8]:
        push_pool(m)
    for m in base[:8]:
        half = _half_monomial(m)
        if half:
            push_pool(half)
    ordered = _ordered_vars(dist, pset) if dist else sorted(pset)
    for a in ordered:
        for b in ordered:
            if a != b:
                push_pool(''.join(sorted(a + b)))
    pool = pool[:10]
    terms = []

    def push_term(t):
        t = _norm(t)
        if t and _vars_of(t) <= pset and t not in terms \
                and _term_domain_obvious(t, domain):
            terms.append(t)

    for v in ordered:
        push_term(mono(v))
        push_term(add(mono(v), {'': Fraction(1)}))
        push_term(add(mono(v), {'': Fraction(1)}, -1))
    for m in pool:
        push_term({m: Fraction(1)})
        push_term({m: Fraction(-1)})
    for a, b in combinations(pool, 2):
        push_term({a: Fraction(1), b: Fraction(1)})
        push_term({a: Fraction(1), b: Fraction(-1)})
        push_term({a: Fraction(-1), b: Fraction(1)})
        push_term({a: Fraction(-1), b: Fraction(-1)})
    for a, b in combinations(ordered, 2):
        push_term(add(mono(a), mono(b)))
        push_term(add(mono(a), mono(b), -1))
    return terms[:48]


def _forall_candidates(gamma, params, goal_monos, gamma_monos, domain, dist,
                       deadline):
    premises = [(i, g) for i, g in enumerate(gamma)
                if isinstance(g, ForAll) and isinstance(g.body, Atom)
                and g.body.op in ('=', '>=', '>')]
    if dist:
        premises.sort(key=lambda ig: (
            _dist_of(dist, set(free_vars(ig[1].body)) - {ig[1].var}), ig[0]))
    if not premises:
        return [], False
    terms = _forall_terms(params, goal_monos, gamma_monos, domain, dist)
    out, truncated = [], False
    for i, g in premises[:_MAX_FORALL_PREMISES]:
        if _expired(deadline):
            truncated = True
            break
        for term in terms:
            inst = subst(g.body, g.var, term)
            if not isinstance(inst, Atom) or inst.op not in ('=', '>=', '>'):
                continue
            poly = _norm(inst.p)
            if not poly or _degree(poly) > _MAX_DEGREE or len(poly) > _MAX_TERMS:
                continue
            node = {'rule': 'forall_elim', 'term': poly_to_json(term),
                    'formula': formula_to_json(g),
                    'proof': {'rule': 'assumption', 'index': i}}
            tdesc = '+'.join(f'{c}*{m}' for m, c in sorted(term.items()))
            out.append({'source': 'forall_instance', 'poly': poly,
                        'op': inst.op, 'proof': node,
                        'reason': f'forall_instance(ref{i},term={tdesc})'})
    return out, truncated


# ---------------- 主生成 ----------------

def generate(gamma, params, goal, domain, deadline=None):
    """生成候选中间事实。

    返回 (cut_candidates, direct_candidates, info)：cut 候选供联合组合
    使用；direct 候选已蕴含目标，只算直接闭合。候选含 fact/proof/
    source/reason 与实际多项式，本函数不核验候选。
    """
    gamma = tuple(gamma)
    params = tuple(params)
    pset = set(params)
    goal_p = _norm(goal.p)
    goal_vars = _vars_of(goal_p) & pset
    if not goal_vars:
        goal_vars = {v for g in gamma for v in free_vars(g)} & pset
    goal_monos = set(goal_p)
    goal_signed = dict(goal_p)
    var_sets = []
    for g in gamma:
        if isinstance(g, Atom):
            var_sets.append(set(poly_vars(g.p)))
        else:
            var_sets.append(set(free_vars(g)) & pset)
    var_sets.extend(set(m) for m in goal_monos)
    dist = _var_distances(goal_vars, var_sets)
    gamma_keys = {(g.op, _poly_key(g.p)) for g in gamma if isinstance(g, Atom)}
    gamma_facts = [(_norm(g.p), g.op) for g in gamma
                   if isinstance(g, Atom) and _norm(g.p) and g.modulus == 0]
    gamma_monos = {m for p, _op in gamma_facts for m in p}

    raw, truncated = [], False
    by_source = {}
    for source in SOURCE_ORDER:
        if _expired(deadline):
            truncated = True
            break
        if source == 'product_sign' and goal.op == '=':
            by_source[source] = 0
            continue
        if source == 'product_sign':
            cands, tr = _product_candidates(
                gamma, params, domain, goal_vars, goal_monos, dist, deadline)
        elif source == 'eq_multiple':
            cands, tr = _eq_candidates(
                gamma, params, goal_monos, goal_vars, dist, deadline)
        else:
            cands, tr = _forall_candidates(
                gamma, params, goal_monos, gamma_monos, domain, dist, deadline)
        truncated = truncated or tr
        by_source[source] = len(cands)
        raw.extend(cands)

    cuts, directs = [], []
    seen = set()
    for cand in raw:
        verdict = _acceptable(cand['poly'], cand['op'], gamma_keys,
                               gamma_facts, goal, params, goal_monos,
                               goal_vars, goal_signed, dist)
        if verdict not in (None, 'direct'):
            continue
        key = _equiv_key(cand['poly'], cand['op'])
        if key in seen:
            continue
        seen.add(key)
        cand = dict(cand)
        cand['fact'] = _make_atom(cand['poly'], cand['op'])
        cand['score'] = _score(cand['poly'], goal_monos, goal_vars,
                               goal_signed, cand['op'])
        (directs if verdict == 'direct' else cuts).append(cand)

    def _sort_key(c):
        return (-c['score'], _degree(c['poly']), len(c['poly']),
                SOURCE_ORDER.index(c['source']), c['reason'])

    cuts.sort(key=_sort_key)
    directs.sort(key=_sort_key)
    info = {'by_source': by_source, 'truncated': truncated,
            'raw': len(raw), 'cut': len(cuts), 'direct': len(directs)}
    return cuts[:_MAX_CANDIDATES], directs[:_MAX_DIRECT], info
