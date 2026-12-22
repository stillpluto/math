"""由目标和等式的单项式生成候选，精确配平，再交由原核验器重放。"""
import time
from itertools import combinations

from . import lemma_squares, lemma_weights
from .lemma_bank import ray, signature
from .lemma_cone import solve_cone
from .proofcheck import encode_poly, replay
from .proofengine import _coeff_ok, _initial_domains
from .statement import mono, mul_unchecked, scale


def _nonnegative(term, domains):
    return all(domains[v] in ('nn', 'nnint', 'pos', 'posint') or term.count(v) % 2 == 0
               for v in set(term))


def _support(poly, equalities):
    """从目标、等式和两端中点寻找隐项。仅对能碰到已有项的等式倍式扩展。"""
    support = set(poly).union(*equalities)
    degree = max(map(len, support), default=0)
    products = []
    if equalities:
        for a, b in combinations(sorted(poly), 2):
            both = ''.join(sorted(a + b))
            if both[::2] == both[1::2]:
                support.add(both[::2])
                if len(support) > 64:
                    return support, products
        seen = set()
        for _ in range(2):
            for i, eq in enumerate(equalities):
                for term in sorted(support, key=lambda t: (len(t), t)):
                    for divisor in sorted(eq):
                        if not divisor or term == divisor:
                            continue
                        factor = term
                        for v in divisor:
                            factor = factor.replace(v, '', 1)
                        if len(factor) + len(divisor) != len(term) or (i, factor) in seen:
                            continue
                        seen.add((i, factor))
                        multiple = mul_unchecked(eq, mono(factor))
                        if any(len(t) > degree for t in multiple):
                            continue
                        products.append((multiple, dict(rule='eq_multiply', given_index=i,
                                                        factor=encode_poly(mono(factor)))))
                        support.update(multiple)
                        if len(products) >= 32:
                            return support, products
    return support, products


def _propose(poly, support, domains, sources, deadline, given_terms):
    visible = sorted(t for t in poly if poly[t] > 0 and _nonnegative(t, domains))
    hidden = sorted(support - set(poly))
    # 等式移项可把右侧的项变成正项，不能只按目标系数判断。
    outer = visible + sorted(t for t in support - set(visible)
                             if (t not in poly or t in given_terms) and _nonnegative(t, domains))
    cross = sorted(t for t in poly if t not in visible or t in given_terms) + hidden
    negative = sorted(t for t in poly if poly[t] < 0) + hidden
    if sources is None:
        yield from lemma_squares.discover(poly, outer, cross, deadline=deadline)
        yield from lemma_weights.discover(outer, negative, deadline=deadline)
    else:
        ratios = [r for kind, r in sources if kind == 'sos']
        weights = [w for kind, w in sources if kind == 'wamgm']
        yield from lemma_squares.transfer(poly, outer, cross, ratios, deadline=deadline)
        yield from lemma_weights.transfer(outer, negative, weights, deadline=deadline)


def _combine(poly, domains, givens, products, candidates, deadline):
    # 等式的系数可正可负。松弛项只允许由现有 coeff 或 sos 规则证明。
    eqs = givens + [p for p, _ in products]
    cols = [p for p, _, _ in candidates]
    for eq in eqs:
        cols.extend((eq, scale(eq, -1)))
    support = set(poly).union(*cols)
    slack = [t for t in sorted(support) if _coeff_ok(mono(t), domains)
             or all(t.count(v) % 2 == 0 for v in set(t))]
    cols.extend(mono(t) for t in slack)
    coeffs = solve_cone(poly, cols, deadline=deadline)
    if coeffs is None:
        return None
    used = [(c, p, proof, src) for c, (p, proof, src) in zip(coeffs, candidates) if c]
    if not used:
        return None
    rest = iter(coeffs[len(candidates):])
    eq_coeffs = [next(rest) - next(rest) for _ in eqs]
    extra = [(c, p, proof) for c, (p, proof) in zip(eq_coeffs[len(givens):], products) if c]
    remainder = {}
    squares = []
    for t, coeff in zip(slack, rest):
        if coeff:
            remainder[t] = coeff
            if not _coeff_ok(mono(t), domains):
                squares.append(dict(weight=str(coeff), poly={t[::2]: '1'}))
    leaf = dict(rule='sos', multiplier=None, squares=squares)
    node = dict(rule='lemma_combo', ge_coeffs=[str(c) for c, *_ in used],
                eq_coeffs=list(map(str, eq_coeffs[:len(givens)])) + [str(c) for c, *_ in extra],
                remainder_poly=encode_poly(remainder), remainder_cert=leaf)
    for _, p, proof, _ in reversed(used):
        node = dict(rule='lemma', lemma_op='>=', lemma_poly=encode_poly(p),
                    lemma_proof=proof, child=node)
    for _, p, proof in reversed(extra):
        node = dict(rule='lemma', lemma_op='=', lemma_poly=encode_poly(p),
                    lemma_proof=proof, child=node)
    return node, [src for _, _, _, src in used]


def search(problem, bank, *, deadline, mode='hybrid'):
    """迁移优先。空库或未匹配时可以继续冷发现，绝不写回测试题。"""
    if mode not in ('hybrid', 'transfer', 'discover'):
        raise ValueError('未知引理搜索模式')
    poly = problem.goal.fact.p
    if not poly or problem.goal.fact.op != '>=' or time.monotonic() >= deadline:
        return None
    domains = _initial_domains(problem)
    givens = [s.fact.p for s in problem.given if s.fact.op == '=']
    if len(poly) + sum(map(len, givens)) > 48:
        return None
    support, products = _support(poly, givens)
    if len(support) > 64:
        return None
    given_terms = set().union(*givens)
    start = time.monotonic()
    sources = bank.lookup(poly) if mode != 'discover' else {}
    candidates, seen = [], {ray(poly)}
    for phase in ('transfer', 'discover'):
        if ((phase == 'transfer' and not sources) or (phase == 'discover' and mode == 'transfer')):
            continue
        warm = phase == 'transfer'
        end = start + (deadline - start) / 3 if warm and mode == 'hybrid' else deadline
        stop = time.monotonic() + max(0, end - time.monotonic()) * 0.65
        proposals = _propose(poly, support, domains, sources if warm else None, stop, given_terms)
        for p, proof in proposals:
            key = ray(p)
            if not p or key in seen:
                continue
            replay(proof, p, domains, [], '>=')
            source = sources[signature(proof)] if warm else None
            seen.add(key)
            candidates.append((p, proof, source))
        if candidates:
            found = _combine(poly, domains, givens, products, candidates, end)
            if found:
                node, refs = found
                return node, dict(lemma_candidates_tried=len(candidates), lemmas_proved=len(refs),
                                  lemma_sources=refs, reused=sum(i is not None for i in refs),
                                  phase=phase)
    return None
