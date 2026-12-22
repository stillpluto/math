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


def _midpoints(terms, variables):
    """两单项式指数平均皆为整数时的几何中点 (隐项)。"""
    out = set()
    for a, b in combinations(sorted(terms), 2):
        ea = [a.count(v) for v in variables]
        eb = [b.count(v) for v in variables]
        if all((x + y) % 2 == 0 for x, y in zip(ea, eb)):
            out.add(''.join(v * ((x + y) // 2)
                            for v, x, y in zip(variables, ea, eb)))
    return out


def _support(poly, equalities):
    """从目标、等式、中点与商单项式寻找隐项。仅对能碰到已有项的等式倍式扩展。"""
    support = set(poly).union(*equalities)
    degree = max(map(len, support), default=0)
    variables = sorted({ch for t in support for ch in t})
    # 几何中点不再只等式时才找: 无条件目标同样可能需要隐藏对角/外项。
    support.update(_midpoints(poly, variables))
    products = []
    if equalities:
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
                        if len(products) >= 32 or len(support) > 96:
                            return support, products
    if len(support) <= 64:
        # 商单项式: 某目标项整除另一目标项时商可能成为隐藏外项/根项来源。
        for t in sorted(poly):
            for s in sorted(poly):
                if s == t or len(s) >= len(t):
                    continue
                if all(t.count(v) >= s.count(v) for v in variables):
                    q = ''.join(v * (t.count(v) - s.count(v)) for v in variables)
                    if 1 <= len(q) <= 4:
                        support.add(q)
            if len(support) > 80:
                break
    return support, products


def _propose(poly, support, domains, sources, deadline, given_terms):
    visible = sorted(t for t in poly if poly[t] > 0 and _nonnegative(t, domains))
    hidden = sorted(support - set(poly))
    # 等式移项可把右侧的项变成正项，不能只按目标系数判断。
    outer = visible + sorted(t for t in support - set(visible)
                             if (t not in poly or t in given_terms) and _nonnegative(t, domains))
    cross = sorted(t for t in poly if t not in visible or t in given_terms) + hidden
    negative = sorted(t for t in poly if poly[t] < 0) + hidden
    # 主池保持旧口径 (可见外项/目标负项), 隐藏中点与商项只作后置补充池,
    # 避免新候选无谓改变旧分解的签名归属; 锥求解仍可使用全部候选。
    outer_main = visible + sorted(t for t in support - set(visible)
                                  if t in given_terms and _nonnegative(t, domains))
    cross_main = sorted(t for t in poly if t not in visible or t in given_terms)
    negative_main = sorted(t for t in poly if poly[t] < 0)
    if sources is None:
        yield from lemma_squares.discover(poly, outer_main, cross_main, deadline=deadline)
        yield from lemma_weights.discover(outer_main, negative_main, deadline=deadline)
        yield from lemma_squares.discover_factors(poly, outer, cross, deadline=deadline)
        yield from lemma_weights.discover(outer, negative, deadline=deadline, limit=64)
    else:
        ratios = [r for kind, r in sources if kind == 'sos']
        patterns = [pat for kind, pat in sources
                    if isinstance(kind, str) and kind.startswith('sos') and kind != 'sos']
        weights = [w for kind, w in sources if kind == 'wamgm']
        yield from lemma_squares.transfer(poly, outer_main, cross_main, ratios,
                                          deadline=deadline, limit=64, patterns=patterns)
        yield from lemma_weights.transfer(outer_main, negative_main, weights,
                                          deadline=deadline)
        yield from lemma_squares.transfer_factors(poly, outer, cross, ratios,
                                                  deadline=deadline, limit=24)
        yield from lemma_weights.transfer(outer, negative, weights, deadline=deadline,
                                          limit=32)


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
    coeffs = solve_cone(poly, cols, deadline=deadline, max_pivots=1024)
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
        # 旧实现遇超限直接放弃; 改为保留目标/等式项并按次数截断隐项后继续,
        # 期限仍由调用方切片约束, 不影响回退预算。
        keep = set(poly)
        for eq in givens:
            keep.update(eq)
        rest = sorted(support - keep, key=lambda t: (len(t), t))
        support = keep | set(rest[:max(0, 64 - len(keep))])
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
            try:
                replay(proof, p, domains, [], '>=')
                source = sources.get(signature(proof)) if warm else None
            except Exception:
                continue
            if warm and source is None:
                continue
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
