"""由目标和等式的单项式生成候选，精确配平，再交由原核验器重放。

可选 lemma_trace 为普通 list 时, 经 _Trace 追加 candidate/combination/
finished 事件; 为 None 时不构造记录器、不记录, 搜索与证书不变。
未选中、组合失败或超时都不表示候选为假; 组合成功仅表示锥组合形成,
不等于统一核验通过。
"""
import time
from copy import deepcopy
from itertools import combinations

from . import lemma_squares, lemma_weights
from .lemma_bank import ray, signature
from .lemma_cone import solve_cone
from .proofcheck import decode_poly, encode_poly, replay
from .proofengine import _coeff_ok, _initial_domains
from .statement import mono, mul_unchecked, scale


class _Trace:
    """轻量记录器: 仅开启轨迹时构造, 候选编号即各自入池序号。"""

    __slots__ = ('out', 'count')

    def __init__(self, out):
        self.out = out
        self.count = 0

    def candidate(self, round_index, phase, poly, proof, source):
        self.out.append({'event': 'candidate', 'round': round_index, 'phase': phase,
                         'candidate_id': self.count, 'poly': encode_poly(poly),
                         'proof': deepcopy(proof), 'bank_record_index': source})
        self.count += 1

    def combination(self, round_index, phase, candidates, found, deadline):
        if found is not None:
            result = 'combined'
            contributions = _contributions(found[0], candidates)
        elif time.monotonic() >= deadline:
            result = 'timeout'
            contributions = []
        else:
            result = 'failed'
            contributions = []
        self.out.append({'event': 'combination', 'round': round_index, 'phase': phase,
                         'pool_size': len(candidates), 'result': result,
                         'contributions': contributions})

    def finished(self, result):
        self.out.append({'event': 'finished', 'result': result})


def _contributions(node, candidates):
    """从组合节点读出非零候选贡献 [[candidate_id, 精确系数], ...]。"""
    ids = {ray(p): i for i, (p, _, _) in enumerate(candidates)}
    polys, cur = [], node
    while cur.get('rule') == 'lemma':
        if cur.get('lemma_op') == '>=':
            polys.append(cur['lemma_poly'])
        cur = cur['child']
    # 外层引理的遍历顺序即 used 顺序, 与 ge_coeffs 对齐。
    return [[ids[ray(decode_poly(p))], coeff]
            for p, coeff in zip(polys, cur['ge_coeffs'])]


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


def search(problem, bank, *, deadline, mode='hybrid', lemma_trace=None):
    """迁移优先。空库或未匹配时可以继续冷发现，绝不写回测试题。"""
    if mode not in ('hybrid', 'transfer', 'discover'):
        raise ValueError('未知引理搜索模式')
    poly = problem.goal.fact.p
    rec = _Trace(lemma_trace) if lemma_trace is not None else None
    if not poly or problem.goal.fact.op != '>=' or time.monotonic() >= deadline:
        if rec:
            rec.finished('timeout' if poly and problem.goal.fact.op == '>=' else 'not_attempted')
        return None
    domains = _initial_domains(problem)
    givens = [s.fact.p for s in problem.given if s.fact.op == '=']
    if len(poly) + sum(map(len, givens)) > 48:
        if rec:
            rec.finished('not_attempted')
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
    round_index = 0
    for phase in ('transfer', 'discover'):
        if ((phase == 'transfer' and not sources) or (phase == 'discover' and mode == 'transfer')):
            continue
        warm = phase == 'transfer'
        end = start + (deadline - start) / 2 if warm and mode == 'hybrid' else deadline
        stop = time.monotonic() + max(0, end - time.monotonic()) * 0.65
        proposals = _propose(poly, support, domains, sources if warm else None, stop, given_terms)
        for p, proof in proposals:
            key = ray(p)
            if not p or key in seen:
                continue
            if time.monotonic() >= end:
                if rec:
                    rec.finished('timeout')
                return None
            replay(proof, p, domains, [], '>=')
            source = sources[signature(proof)] if warm else None
            seen.add(key)
            candidates.append((p, proof, source))
            if rec:
                rec.candidate(round_index, phase, p, proof, source)
        if candidates:
            found = _combine(poly, domains, givens, products, candidates, end)
            if rec:
                rec.combination(round_index, phase, candidates, found, end)
            if found:
                if rec:
                    rec.finished('combined')
                node, refs = found
                return node, dict(lemma_candidates_tried=len(candidates), lemmas_proved=len(refs),
                                  lemma_sources=refs, reused=sum(i is not None for i in refs),
                                  phase=phase)
        round_index += 1
    if rec:
        rec.finished('not_attempted' if round_index == 0 else
                     'timeout' if time.monotonic() >= deadline else 'failed')
    return None
