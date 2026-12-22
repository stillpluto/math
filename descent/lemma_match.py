"""将库中的三至六项平方结构匹配到新目标。

从目标与等式收集可能的平方根，用两项乘积的符号和系数比例选择起点，
再沿相邻交叉项扩展。评分只影响搜索顺序。每个平方在新题上单独重放，
来源必须是库中现存的系数签名。
"""
from __future__ import annotations

import time
from fractions import Fraction
from itertools import product

from .lemma_bank import ray
from .lemma_cone import _clean
from .lemma_squares import _node, _sqrt_frac
from .proofcheck import InvalidProof, replay
from .statement import TooLarge, mul_unchecked

__all__ = ["transfer"]

_MAX_FOCUS = 48
_BEAM = 16
_BRANCH = 4
_SEEDS = 24
_PER_PATTERN_YIELD = 4


def _patterns(sources):
    """库已按规范型去重。二项平方和 AM-GM 留给原迁移器。"""
    return [pattern for kind, pattern in sources
            if kind in ('sos3', 'sos4', 'sos5', 'sos6')]


def _body_key(body):
    items = sorted(body.items())
    if not items:
        return ()
    base = items[0][1]
    return tuple((k, v / base) for k, v in items)


def transfer(poly, domains, givens, products, sources, *, deadline, limit=32):
    """实例化库中实际存在的 3-6 项平方签名到目标根上, 逐条重放后产出。

    ``sources`` 为 ``bank.lookup(poly)``; ``products`` 为
    ``lemma_search._support`` 第二返回值。产出 ``(poly, proof)`` 生成器,
    至多 ``limit`` 条; 模式按种子分排序后流式处理, 期限耗尽即停。
    """
    if limit <= 0 or not poly or time.monotonic() >= deadline:
        return
    patterns = _patterns(sources)
    if not patterns:
        return
    poly = _clean(poly)
    if not poly:
        return

    # ---- 证据通道: 目标 (1) / 等式 (2) / 倍式 (4) / 中点 (8) / 商项 (16) ----
    evid = {}

    def _mark(term, bit):
        evid[term] = evid.get(term, 0) | bit

    for t in poly:
        _mark(t, 1)
    for eq in givens:
        for t in eq:
            _mark(t, 2)
    for multiple, _ in products:
        for t in multiple:
            _mark(t, 4)
    terms0 = sorted(evid)
    variables = sorted({ch for t in terms0 for ch in t})

    def _exp(term):
        return tuple(term.count(v) for v in variables)

    def _term_of(exp):
        return ''.join(v * n for v, n in zip(variables, exp) if n)

    exps = {t: _exp(t) for t in terms0}
    roots = set()
    for t in terms0:
        e = exps[t]
        if all(n % 2 == 0 for n in e):
            roots.add(_term_of(tuple(n // 2 for n in e)))
    n0 = len(terms0)
    for i in range(n0):
        if i % 32 == 0 and time.monotonic() >= deadline:
            return
        ei = exps[terms0[i]]
        for j in range(i + 1, n0):
            ej = exps[terms0[j]]
            if all((a + b) % 2 == 0 for a, b in zip(ei, ej)):
                mid = _term_of(tuple((a + b) // 2 for a, b in zip(ei, ej)))
                roots.add(mid)
                _mark(mid, 8)
            for a_, b_ in ((ei, ej), (ej, ei)):
                if all(a >= b for a, b in zip(a_, b_)):
                    diff = tuple(a - b for a, b in zip(a_, b_))
                    if 1 <= sum(diff) <= 4:
                        q = _term_of(diff)
                        roots.add(q)
                        _mark(q, 16)
    for t in terms0:
        if time.monotonic() >= deadline:
            return
        e = exps[t]
        total = 1
        for n in e:
            total *= n + 1
        if total > 256:
            continue
        for powers in product(*(range(n + 1) for n in e)):
            roots.add(_term_of(powers))

    prod_cache = {}

    def _prod(a, b):
        key = (a, b) if a <= b else (b, a)
        t = prod_cache.get(key)
        if t is None:
            t = ''.join(sorted(a + b))
            prod_cache[key] = t
        return t

    # ---- 聚焦: 对角有证据, 或整除某目标项 (强边因子根) ----
    poly_exps = [exps[t] for t in poly]
    focused = []
    for r in roots:
        if len(r) > 50:  # 平方必须落在输入语言的 100 次上限内。
            continue
        if _prod(r, r) in evid:
            focused.append(r)
            continue
        er = _exp(r)
        if any(all(a <= b for a, b in zip(er, ep)) for ep in poly_exps):
            focused.append(r)
    focused.sort(key=lambda r: (0 if poly.get(_prod(r, r), Fraction(0)) > 0
                                else 1, r))
    root_list = sorted(focused[:_MAX_FOCUS])
    n_roots = len(root_list)
    if n_roots < 3:
        return
    diag_poly = [poly.get(_prod(r, r), Fraction(0)) for r in root_list]
    diag_base = []
    for i, r in enumerate(root_list):
        d = diag_poly[i]
        if d > 0:
            diag_base.append(2.0)
        elif d < 0:
            diag_base.append(-3.0)
        elif _prod(r, r) in evid:
            diag_base.append(1.0)
        else:
            diag_base.append(-1.0)

    # ---- 强边: 交叉项在证据中 (含目标系数) ----
    edge = {}
    adjacency = [set() for _ in root_list]
    for i in range(n_roots):
        ri = root_list[i]
        for j in range(i + 1, n_roots):
            term = _prod(ri, root_list[j])
            pc = poly.get(term, Fraction(0))
            mask = evid.get(term, 0)
            if pc or mask:
                edge[(i, j)] = (pc, mask)
                adjacency[i].add(j)
                adjacency[j].add(i)
    diag_pos = [i for i in range(n_roots) if diag_poly[i] > 0]
    cand_pairs = list(edge)
    cand_pairs += [(i, j) for a, i in enumerate(diag_pos)
                   for j in diag_pos[a + 1:] if (i, j) not in edge]

    def _edge(i, j):
        return edge.get((i, j) if i < j else (j, i), (Fraction(0), 0))

    def _lam_bonus(lam_x, idx, coeff):
        d = diag_poly[idx]
        if d <= 0 or lam_x is None:
            return 0.0
        ratio = lam_x / (d / (coeff * coeff))
        return 1.0 if Fraction(1, 4) <= ratio <= 4 else 0.0

    def _pair_eval(i, va, j, vb):
        s = diag_base[i] + diag_base[j]
        pc, mask = _edge(i, j)
        lam_x = None
        if pc:
            prod = va * vb
            if (pc > 0) == (prod > 0):
                s += 3.0
                lam_x = pc / (2 * prod)
                s += _lam_bonus(lam_x, i, va) + _lam_bonus(lam_x, j, vb)
            else:
                s -= 4.0
        elif mask:
            s += 1.2 if mask & 6 else 0.8
        else:
            s -= 2.0
        return s, lam_x

    def _inc_eval(rts, cfs, lams, i, c):
        s = diag_base[i]
        new_lams = []
        for j, ca in zip(rts, cfs):
            pc, mask = _edge(i, j)
            if pc:
                prod = ca * c
                if (pc > 0) == (prod > 0):
                    s += 3.0
                    lam_x = pc / (2 * prod)
                    new_lams.append(lam_x)
                    for prev in lams + tuple(new_lams[:-1]):
                        ratio = lam_x / prev
                        if Fraction(3, 4) <= ratio <= Fraction(4, 3):
                            s += 2.0
                            break
                        if Fraction(1, 2) <= ratio <= 2:
                            s += 0.5
                            break
                    s += 0.5 * _lam_bonus(lam_x, i, c)
                else:
                    s -= 4.0
            elif mask:
                s += 1.2 if mask & 6 else 0.8
            else:
                s -= 2.0
        return s, tuple(new_lams)

    # ---- 模式排序: 锚点种子分 (前两槽强边) + 比例命中 ----
    ratio_union = set()
    for (i, j), (pc, _mask) in edge.items():
        di, dj = diag_poly[i], diag_poly[j]
        if pc and di:
            ratio_union.add(pc / (2 * di))
        if pc and dj:
            ratio_union.add(2 * dj / pc)
        if di > 0 and dj > 0:
            root_ratio = _sqrt_frac(dj / di)
            if root_ratio:
                if pc:
                    ratio_union.add(root_ratio if pc > 0 else -root_ratio)
                else:
                    ratio_union.add(root_ratio)
                    ratio_union.add(-root_ratio)

    def _slots(pattern):
        return sorted(pattern, key=lambda v: (pattern.count(v), -abs(v), v))

    def _seeds(slots):
        va, vb = slots[0], slots[1]
        scored = []
        for i, j in cand_pairs:
            for a, b in ((i, j), (j, i)):
                s, lam_x = _pair_eval(a, va, b, vb)
                scored.append((-s, a, b, lam_x))
        scored.sort(key=lambda x: (x[0], x[1], x[2]))
        return [(a, b, -neg, lam) for neg, a, b, lam in scored[:_SEEDS]]

    evaluated = []
    for pattern in patterns:
        if time.monotonic() >= deadline:
            break
        slots = _slots(pattern)
        seeds = _seeds(slots)
        if not seeds:
            continue
        ratios = {pattern[q] / pattern[p]
                  for p in range(len(pattern)) for q in range(len(pattern))
                  if p != q}
        hits = len(ratios & ratio_union)
        evaluated.append((-seeds[0][2], -hits, pattern, slots, seeds))
    evaluated.sort(key=lambda x: (x[0], x[1], len(x[2]), x[2]))

    # ---- 局部扩展 + 流式重放产出 ----
    # 第一遍每模式只产出最佳一条 (防前几模式的次优候选挤占 limit),
    # 其余候选留存, 第一遍走完后按模式轮次补产 (仍受 limit/期限约束)。
    replay_domains = dict(domains or {})
    seen_body, seen_ray = set(), {ray(poly)}
    yielded = 0
    stored = []

    def _emit(body):
        nonlocal yielded
        if yielded >= limit:
            return None
        bk = _body_key(body)
        if bk in seen_body:
            return None
        seen_body.add(bk)
        try:
            cand_poly = mul_unchecked(body, body)
        except TooLarge:
            return None
        if not cand_poly:
            return None
        rk = ray(cand_poly)
        if rk in seen_ray:
            return None
        seen_ray.add(rk)
        dom = replay_domains
        missing = {v for t in cand_poly for v in t if v not in dom}
        if missing:
            dom = dict(dom)
            for v in missing:
                dom[v] = 'real'
        node = _node(body)
        try:
            replay(node, cand_poly, dom, [], '>=')
        except InvalidProof:
            return None
        yielded += 1
        return cand_poly, node

    for _neg_seed, _neg_hits, pattern, slots, seeds in evaluated:
        if yielded >= limit or time.monotonic() >= deadline:
            return
        k = len(pattern)
        if k > n_roots:
            continue
        beam = [(score, (a, b), (slots[0], slots[1]),
                 (lam,) if lam is not None else ())
                for a, b, score, lam in seeds]
        aborted = False
        for depth in range(2, k):
            if time.monotonic() >= deadline:
                aborted = True
                break
            c = slots[depth]
            nxt = {}
            for score, rts, cfs, lams in beam:
                used = set(rts)
                cand = set()
                for u in rts:
                    cand.update(adjacency[u])
                cand -= used
                if not cand:
                    cand = set(range(n_roots)) - used
                incs = []
                for i in cand:
                    inc, nl = _inc_eval(rts, cfs, lams, i, c)
                    incs.append((-inc, i, nl))
                incs.sort(key=lambda x: (x[0], x[1]))
                for neg, i, nl in incs[:_BRANCH]:
                    nr = rts + (i,)
                    ns = score - neg
                    if nr not in nxt or ns > nxt[nr][0]:
                        nxt[nr] = (ns, nr, cfs + (c,), lams + nl)
            if not nxt:
                beam = []
                break
            beam = sorted(nxt.values(),
                          key=lambda st: (-st[0], st[1]))[:_BEAM]
        if aborted or not beam:
            continue
        beam.sort(key=lambda st: (-st[0], st[1]))
        bodies, local_seen = [], set()
        for _score, rts, cfs, _lams in beam[:2 * _PER_PATTERN_YIELD]:
            body = {root_list[i]: c for i, c in zip(rts, cfs)}
            if len(body) != k:
                continue
            bk = _body_key(body)
            if bk in local_seen:
                continue
            local_seen.add(bk)
            bodies.append(body)
        if not bodies:
            continue
        stored.append(bodies)
        if time.monotonic() >= deadline:
            return
        out = _emit(bodies[0])
        if out is not None:
            yield out
        if yielded >= limit:
            return
    for bodies in stored:
        for body in bodies[1:_PER_PATTERN_YIELD]:
            if yielded >= limit or time.monotonic() >= deadline:
                return
            out = _emit(body)
            if out is not None:
                yield out
