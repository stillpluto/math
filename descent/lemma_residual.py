"""第17阶段: 由残差反推中间引理的冷发现。

思路 (全部精确有理数, 不依赖模型, 不新增核验规则):
* 独立 Schur 通道: 在乘积两两无碰撞、正对角的根基上逐行精确
  Schur 补消元, 每消一个主元给该行一个单平方候选 (至多 6 根),
  是稠密正定二次型的规范对角化分解, 不依赖残差贪心选方;
* 以目标多项式的系数冲突 (负系数 / 非系数可证项) 为锚, 用单项式
  因式分解反推平方根 (含目标中缺失对角的隐藏根), 再从交叉项与
  对角预算反解比例;
* Gram 行配方: 对每个根 u (对角系数 du>0) 作平方
  (u + sum_v R[u*v]/(2*du) * v)^2, 并取其二伙伴子集 (共享根时
  整行是混合平方, 子集才可能是真平方);
* 共享对角预算的均分猜测 (c/(2*du) 之外还有 c/du 等) 覆盖
  同一对角被多个平方分摊的情形;
* 等式多项式的单项式倍式扩入根池/项池 (约束消元的项来源);
* 选最优平方按对角预算权重从残差中剥离, 在新残差上重复上述
  反推 —— 后续平方的比例在残差里才干净, 这是旧一次性枚举缺失的
  多步分解来源。残差上的加权 AM-GM 目标池同样来自残差坏项。

每个候选是单项 ``sos`` 平方或单组 ``wamgm``, 逐条经 proofcheck.replay
验证 (只有预期的 InvalidProof 允许跳过, 其余异常向上抛出; 且排除与
目标成正比例的整体多项式); 非负组合权重一概交回调用方
(如 lemma_search._combine) 判定。本函数只生成候选。
"""
from __future__ import annotations

import time
from fractions import Fraction
from itertools import combinations, product, zip_longest

from . import lemma_weights
from .lemma_bank import ray
from .lemma_cone import _clean
from .lemma_squares import _sqrt_frac
from .proofcheck import InvalidProof, encode_poly, replay
from .statement import mul_unchecked

__all__ = ["discover"]

_NN = {"nn", "nnint", "pos", "posint"}


def _prod(a, b):
    return "".join(sorted(a + b))


def _half(term):
    out = []
    for v in sorted(set(term)):
        n = term.count(v)
        if n % 2:
            return None
        out.append(v * (n // 2))
    return "".join(out)


def _term_ok(term, domains):
    return all(domains.get(v) in _NN or term.count(v) % 2 == 0 for v in set(term))


def _bad(residual, domains):
    return {t: c for t, c in residual.items()
            if c < 0 or not _term_ok(t, domains)}


def _sos_node(body):
    ordered = {k: body[k] for k in sorted(body)}
    return {"rule": "sos", "multiplier": None,
            "squares": [{"weight": "1", "poly": encode_poly(ordered)}]}


def _pool(poly, givens, deadline):
    """项池: 目标/等式项、中点项、等式单项式倍式项; 根池: 项的
    平方根与全部 (受限) 因子单项式, 含常数根 ''。"""
    maxdeg = max((len(t) for t in poly), default=0)
    terms = set(poly)
    for g in givens:
        terms.update(g)
    for a, b in combinations(sorted(poly)[:64], 2):
        if time.monotonic() >= deadline:
            break
        mid = []
        for v in sorted(set(a) | set(b)):
            s = a.count(v) + b.count(v)
            if s % 2:
                mid = None
                break
            mid.append(v * (s // 2))
        if mid is not None:
            m = "".join(mid)
            if len(m) <= maxdeg:
                terms.add(m)
    for _ in range(2):
        if time.monotonic() >= deadline or not givens:
            break
        added = set()
        for g in givens:
            for t in sorted(terms):
                for d in sorted(g):
                    if not d or any(t.count(v) < d.count(v) for v in set(d)):
                        continue
                    factor = t
                    for v in d:
                        factor = factor.replace(v, "", 1)
                    mult = g
                    if factor:
                        mult = mul_unchecked({factor: Fraction(1)}, g)
                    if all(len(x) <= maxdeg for x in mult):
                        added.update(mult)
        if not added - terms:
            break
        terms.update(added)
        if len(terms) > 96:
            break
    terms = set(sorted(terms, key=lambda t: (len(t), t))[:96]) | set(poly) \
        | {t for g in givens for t in g}
    roots = set()
    if maxdeg >= 2:
        roots.add("")
    for t in terms:
        h = _half(t)
        if h is not None:
            roots.add(h)
        variables = sorted(set(t))
        total = 1
        for v in variables:
            total *= t.count(v) + 1
        if total > 128:
            continue
        for fac in product(*[range(t.count(v) + 1) for v in variables]):
            u = "".join(v * n for v, n in zip(variables, fac))
            if 1 <= len(u) and 2 * len(u) <= maxdeg:
                roots.add(u)
    bad0 = _bad(poly, {})  # 空域下仅偶次项可证, 专门给根打分
    scored = []
    for r in roots:
        s = 0
        if _prod(r, r) in terms:
            s += 2
        if any(all(t.count(v) >= r.count(v) for v in set(r)) for t in bad0):
            s += 2
        if len(r) <= 2:
            s += 1
        scored.append((-s, len(r), r))
    keep = {r for _n, _l, r in sorted(scored)[:30]}
    return sorted(keep, key=lambda r: (len(r), r))


def _pair_ratios(residual, u, v):
    """由残差交叉项 c 与对角 du/dv 反解比例 r (body = u + r*v)。"""
    t = _prod(u, v)
    c = residual.get(t, Fraction(0))
    du = residual.get(_prod(u, u), Fraction(0))
    dv = residual.get(_prod(v, v), Fraction(0))
    if not c:
        if du > 0 and dv > 0:
            root = _sqrt_frac(dv / du)
            return [root, -root] if root else []
        return [Fraction(1), Fraction(-1)] if du <= 0 or dv <= 0 else []
    out = []
    def push(r):
        if r and r not in out:
            out.append(r)
    if du > 0:
        push(c / (2 * du))
    if dv > 0:
        push(2 * dv / c)
    root = _sqrt_frac(dv / du) if du > 0 and dv > 0 else None
    if root:
        push(root if c > 0 else -root)
    if du > 0:
        push(c / du)          # 对角被两平方均分的预算猜测
    if dv > 0:
        push(dv / c)
    if du <= 0 and dv <= 0:
        for r in (Fraction(1), Fraction(2), Fraction(1, 2)):
            push(r if c > 0 else -r)
    # 比例符号须与交叉项同号 (正权重组合才能命中)
    return [r for r in out if r * c > 0][:4]


def _score(expansion, residual, domains):
    """候选对残差坏项的修复力 (仅排序/剥离选择, 非证明依据)。"""
    budget = None
    for t, e in expansion.items():
        if e > 0 and residual.get(t, Fraction(0)) > 0:
            r = residual[t] / e
            budget = r if budget is None else min(budget, r)
    w = budget
    if not w:
        # 无正对角预算时以取消负项定权重: residual[t] 与 e 同为负,
        # 商严格为正 (-residual[t]/e 会错为负, 切勿如此写)。
        cands = [residual[t] / e for t, e in expansion.items()
                 if e < 0 and residual.get(t, Fraction(0)) < 0]
        w = min(cands) if cands else Fraction(1)
    gain = Fraction(0)
    for t, e in expansion.items():
        r = residual.get(t, Fraction(0))
        if r < 0 and e < 0:
            gain += 2 * min(-r, w * -e)
        elif r > 0 and not _term_ok(t, domains) and e > 0:
            gain += min(r, w * e)
        elif e > 0 and r <= 0:
            gain -= w * e / 4
        elif e < 0 and r >= 0 and _term_ok(t, domains):
            gain -= w * -e / 4
    return gain, w


def _round_bodies(residual, roots, unique_cross, domains, deadline):
    """本轮残差上由 Gram 行、交叉对与共享根三元组反推的平方体。"""
    bodies = []
    seen_body = set()

    def push(body):
        body = {k: Fraction(v) for k, v in body.items() if v}
        if not (2 <= len(body) <= 5):
            return
        key = tuple(sorted(body.items()))
        if key in seen_body:
            return
        seen_body.add(key)
        bodies.append(body)

    bad = _bad(residual, domains)
    # Gram 行: 锚根对角为正时以交叉项定其余系数, 含二伙伴子集
    for u in roots:
        if time.monotonic() >= deadline:
            return bodies
        du = residual.get(_prod(u, u), Fraction(0))
        if du <= 0:
            continue
        partners = []
        for v in roots:
            if time.monotonic() >= deadline:
                break
            if v == u:
                continue
            t = _prod(u, v)
            if t in unique_cross and residual.get(t):
                partners.append((v, residual[t] / (2 * du)))
        partners.sort(key=lambda vr: (-abs(residual[_prod(u, vr[0])]), vr[0]))
        if partners:
            push({u: Fraction(1), **dict((v, r) for v, r in partners[:4])})
            for (v, rv), (w, rw) in combinations(partners[:4], 2):
                push({u: Fraction(1), v: rv, w: rw})
    # 交叉项锚定的二项平方: 比例来自残差对角预算 (含均分猜测)
    for t in sorted(bad):
        if time.monotonic() >= deadline:
            return bodies
        if t not in unique_cross:
            continue
        u, v = unique_cross[t]  # pair_map 构造保证 u*v == t
        for r in _pair_ratios(residual, u, v):
            push({u: Fraction(1), v: r})
    # 共享锚根的三元组: 两伙伴比例各自反解的组合
    for u in roots:
        if time.monotonic() >= deadline:
            return bodies
        partners = []
        for v in roots:
            if v == u:
                continue
            t = _prod(u, v)
            if t in unique_cross and t in bad:
                opts = _pair_ratios(residual, u, v)
                if opts:
                    partners.append((v, opts[:2]))
        for (v, ov), (w, ow) in combinations(partners[:4], 2):
            for rv in ov:
                for rw in ow:
                    push({u: Fraction(1), v: rv, w: rw})
    return bodies


def _schur_bodies(poly, roots, deadline):
    """无碰撞正对角基上的逐行 Schur 补配方: 每步按当前最大对角
    选主元, 该精确行给一个单平方候选, 再做 Schur 更新消去主元。
    基至多 6 根, 故平方体至多 6 根、伙伴至多 5 个, 无截断。"""
    basis, used = [], set()
    for r in roots:
        if time.monotonic() >= deadline:
            break
        if poly.get(_prod(r, r), Fraction(0)) <= 0:
            continue
        prods = [_prod(r, s) for s in basis] + [_prod(r, r)]
        if used.intersection(prods):
            continue
        basis.append(r)
        used.update(prods)
        if len(basis) >= 6:
            break
    return _schur_rows(poly, basis, deadline)


def _schur_rows(poly, basis, deadline):
    """给定根基，按最大正对角逐行配方。碰撞时结果仅作单平方猜测。"""
    if len(basis) < 2:
        return []
    n = len(basis)
    mat = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] = poly.get(_prod(basis[i], basis[i]), Fraction(0))
        for j in range(i + 1, n):
            mat[i][j] = mat[j][i] = \
                poly.get(_prod(basis[i], basis[j]), Fraction(0)) / 2
    remaining = list(range(n))
    bodies = []
    while remaining:
        if time.monotonic() >= deadline:
            break
        pivot = remaining[0]
        for i in remaining[1:]:
            if mat[i][i] > mat[pivot][pivot]:
                pivot = i
        piv = mat[pivot][pivot]
        if piv <= 0:
            break
        partners = [j for j in remaining if j != pivot and mat[pivot][j]]
        if partners:
            body = {basis[pivot]: Fraction(1)}
            for j in partners:
                body[basis[j]] = mat[pivot][j] / piv
            bodies.append(body)
        for j in remaining:
            if j == pivot:
                continue
            for k in remaining:
                if k != pivot:
                    mat[j][k] -= mat[pivot][j] * mat[pivot][k] / piv
        remaining.remove(pivot)
    return bodies


def discover(poly, domains, givens, *, deadline, limit=64):
    """生成可单独 replay 的 (p, proof) 候选, 供 _combine 定权组合。

    接口与 lemma_squares/lemma_weights.discover 一致地以生成器交付;
    ``domains`` 为 _initial_domains 输出, ``givens`` 为等式多项式列表,
    ``deadline`` 为 time.monotonic() 绝对读数。
    """
    if limit <= 0 or time.monotonic() >= deadline:
        return
    poly = _clean(poly)
    if not poly:
        return
    domains = dict(domains or {})
    givens = [_clean(g) for g in (givens or [])]
    givens = [g for g in givens if g]
    if len(poly) > 128 or sum(len(g) for g in givens) > 128:
        return  # 大输入预算上限; 调用方本已限制在远小于此的规模
    roots = _pool(poly, givens, deadline)
    if not roots:
        return
    # 乘积无碰撞的根对才可用交叉项系数反推 (碰撞项系数含多对贡献)
    pair_map = {}
    for i, u in enumerate(roots):
        for v in roots[i:]:
            pair_map.setdefault(_prod(u, v), []).append((u, v))
    unique_cross = {t: ps[0] for t, ps in pair_map.items()
                    if len(ps) == 1 and ps[0][0] != ps[0][1]}
    goal_ray = ray(poly)
    seen = {goal_ray}
    emitted = 0
    # Schur 通道先行 (独立于残差贪心): 稠密正定型的规范分解。
    for body in _schur_bodies(poly, roots, deadline):
        if emitted >= limit or time.monotonic() >= deadline:
            return
        expansion = mul_unchecked(body, body)
        key = ray(expansion)
        if key in seen:
            continue
        seen.add(key)
        node = _sos_node(body)
        try:
            replay(node, expansion, domains, [], ">=")
        except InvalidProof:
            continue
        emitted += 1
        yield expansion, node
    residual = dict(poly)
    for _round in range(5):
        if emitted >= limit or time.monotonic() >= deadline:
            return
        if not _bad(residual, domains) and all(
                c >= 0 for c in residual.values()):
            return
        bodies = _round_bodies(residual, roots, unique_cross, domains, deadline)
        scored = []
        for body in bodies:
            expansion = mul_unchecked(body, body)
            gain, w = _score(expansion, residual, domains)
            scored.append((-gain, tuple(sorted(body.items())), body,
                           expansion, w, ray(expansion)))
        scored.sort(key=lambda x: (x[0], x[1]))
        # 残差坏项的加权 AM-GM: 外项池含隐藏对角 (根平方), 目标为坏项
        wamgm = []
        bad = _bad(residual, domains)
        if bad and time.monotonic() < deadline:
            relevant = [r for r in roots
                        if any(all(t.count(v) >= r.count(v) for v in set(r))
                               for t in bad)
                        or residual.get(_prod(r, r), Fraction(0)) > 0]
            outer = sorted({_prod(r, r) for r in relevant}
                           | {t for t, c in residual.items()
                              if c > 0 and _term_ok(t, domains)})
            slice_end = min(deadline,
                            time.monotonic() + (deadline - time.monotonic()) / 3)
            for p, proof in lemma_weights.discover(
                    outer[:18], sorted(bad), deadline=slice_end, limit=6):
                gain, w = _score(p, residual, domains)
                wamgm.append((-gain, tuple(sorted(p.items())), p, proof))
        # 每轮配额是相对轮首已发射数的增量 (累计上限为 limit);
        # 二项与多项平方交替发射, 防 Gram 变体挤占干净二项平方。
        per_round = limit if limit <= 12 else 10
        target = min(limit, emitted + per_round)
        square_target = target - (2 if wamgm else 0)
        # 只沿本轮实际发射且能改善残差的平方继续，保留其精确权重。
        peel = None
        pairs = [s for s in scored if len(s[2]) == 2]
        multis = [s for s in scored if len(s[2]) >= 3]
        ordered = [s for pair in zip_longest(multis, pairs)
                   for s in pair if s is not None]
        for _neg, _key, body, expansion, _w, key in ordered:
            if emitted >= square_target or time.monotonic() >= deadline:
                break
            if key in seen:
                continue
            seen.add(key)
            node = _sos_node(body)
            try:
                replay(node, expansion, domains, [], ">=")
            except InvalidProof:
                continue
            emitted += 1
            if _neg < 0 and _w > 0 and (peel is None or _neg < peel[0]):
                peel = (_neg, expansion, _w)
            yield expansion, node
        for _neg, _key, p, proof in sorted(wamgm, key=lambda x: (x[0], x[1])):
            if emitted >= target or time.monotonic() >= deadline:
                break
            key = ray(p)
            if key in seen:
                continue
            seen.add(key)
            try:
                replay(proof, p, domains, [], ">=")
            except InvalidProof:
                continue
            emitted += 1
            yield p, proof
        if peel is None or time.monotonic() >= deadline:
            return
        _, expansion, w = peel
        for t, e in expansion.items():
            residual[t] = residual.get(t, Fraction(0)) - w * e
            if not residual[t]:
                del residual[t]
