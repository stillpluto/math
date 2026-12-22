"""等式约束下的自主引理发现（第18阶段）。

先尝试消去与多个目标项系数成比例的等式倍式，再试大系数单项。
每次都在剩余式上独立找平方和 AM-GM 候选。消去时的比例只是猜测，
最终由组合器在原目标和等式列上重新求权重并由核验器检查。

剩余式先廉价试局部精确配方：取全部正对角根（不设六根上限），按
交叉项连通关系切分分量、稀疏分量优先，逐分量 Schur/LDL 逐行配方
只出独立单平方；之后再用 lemma_residual 补其余候选。
"""
from __future__ import annotations

import time
from collections import Counter
from fractions import Fraction

from .lemma_cone import _clean
from . import lemma_residual
from .lemma_residual import _half, _prod, _schur_rows, _sos_node
from .lemma_bank import ray, signature
from .proofcheck import InvalidProof, replay
from .statement import TooLarge, mul_unchecked

__all__ = ["discover"]

_MAX_EQS = 48
_MAX_TERMS = 96
_PER_RESIDUAL = 16
_TOP_SINGLES = 8


def _eqs(givens, products):
    """等式列：givens 在前、products 按传入顺序在后，去重封顶。"""
    out, seen = [], set()

    def push(poly):
        poly = _clean(poly)
        if not poly or len(out) >= _MAX_EQS:
            return
        key = tuple(sorted(poly.items()))
        if key not in seen:
            seen.add(key)
            out.append(poly)

    for g in givens:
        push(g)
    for poly, _proof in products:
        push(poly)
    return out


def _apply(base, eq, delta):
    out = dict(base)
    for t, c in eq.items():
        out[t] = out.get(t, Fraction(0)) - delta * c
        if not out[t]:
            del out[t]
    return out


def _dup_ratios(base, eqs):
    """[(次数, 等式下标, 比例)]：同比例项数 >=2，次数降序（确定性）。"""
    out = []
    for idx, eq in enumerate(eqs):
        for ratio, n in Counter(base[t] / eq[t] for t in eq if t in base).items():
            if n >= 2:
                out.append((n, idx, ratio))
    out.sort(key=lambda item: (-item[0], item[1], item[2]))
    return out


def _singles(base, eqs):
    """[(等式下标, 比例)]：全部单项比例，按目标项系数幅值降序。"""
    out = []
    for idx, eq in enumerate(eqs):
        for t, c in eq.items():
            if t in base:
                out.append((-abs(base[t]), idx, t, base[t] / c))
    out.sort(key=lambda item: (item[0], item[1], item[2], item[3]))
    return [(idx, ratio) for _neg, idx, _t, ratio in out]


def _residual_stream(poly, eqs, deadline):
    """按优先级惰性生成剩余式（去重、非空），超时即停。"""
    seen = set()

    def fresh(residual):
        if not residual or len(residual) > _MAX_TERMS:
            return None
        key = tuple(sorted(residual.items()))
        if key in seen:
            return None
        seen.add(key)
        return residual

    # 1) 重复比例单倍式直消（按重复次数），随后前三名的成对/三重累积。
    dups = _dup_ratios(poly, eqs)
    for _n, idx, ratio in dups:
        if time.monotonic() >= deadline:
            return
        got = fresh(_apply(poly, eqs[idx], ratio))
        if got is not None:
            yield got
    for combo in ((0, 1), (0, 2), (1, 2), (0, 1, 2)):
        if time.monotonic() >= deadline or combo[-1] >= len(dups):
            continue
        work = poly
        for pos in combo:
            _n, idx, ratio = dups[pos]
            work = _apply(work, eqs[idx], ratio)
        got = fresh(work)
        if got is not None:
            yield got

    # 2) 大系数单项直消（被等式倍式改变的单个隐藏项亦在此）。
    for idx, ratio in _singles(poly, eqs)[:_TOP_SINGLES]:
        if time.monotonic() >= deadline:
            return
        got = fresh(_apply(poly, eqs[idx], ratio))
        if got is not None:
            yield got


def _local_bodies(residual, roots, deadline):
    """全部正对角根的连通分量局部 Schur 配方（不限六根，稀疏优先）。

    每步取当前对角最大主元，其精确行给出一个单平方体，再 Schur
    更新消去该主元。交叉项把根连成块：不同块的平方互不干扰。
    只生成独立单平方候选（w=1 的 sos 节点），由调用方统一重放过滤。
    """
    neighbours = {r: set() for r in roots}
    for i, a in enumerate(roots):
        for b in roots[i + 1:]:
            if _prod(a, b) in residual:
                neighbours[a].add(b)
                neighbours[b].add(a)
    components, seen = [], set()
    for r in roots:
        if r in seen:
            continue
        comp, stack = [], [r]
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            comp.append(x)
            stack.extend(neighbours[x] - seen)
        comp.sort(key=lambda r: (len(r), r))
        components.append(comp)
    for comp in sorted(components, key=lambda c: (len(c), c)):
        if time.monotonic() >= deadline:
            return
        if not 2 <= len(comp) <= 12:
            continue
        # 同样大的对角项按根的逆字典序取主元，块内乘积可能碰撞。
        for body in _schur_rows(residual, sorted(comp, reverse=True), deadline):
            if len(body) > 6:  # 只提交可提取为库签名的平方。
                continue
            try:
                expansion = mul_unchecked(body, body)
            except TooLarge:
                continue
            yield expansion, _sos_node(body)


def discover(poly, domains, givens, products, *, deadline, limit=48):
    """在等式直消后的剩余式上生成可独立重放的平方 / AM-GM 子引理。

    ``products`` 是 ``lemma_search._support`` 返回并经增补的第二值
    ``[(eq_poly, eq_multiply_proof), ...]``。无 ``givens`` 快速返回。
    每个 ``(p, proof)`` 均无条件 ``replay`` 通过、签名可提取且非整体
    目标；组合权重交回调用方。生成器，靠前剩余式几何优先取剩余时间。
    """
    if limit <= 0 or time.monotonic() >= deadline:
        return
    poly = _clean(poly)
    if not poly or len(poly) > _MAX_TERMS:
        return
    givens = [_clean(g) for g in (givens or [])]
    givens = [g for g in givens if g]
    if not givens:
        return  # 无等式快速返回：残差直消无从着手
    eqs = _eqs(givens, products)
    domains = dict(domains or {})
    start = time.monotonic()
    residuals = list(_residual_stream(poly, eqs, deadline))
    seen = {ray(poly)}
    emitted = 0

    def _accept(cand, proof):
        """统一过滤: 去重、独立重放、签名可提取、非整体。"""
        key = ray(cand)
        if not cand or key in seen:
            return False
        seen.add(key)
        try:
            replay(proof, cand, domains, [], ">=")
        except InvalidProof:
            return False
        return signature(proof) is not None

    # 先廉价试全部剩余式的局部配方 (通常毫秒级, 限时为总预算一半);
    # 局部至多占配额三分之二, 为残差通道留位。
    local_deadline = min(deadline, start + (deadline - start) / 2)
    local_cap = max(1, limit * 2 // 3) if limit >= 6 else limit
    for residual in residuals:
        if emitted >= local_cap or time.monotonic() >= local_deadline:
            break
        roots = [root for term, c in residual.items()
                 if c > 0 and (root := _half(term)) is not None]
        if len(roots) <= 6:
            continue
        got = 0
        for cand, proof in _local_bodies(residual, roots, local_deadline):
            if got >= 8 or emitted >= local_cap or time.monotonic() >= local_deadline:
                break
            if _accept(cand, proof):
                emitted += 1
                got += 1
                yield cand, proof
    # 再在各剩余式上用残差通道补候选 (靠前者几何优先取剩余时间)。
    for pos, residual in enumerate(residuals):
        if emitted >= limit or time.monotonic() >= deadline:
            return
        now = time.monotonic()
        slice_deadline = deadline if pos == len(residuals) - 1 else \
            min(deadline, now + (deadline - now) / 2)
        for cand, proof in lemma_residual.discover(
                residual, domains, [], deadline=slice_deadline,
                limit=min(_PER_RESIDUAL, limit - emitted)):
            if emitted >= limit or time.monotonic() >= deadline:
                return
            if _accept(cand, proof):
                emitted += 1
                yield cand, proof
