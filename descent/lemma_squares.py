"""阶段 14: 二项平方引理候选的冷发现与比例迁移。

每个候选是 ``(A+r*B)`` 的平方 (``A``、``B`` 是两个不同根单项式,
``r`` 非零有理数), 用原生 ``sos`` 单项证书表示
(``multiplier=None``、``weight=1``、对候选本身无剩余项)。
候选只是一个非负引理猜想: 它是否与目标组合成立,
由调用方独立 replay 判断。系数一律 ``Fraction`` 精确运算;
根由 ``outer`` 中全偶次单项式开方得到 (空串根为常数 1)。
"""
from __future__ import annotations

import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import isqrt

from .statement import mul_unchecked

__all__ = ["discover", "transfer", "discover_factors", "transfer_factors"]


def _sqrt_frac(value):
    """有理完全平方根 (精确开方); 非完全平方有理数时返回 None。"""
    if value <= 0:
        return None
    num, den = isqrt(value.numerator), isqrt(value.denominator)
    if num * num == value.numerator and den * den == value.denominator:
        return Fraction(num, den)
    return None


def _node(body):
    return {"rule": "sos", "multiplier": None,
            "squares": [{"weight": "1",
                          "poly": {k: str(v) for k, v in sorted(body.items())}}]}


def _match_score(d_a, d_b, cross, r, sources):
    """候选与目标可见三项系数的匹配分 (供排序, 不作过滤)。"""
    score = sources
    if cross:
        if 2 * r == cross:
            # 候选以 weight=1 归一化, 交叉项精确吻合是最强单项证据.
            score += 6
        elif r * cross > 0:
            score += 1
        else:
            score -= 4
    if d_a == 1:
        score += 1
    if d_a > 0 and d_b > 0 and d_b == d_a * r * r:
        score += 4
    if d_b > 0 and d_b == r * r:
        score += 2
    if cross and d_a > 0 and cross == 2 * d_a * r:
        score += 3
    if cross and d_b > 0 and cross * r == 2 * d_b:
        score += 3
    if d_a < 0:
        score -= 2
    if d_b < 0:
        score -= 2
    return score


def _ratios(a, b, cross):
    """按对角系数、交叉项和完全平方比猜测权重。"""
    if cross:
        yield cross / 2
        if a > 0:
            yield cross / (2 * a)
        if b > 0:
            yield 2 * b / cross
    for value in (b / a if a > 0 else 0, b, 1 / a if a > 0 else 0):
        mag = _sqrt_frac(value)
        if mag:
            yield mag
            yield -mag


def _collect(poly, outer, inner, ratios, deadline, limit):
    if limit <= 0 or time.monotonic() >= deadline:
        return
    # 单项式是已排序的变量串，全偶次时相邻两字符相同。
    roots = sorted({m[::2] for m in outer if m[::2] == m[1::2]})
    # 交叉项既可能在目标负项/隐项中, 也可能是目标正项 (同号根), 都须考虑。
    terms = set(inner) | set(poly)
    learned = None
    if ratios is not None:
        learned = {Fraction(r) for r in ratios if r}
        learned.update({1 / r for r in learned})
    records = []
    for a, b in combinations(roots, 2):
        if time.monotonic() >= deadline:
            return
        ab = ''.join(sorted(a + b))
        if ab not in terms:
            continue
        ca, cb, cross = (Fraction(poly.get(''.join(sorted(t)), 0)) for t in (a + a, b + b, ab))
        if learned is None:
            choices = list(_ratios(ca, cb, cross))
            choices += [1 / r for r in _ratios(cb, ca, cross)]
        else:
            choices = list(learned)
        for r, count in Counter(choices).items():
            if time.monotonic() >= deadline:
                return
            score = _match_score(ca, cb, cross, r, count)
            records.append((-score, a, b, r))
    for _, a, b, r in sorted(records)[:limit]:
        if time.monotonic() >= deadline:
            return
        body = {a: Fraction(1), b: r}
        yield mul_unchecked(body, body), _node(body)


def _pair_guesses(ca, cb, cross):
    out = {Fraction(v) for v in _ratios(ca, cb, cross) if v}
    out.update(Fraction(1) / v for v in _ratios(cb, ca, cross) if v)
    return out


def _score_body(poly, eligible, roots, coeffs):
    expansion = {}
    for i, ri in enumerate(roots):
        for j, rj in enumerate(roots):
            if j < i:
                continue
            mono = ''.join(sorted(ri + rj))
            add = coeffs[i] * coeffs[j] * (1 if i == j else 2)
            expansion[mono] = expansion.get(mono, Fraction(0)) + add
    score = 0
    for mono, coeff in expansion.items():
        if not coeff:
            continue
        tc = poly.get(mono, Fraction(0))
        if tc:
            score += 3 if (tc > 0) == (coeff > 0) else -5
        elif mono in eligible:
            score -= 1
        else:
            score -= 4
    for i in range(len(roots)):
        for j in range(i + 1, len(roots)):
            di = poly.get(''.join(sorted(roots[i] + roots[i])), Fraction(0))
            dj = poly.get(''.join(sorted(roots[j] + roots[j])), Fraction(0))
            cross = poly.get(''.join(sorted(roots[i] + roots[j])), Fraction(0))
            score += _match_score(di, dj, cross, coeffs[j] / coeffs[i], 0)
    return score


def _multi_records(poly, roots, eligible, size, coeff_options, deadline):
    """size 项平方记录: 所有两两乘积须在 eligible 中, 按匹配分排序。"""
    records, seen = [], set()
    for combo in combinations(roots, size):
        if time.monotonic() >= deadline:
            return records
        pairs = [''.join(sorted(combo[i] + combo[j]))
                 for i in range(size) for j in range(i + 1, size)]
        if any(p not in eligible for p in pairs):
            continue
        for coeffs in coeff_options(combo):
            if time.monotonic() >= deadline:
                return records
            if not coeffs or any(not c for c in coeffs):
                continue
            key = (combo, coeffs)
            if key in seen:
                continue
            seen.add(key)
            score = _score_body(poly, eligible, combo, coeffs)
            records.append((-score, combo, coeffs))
    return records


def _yield_records(records, deadline, limit):
    for _neg, roots, coeffs in sorted(records)[:limit]:
        if time.monotonic() >= deadline:
            return
        body = dict(zip(roots, coeffs))
        yield mul_unchecked(body, body), _node(body)


def _outer_roots(outer):
    return sorted({m[::2] for m in outer if m[::2] == m[1::2]})


def _multi_worthwhile(poly, roots):
    """按可见负交叉项数量限制枚举。这是搜索启发式，可能漏掉有效分解。"""
    products = {''.join(sorted(a + b)) for a, b in combinations(roots, 2)}
    return sum(1 for t, c in poly.items() if c < 0 and t in products) >= 2


def _multi_discover(poly, outer, inner, deadline, limit):
    if limit <= 0:
        return
    roots = _outer_roots(outer)
    if not _multi_worthwhile(poly, roots):
        return
    eligible = set(poly) | set(inner) | set(outer)
    simple = {Fraction(1), Fraction(-1), Fraction(2), Fraction(-2),
              Fraction(1, 2), Fraction(-1, 2)}

    def options3(combo):
        a, b, c = combo
        def diag(t):
            return poly.get(''.join(sorted(t + t)), Fraction(0))
        def cross(x, y):
            return poly.get(''.join(sorted(x + y)), Fraction(0))
        rs = _pair_guesses(diag(a), diag(b), cross(a, b)) | simple
        ss = _pair_guesses(diag(a), diag(c), cross(a, c)) | simple
        return [(Fraction(1), r, s) for r in rs for s in ss]

    yielded = 0
    for item in _yield_records(
            _multi_records(poly, roots, eligible, 3, options3, deadline),
            deadline, limit - limit // 2):
        yield item
        yielded += 1
    if time.monotonic() >= deadline or yielded >= limit:
        return
    yield from _yield_records(
        _multi_records(poly, roots, eligible, 4,
                       lambda _c: [(Fraction(1), *signs) for signs
                                   in product((Fraction(1), Fraction(-1)), repeat=3)],
                       deadline),
        deadline, limit - yielded)


def _multi_transfer(poly, outer, inner, patterns, deadline, limit):
    if limit <= 0 or not patterns:
        return
    roots = _outer_roots(outer)
    if not _multi_worthwhile(poly, roots):
        return
    eligible = set(poly) | set(inner) | set(outer)
    by_size = {}
    for pat in patterns:
        vals = tuple(Fraction(v) for v in pat)
        if 3 <= len(vals) <= 6 and all(vals):
            by_size.setdefault(len(vals), set()).add(vals)
    yielded = 0
    sizes = sorted(by_size)
    for idx, size in enumerate(sizes):
        if yielded >= limit or time.monotonic() >= deadline:
            return
        pats = by_size[size]
        cap = -(-(limit - yielded) // (len(sizes) - idx))

        def options(_combo, pats=pats):
            for pat in pats:
                yield from set(permutations(pat))

        for item in _yield_records(
                _multi_records(poly, roots, eligible, size, options, deadline),
                deadline, cap):
            yield item
            yielded += 1


def _factor_pairs(poly, inner):
    """eligible 单项式的全部有序因子对 (A,B), A<B, A*B 为该单项式。"""
    eligible = sorted(set(poly) | set(inner))
    variables = sorted({ch for t in eligible for ch in t})
    pairs = []
    for term in eligible:
        exps = [term.count(v) for v in variables]
        total = 1
        for e in exps:
            total *= e + 1
        if total > 512:
            continue
        ranges = [range(e + 1) for e in exps]
        for fac in product(*ranges):
            a = ''.join(v * n for v, n in zip(variables, fac))
            b = ''.join(v * (e - n) for v, n, e in zip(variables, fac, exps))
            if a < b:
                pairs.append((a, b, term))
    return pairs


def _collect_factors(poly, outer, inner, ratios, deadline, limit):
    if limit <= 0 or time.monotonic() >= deadline:
        return
    support = set(poly) | set(outer) | set(inner)
    learned = None
    if ratios is not None:
        learned = {Fraction(r) for r in ratios if Fraction(r)}
        learned.update(Fraction(1) / r for r in list(learned))
        if not learned:
            return
    simple = {Fraction(1), Fraction(-1), Fraction(2), Fraction(-2),
              Fraction(1, 2), Fraction(-1, 2)}
    records = []
    for a, b, _term in _factor_pairs(poly, inner):
        if time.monotonic() >= deadline:
            return
        da = ''.join(sorted(a + a))
        db = ''.join(sorted(b + b))
        ca = poly.get(da, Fraction(0))
        cb = poly.get(db, Fraction(0))
        cross = poly.get(''.join(sorted(a + b)), Fraction(0))
        if cross == 0 and da not in poly and db not in poly:
            continue
        choices = learned if learned is not None else \
            (_pair_guesses(ca, cb, cross) | simple)
        for r in choices:
            score = _match_score(ca, cb, cross, r, 0)
            score += 2 if ca > 0 else (-3 if da not in support else -1)
            score += 2 if cb > 0 else (-3 if db not in support else -1)
            records.append((-score, a, b, r))
    yield from _yield_records(
        [(neg, (a, b), (Fraction(1), r)) for neg, a, b, r in records],
        deadline, limit)


def discover_factors(poly, outer, inner, *, deadline, limit=48):
    """因子根二项平方: 根不必是可见对角项的平方根, 可为任一
    目标/隐项单项式的因子; 隐藏对角只罚排序, 组合时由锥精确判定。"""
    yield from _collect_factors(poly, outer, inner, None, deadline, limit)


def transfer_factors(poly, outer, inner, ratios, *, deadline, limit=48):
    """仅用已核验比例及倒数在因子根上生成二项平方。"""
    yield from _collect_factors(poly, outer, inner, ratios or (), deadline, limit)


def discover(poly, outer, inner, *, deadline, limit=128):
    """冷发现二项平方比例及三、四项平方系数; 见 _collect/_multi_discover。
    小 limit 逐字保持旧行为 (二项优先占满), 大 limit 给多项平方留额。"""
    if limit <= 0:
        return
    reserve = 32 if limit >= 64 else 0
    count = 0
    for item in _collect(poly, outer, inner, None, deadline, limit - reserve):
        yield item
        count += 1
    if count < limit and time.monotonic() < deadline:
        yield from _multi_discover(poly, outer, inner, deadline, limit - count)


def transfer(poly, outer, inner, ratios, *, deadline, limit=128, patterns=()):
    """仅迁移已核验的二项比例/多项系数规范型, 目标系数只用于排序。"""
    if limit <= 0:
        return
    reserve = 32 if patterns and limit >= 64 else 0
    count = 0
    for item in _collect(poly, outer, inner, ratios or (), deadline, limit - reserve):
        yield item
        count += 1
    if patterns and count < limit and time.monotonic() < deadline:
        yield from _multi_transfer(poly, outer, inner, patterns, deadline,
                                   limit - count)
