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
from itertools import combinations
from math import isqrt

from .statement import mul_unchecked

__all__ = ["discover", "transfer"]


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
    terms = set(inner)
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


def discover(poly, outer, inner, *, deadline, limit=128):
    """冷发现有理数 ``r``: 交叉项 ``c`` 给 ``c/2`` (以候选首项系数 1
    为尺度) 及以可见对角项为尺度的 ``c/(2*dA)``、``2*dB/c``;
    对角比 ``dB/dA`` 与单对角项的完全平方根给出 ``|r|`` 的两个符号。
    共享对角或隐藏对角/交叉项只影响匹配排序, 不作过滤。"""
    yield from _collect(poly, outer, inner, None, deadline, limit)


def transfer(poly, outer, inner, ratios, *, deadline, limit=128):
    """仅迁移已核验的比例及倒数，目标的系数只用于排序。"""
    yield from _collect(poly, outer, inner, ratios or (), deadline, limit)
