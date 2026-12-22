"""阶段14: 通用加权 AM-GM 辅助引理候选生成(冷发现与已核验权重迁移)。
仅 yield 候选(poly,node): 权重和1的outer正项减一个inner项, node为现有wamgm
单组无乘子零余项amount=1证书。不新增可信规则, 调用方须逐条独立replay; Fraction精确算术。
"""
import time
from fractions import Fraction
from itertools import combinations

from .proofengine import _rref_solve

_MAX_SIZE = 5


def _prep(outer, inner):
    variables = sorted({ch for m in (*outer, *inner) for ch in m})
    outer_u = list(dict.fromkeys(outer))
    inner_u = list(dict.fromkeys(inner))
    exps = {}
    for m in dict.fromkeys((*outer_u, *inner_u)):
        exps[m] = tuple(m.count(v) for v in variables)
    lookup = {}
    for m in outer_u:
        lookup.setdefault(exps[m], m)
    return variables, outer_u, inner_u, exps, lookup


def _candidate(monos, weights, target):
    poly = {}
    for mono_str, w in zip(monos, weights):
        poly[mono_str] = poly.get(mono_str, Fraction(0)) + w
    poly[target] = poly.get(target, Fraction(0)) - 1
    if not poly[target]:
        del poly[target]
    node = {'rule': 'wamgm', 'multiplier': None, 'remainder_poly': {},
            'groups': [{'monos': list(monos),
                        'weights': [str(w) for w in weights],
                        'target': target, 'amount': '1'}]}
    return poly, node


def discover(outer, inner, *, deadline, limit=128):
    """冷发现2..5项仿射独立正权凸组合: size外层、inner内层轮流防饿死;
    _rref_solve唯一解(basis非空即依赖), 坐标/次数区间与变动维数剪枝, 依赖支持集缓存。"""
    if limit <= 0:
        return
    _vars, outer_u, inner_u, exps, _lookup = _prep(outer, inner)
    seen, dependent, count = set(), set(), 0
    fexps = {m: tuple(Fraction(x) for x in exps[m]) for m in outer_u}
    one, solve, now = Fraction(1), _rref_solve, time.monotonic
    for size in range(2, _MAX_SIZE + 1):
        if size > len(outer_u):
            break
        for target in inner_u:
            texp, tdeg = exps[target], len(target)
            for combo in combinations(outer_u, size):
                if count >= limit or now() >= deadline:
                    return
                if combo in dependent:
                    continue
                degs = [len(m) for m in combo]
                if tdeg < min(degs) or tdeg > max(degs):
                    continue
                cols, varying, ok = list(zip(*(exps[m] for m in combo))), [], True
                for j, t in enumerate(texp):
                    lo, hi = min(cols[j]), max(cols[j])
                    if t < lo or t > hi:
                        ok = False
                        break
                    if lo != hi:
                        varying.append(j)
                if not ok or len(varying) < size - 1:
                    continue
                rows = [[one] * size] + [[fexps[m][j] for m in combo] for j in varying]
                rhs = [one] + [Fraction(texp[j]) for j in varying]
                solved = solve(rows, rhs, size)
                if solved is None:
                    continue
                weights, basis = solved
                if basis:
                    dependent.add(combo)
                    continue
                if any(w <= 0 for w in weights):
                    continue
                key = (target, combo, tuple(weights))
                if key in seen:
                    continue
                seen.add(key)
                count += 1
                yield _candidate(combo, weights, target)
                if count >= limit:
                    return


def _assignments(outer_u, exps, lookup, texp, rem_weights, w_last, deadline, state):
    """DFS分配前k-1项: 部分和超目标剪枝, 相邻等权重槽位序号递增去重;
    叶子仅指数反推末项并查表, 不求解线性方程。"""
    chosen, chosen_set = [], set()
    partial = [Fraction(0)] * len(texp)

    def rec(pos, start):
        if state['stop']:
            return
        state['nodes'] += 1
        if state['nodes'] % 64 == 0 and time.monotonic() >= deadline:
            state['stop'] = True
            return
        if pos == len(rem_weights):
            last_exp = []
            for t, p in zip(texp, partial):
                e = (Fraction(t) - p) / w_last
                if e.denominator != 1 or e < 0:
                    return
                last_exp.append(int(e))
            last = lookup.get(tuple(last_exp))
            if last is None or last in chosen_set:
                return
            yield tuple(sorted(zip((*chosen, last), (*rem_weights, w_last))))
            return
        w = rem_weights[pos]
        for idx in range(start, len(outer_u)):
            if state['stop']:
                return
            mono_str = outer_u[idx]
            if mono_str in chosen_set:
                continue
            exp = exps[mono_str]
            if any(partial[j] + w * exp[j] > texp[j] for j in range(len(texp))):
                continue
            chosen.append(mono_str)
            chosen_set.add(mono_str)
            for j in range(len(texp)):
                partial[j] += w * exp[j]
            nxt = idx + 1 if pos + 1 < len(rem_weights) and rem_weights[pos + 1] == w else 0
            yield from rec(pos + 1, nxt)
            for j in range(len(texp)):
                partial[j] -= w * exp[j]
            chosen.pop()
            chosen_set.discard(mono_str)

    yield from rec(0, 0)


def transfer(outer, inner, signatures, *, deadline, limit=128):
    """迁移: 仅用已核验权重(排列去重), 分配前k-1项后指数反推末项查表;
    换变量/变指数/乘公共单项式由新指数恒等式自动涵盖。按签名长、目标轮流, 输出去重。"""
    if limit <= 0:
        return
    _vars, outer_u, inner_u, exps, lookup = _prep(outer, inner)
    if not outer_u or not inner_u:
        return
    unique = set()
    for sig in signatures:
        if time.monotonic() >= deadline:
            return
        try:
            weights = tuple(Fraction(w) for w in sig)
        except (TypeError, ValueError, ZeroDivisionError):
            continue
        if not 2 <= len(weights) <= len(outer_u):
            continue
        if any(w <= 0 for w in weights) or sum(weights) != 1:
            continue
        unique.add(tuple(sorted(weights)))
    sigs = sorted(unique, key=lambda s: (len(s), s))
    seen, count = set(), 0
    for size in sorted({len(s) for s in sigs}):
        for target in inner_u:
            texp = exps[target]
            for weights in (s for s in sigs if len(s) == size):
                # 固定最小权重为待反推项。其余槽位已遍历所有合法分配。
                w_last = weights[0]
                if count >= limit or time.monotonic() >= deadline:
                    return
                rem = weights[:0:-1]
                state = {'stop': False, 'nodes': 0}
                for pairs in _assignments(outer_u, exps, lookup, texp,
                                           rem, w_last, deadline, state):
                    if count >= limit or time.monotonic() >= deadline:
                        return
                    key = (target, pairs)
                    if key in seen:
                        continue
                    seen.add(key)
                    count += 1
                    yield _candidate([m for m, _w in pairs],
                                     [w for _m, w in pairs], target)
                    if count >= limit:
                        return
