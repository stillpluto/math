"""有界联合整数多项式见证合成（多变量 / 嵌套 Exists）。

处理连续 ``Exists`` 链在等式合取正文中的见证: 对存在变量联合求 witness
多项式 (只依赖当前参数), 使代入后每个等式原子成为多项式恒等式。

两条互补路线, 均为精确算术, 失败一律返回空列表回落原搜索 (不判否):

A. 仿射联合: 等式对存在变量仿射 (每个单项至多含一个存在因子) 时,
   把每个 witness 写成参数单项式基底的线性组合, 对系数未知量建一次
   精确线性系统 (自由变量轮换给出至多三个候选), 解后复核恒等式。
   基底取常数、参数变量与等式中出现的参数单项式 (含去掉存在因子后
   的余项), 因此可处理参数系数、不同次数的基底与常数构造。

B. 可分离幂匹配: 每个单项的存在部分仅为单个变量的纯幂时, 按
   (等式, 存在变量) 分组; 候选 witness 为从系数比导出标量与单项式
   根得到的单项/双项多项式, 用部分余项支撑剪枝与最后一个变量的
   精确余项索引回溯匹配。可处理不同次数、权重、符号与乘积单项式
   (如 a*b, 2*a*b), 但不处理存在变量之间的混合单项式。

所有规模上限均为独立有界常数, 不放宽调用方的节点/候选预算;
超限或形状不符即返回空列表。求出的一组 witness 只说明正文 (恒等
等式合取) 可证, 全称结论仍须调用方引入参数后逐点成立。
"""
from __future__ import annotations

import time
from fractions import Fraction

from .qformula import Atom, And
from .statement import add, checked, replace

MAX_EXIST_VARS = 4
MAX_EQUATIONS = 4
MAX_PARAMS = 6
MAX_BASIS_A = 10
MAX_BASIS_B = 12
MAX_UNKNOWNS_A = 32
MAX_TERMS = 64
MAX_ROWS_A = 256
MAX_SCALARS_PER_VAR = 12
MAX_CANDIDATES_PER_VAR = 40
MAX_B_STEPS = 4096
MAX_TUPLES = 3
MAX_COEFF_ABS = 10 ** 6
_MAX_ROOT_NUM = 10 ** 18


def _expired(deadline):
    return deadline is not None and time.monotonic() > deadline


def _mono_mul(a, b):
    return ''.join(sorted(a + b))


def _counts(mono_key):
    out = {}
    for ch in mono_key:
        out[ch] = out.get(ch, 0) + 1
    return out


def _root_of_quotient(pure, rest, d):
    """单项式 pure/rest 是否为 d 次幂: 返回根单项式, 否则 None。"""
    if d < 1:
        return None
    cp, cr = _counts(pure), _counts(rest)
    out = []
    for ch in sorted(set(cp) | set(cr)):
        diff = cp.get(ch, 0) - cr.get(ch, 0)
        if diff < 0 or diff % d:
            return None
        out.append(ch * (diff // d))
    return ''.join(out)


def _int_nth_root(n, d):
    if n < 0 or n > _MAX_ROOT_NUM:
        return None
    if d == 1 or n in (0, 1):
        return n
    lo, hi = 1, 1 << ((n.bit_length() + d - 1) // d)
    while lo <= hi:
        mid = (lo + hi) // 2
        p = mid ** d
        if p == n:
            return mid
        if p < n:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def _frac_nth_root(value, d):
    if d == 1:
        return value
    if value < 0:
        if d % 2 == 0:
            return None
        root = _frac_nth_root(-value, d)
        return -root if root is not None else None
    num = _int_nth_root(value.numerator, d)
    den = _int_nth_root(value.denominator, d)
    if num is None or den is None:
        return None
    return Fraction(num, den)


def _flatten_eqs(body):
    """正文须为等式原子的 And 合取 (或单个等式); 否则返回 None。"""
    eqs = []

    def walk(f):
        if isinstance(f, And):
            return walk(f.left) and walk(f.right)
        if isinstance(f, Atom) and f.op == '=' and f.modulus == 0:
            eqs.append(f.p)
            return True
        return False

    if not walk(body):
        return None
    return eqs


def _usable_tuple(tup, params, domain):
    if len(tup) == 0:
        return False
    pset = set(params)
    for w in tup:
        if not set(''.join(w)) <= pset:
            return False
        for v in w.values():
            if abs(v) > MAX_COEFF_ABS:
                return False
            if domain != 'real' and v.denominator != 1:
                return False
    return True


def _is_identity(eqs, exist_vars, tup):
    polys = [dict(p) for p in eqs]
    try:
        for var, w in zip(exist_vars, tup):
            polys = [replace(p, var, w) for p in polys]
    except (ValueError, TypeError, RecursionError):
        return False
    return all(not p for p in polys)


def _solve_parametric(rows, rhs, ncols):
    """精确高斯消元: 返回 (特解, 零空间基) 或 None (不一致)。"""
    aug = [list(r) + [rhs[i]] for i, r in enumerate(rows)]
    pivots = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(aug)) if aug[i][c]), None)
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        pv = aug[r][c]
        aug[r] = [x / pv for x in aug[r]]
        for i in range(len(aug)):
            if i != r and aug[i][c]:
                fac = aug[i][c]
                aug[i] = [a - fac * b for a, b in zip(aug[i], aug[r])]
        pivots.append(c)
        r += 1
        if r == len(aug):
            break
    for i in range(r, len(aug)):
        if aug[i][ncols]:
            return None
    particular = [Fraction(0)] * ncols
    for i, c in enumerate(pivots):
        particular[c] = aug[i][ncols]
    pivot_set = set(pivots)
    null_basis = []
    for f in range(ncols):
        if f in pivot_set:
            continue
        vec = [Fraction(0)] * ncols
        vec[f] = Fraction(1)
        for i, c in enumerate(pivots):
            vec[c] = -aug[i][f]
        null_basis.append(vec)
    return particular, null_basis


def _solver_affine(eqs, params, exist_vars, domain, deadline):
    """路线 A: 仿射等式的基底系数一次求解。"""
    eset = set(exist_vars)
    for p in eqs:
        for mono_key in p:
            if sum(1 for ch in mono_key if ch in eset) > 1:
                return []
    basis, seen = [], set()

    def add_basis(m):
        if m not in seen:
            seen.add(m)
            basis.append(m)

    add_basis('')
    for v in params:
        add_basis(v)
    rests = set()
    for p in eqs:
        for mono_key in p:
            # 剥离全部存在因子 (仿射时至多一个, 防残留占用基名额)。
            rests.add(''.join(ch for ch in mono_key if ch not in eset))
    for m in sorted(rests, key=lambda x: (len(x), x)):
        add_basis(m)
    if len(seen) > MAX_BASIS_A or len(basis) * len(exist_vars) > MAX_UNKNOWNS_A:
        return []
    ncols = len(basis) * len(exist_vars)
    row_map = {}
    for ei, p in enumerate(eqs):
        if _expired(deadline) or len(row_map) > MAX_ROWS_A:
            return []
        for mono_key, coeff in p.items():
            echars = [ch for ch in mono_key if ch in eset]
            if not echars:
                row = row_map.setdefault((ei, mono_key), [[Fraction(0)] * ncols, Fraction(0)])
                row[1] += coeff
            else:
                var = echars[0]
                idx = exist_vars.index(var)
                # 仿射至多一个存在因子; 仍全剥离以免残留变量进基底。
                rest = ''.join(ch for ch in mono_key if ch not in eset)
                for j, m in enumerate(basis):
                    out = _mono_mul(rest, m)
                    row = row_map.setdefault((ei, out), [[Fraction(0)] * ncols, Fraction(0)])
                    row[0][idx * len(basis) + j] += coeff
    rows = [v[0] for v in row_map.values()]
    rhs = [-v[1] for v in row_map.values()]
    # 纯常数行 (系数全零) 只由一致性决定, 保留以便消元判矛盾。
    got = _solve_parametric(rows, rhs, ncols) if rows else (
        [Fraction(0)] * ncols, [])
    if got is None or _expired(deadline):
        return []
    particular, null_basis = got
    variants = [particular]
    for vec in null_basis:
        if len(variants) >= MAX_TUPLES:
            break
        variants.append([a + b for a, b in zip(particular, vec)])
    out = []
    for sol in variants:
        tup = []
        for idx in range(len(exist_vars)):
            w = {}
            for j, m in enumerate(basis):
                v = sol[idx * len(basis) + j]
                if v:
                    w[m] = v
            tup.append(w)
        tup = tuple(tup)
        if _usable_tuple(tup, params, domain) and _is_identity(eqs, exist_vars, tup):
            if tup not in out:
                out.append(tup)
    return out


def _poly_key(p):
    return tuple(sorted(p.items()))


def _solver_separable(eqs, params, exist_vars, domain, deadline):
    """路线 B: 可分离纯幂分组 + 余项索引/支撑剪枝回溯。

    对 k <= MAX_EXIST_VARS 的任意链长用同一回溯 (步数上限
    MAX_B_STEPS 封顶); 双项候选仅在 k<=2 时生成以限制组合数。
    """
    eset = set(exist_vars)
    # 按 (等式, 存在变量) 分组: 纯参数部分与单变量组。
    pures = []
    groups = []  # groups[eq_idx][var_idx] = poly
    degrees = {v: set() for v in exist_vars}
    for p in eqs:
        pure, per_var = {}, [{} for _ in exist_vars]
        for mono_key, coeff in p.items():
            chars = {ch for ch in mono_key if ch in eset}
            if len(chars) > 1:
                return []
            if not chars:
                pure[mono_key] = pure.get(mono_key, Fraction(0)) + coeff
            else:
                var = next(iter(chars))
                per_var[exist_vars.index(var)][mono_key] = (
                    per_var[exist_vars.index(var)].get(mono_key, Fraction(0)) + coeff)
                degrees[var].add(mono_key.count(var))
        pures.append({k: v for k, v in pure.items() if v})
        groups.append(per_var)
    all_degrees = sorted({d for s in degrees.values() for d in s if d >= 1})
    if not all_degrees:
        return []

    basis, seen = [], set()

    def add_basis(m):
        if m is not None and m not in seen:
            seen.add(m)
            basis.append(m)

    add_basis('')
    for v in params:
        add_basis(v)
    rests, pure_monos = set(), set()
    for p in eqs:
        for mono_key in p:
            # 剥离全部存在幂因子: 高次项 (如 y^3) 只留参数余项,
            # 否则残留存在变量构成的单项式会占用候选名额。
            rests.add(''.join(ch for ch in mono_key if ch not in eset))
            if not {ch for ch in mono_key if ch in eset}:
                pure_monos.add(mono_key)
    for m in sorted(rests, key=lambda x: (len(x), x)):
        add_basis(m)
    for d in all_degrees:
        if _expired(deadline):
            return []
        for t in sorted(pure_monos):
            add_basis(_root_of_quotient(t, '', d))
        for r in sorted(rests):
            for t in sorted(pure_monos):
                add_basis(_root_of_quotient(t, r, d))
    if len(seen) > MAX_BASIS_B:
        return []

    scalars_per_var = []
    for idx, var in enumerate(exist_vars):
        scalars = {Fraction(1), Fraction(-1)}
        for ei in range(len(eqs)):
            for mono_key, tc in groups[ei][idx].items():
                d = mono_key.count(var)
                rest = ''.join(ch for ch in mono_key if ch not in eset)
                for t, pc in pures[ei].items():
                    if _root_of_quotient(t, rest, d) is None:
                        continue
                    root = _frac_nth_root(-pc / tc, d)
                    if root is not None and root:
                        scalars.add(root)
                        if d % 2 == 0:
                            scalars.add(-root)
        scalars_per_var.append(
            sorted(scalars, key=lambda s: (abs(s), s < 0))[:MAX_SCALARS_PER_VAR])

    def contrib(idx, w):
        var = exist_vars[idx]
        try:
            return tuple(replace(groups[ei][idx], var, w)
                         for ei in range(len(eqs)))
        except (ValueError, TypeError, RecursionError):
            return None

    def score(c):
        total = 0
        for ei in range(len(eqs)):
            total += len(set(c[ei]) & set(pures[ei]))
        return total

    def neg_penalty(w):
        # 自然/正域下优先非负系数候选 (仅排序启发, 不影响正确性)。
        if domain not in ('natural', 'positive'):
            return 0
        return sum(1 for v in w.values() if v < 0)

    allow_pairs = len(exist_vars) <= 2 and len(basis) <= 8
    candidates = []
    for idx in range(len(exist_vars)):
        if _expired(deadline):
            return []
        monos = []
        mono_seen = set()
        for s in scalars_per_var[idx]:
            for m in basis:
                w = {m: s}
                key = _poly_key(w)
                if key not in mono_seen:
                    mono_seen.add(key)
                    c = contrib(idx, w)
                    if c is not None:
                        monos.append((w, c))
        monos.sort(key=lambda wc: (-score(wc[1]), neg_penalty(wc[0]), _poly_key(wc[0])))
        monos = monos[:24]
        pairs = []
        if allow_pairs:
            seen_pair = set()
            for a in range(len(monos)):
                for b in range(a + 1, len(monos)):
                    wa, wb = monos[a][0], monos[b][0]
                    (ma, _), = wa.items()
                    (mb, _), = wb.items()
                    if ma == mb:
                        continue
                    w = dict(wa)
                    w.update(wb)
                    key = _poly_key(w)
                    if key in seen_pair:
                        continue
                    seen_pair.add(key)
                    c = contrib(idx, w)
                    if c is not None:
                        pairs.append((w, c))
            pairs.sort(key=lambda wc: (-score(wc[1]), neg_penalty(wc[0]),
                                       len(wc[0]), _poly_key(wc[0])))
            pairs = pairs[:16]
        ordered = [({}, contrib(idx, {}))] + monos + pairs
        dedup, final = set(), []
        for w, c in ordered:
            if c is None:
                continue
            key = _poly_key(w)
            if key not in dedup and len(final) < MAX_CANDIDATES_PER_VAR:
                dedup.add(key)
                final.append((w, c))
        candidates.append(final)

    k = len(exist_vars)
    # 后缀可用支撑: 第 i 个变量之后 (含最后一个) 全部候选能产生的单项式并集。
    suffix_supports = []
    for start in range(k):
        unions = []
        for ei in range(len(eqs)):
            sup = set()
            for t in range(start, k):
                for _, c in candidates[t]:
                    sup |= set(c[ei])
            unions.append(sup)
        suffix_supports.append(unions)

    last_index = {}
    for ci, (_, c) in enumerate(candidates[k - 1]):
        last_index.setdefault(tuple(_poly_key(x) for x in c), []).append(ci)

    solutions = []
    steps = [0]

    def negated(partial):
        return tuple({m: -v for m, v in part.items()} for part in partial)

    def rec(idx, partial):
        if len(solutions) >= MAX_TUPLES or steps[0] > MAX_B_STEPS or _expired(deadline):
            return
        if idx == k - 1:
            need = tuple(_poly_key(x) for x in negated(partial))
            for ci in last_index.get(need, ()):
                steps[0] += 1
                if steps[0] > MAX_B_STEPS:
                    return
                tup = tuple(w for w, _ in chosen) + (candidates[idx][ci][0],)
                if _usable_tuple(tup, params, domain) and _is_identity(eqs, exist_vars, tup):
                    if tup not in solutions:
                        solutions.append(tup)
                if len(solutions) >= MAX_TUPLES:
                    return
            return
        for w, c in candidates[idx]:
            steps[0] += 1
            if steps[0] > MAX_B_STEPS or _expired(deadline):
                return
            new_partial = tuple(add(partial[ei], c[ei]) for ei in range(len(eqs)))
            # 支撑剪枝: 余项中已出现的每个单项式必须能被其余变量抵消。
            if any(not set(new_partial[ei]) <= suffix_supports[idx + 1][ei]
                   for ei in range(len(eqs))):
                continue
            chosen.append((w, c))
            rec(idx + 1, new_partial)
            chosen.pop()
            if len(solutions) >= MAX_TUPLES:
                return

    chosen = []
    try:
        rec(0, tuple(pures))
    except RecursionError:
        return solutions
    return solutions


def joint_witnesses(params, exist_vars, body, domain, deadline=None):
    """返回至多 MAX_TUPLES 组联合 witness (与 exist_vars 对齐)。

    任一门控/规模条件不满足、求解失败或超时都返回 []，调用方回落原
    搜索; 本函数不构成对存在性或全称命题的任何否定结论。
    """
    try:
        params = tuple(params)
        exist_vars = tuple(exist_vars)
    except TypeError:
        return []
    if not (1 <= len(exist_vars) <= MAX_EXIST_VARS):
        return []
    if len(set(exist_vars)) != len(exist_vars) or len(params) > MAX_PARAMS:
        return []
    if not all(isinstance(v, str) and len(v) == 1 for v in params + exist_vars):
        return []
    if set(params) & set(exist_vars):
        return []
    eqs = _flatten_eqs(body)
    if eqs is None or not eqs or len(eqs) > MAX_EQUATIONS:
        return []
    if sum(len(p) for p in eqs) > MAX_TERMS:
        return []
    allowed = set(params) | set(exist_vars)
    for p in eqs:
        try:
            checked(p)
        except Exception:
            return []
        if not set(''.join(p)) <= allowed:
            return []
    if _expired(deadline):
        return []
    out = []
    for tup in _solver_affine(eqs, params, exist_vars, domain, deadline):
        if tup not in out and len(out) < MAX_TUPLES:
            out.append(tup)
    if len(out) < MAX_TUPLES and not _expired(deadline):
        for tup in _solver_separable(eqs, params, exist_vars, domain, deadline):
            if tup not in out and len(out) < MAX_TUPLES:
                out.append(tup)
    return out
