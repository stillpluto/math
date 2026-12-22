"""residue_obstruction 的有界搜索：返回单个 JSON 证明节点或 None。

不按题目/变量名/常数分派：只枚举通用有界常数偏移、通用因子对与
二次型 U^2+c*V^2（c=1 或 2）分解，候选必须通过 qshift 独立核验后
才返回。直接整除允许变量因子 A 与常数复合模数的子因子；正性允许
引用/域证据与正定二次型的 SOS 分解（见 qshift）。
"""
from __future__ import annotations

import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd, isfinite, isqrt

from .statement import add, checked, mono, mul, power, scale
from .qformula import Atom, FalseF, Predicate, atom, poly_to_json, poly_vars
from .qshift import (_basis_text, _find_coprime_evidence, _find_mod_evidence,
                     _find_positive_evidence, _is_int_poly, formula_vars)
from . import qshift as _verifier

_MAX_SHIFT = 12
_MAX_FACTOR_CALLS = 100
_MAX_SUM_CALLS = 120
_MAX_FACTOR_CANDIDATES = 700
_MAX_ENUM_VARS = 6


class _Budget(Exception):
    pass


class _Deadline(_Budget):
    pass


def _key(p):
    return tuple(sorted((k, Fraction(v)) for k, v in p.items() if v))


def _norm(poly):
    if isinstance(poly, Atom):
        return dict(poly.p)
    if not isinstance(poly, dict):
        raise ValueError('多项式应为 dict')
    out = {}
    for k, v in poly.items():
        if not isinstance(k, str):
            raise ValueError('单项式应为字符串')
        fv = Fraction(v) if not isinstance(v, Fraction) else v
        if fv:
            out[k] = fv
    return checked(out)


def _clean(p):
    return {k: v for k, v in p.items() if v}


def _lead(p):
    return max(p.items(), key=lambda kv: (len(kv[0]), kv[0]))


def _divides_mono(a, b):
    ca, cb = Counter(a), Counter(b)
    return all(cb[c] >= n for c, n in ca.items())


def _divide(P, A):
    """单除式多项式除法；整除时返回商，否则 None（总次数-字典序）。"""
    if not A:
        return None
    rem = dict(P)
    quo = {}
    lm, lc = _lead(A)
    for _ in range(1000):
        if not rem:
            return quo
        rm, rc = _lead(rem)
        if not _divides_mono(lm, rm):
            return None
        qm = ''.join(sorted((Counter(rm) - Counter(lm)).elements()))
        qc = rc / lc
        quo = add(quo, {qm: qc} if qm else {'': qc})
        sub = scale(mul({qm: qc} if qm else {'': qc}, A), -1)
        rem = _clean(add(rem, sub))
    return None


# 约数/根枚举的严格上限：超上限只给平凡约数或放弃根，绝不按数值大小循环。
_MAX_DIVISOR_N = 10 ** 10
_MAX_ROOT_BITS = 2048


def _divisors(n):
    n = abs(int(n))
    if n == 0:
        return []
    if n > _MAX_DIVISOR_N:
        return [1, n]
    out = []
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            out.append(d)
            if d * d != n:
                out.append(n // d)
    return sorted(out)


def _int_nth_root(a, n):
    a = abs(int(a))
    if a < 2:
        return a
    if a.bit_length() > _MAX_ROOT_BITS:
        return None
    lo, hi = 1, 1 << ((a.bit_length() + n - 1) // n + 1)
    while lo <= hi:
        mid = (lo + hi) // 2
        v = mid ** n
        if v == a:
            return mid
        if v < a:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def _mono_root(m, n):
    cnt = Counter(m)
    if any(v % n for v in cnt.values()):
        return None
    return ''.join(ch * (cnt[ch] // n) for ch in sorted(cnt))


def _mono_of(chars):
    return ''.join(sorted(chars))


def _vars_of(p):
    out = []
    for v in poly_vars(p):
        if v not in out:
            out.append(v)
    return out


def _mono_pool(poly):
    pool = []

    def push(m):
        if m not in pool:
            pool.append(m)

    for m in sorted(poly):
        for n in (2, 3, 4):
            r = _mono_root(m, n)
            if r is not None:
                push(r)
    for v in _vars_of(poly):
        push(v)
    for m in sorted(poly):
        push(m)
    vs = _vars_of(poly)
    for a, b in combinations(vs, 2):
        push(_mono_of(a + b))
    push('')
    return pool[:12]


def _coeff_options(poly):
    vals = [1, -1]
    mags = set()
    for v in poly.values():
        if v.denominator == 1:
            for d in _divisors(int(v)):
                mags.add(d)
    for d in sorted(mags):
        if d not in (1,):
            vals += [d, -d]
    for d in (2, 3):
        if d not in vals:
            vals += [d, -d]
    return vals[:8]


def _const_divisor_pairs(k):
    if k == 0:
        return []
    out = []
    for d in _divisors(k):
        q = k // d
        out.append(({'': Fraction(d)}, {'': Fraction(q)}))
        out.append(({'': Fraction(-d)}, {'': Fraction(-q)}))
    return out


def _pattern_factors(poly):
    """幂差/奇幂和/Sophie Germain 的显式因子（仍逐个整除验证）。"""
    out = []

    def push(A):
        A = _clean(A)
        if A and _key(A) not in [_key(x) for x in out] \
                and set(A) == set(A):  # 非空
            if not (set(A) == {''}):
                out.append(A)

    if len(poly) != 2:
        return out
    terms = list(poly.items())
    # Sophie Germain: S^4 + 4*T^4
    for (m1, c1), (m2, c2) in (terms, terms[::-1]):
        if c1 > 0 and c2 > 0 and c1.denominator == 1 and c2.denominator == 1:
            r1 = _int_nth_root(int(c1), 4)
            r2 = _int_nth_root(int(c2) // 4, 4) if int(c2) % 4 == 0 else None
            if r1 is not None and r2 is not None:
                sm, tm = _mono_root(m1, 4), _mono_root(m2, 4)
                if sm is not None and tm is not None:
                    S, T = {sm: Fraction(r1)} if sm else {'': Fraction(r1)}, \
                        {tm: Fraction(r2)} if tm else {'': Fraction(r2)}
                    push(add(add(power(S, 2), scale(mul(S, T), 2)), scale(power(T, 2), 2)))
                    push(add(add(power(S, 2), scale(mul(S, T), -2)), scale(power(T, 2), 2)))
    for n in (2, 3, 4):
        roots = []
        ok = True
        for m, c in terms:
            rm = _mono_root(m, n)
            if rm is None or c.denominator != 1:
                ok = False
                break
            ra = _int_nth_root(int(c), n)
            if ra is None:
                ok = False
                break
            roots.append(({rm: Fraction(ra)} if rm else {'': Fraction(ra)},
                          {rm: Fraction(-ra)} if rm else {'': Fraction(-ra)}))
        if not ok:
            continue
        for S in roots[0]:
            for T in roots[1]:
                for eps in (1, -1):
                    if add(power(S, n), power(T, n), eps) == poly:
                        if eps == -1:
                            push(add(S, T, -1))
                        elif n % 2 == 1:
                            push(add(S, T))
    return out


_FACTOR_CACHE = {}
_SUM_CACHE = {}
_FORM_CACHE = {}


def factor_pairs(poly, *, deadline=None):
    """生成若干 (A,B) 使 A*B=poly（全部为多项式 dict）。

    覆盖：常数因子对、提取公因式（内容/公有单项式）、子式候选整除、
    2/3/4 次幂差与奇次幂和、Sophie Germain 四次和。每个返回对都经过
    精确乘法复核；平凡对 (1,poly) 放在末尾。
    """
    try:
        poly = _norm(poly)
    except Exception:
        return []
    if not poly:
        return []
    cache_key = _key(poly)
    if cache_key in _FACTOR_CACHE:
        return [(dict(a), dict(b)) for a, b in _FACTOR_CACHE[cache_key]]

    pairs, seen = [], set()

    def emit(A, B):
        A, B = _clean(dict(A)), _clean(dict(B))
        if mul(A, B) != poly:
            return
        k = (_key(A), _key(B))
        if k not in seen:
            seen.add(k)
            pairs.append((A, B))

    int_ok = _is_int_poly(poly)
    if set(poly) == {''} and int_ok:
        for A, B in _const_divisor_pairs(int(poly[''])):
            emit(A, B)

    lead_mono, lead_coeff = _lead(poly)
    candidates = []

    _push_tick = [0]

    def push_candidate(A):
        # 候选生成是最贵枚举段：周期性检查 deadline，避免单次因子分解远超预算
        _push_tick[0] += 1
        if deadline is not None and _push_tick[0] % 64 == 0 \
                and time.monotonic() >= deadline:
            raise _Deadline()
        A = _clean(dict(A))
        if not A or len(candidates) >= _MAX_FACTOR_CANDIDATES:
            return
        if set(A) == {''}:
            return
        lm, lc = _lead(A)
        if not _divides_mono(lm, lead_mono):
            return
        if lc.denominator != 1 or lead_coeff.denominator != 1 \
                or (lead_coeff / lc).denominator != 1:
            # 允许商为有理数时仍可整除（外部分解面），但优先整数因子
            if lc == 0:
                return
        if _key(A) not in {_key(c) for c in candidates}:
            candidates.append(A)

    for A in _pattern_factors(poly):
        push_candidate(A)

    # 提取公因式：公有单项式与内容
    if poly:
        common = None
        for m in poly:
            cnt = Counter(m)
            if common is None:
                common = dict(cnt)
            else:
                for ch in list(common):
                    common[ch] = min(common[ch], cnt.get(ch, 0))
                    if common[ch] == 0:
                        del common[ch]
        mono_part = ''.join(ch * n for ch, n in sorted((common or {}).items()))
        content = 0
        if int_ok:
            for v in poly.values():
                content = gcd(content, abs(int(v)))
        if mono_part or (content and content != 1):
            M = {}
            if mono_part:
                M[mono_part] = Fraction(content if content else 1)
            if content and content != 1 and not mono_part:
                M = {'': Fraction(content)}
            push_candidate(M)
            push_candidate(scale(M, -1))

    terms = list(poly.items())
    if len(terms) <= 7:
        subsets = []
        for r in range(1, len(terms) + 1):
            subsets.extend(combinations(terms, r))
    else:
        subsets = []
        for r in (1, 2, 3, len(terms)):
            subsets.extend(combinations(terms, r))
    for sub in subsets:
        push_candidate(dict(sub))

    pool = _mono_pool(poly)
    opts = _coeff_options(poly)
    for m in pool:
        if m:
            for c in opts[:4]:
                push_candidate({m: Fraction(c)})
    for m1, m2 in combinations(pool, 2):
        for c1 in opts[:4]:
            for c2 in opts[:4]:
                A = {}
                if c1:
                    A[m1] = Fraction(c1)
                if c2:
                    A[m2] = Fraction(c2)
                push_candidate(A)
    # 三项式候选（系数 +-1），首项可整除性已在 push_candidate 中过滤
    if len(pool) <= 9:
        for trip in combinations(pool, 3):
            for signs in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)):
                push_candidate({m: Fraction(s) for m, s in zip(trip, signs) if s})
    # 单变量二次候选
    vs = _vars_of(poly)
    if len(vs) == 1:
        v = vs[0]
        lead_deg = max(len(m) for m in poly)
        if lead_deg >= 2:
            a_opts = [d for d in _divisors(int(lead_coeff))] if lead_coeff.denominator == 1 else [1]
            const_coeff = poly.get('', Fraction(0))
            c_opts = [d for d in _divisors(int(const_coeff))] if const_coeff.denominator == 1 and const_coeff else [0, 1, -1]
            for a in a_opts[:6]:
                for c0 in c_opts[:6]:
                    for c in (c0, -c0):
                        for b in range(-8, 9):
                            push_candidate({v * 2: Fraction(a),
                                            v: Fraction(b), '': Fraction(c)})

    for A in candidates:
        if deadline is not None and time.monotonic() >= deadline:
            raise _Deadline()
        B = _divide(poly, A)
        if B:
            emit(A, B)
            emit(B, A)

    # 内容常数因子对（非平凡）
    if int_ok and set(poly) != {''}:
        content = 0
        for v in poly.values():
            content = gcd(content, abs(int(v)))
        for d in _divisors(content):
            if d == 1:
                continue
            emit({'': Fraction(d)}, scale(poly, Fraction(1, d)))
            emit({'': Fraction(-d)}, scale(poly, Fraction(-1, d)))

    emit({'': Fraction(1)}, poly)
    emit(poly, {'': Fraction(1)})
    emit({'': Fraction(-1)}, scale(poly, -1))
    result = pairs[:64]
    if len(_FACTOR_CACHE) > 500:
        _FACTOR_CACHE.clear()
    _FACTOR_CACHE[cache_key] = [(dict(a), dict(b)) for a, b in result]
    return result


def _sqrt_coeff_candidate(c):
    if c < 0 or c.denominator != 1:
        return None
    r = _int_nth_root(int(c), 2)
    return r


def _square_root_poly(R, *, deadline=None):
    """分阶段惰性尝试多项式平方根，找到即返回（常见情形先命中）。"""
    if not R:
        return {}
    if set(R) == {''}:
        r = _sqrt_coeff_candidate(R[''])
        return {'': Fraction(r)} if r is not None else None
    if max(len(m) for m in R) % 2:
        # 平方多项式总次数必为偶数
        return None
    pool = _mono_pool(R)
    seen = set()
    tick = [0]

    def test(P):
        tick[0] += 1
        if deadline is not None and tick[0] % 32 == 0 \
                and time.monotonic() >= deadline:
            raise _Deadline()
        P = _clean(P)
        if not P:
            return None
        k = _key(P)
        if k in seen:
            return None
        seen.add(k)
        return P if power(P, 2) == R else None

    for m in sorted(R):
        rm = _mono_root(m, 2)
        rc = _sqrt_coeff_candidate(R[m]) if R[m] > 0 else None
        if rm is not None and rc is not None:
            got = test({rm: Fraction(rc)} if rm else {'': Fraction(rc)})
            if got is not None:
                return got
    for m in pool:
        for sgn in (1, -1):
            got = test({m: Fraction(sgn)} if m else {'': Fraction(sgn)})
            if got is not None:
                return got
    for m1, m2 in combinations(pool, 2):
        for s in (1, -1):
            got = test({m1: Fraction(1), m2: Fraction(s)})
            if got is not None:
                return got
    root_terms = []
    for m, c in R.items():
        rm = _mono_root(m, 2)
        rc = _sqrt_coeff_candidate(c) if c > 0 else None
        if rm is not None and rc is not None:
            root_terms.append((rm, Fraction(rc)))
    if 0 < len(root_terms) <= 6:
        for r in range(1, len(root_terms) + 1):
            for sub in combinations(root_terms, r):
                for sgn in (1, -1):
                    got = test({m: sgn * c for m, c in sub})
                    if got is not None:
                        return got
    if len(pool) <= 8:
        for trip in combinations(pool, 3):
            for signs in ((1, 1, 1), (1, 1, -1), (1, -1, -1)):
                got = test({m: Fraction(s) for m, s in zip(trip, signs)})
                if got is not None:
                    return got
    return None


def _sum_square_bases(poly):
    bases, seen = [], set()

    max_deg = max((len(m) for m in poly), default=0) // 2

    def push(P):
        P = _clean(dict(P))
        if P and max(len(m) for m in P) > max_deg:
            return
        k = _key(P)
        if k not in seen and len(bases) < 90:
            seen.add(k)
            bases.append(P)

    push({})
    for c in (1, 2, 3):
        push({'': Fraction(c)})
    pool = []
    for m in sorted(poly):
        rm = _mono_root(m, 2)
        rc = _sqrt_coeff_candidate(poly[m]) if poly[m] > 0 else None
        if rm is not None and rc is not None:
            push({rm: Fraction(rc)} if rm else {'': Fraction(rc)})
            pool.append(rm)
    for v in _vars_of(poly):
        push(mono(v))
        pool.append(v)
    for m in _mono_pool(poly):
        if m and m not in pool:
            pool.append(m)
    pool = pool[:10]
    for m in pool:
        push({m: Fraction(1)})
    for m1, m2 in combinations(pool, 2):
        for c1, c2 in ((1, 1), (1, -1), (2, 1), (1, 2), (2, -1), (1, -2)):
            P = {m1: Fraction(c1), m2: Fraction(c2)}
            push(P)
    for m1 in pool:
        for c in (1, 2):
            for off in (1, -1, 2, -2):
                push({m1: Fraction(c), '': Fraction(off)})
    if len(pool) <= 7:
        for trip in combinations(pool, 3):
            push({m: Fraction(1) for m in trip})
    return bases


def _sum_squares(poly, *, deadline=None):
    if not poly or max(len(m) for m in poly) % 2:
        return []
    key = _key(poly)
    if key in _SUM_CACHE:
        return [tuple(dict(x) for x in pr) for pr in _SUM_CACHE[key]]
    out, seen = [], set()
    for U in _sum_square_bases(poly):
        if deadline is not None and time.monotonic() >= deadline:
            raise _Deadline()
        R = _clean(add(poly, power(U, 2), -1))
        V = _square_root_poly(R, deadline=deadline)
        if V is None:
            continue
        pair = tuple(sorted((U, V), key=_key))
        k = (_key(pair[0]), _key(pair[1]))
        if k not in seen:
            seen.add(k)
            out.append(pair)
        if len(out) >= 12:
            break
    if len(_SUM_CACHE) > 500:
        _SUM_CACHE.clear()
    _SUM_CACHE[key] = [(dict(a), dict(b)) for a, b in out]
    return out


def _form_squares(poly, second_coeff=1, *, deadline=None):
    """分解 poly = U^2 + second_coeff*V^2（保留 (U,V) 定向并去重）。"""
    if second_coeff == 1:
        return _sum_squares(poly, deadline=deadline)
    if not poly or max(len(m) for m in poly) % 2:
        return []
    key = (second_coeff, _key(poly))
    if key in _FORM_CACHE:
        return [tuple(dict(x) for x in pr) for pr in _FORM_CACHE[key]]
    out, seen = [], set()
    for U in _sum_square_bases(poly):
        if deadline is not None and time.monotonic() >= deadline:
            raise _Deadline()
        R = _clean(add(poly, power(U, 2), -1))
        scaled = scale(R, Fraction(1, second_coeff)) if R else {}
        V = _square_root_poly(scaled, deadline=deadline)
        if V is None:
            continue
        # 系数 2 的一侧不可交换：保留 (U,V) 定向，不排序
        k = (_key(U), _key(V))
        if k not in seen:
            seen.add(k)
            out.append((dict(U), dict(V)))
        if len(out) >= 12:
            break
    if len(_FORM_CACHE) > 500:
        _FORM_CACHE.clear()
    _FORM_CACHE[key] = [(dict(a), dict(b)) for a, b in out]
    return out


def _rep_masks(D):
    terms = list(D.items())
    n = len(terms)
    sign_mask = 0
    for i, (_, c) in enumerate(terms):
        if c > 0:
            sign_mask |= 1 << i
    if n <= 7:
        masks = list(range(1 << n))
        masks.sort(key=lambda m: (bin(m ^ sign_mask).count('1'), m))
        return masks
    masks = {sign_mask}
    for i in range(n):
        masks.add(sign_mask ^ (1 << i))
    for i, j in combinations(range(n), 2):
        masks.add(sign_mask ^ (1 << i) ^ (1 << j))
    return sorted(masks, key=lambda m: (bin(m ^ sign_mask).count('1'), m))


def propose(gamma, goal, domain, *, deadline=None):
    """搜索一条 residue_obstruction 节点；找不到返回 None（有界）。

    deadline 为绝对单调时钟时刻（time.monotonic() 基准），仅关键词传入；
    到期后尽快退出并返回 None。None 表示不设截止（沿用计数预算）。
    """
    try:
        return _propose(gamma, goal, domain, deadline=deadline)
    except _Budget:
        return None
    except Exception:
        return None


def _propose(gamma, goal, domain, deadline=None):
    if deadline is not None and (isinstance(deadline, bool)
                                  or not isinstance(deadline, (int, float))
                                  or not isfinite(deadline)):
        return None

    def _check_deadline():
        if deadline is not None and time.monotonic() >= deadline:
            raise _Deadline()

    try:
        _check_deadline()
    except _Deadline:
        return None
    if domain not in ('integer', 'natural', 'positive'):
        return None
    if not isinstance(gamma, (tuple, list)):
        return None
    gamma = tuple(gamma)
    assumed = False
    eff = list(gamma)
    if isinstance(goal, FalseF):
        pass
    elif isinstance(goal, Atom) and goal.op == '!=' and goal.modulus == 0:
        eff.append(atom(goal.p, '=', 0))
        assumed = True
    else:
        return None
    eff = tuple(eff)
    if len(eff) > 32:
        return None
    params = set()
    for f in list(eff) + [goal]:
        params.update(formula_vars(f))
    if len(params) > _MAX_ENUM_VARS + 2:
        return None

    counters = {'factor': 0, 'factor_max': _MAX_FACTOR_CALLS, 'sum': 0,
                'factor2': 0, 'factor2_max': 0}
    _ev_cache = {'pos': {}, 'mod': {}, 'cop': {}}

    def _pos_ev(A):
        k = _key(A)
        c = _ev_cache['pos']
        if k not in c:
            c[k] = _find_positive_evidence(A, eff, domain)
        return c[k]

    def _mod_ev(A, second_coeff):
        k = (second_coeff, _key(A))
        c = _ev_cache['mod']
        if k not in c:
            c[k] = _find_mod_evidence(A, eff, second_coeff)
        return c[k]

    def _cop_ev(U, V):
        k = (_key(U), _key(V))
        c = _ev_cache['cop']
        if k not in c:
            c[k] = _find_coprime_evidence(U, V, eff)
        return c[k]

    def factor_cached(p):
        _check_deadline()
        if _key(p) not in _FACTOR_CACHE:
            counters['factor'] += 1
            if counters['factor'] > counters['factor_max']:
                raise _Budget()
        return factor_pairs(p, deadline=deadline)

    def factor_for(p, second_coeff):
        """系数 2 尝试单独小预算，不挤占系数 1 的原有因子预算。"""
        if second_coeff == 1:
            return factor_cached(p)
        _check_deadline()
        if _key(p) not in _FACTOR_CACHE:
            counters['factor2'] += 1
            if counters['factor2'] > counters.get('factor2_max', 0):
                raise _Budget()
        return factor_pairs(p, deadline=deadline)

    def sum_cached(p, second_coeff=1):
        _check_deadline()
        cache = _SUM_CACHE if second_coeff == 1 else _FORM_CACHE
        ckey = _key(p) if second_coeff == 1 else (second_coeff, _key(p))
        if ckey not in cache:
            counters['sum'] += 1
            if counters['sum'] > _MAX_SUM_CALLS:
                raise _Budget()
        return _form_squares(p, second_coeff, deadline=deadline)

    def build(kind, source, A, B, U, V, left=None, right=None, shift=None,
              product_side=None, second_coeff=1, divisor=None, divisor_quotient=None):
        _check_deadline()
        if not (_is_int_poly(A) and _is_int_poly(U) and _is_int_poly(V)):
            return None
        if B is not None and not (_is_int_poly(B) and B):
            return None
        varset = set()
        for p in (A, U, V) + ((B,) if B is not None else ()):
            varset.update(poly_vars(p))
        if not varset <= params or not A:
            return None
        pos = _pos_ev(A)
        if pos is None:
            return None
        mod_ev = _mod_ev(A, second_coeff)
        if mod_ev is None:
            return None
        cop = _cop_ev(U, V)
        if cop is None:
            return None
        node = {
            'rule': 'residue_obstruction',
            'kind': kind,
            'source': source,
            'assumed_goal': assumed,
            'basis': _basis_text(kind, source, assumed, A, B, U, V, pos, mod_ev, cop,
                                 left=left, right=right, shift=shift,
                                 product_side=product_side, second_coeff=second_coeff,
                                 divisor=divisor, divisor_quotient=divisor_quotient),
            'factor_a': poly_to_json(A),
            'square_u': poly_to_json(U),
            'square_v': poly_to_json(V),
            'positive': pos,
            'coprime': cop,
        }
        if second_coeff == 2:
            node['second_coeff'] = '2'
            node['mod8'] = mod_ev
        else:
            node['mod4'] = mod_ev
        if divisor_quotient is not None and kind == 'dvd':
            node['divisor_quotient'] = poly_to_json(divisor_quotient)
        if B is not None:
            node['factor_b'] = poly_to_json(B)
        if kind == 'shift':
            node['left'] = poly_to_json(left)
            node['right'] = poly_to_json(right)
            node['shift'] = str(shift)
            node['product_side'] = product_side
        try:
            if _verifier.verify(node, gamma, domain, goal) is True:
                return node
        except Exception:
            return None
        return None

    # 1) 直接给定整除：常数模数原子（允许复合模数的子因子），或
    #    Predicate('divides', D, S)（D 为变量因子时允许其多项式子因子）。
    for i, g in enumerate(eff):
        if isinstance(g, Atom) and g.op == '|' and g.modulus > 0 \
                and _is_int_poly(g.p):
            divs = _divisors(g.modulus)
            for second_coeff, ok in ((1, lambda d: d % 4 == 3),
                                     (2, lambda d: d % 8 in (5, 7))):
                cands = [d for d in divs if ok(d)]
                if not cands:
                    continue
                ordered = ([g.modulus] if g.modulus in cands else []) + \
                    [d for d in cands if d != g.modulus]
                decomps = sum_cached(g.p, second_coeff)
                for d in ordered:
                    A = {'': Fraction(d)}
                    div_poly = None
                    div_quo = None
                    if d != g.modulus:
                        div_poly = {'': Fraction(g.modulus)}
                        div_quo = {'': Fraction(g.modulus // d)}
                    for U, V in decomps:
                        node = build('dvd_const', i, A, None, U, V,
                                     second_coeff=second_coeff, divisor=div_poly,
                                     divisor_quotient=div_quo)
                        if node is not None:
                            return node
        elif isinstance(g, Predicate) and g.name == 'divides' and len(g.polys) == 2:
            A_src, S = g.polys
            if not (_is_int_poly(A_src) and _is_int_poly(S)) or not S:
                continue
            cand_list = [(dict(A_src), None)]
            try:
                sub_pairs = factor_cached(A_src)
            except _Budget:
                sub_pairs = []
            seen_cand = {_key(A_src)}
            for A2, Q in sub_pairs:
                k2 = _key(A2)
                if k2 in seen_cand or _const_is_unit(A2):
                    continue
                seen_cand.add(k2)
                cand_list.append((dict(A2), dict(Q)))
            for second_coeff in (1, 2):
                decomps = None
                for A2, Q in cand_list:
                    if _pos_ev(A2) is None or _mod_ev(A2, second_coeff) is None:
                        continue
                    if decomps is None:
                        decomps = sum_cached(S, second_coeff)
                    for U, V in decomps:
                        node = build('dvd', i, A2, None, U, V,
                                     second_coeff=second_coeff,
                                     divisor=A_src if Q is not None else None,
                                     divisor_quotient=Q)
                        if node is not None:
                            return node

    eq_sources = [(i, g.p) for i, g in enumerate(eff)
                  if isinstance(g, Atom) and g.op == '=' and g.p and _is_int_poly(g.p)]

    # 0) 廉价预扫：仅 shift=0 的精确二次型匹配（掩码距符号拆分 <=2、简单底、
    #    双系数双定向，系数 2 优先），最多 3 次新因子分解（已分解多项式走全局
    #    缓存）；命中即返回，避免短预算下被系数 1 全量阶段的昂贵因子分解挡住
    #    （如 x^2+2y^2=15z^2 的 (x,y) 系数 2 精确匹配）。
    _cheap_left = [3]
    try:
        for i, D in eq_sources:
            terms = list(D.items())
            sign_mask = 0
            for j, (_, c) in enumerate(terms):
                if c > 0:
                    sign_mask |= 1 << j
            for mask in _rep_masks(D):
                if bin(mask ^ sign_mask).count('1') > 2:
                    break
                _check_deadline()
                P = {m: c for j, (m, c) in enumerate(terms) if mask >> j & 1}
                Q = _clean(add(P, D, -1))
                for sum_side, prod_side, side in ((Q, P, 'left'), (P, Q, 'right')):
                    bases, bseen = [], set()

                    def push_simple(Bp):
                        Bp = _clean(dict(Bp))
                        k = _key(Bp)
                        if k not in bseen and len(bases) < 10:
                            bseen.add(k)
                            bases.append(Bp)

                    push_simple({})
                    push_simple({'': Fraction(1)})
                    for m in sorted(sum_side):
                        rm = _mono_root(m, 2)
                        if rm is not None:
                            push_simple({rm: Fraction(1)} if rm else {'': Fraction(1)})
                        push_simple({m: Fraction(1)})
                    for v in _vars_of(sum_side):
                        push_simple(mono(v))
                    for U, V in combinations_with_replacement(bases, 2):
                        _check_deadline()
                        if _cop_ev(U, V) is None:
                            continue
                        orientations = [(U, V, 2)]
                        if _key(U) != _key(V):
                            orientations.append((V, U, 2))
                        orientations.append((U, V, 1))
                        for UU, VV, second_coeff in orientations:
                            S = add(power(UU, 2), scale(power(VV, 2), second_coeff))
                            if _clean(add(S, sum_side, -1)):
                                continue
                            if not prod_side:
                                continue
                            if _key(prod_side) not in _FACTOR_CACHE:
                                if _cheap_left[0] <= 0:
                                    continue
                                _cheap_left[0] -= 1
                            for A, B in factor_pairs(prod_side, deadline=deadline):
                                if _const_is_unit(A):
                                    continue
                                node = build('shift', i, A, B, UU, VV, left=P, right=Q,
                                             shift=0, product_side=side,
                                             second_coeff=second_coeff)
                                if node is not None:
                                    return node
    except _Deadline:
        raise
    except _Budget:
        pass

    for phase in (1, 2):
        # 1b) 低成本定向移项（优先于通用搜索）：掩码距符号拆分 <=2 的换边表示、
        #     简单平方和底（单项式底/常数 1）、乘积的两个方向；仅当 U^2+V^2 与
        #     和侧的差为有界常数时才做因子分解，避免通用搜索挤出廉价移项。
        counters['factor'] = 0
        counters['factor_max'] = 12 if phase == 1 else 0
        counters['factor2'] = 0
        counters['factor2_max'] = 0 if phase == 1 else 4
        try:
            for i, D in eq_sources:
                terms = list(D.items())
                sign_mask = 0
                for j, (_, c) in enumerate(terms):
                    if c > 0:
                        sign_mask |= 1 << j
                for mask in _rep_masks(D):
                    if bin(mask ^ sign_mask).count('1') > 2:
                        break
                    _check_deadline()
                    P = {m: c for j, (m, c) in enumerate(terms) if mask >> j & 1}
                    Q = _clean(add(P, D, -1))
                    for sum_side, prod_side, side in ((Q, P, 'left'), (P, Q, 'right')):
                        bases, bseen = [], set()

                        def push_simple(Bp):
                            Bp = _clean(dict(Bp))
                            k = _key(Bp)
                            if k not in bseen and len(bases) < 10:
                                bseen.add(k)
                                bases.append(Bp)

                        push_simple({})
                        push_simple({'': Fraction(1)})
                        for m in sorted(sum_side):
                            rm = _mono_root(m, 2)
                            if rm is not None:
                                push_simple({rm: Fraction(1)} if rm else {'': Fraction(1)})
                            push_simple({m: Fraction(1)})
                        for v in _vars_of(sum_side):
                            push_simple(mono(v))
                        for U, V in combinations_with_replacement(bases, 2):
                            _check_deadline()
                            if _cop_ev(U, V) is None:
                                continue
                            # 系数 2 时 (U,V) 与 (V,U) 给出不同二次型，两者都试（系数 1 对称只试一次）
                            if phase == 1:
                                orientations = [(U, V, 1)]
                            else:
                                orientations = [(U, V, 2)]
                                if _key(U) != _key(V):
                                    orientations.append((V, U, 2))
                            for UU, VV, second_coeff in orientations:
                                S = add(power(UU, 2), scale(power(VV, 2), second_coeff))
                                delta = _clean(add(S, sum_side, -1))
                                if set(delta) - {''}:
                                    continue
                                c = delta.get('', Fraction(0))
                                if c.denominator != 1 or abs(int(c)) > _MAX_SHIFT:
                                    continue
                                prod_poly = _clean(add(prod_side,
                                                       {'': Fraction(int(c))} if c else {}))
                                if not prod_poly:
                                    continue
                                try:
                                    pairs_list = factor_for(prod_poly, second_coeff)
                                except _Deadline:
                                    raise
                                except _Budget:
                                    continue
                                for A, B in pairs_list:
                                    if _const_is_unit(A):
                                        continue
                                    node = build('shift', i, A, B, UU, VV, left=P, right=Q,
                                                 shift=int(c), product_side=side,
                                                 second_coeff=second_coeff)
                                    if node is not None:
                                        return node
        except _Deadline:
            raise
        except _Budget:
            pass

        # 2) 直接给定 A*B = U^2+V^2：用单项式底候选拼出平方和后分解 D+S
        counters['factor'] = 0
        counters['factor_max'] = 20 if phase == 1 else 0
        counters['factor2'] = 0
        counters['factor2_max'] = 0 if phase == 1 else 6
        try:
            for i, D in eq_sources:
                bases = []
                seen = set()

                def push_base(P):
                    k = _key(P)
                    if k not in seen and len(bases) < 16:
                        seen.add(k)
                        bases.append(_clean(P))

                push_base({'': Fraction(1)})
                push_base({})
                for m in _mono_pool(D):
                    if m:
                        push_base({m: Fraction(1)})
                for v in _vars_of(D):
                    push_base(mono(v))
                for U, V in combinations(bases, 2):
                    _check_deadline()
                    if _cop_ev(U, V) is None:
                        continue
                    if phase == 1:
                        orientations = [(U, V, 1)]
                    else:
                        orientations = [(U, V, 2), (V, U, 2)]
                    for UU, VV, second_coeff in orientations:
                        S = add(power(UU, 2), scale(power(VV, 2), second_coeff))
                        T = _clean(add(D, S))
                        if not T:
                            continue
                        try:
                            pairs_list = factor_for(T, second_coeff)
                        except _Deadline:
                            raise
                        except _Budget:
                            continue
                        for A, B in pairs_list:
                            if _const_is_unit(A):
                                continue
                            node = build('product', i, A, B, UU, VV,
                                         second_coeff=second_coeff)
                            if node is not None:
                                return node
                for U in (bases if phase == 1 else []):
                    _check_deadline()
                    if not U:
                        continue
                    S = power(U, 2)
                    T = _clean(add(D, S))
                    if not T:
                        continue
                    for A, B in factor_cached(T):
                        if _const_is_unit(A):
                            continue
                        node = build('product', i, A, B, U, {})
                        if node is not None:
                            return node
        except _Deadline:
            raise
        except _Budget:
            pass

        # 3) 常数偏移（定向）：对每条等式的换边表示 P,Q，
        #    由二次型候选 S=U^2+c*V^2 反推常数差 c0=S-(和侧)，
        #    再对乘积侧 P/Q+c0 做因子分解并核验。先系数 1 全量（原有行为
        #    与预算不变），失败后才以较小配对/因子预算补试系数 2，避免
        #    系数 1 的成功路径被交错尝试拖慢。
        counters['factor'] = 0
        counters['factor_max'] = 30 if phase == 1 else 0
        counters['factor2'] = 0
        counters['factor2_max'] = 0 if phase == 1 else 8
        pair_attempts = [0]
        pair_cap = 15000 if phase == 1 else 8000
        try:
            for i, D in eq_sources:
                terms = list(D.items())
                for mask in _rep_masks(D):
                    P = {m: c for j, (m, c) in enumerate(terms) if mask >> j & 1}
                    Q = _clean(add(P, D, -1))
                    for sum_side, prod_side, side in ((Q, P, 'left'), (P, Q, 'right')):
                        bases = _sum_square_bases(sum_side if sum_side else D)
                        for U, V in combinations_with_replacement(bases, 2):
                            _check_deadline()
                            pair_attempts[0] += 1
                            if pair_attempts[0] > pair_cap:
                                raise _Budget()
                            if _cop_ev(U, V) is None:
                                continue
                            if phase == 1:
                                orientations = [(U, V, 1)]
                            else:
                                orientations = [(U, V, 2)]
                                if _key(U) != _key(V):
                                    orientations.append((V, U, 2))
                            for UU, VV, second_coeff in orientations:
                                S = add(power(UU, 2), scale(power(VV, 2), second_coeff))
                                delta = _clean(add(S, sum_side, -1))
                                if set(delta) - {''}:
                                    continue
                                c = delta.get('', Fraction(0))
                                if c.denominator != 1 or abs(int(c)) > _MAX_SHIFT:
                                    continue
                                c = int(c)
                                prod_poly = _clean(add(prod_side,
                                                       {'': Fraction(c)} if c else {}))
                                if not prod_poly:
                                    continue
                                try:
                                    pairs_list = factor_for(prod_poly, second_coeff)
                                except _Deadline:
                                    raise
                                except _Budget:
                                    continue
                                for A, B in pairs_list:
                                    if _const_is_unit(A):
                                        continue
                                    node = build('shift', i, A, B, UU, VV, left=P, right=Q,
                                                 shift=c, product_side=side,
                                                 second_coeff=second_coeff)
                                    if node is not None:
                                        return node
        except _Deadline:
            raise
        except _Budget:
            pass
    return None


def _const_is_unit(p):
    return set(p) == {''} and abs(p['']) == 1
