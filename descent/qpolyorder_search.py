"""通用因子分解（F）与严格乘积序组合（O）提议搜索。

两种可独立消融的动作，开关由 qsearch.prove 的 poly_factor/poly_order
传入；两者同关时本模块永不被调用。返回的节点只能是
poly_factor_order 叶子（见 qpolyorder），返回前用该独立核验器复核。

F（factor）：对目标、目标减平方（配凑）、目标减前提倍式等派生多项式
做通用多元分解提议，取非平凡因子对，因子符号由既有符号证据搜索给出。
通用枚举包括既有 factor_pairs、由系数约数构成的多元一次型、单项式
根二项式与子式候选；每个候选都经精确整除与乘积恒等复核，不内置任何
目标恒等式、常数或变量名。

O（order）：从可证前提出发，把前提多项式、变量及其和差构成的候选池
中两两可证正/非负（严格界优先）的多项式相乘，以乘积恒等对齐目标，
余项由等式/序前提、平方项与非负常数组合分解。O 不分解目标。

F+O：F 的因子符号可由 O 候选池的乘积证据补充（记录为 FO），O 的
候选池纳入 F 发现的因子。符号证据、余项分解与最终节点均以实际
使用的数据记录，搜索器不拥有证明权限。
"""
from __future__ import annotations

import copy
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, product as _iproduct
from math import gcd, isqrt

from .qlinear import solve as _solve
from .statement import add, mono, mul, power, scale, show
from .qformula import Atom, poly_to_json, poly_vars
from .qorder import formula_params
from .qpolyorder import verify as _verify_node
from .qorder_search import _expired, _normalize_deadline, find_sign_evidence
from .qshift_search import _divide, _int_nth_root, _mono_root, factor_pairs

_MAX_PARAMS = 10
_MAX_GAMMA = 32
_MAX_FACTOR_CANDIDATES = 900
_MAX_POOL = 28
_MAX_DECOMPOSE_ATTEMPTS = 240
_CACHE = {}
_CACHE_MAX = 256


def _norm(p):
    return {k: Fraction(v) for k, v in p.items() if v}


def _key(p):
    return tuple(sorted(_norm(p).items()))


def _degree(p):
    return max((len(k) for k in p), default=0)


def _nontrivial(p):
    p = _norm(p)
    return (bool(p) and set(p) != {''}
            and all(v.denominator == 1 for v in p.values()))


def _divisors(n):
    n = abs(int(n))
    if n == 0 or n > 10 ** 10:
        return [1, n] if n else []
    out = []
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            out.append(d)
            if d * d != n:
                out.append(n // d)
    return sorted(out)


def _vars_of(p):
    out = []
    for v in poly_vars(p):
        if v not in out:
            out.append(v)
    return out


# ---------------- 符号证据缓存（含 O 乘积补充） ----------------

class _SignCache:
    def __init__(self, gamma, domain, deadline, order_on, pool):
        self.gamma = gamma
        self.domain = domain
        self.deadline = deadline
        self.order_on = order_on
        self.pool = pool
        self.cache = {}
        self.boosted = set()
        self.f_only_keys = set()
        self.boost_f_only = set()
        self._pending_boost_f_only = False

    def set_pool(self, pool):
        """池替换时失效 None 缓存：旧池下失败的乘积补充在新池下可能成立。"""
        self.pool = pool
        self.cache = {k: v for k, v in self.cache.items() if v is not None}

    def get(self, poly, strict, positive):
        key = (_key(poly), bool(strict), bool(positive))
        if key in self.cache:
            return self.cache[key]
        ev = find_sign_evidence(poly, self.gamma, self.domain,
                                strict=bool(strict), positive=bool(positive),
                                deadline=self.deadline)
        if ev is None and self.order_on and not _expired(self.deadline):
            self._pending_boost_f_only = False
            ev = self._product_boost(poly, bool(strict), bool(positive))
            if ev is not None:
                self.boosted.add(key)
                if self._pending_boost_f_only:
                    self.boost_f_only.add(key)
        if not _expired(self.deadline):
            self.cache[key] = ev
        return ev

    def _product_boost(self, poly, strict, positive):
        """把目标符号拆成候选池中两因子之积的符号（O 的乘积序组合）。"""
        target = _norm(poly)
        if _degree(target) < 2 or len(self.pool) < 2:
            return None
        patterns = [(1, 1), (-1, -1)] if positive else [(1, -1), (-1, 1)]
        strict_opts = ([(True, True)] if strict
                       else [(True, True), (True, False), (False, True), (False, False)])
        for i, u in enumerate(self.pool):
            if _expired(self.deadline):
                return None
            if not (1 <= _degree(u) < _degree(target)):
                continue
            for v in self.pool[i:]:
                if not (1 <= _degree(v) < _degree(target)):
                    continue
                try:
                    if mul(u, v) != target:
                        continue
                except Exception:
                    continue
                for su, sv in patterns:
                    for tu, tv in strict_opts:
                        if _expired(self.deadline):
                            return None
                        eu = find_sign_evidence(u, self.gamma, self.domain,
                                                strict=tu, positive=su > 0,
                                                deadline=self.deadline)
                        if eu is None:
                            continue
                        ev = find_sign_evidence(v, self.gamma, self.domain,
                                                strict=tv, positive=sv > 0,
                                                deadline=self.deadline)
                        if ev is None:
                            continue
                        both_strict = tu and tv
                        if both_strict:
                            op = '>' if positive else '<'
                        else:
                            op = '>=' if positive else '<='
                        node_ev = {'poly': poly_to_json(target), 'op': op,
                                   'evidence': {'kind': 'product', 'left': eu, 'right': ev}}
                        try:
                            from .qorder import sign_set
                            sign_set(node_ev, self.gamma, self.domain)
                            if _key(u) in self.f_only_keys or _key(v) in self.f_only_keys:
                                self._pending_boost_f_only = True
                            return node_ev
                        except Exception:
                            continue
        return None


def _provable_pool(gamma, goal, params, extra=()):
    out, seen = [], set()

    def push(p):
        p = _norm(p)
        if (not p or len(p) > 4 or _degree(p) > 4 or _key(p) in seen
                or len(out) >= _MAX_POOL
                or any(v.denominator != 1 for v in p.values())):
            return
        seen.add(_key(p))
        out.append(p)

    for g in gamma:
        if isinstance(g, Atom) and g.op != '|' and g.modulus == 0:
            push(g.p)
    for v in params:
        push(mono(v))
    # F 发现的额外因子优先入池（否则池上限会把新组合挤掉）
    for p in extra:
        push(p)
    # 前提对组合在变量对之前入池：池上限下优先保留可证前提的组合，
    # 否则变量对枚举会把前提组合（如 (a-b)+(c-d)）挤出池外。
    atoms = [g.p for g in gamma if isinstance(g, Atom) and g.op != '|' and g.modulus == 0]
    for p, q in combinations(atoms[:8], 2):
        push(add(p, q))
        push(add(p, q, -1))
    for a, b in combinations(params, 2):
        push(add(mono(a), mono(b)))
        push(add(mono(a), mono(b), -1))
        push(add(mono(b), mono(a), -1))
    if isinstance(goal, Atom):
        for m in goal.p:
            push({m: Fraction(1)})
            push({m: Fraction(-1)})
    return out


def _square_bases(gamma, goal, params, diff=None):
    out, seen = [], set()

    def push(p):
        p = _norm(p)
        if not p or len(p) > 3 or _degree(p) > 3 or _key(p) in seen or len(out) >= 16:
            return
        if any(v.denominator != 1 for v in p.values()):
            return
        seen.add(_key(p))
        out.append(p)

    for v in params:
        push(mono(v))
    for a, b in combinations(params, 2):
        push(add(mono(a), mono(b), -1))
        push(add(mono(a), mono(b)))
        push({a: Fraction(1), b: Fraction(-2)})
        push({a: Fraction(2), b: Fraction(-1)})
    for g in gamma:
        if isinstance(g, Atom) and len(g.p) <= 3:
            push(g.p)
    src = diff if diff else (goal.p if isinstance(goal, Atom) else {})
    for m, c in src.items():
        r = _mono_root(m, 2)
        if r is not None and c > 0:
            v = _int_nth_root(int(c), 2) if c.denominator == 1 else None
            if v is not None:
                push({r: Fraction(v)} if r else {'': Fraction(v)})
    return out


# ---------------- 余项分解 ----------------

def _decompose(diff, gamma, domain, params, deadline, square_bases):
    """把 diff 分解为等式/序前提组合 + 平方项 + 非负常数；失败 None。

    返回 (terms, squares, offset)，terms/squares 即叶子字段的 JSON 列表。
    系数符号约束与叶子核验器一致：等式自由，序前提与平方与常数非负。
    """
    diff = _norm(diff)
    if not diff:
        return [], [], Fraction(0)
    specs = []  # (kind, payload, poly, free?)
    for i, g in enumerate(gamma):
        if isinstance(g, Atom) and g.modulus == 0 and g.op in ('=', '>', '>='):
            specs.append(('ref', i, dict(g.p), g.op == '='))
    for base in square_bases:
        specs.append(('square', base, power(base, 2), False))
    if not specs:
        return None
    eq_idx = [i for i, s in enumerate(specs) if s[3]]
    other_idx = [i for i, s in enumerate(specs) if not s[3]]
    universe = sorted(set(diff) | {k for s in specs for k in s[2]} | {''})
    if len(universe) > 48:
        return None

    attempts = [0]

    def try_subset(idxs):
        attempts[0] += 1
        if attempts[0] > _MAX_DECOMPOSE_ATTEMPTS or _expired(deadline):
            return None
        cols = [specs[i][2] for i in idxs] + [{ '': Fraction(1)}]
        rows = [[c.get(u, Fraction(0)) for c in cols] for u in universe]
        rhs = [diff.get(u, Fraction(0)) for u in universe]
        sol = _solve(rows, rhs)
        if sol is None:
            return None
        for j, i in enumerate(idxs):
            if not specs[i][3] and sol[j] < 0:
                return None
        if sol[-1] < 0:
            return None
        terms, squares = [], []
        for j, i in enumerate(idxs):
            if not sol[j]:
                continue
            kind, payload, _, _ = specs[i]
            if kind == 'ref':
                terms.append({'ref': payload, 'coeff': str(sol[j])})
            else:
                squares.append({'poly': poly_to_json(payload), 'coeff': str(sol[j])})
        return terms, squares, sol[-1]

    # 单项（按共有单项式系数比优先）与小组子集
    subsets = []
    for i in range(len(specs)):
        subsets.append((i,))
    for size in (2, 3):
        for eqs in combinations(eq_idx, min(size, len(eq_idx))):
            for oth in combinations(other_idx, size - len(eqs)):
                subsets.append(eqs + oth)
        if len(eq_idx) >= 2 and size == 3:
            for eqs in combinations(eq_idx, 2):
                for oth in combinations(other_idx, 1):
                    subsets.append(eqs + oth)
    # 含偏移的单项/双项在子集求解里已含常数列
    seen_sub = set()
    for sub in subsets:
        if sub in seen_sub:
            continue
        seen_sub.add(sub)
        got = try_subset(sub)
        if got is not None:
            return got
        if attempts[0] > _MAX_DECOMPOSE_ATTEMPTS or _expired(deadline):
            return None
    return None


def _remainder_strict(terms, offset, gamma):
    if offset > 0:
        return True
    return any(gamma[t['ref']].op == '>' for t in terms
               if isinstance(gamma[t['ref']], Atom))


# ---------------- F：多元分解提议 ----------------

def _multi_factor_pairs(poly, deadline):
    poly = _norm(poly)
    out, seen = [], set()

    def emit(A, B):
        A, B = _norm(A), _norm(B)
        if not _nontrivial(A) or not _nontrivial(B):
            return
        try:
            if mul(A, B) != poly:
                return
        except Exception:
            return
        key = frozenset((_key(A), _key(B)))
        if key not in seen:
            seen.add(key)
            out.append((A, B))

    def try_candidate(A):
        A = _norm(A)
        if not _nontrivial(A) or len(A) > 6 or _degree(A) > _degree(poly):
            return
        B = _divide(poly, A)
        if B:
            emit(A, B)

    try:
        for A, B in factor_pairs(poly, deadline=deadline):
            emit(A, B)
    except Exception:
        pass
    if _expired(deadline):
        return out

    # 子式候选（4/5 项子集，限界）
    items = list(poly.items())
    if 4 <= len(items) <= 9:
        tick = 0
        for r in (4, 5):
            for sub in combinations(items, r):
                tick += 1
                if tick % 32 == 0 and _expired(deadline):
                    return out
                try_candidate(dict(sub))

    # 单项式根二项式：s*R1 ± t*R2（s,t 取系数约数）
    tick = 0
    for (m1, c1), (m2, c2) in combinations(items, 2):
        for k in (2, 3, 4):
            r1, r2 = _mono_root(m1, k), _mono_root(m2, k)
            if r1 is None or r2 is None or c1.denominator != 1 or c2.denominator != 1:
                continue
            s_opts = [d for d in _divisors(int(c1))[:5]]
            t_opts = [d for d in _divisors(int(c2))[:5]]
            exact_s = _int_nth_root(int(c1), k) if c1 > 0 else None
            exact_t = _int_nth_root(int(c2), k) if c2 > 0 else None
            if exact_s is not None and exact_s not in s_opts:
                s_opts.append(exact_s)
            if exact_t is not None and exact_t not in t_opts:
                t_opts.append(exact_t)
            for s in s_opts:
                for t in t_opts:
                    for sgn in (1, -1):
                        tick += 1
                        if tick % 32 == 0 and _expired(deadline):
                            return out
                        A = {}
                        if r1:
                            A[r1] = Fraction(s)
                        elif s:
                            A[''] = Fraction(s)
                        if r2:
                            A[r2] = Fraction(sgn * t)
                        elif t:
                            A[''] = Fraction(sgn * t)
                        try_candidate(A)

    # 多元一次型：系数取自多项式系数的约数（含 ±1）
    vs = _vars_of(poly)
    if 2 <= len(vs) <= 4 and not _expired(deadline):
        mags = {1, 2}
        for v in poly.values():
            if v.denominator == 1:
                mags.update(_divisors(int(v))[:4])
        mags = sorted(mags)[:5]
        const_opts = [Fraction(0)]
        c0 = poly.get('', Fraction(0))
        if c0.denominator == 1 and c0:
            const_opts += [Fraction(s * d) for d in _divisors(int(c0))[:3] for s in (1, -1)]
        opts = [Fraction(0)] + [Fraction(s * d) for d in mags for s in (1, -1)]
        tick = 0
        for r in range(1, min(3, len(vs)) + 1):
            for sub in combinations(vs, r):
                for coeffs in _iproduct([o for o in opts if o], repeat=r):
                    for co in const_opts:
                        tick += 1
                        if tick > _MAX_FACTOR_CANDIDATES or _expired(deadline):
                            return out
                        A = {v: c for v, c in zip(sub, coeffs) if c}
                        if co:
                            A[''] = co
                        try_candidate(A)
    return out


def _factor_source_polys(gamma, goal, domain, params, deadline):
    """F 的派生多项式：目标、目标减平方（配凑）、目标减前提倍式。"""
    out = [(dict(goal.p), 'goal')]
    bases = _square_bases(gamma, goal, params)
    for base in bases:
        p = add(goal.p, power(base, 2), -1)
        if p:
            out.append((p, 'complete_square'))
    for i, g in enumerate(gamma):
        if not (isinstance(g, Atom) and g.modulus == 0 and g.op in ('=', '>', '>=')):
            continue
        shared = next((m for m in g.p if m in goal.p), None)
        if shared is None or not g.p.get(shared):
            continue
        ratio = goal.p[shared] / g.p[shared]
        if ratio:
            p = add(goal.p, g.p, -ratio)
            if p:
                out.append((p, 'goal_minus_premise'))
    return out


# ---------------- 主提议 ----------------

def propose(gamma, goal, domain, *, deadline=None, factor=False, order=False,
            records=None):
    """搜索 poly_factor_order 节点；成功返回节点 dict，失败返回 None。

    factor/order 为两开关（须严格 bool）；关闭的动作不产生候选。
    records 为可选 list：追加本次提议/失败阶段的诊断记录（有界）。
    """
    stage = {'factor_pairs': 0, 'order_pairs': 0, 'decompose_failed': 0,
             'sign_failed': 0}
    cache_key = None

    def record(status, action=None, factors=None):
        if records is None:
            return
        entry = {'status': status, 'action': action,
                 'goal': show(goal.p) if isinstance(goal, Atom) else None,
                 'op': getattr(goal, 'op', None), 'domain': domain,
                 'factor': bool(factor), 'order': bool(order)}
        if factors:
            entry['factors'] = [show(a) for a in factors]
        if status != 'proposed':
            entry['stage'] = dict(stage)
        # 不截断共享记录列表：实际计数（proposals）须覆盖全部提议，
        # 截断只允许发生在 stats 快照的展示副本上（见 qsearch._sync）。
        records.append(entry)

    def finish(node, action=None, factors=None):
        if node is not None and cache_key is not None and not _expired(deadline):
            if len(_CACHE) > _CACHE_MAX:
                _CACHE.clear()
            _CACHE[cache_key] = {
                'node': copy.deepcopy(node),
                'action': action,
                'factors': (copy.deepcopy(factors)
                            if factors is not None else None),
            }
        return node

    if type(factor) is not bool or type(order) is not bool:
        record('rejected_switch_type')
        return None
    if not factor and not order:
        return None
    deadline = _normalize_deadline(deadline)
    if deadline is False:
        record('rejected_deadline')
        return None
    if not (isinstance(goal, Atom) and goal.op in ('>', '>=') and goal.modulus == 0
            and goal.p):
        record('inapplicable_goal_shape')
        return None
    if not isinstance(gamma, (tuple, list)) or isinstance(gamma, (str, bytes)):
        record('inapplicable_gamma')
        return None
    gamma = tuple(gamma)
    if len(gamma) > _MAX_GAMMA or _expired(deadline):
        record('inapplicable_limits')
        return None
    try:
        params = formula_params(gamma, goal)
    except Exception:
        record('inapplicable_params')
        return None
    if len(params) > _MAX_PARAMS:
        record('inapplicable_limits')
        return None
    if any(v.denominator != 1 for v in goal.p.values()):
        record('inapplicable_goal_coeffs')
        return None
    if _degree(goal.p) < 2:
        # 两个非平凡因子的乘积次数至少为 2；一次目标留给既有线性路线，
        # 避免 F/O 在线性链上空转（搜索空间门槛，不影响核验器）。
        record('inapplicable_goal_degree')
        return None
    cache_key = (gamma, goal, domain, factor, order)
    if cache_key in _CACHE:
        entry = _CACHE[cache_key]
        cached = entry['node']
        if cached is None:
            saved = entry.get('stage')
            if isinstance(saved, dict):
                stage.update(saved)
            record('failed')
            return None
        action = entry['action']
        factors = entry['factors']
        record('proposed', action, factors)
        return copy.deepcopy(cached)

    pool = _provable_pool(gamma, goal, params)
    signs = _SignCache(gamma, domain, deadline, order, pool)
    square_bases = _square_bases(gamma, goal, params)

    def attempt(A, B, action, rem=None, extra_fo=False):
        if _expired(deadline):
            return None
        prod = mul(A, B)
        if rem is None:
            rem = _decompose(add(goal.p, prod, -1), gamma, domain, params,
                             deadline, square_bases)
        if rem is None:
            stage['decompose_failed'] += 1
            return None
        terms, squares, offset = rem
        rem_strict = _remainder_strict(terms, offset, gamma)
        if goal.op == '>' and not rem_strict:
            combos = [(True, True)]
        else:
            combos = [(True, True), (False, False), (True, False), (False, True)]
        for sa, sb in combos:
            for oa, ob in ((1, 1), (-1, -1)):
                if _expired(deadline):
                    return None
                ea = signs.get(A, sa, oa > 0)
                if ea is None:
                    continue
                eb = signs.get(B, sb, ob > 0)
                if eb is None:
                    continue
                node = {'rule': 'poly_factor_order',
                        'goal_poly': poly_to_json(goal.p),
                        'factors': [poly_to_json(A), poly_to_json(B)],
                        'remainder_terms': terms,
                        'remainder_poly': poly_to_json(add(goal.p, prod, -1)),
                        'remainder_strict': rem_strict,
                        'squares': squares,
                        'offset': str(offset),
                        'factor_signs': [ea, eb]}
                try:
                    if _verify_node(node, gamma, domain, goal) is True:
                        ka, kb = (_key(A), sa, oa > 0), (_key(B), sb, ob > 0)
                        boosted = ka in signs.boosted or kb in signs.boosted
                        boost_fo = (ka in signs.boost_f_only
                                    or kb in signs.boost_f_only)
                        # FO 来源绑定：F 因子被 O 采用（extra_fo）、符号由含
                        # F 独有因子的池乘积补充（boost_fo），或 F 提议用了
                        # O 乘积补充（boosted）。仅 O 自身池内组合记 O。
                        label = ('FO' if extra_fo or boost_fo
                                 or (action == 'F' and boosted) else action)
                        record('proposed', label, (A, B))
                        return finish(node, label, (A, B))
                except Exception:
                    stage['sign_failed'] += 1
                    continue
        stage['sign_failed'] += 1
        return None

    discovered_factors = []
    if factor:
        for P, _src in _factor_source_polys(gamma, goal, domain, params, deadline):
            if _expired(deadline):
                break
            for A, B in _multi_factor_pairs(P, deadline):
                stage['factor_pairs'] += 1
                discovered_factors.extend((A, B))
                node = attempt(A, B, 'F')
                if node is not None:
                    return node
    if order:
        pool2 = _provable_pool(gamma, goal, params,
                               extra=discovered_factors[:12]) if factor else pool
        # 反向采用标注：仅 F 发现、基池没有的因子被 O 采用即记 FO 来源；
        # 池变后失效旧池失败缓存，否则新增组合在 signs.get 处被挡。
        f_only = ({_key(p) for p in discovered_factors}
                  - {_key(p) for p in pool}) if factor else set()
        signs.f_only_keys = f_only
        signs.set_pool(pool2)
        for i, U in enumerate(pool2):
            if _expired(deadline):
                break
            for V in pool2[i:]:
                if _expired(deadline):
                    break
                try:
                    prod = mul(U, V)
                except Exception:
                    continue
                if _degree(prod) > 8 or len(prod) > 24:
                    continue
                stage['order_pairs'] += 1
                rem = _decompose(add(goal.p, prod, -1), gamma, domain, params,
                                 deadline, square_bases)
                if rem is None:
                    stage['decompose_failed'] += 1
                    continue
                extra_fo = _key(U) in f_only or _key(V) in f_only
                node = attempt(U, V, 'O', rem=rem, extra_fo=extra_fo)
                if node is not None:
                    return node
    if not _expired(deadline):
        if len(_CACHE) > _CACHE_MAX:
            _CACHE.clear()
        _CACHE[cache_key] = {'node': None, 'action': None, 'factors': None,
                             'stage': dict(stage)}
    record('failed')
    return None
