"""差分轨道搜索（搜索侧）：从精确小整数点自主拟合初差分行。

共同契约（与独立核验端 ``descent/qinvariant.py`` 一致）：目标恰为
``ForAll(n, Exists(w1, ..., Exists(wm, body)))``，body 为整系数
``=``/``>=``/``>`` 原子合取，域 natural/positive。轨道
``f(t)=sum_j c_j*binom(t,j)`` 由初差分行 ``[c0, ..., cd]`` 表示；
普通目标按 ``n=l+k*t+r`` 分 k 类 (``1<=k<=12``)，``fit_family``
则沿调用方给定的 ``n=P(t)``（index 同为初差分行）拟合一族。

搜索只生成候选：``fit_family`` 返回前必经 ``qinvariant.verify_family``
核验，普通入口的完整节点必经 ``qinvariant.verify``，随后由
``qsearch.prove`` 再经 ``qcheck.verify`` 按原题复核。有限采样仅用于
剪枝与插值，绝不构成证明；失败只是 UNKNOWN 侧信息。

拟合方法（无题目/变量名/公式分派）：按次数上限逐阶搜索——在
``t=0..D`` 的精确解元组中回溯赋值、有限差分插值出候选行，在更多
``t`` 点上直接代入正文剪枝，按预测吻合度与稀疏度排序，各类枚举均有
明确结点/叶/核验/增强求解上限与截止检查。逐点解优先复用
``qrecsearch._solutions_at``；其盒界/参数枚举未命中迅速增大的见证时，
另以通用方法补点：先由只含一个未赋值见证的等式解出强制取值（唯一
整根或小分支）并回代成链；其余未决时再固定其余变量为小整数后余下
单变量多项式用单项幂精确开根或整根因子枚举，以及对可分离等式的
双半索引（meet-in-the-middle）。所有枚举惰性生成并在每次尝试前
核限、查截止，计数不越上限。

普通入口 ``search_both`` 在调用方给定的总截止内共用时间片：
目标对全称变量至多一次（``qinterval_search`` 的适用范围）时先限时
尝试可变宽度区间分类 ``interval_induction``，未解再尝试差分轨道
``search``；差分已穷尽而区间仅因首片截止未判定时，用剩余时间重试
区间。两条路线均不越过总截止，搜索失败不构成反例。"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path

from .qformula import compile_context, parse_formula, parse_given, prepare
from .qrecurrence import _parse_goal
from .statement import TooLarge, evaluate as _poly_eval

_MAX_DEGREE = 6            # 行至多 7 项
_MAX_K = 12
_MAX_VERIFY_TRIALS = 96    # 每族调用内 verify_family 实调次数上限
_MAX_LEAVES_PER_DEGREE = 2000
_MAX_LEAVES_TOTAL = 8000
_MAX_NODES_TOTAL = 30000
_MAX_ENHANCE_ATTEMPTS = 60000
_MAX_VALUE_BITS = 4096
_DIVISOR_CONST_MAX = 200000
_KEEP_SOLUTIONS = 16
_INTERVAL_FIRST_CAP_S = 0.6      # search_both 首试区间的时间片上限
_INTERVAL_FIRST_FRACTION = 0.3   # 且至多总剩余时间的此比例（两者取小）
_INTERVAL_RETRY_S = 1.5          # 无总截止时区间重试的时长（有截止取剩余）


class _Timeout(Exception):
    pass


class _Resource(Exception):
    pass


class _EnhanceCap(Exception):
    pass


def _check_deadline(deadline):
    if deadline is not None and time.monotonic() > deadline:
        raise _Timeout()


def _trim_row(row):
    out = list(row)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _valid_row(row, *, canonical=True):
    if not isinstance(row, list) or not (1 <= len(row) <= _MAX_DEGREE + 1):
        return False
    if any(type(x) is not int or abs(x).bit_length() > 128 for x in row):
        return False
    return not canonical or len(row) == 1 or row[-1] != 0


def _row_from_values(vals):
    """有限差分：值 [f(0)..f(D)] -> 初差分行（已删尾零）。"""
    diffs = [int(v) for v in vals]
    row = []
    while diffs:
        row.append(diffs[0])
        diffs = [b - a for a, b in zip(diffs, diffs[1:])]
    return _trim_row(row)


def _eval_row(row, t):
    return sum(c * comb(t, j) for j, c in enumerate(row) if c)


def _index_value(index, t):
    return _eval_row(index, t)


def _int_nthroot_floor(n, d):
    """精确整数 floor(n**(1/d))（n>=0，d>=1），牛顿迭代加修正。"""
    if d == 1 or n <= 1:
        return n
    x = 1 << ((n.bit_length() + d - 1) // d)
    while True:
        y = ((d - 1) * x + n // pow(x, d - 1)) // d
        if y >= x:
            break
        x = y
    while pow(x + 1, d) <= n:
        x += 1
    while pow(x, d) > n:
        x -= 1
    return x


def _power_roots(rhs, d):
    """x^d=rhs（rhs 为整数）的全部整数根。"""
    if rhs < 0:
        if d % 2 == 0:
            return []
        r = _int_nthroot_floor(-rhs, d)
        return [-r] if pow(r, d) == -rhs else []
    r = _int_nthroot_floor(rhs, d)
    if pow(r, d) != rhs:
        return []
    return [0] if r == 0 else [-r, r] if d % 2 == 0 else [r]


def _univariate_roots(poly):
    """整系数单变量多项式（degree->coeff）的候选整根。

    返回 None 表示本式不能限定候选（多项式恒零，或一般情形常数项
    超过因子枚举上界、系数非整——截断绝不当否定，不得遮掉同一变量
    其它本式之外能解的等式），调用方必须跳过本式而非剪枝。否则返回
    根集合（可为空：空集仅当已精确判定无整根）。单项幂情形精确开根；
    一般情形在上界内用有理根定理完整分因子枚举。
    """
    poly = {d: c for d, c in poly.items() if c}
    if not poly:
        return None
    if max(poly) == 0:
        return set()
    if set(poly) <= {0, max(poly)}:
        d = max(poly)
        ratio = Fraction(-poly.get(0, 0), poly[d])
        if ratio.denominator != 1:
            return set()
        return set(_power_roots(int(ratio), d))
    coeffs = {d: int(c) for d, c in poly.items()
              if Fraction(c).denominator == 1}
    if len(coeffs) != len(poly):
        return None
    roots = set()
    kmin = min(coeffs)
    if kmin > 0:
        roots.add(0)
        coeffs = {d - kmin: c for d, c in coeffs.items()}
    const = abs(coeffs.get(0, 0))
    if const == 0 or const > _DIVISOR_CONST_MAX:
        # 超界（或退化常数项）：本式定不了候选集，返回 None 交其它
        # 等式/后备方法，绝不以截断冒充无整根而剪枝。
        return None

    def ev(x):
        return sum(c * pow(x, d) for d, c in coeffs.items())

    divisors = set()
    i = 1
    while i * i <= const:
        if const % i == 0:
            divisors.update((i, const // i))
        i += 1
    for dv in divisors:
        for x in (dv, -dv):
            if ev(x) == 0:
                roots.add(x)
    return roots


class _PointSolver:
    """单点 n 处的精确解元组：复用 qrecsearch 并以通用方法补大见证。"""

    def __init__(self, goal_f, domain, atoms, n_var, w_vars, deadline, cnt):
        self.domain = domain
        self.l = 1 if domain == 'positive' else 0
        self.atoms = atoms
        self.n_var = n_var
        self.w_vars = list(w_vars)
        self.m = len(w_vars)
        self.deadline = deadline
        self.cnt = cnt
        self.cache = {}
        self._rec_cache = {}
        self._rec_cnt = {'transforms': 0, 'base_attempts': 0,
                         'fit_attempts': 0, 'relation_attempts': 0}
        self.rec_cap = False
        self._last_rec_base = 0
        from . import qrecsearch
        self._qrecsearch = qrecsearch
        self._rec_timeout = qrecsearch._RecTimeout
        shape, reason = qrecsearch.parse_shape(goal_f)
        self.shape = shape if reason is None else None
        # 等式原子中出现的见证下标集合，供强制赋值传播复用。
        self._eq_atoms = []
        for p, op in atoms:
            if op != '=':
                continue
            present = {j for j, var in enumerate(self.w_vars)
                       if any(var in mon for mon in p)}
            self._eq_atoms.append((p, present))

    def holds(self, n_val, tup):
        if len(tup) != self.m or any(type(v) is not int or v < self.l
                                     for v in tup):
            return False
        env = {self.n_var: Fraction(n_val)}
        for v, val in zip(self.w_vars, tup):
            env[v] = Fraction(val)
        for p, op in self.atoms:
            val = _poly_eval(p, env)
            if op == '=' and val != 0:
                return False
            if op == '>=' and val < 0:
                return False
            if op == '>' and val <= 0:
                return False
        return True

    def _tick(self, n=1):
        # 先核限再计数：额度耗尽时计数停在上限，不越界；截止同样在
        # 本次工作开始前检查，超时不计入本次尝试。
        if self.cnt['enhance_attempts'] + n > _MAX_ENHANCE_ATTEMPTS:
            raise _EnhanceCap()
        _check_deadline(self.deadline)
        self.cnt['enhance_attempts'] += n

    def solutions(self, n_val):
        if n_val in self.cache:
            return self.cache[n_val]
        _check_deadline(self.deadline)
        sols, seen = [], set()

        def add(tup):
            tup = tuple(int(v) for v in tup)
            if tup not in seen and self.holds(n_val, tup):
                seen.add(tup)
                sols.append(tup)

        if self.shape is not None and not self.rec_cap:
            try:
                got = self._qrecsearch._solutions_at(
                    self.shape, self.domain, n_val, self._rec_cnt,
                    self._rec_cache, self.deadline, keep=_KEEP_SOLUTIONS)
            except self._rec_timeout:
                raise _Timeout() from None
            except self._qrecsearch._RecCap:
                self.rec_cap = True
                got = []
            except TooLarge as e:
                raise _Resource(str(e)) from None
            try:
                for tup in got:
                    add(tup)
            except TooLarge as e:
                raise _Resource(str(e)) from None
        elif self.shape is None:
            try:
                self._box_solutions(n_val, add)
            except _EnhanceCap:
                pass
            except TooLarge as e:
                raise _Resource(str(e)) from None
        try:
            # 优先强制赋值传播：只含一个未赋值见证的等式直接解出其
            # 取值并回代成链，部分分量很大时不要求其余分量全在小盒内。
            self._forced_propagation(n_val, add)
            # 双变量以下总跑消元（一元单项幂/二元大根均在此）；多变量
            # 已有解时跳过消元，仅无解时补点，避免重复开销。
            if not sols or self.m <= 2:
                self._eliminate_one(n_val, add)
            if self.m >= 2 and not sols:
                self._meet_in_middle(n_val, add)
        except _EnhanceCap:
            pass
        except TooLarge as e:
            raise _Resource(str(e)) from None
        # 简单解优先；超额时保留简单解并附带其余增强解（去重后截断）。
        sols.sort(key=lambda t: (max((abs(v - self.l) for v in t), default=0),
                                 sum(abs(v - self.l) for v in t), t))
        if len(sols) > _KEEP_SOLUTIONS + 8:
            sols = sols[:_KEEP_SOLUTIONS + 8]
        self.cnt['point_attempts'] += (
            self._rec_cnt['base_attempts'] - self._last_rec_base)
        self._last_rec_base = self._rec_cnt['base_attempts']
        self.cache[n_val] = sols
        return sols

    def _uni_for_atom(self, p, n_val, assign, target):
        """原子 p 在已赋值见证（下标->值）下关于 target 的单变量多项式。"""
        uni = {}
        tvar = self.w_vars[target]
        for mon, coeff in p.items():
            rest = mon.replace(self.n_var, '')
            for v in self.w_vars:
                rest = rest.replace(v, '')
            if rest:
                continue
            scale = coeff * Fraction(n_val) ** mon.count(self.n_var)
            for j, val in assign.items():
                if j == target:
                    continue
                e = mon.count(self.w_vars[j])
                if e:
                    scale *= Fraction(val) ** e
            deg = mon.count(tvar)
            uni[deg] = uni.get(deg, Fraction(0)) + scale
        return uni

    # -- 通用补点：优先由单未赋值见证等式强制取值并回代成链 --
    def _forced_propagation(self, n_val, add):
        def rec(assign):
            self._tick()
            by_var = {}
            for p, present in self._eq_atoms:
                unassigned = [j for j in present if j not in assign]
                if len(unassigned) != 1:
                    continue
                v = unassigned[0]
                roots = _univariate_roots(
                    self._uni_for_atom(p, n_val, assign, v))
                if roots is None:
                    continue
                roots = {r for r in roots
                         if type(r) is int and r >= self.l
                         and abs(r).bit_length() <= _MAX_VALUE_BITS}
                by_var[v] = roots if v not in by_var else by_var[v] & roots
                if not by_var[v]:
                    return
            if not by_var:
                if len(assign) == self.m:
                    add(tuple(assign[i] for i in range(self.m)))
                return
            v = min(by_var, key=lambda j: (len(by_var[j]), j))
            for r in sorted(by_var[v]):
                assign[v] = r
                rec(assign)
                del assign[v]

        rec({})

    # -- 通用补点：固定其余变量后单变量求根 --
    def _eliminate_one(self, n_val, add):
        l, m = self.l, self.m
        pools = {0: [()], 1: 96, 2: 16, 3: 8, 4: 5}
        for i in range(m):
            others = [j for j in range(m) if j != i]
            size = pools.get(len(others), 4)
            base = list(range(l, l + size)) if others else None
            extras = [v for v in (n_val - 1, n_val, n_val + 1, 2 * n_val)
                      if v >= l]
            # 惰性笛卡尔积：逐个组合先 _tick 核限/查截止再处理，
            # 高维时不预分配指数级组合表，额度耗尽即停。
            if not others:
                combos = iter([()])
            else:
                pool_vals = sorted(set(base) | set(extras))
                combos = product(*([pool_vals] * len(others)))
            for combo in combos:
                self._tick()
                assign = dict(zip(others, combo))
                cand = None
                impossible = False
                for p, op in self.atoms:
                    if op != '=':
                        continue
                    roots = _univariate_roots(
                        self._uni_for_atom(p, n_val, assign, i))
                    if roots is None:
                        continue
                    cand = roots if cand is None else cand & roots
                    if not cand:
                        impossible = True
                        break
                if impossible:
                    continue
                values = cand if cand is not None else range(l, l + 16)
                for x in values:
                    if type(x) is not int or x < l or abs(x).bit_length() > _MAX_VALUE_BITS:
                        continue
                    tup = [0] * m
                    tup[i] = x
                    for j, v in assign.items():
                        tup[j] = v
                    add(tuple(tup))

    # -- 通用补点：可分离等式的双半索引 --
    def _meet_in_middle(self, n_val, add):
        l, m = self.l, self.m
        caps = {1: 2048, 2: 64, 3: 16, 4: 8, 5: 5, 6: 4}
        for p, op in self.atoms:
            if op != '=':
                continue
            for mask in range(0, 1 << (m - 1)):
                left = [0] + [j for j in range(1, m) if mask >> (j - 1) & 1]
                right = [j for j in range(m) if j not in left]
                if not right:
                    continue
                side_of = {}
                for j in left:
                    side_of[self.w_vars[j]] = 0
                for j in right:
                    side_of[self.w_vars[j]] = 1
                terms = {0: [], 1: []}
                const = Fraction(0)
                valid = True
                for mon, coeff in p.items():
                    present = {side_of[ch] for ch in mon if ch in side_of}
                    scaled = coeff * Fraction(n_val) ** mon.count(self.n_var)
                    if not present:
                        const += scaled
                        continue
                    if len(present) > 1:
                        valid = False
                        break
                    side = present.pop()
                    counts = tuple((self.w_vars[j],
                                    mon.count(self.w_vars[j]))
                                   for j in (left if side == 0 else right)
                                   if mon.count(self.w_vars[j]))
                    terms[side].append((scaled, counts))
                if not valid:
                    continue

                def values_for(idxs):
                    size = min(caps.get(len(idxs), 4),
                               max(24, abs(n_val) + 8))
                    vals = list(range(l, l + size))
                    if len(idxs) == 1:
                        for v in (n_val - 1, n_val, n_val + 1):
                            if v >= l and v not in vals:
                                vals.append(v)
                    return vals

                def partial(terms_side, assign):
                    total = Fraction(0)
                    for scaled, counts in terms_side:
                        term = scaled
                        for var, e in counts:
                            term *= Fraction(assign[var]) ** e
                        total += term
                    return total

                right_map = {}
                for combo in product(*([values_for(right)] * len(right))):
                    self._tick()
                    assign = dict(zip((self.w_vars[j] for j in right), combo))
                    key = partial(terms[1], assign)
                    bucket = right_map.setdefault(key, [])
                    if len(bucket) < 3:
                        bucket.append(combo)
                for combo in product(*([values_for(left)] * len(left))):
                    self._tick()
                    assign = dict(zip((self.w_vars[j] for j in left), combo))
                    need = -const - partial(terms[0], assign)
                    for rcombo in right_map.get(need, []):
                        tup = [0] * m
                        for j, v in zip(left, combo):
                            tup[j] = v
                        for j, v in zip(right, rcombo):
                            tup[j] = v
                        add(tuple(tup))

    def _box_solutions(self, n_val, add):
        size = {1: 80, 2: 24, 3: 12, 4: 8}.get(self.m, 6)
        total = (size + 1) ** self.m
        if total > 20000:
            return
        # 惰性生成（解集在 solutions() 末尾统一按简单度排序），逐个
        # 先 _tick 核限/查截止再求值，不预分配组合表。
        for tup in product(range(self.l, self.l + size + 1),
                           repeat=self.m):
            self._tick()
            add(tup)


def fit_family(goal, domain, index, deadline, stats=None):
    """沿 n=P(t) 拟合一族见证初差分行；返回 rows 或 None。

    index 为 P(t) 的初差分行（t>=0），内部规范化为尾零删尽形式。
    返回前逐族调用 qinvariant.verify_family 核验；stats 写入真实
    用量（attempted/reason/trials/tracks/point_attempts 等）。
    """
    info = stats if isinstance(stats, dict) else {}
    cnt = {'enhance_attempts': 0, 'point_attempts': 0}
    state = {'trials': 0, 'tracks': 0, 'leaves': 0, 'nodes': 0,
             'capped': False, 'timed_out': False}

    def finish(rows, reason, attempted):
        info.update(attempted=attempted, reason=reason,
                    trials=state['trials'], tracks=state['tracks'],
                    leaves=state['leaves'], nodes=state['nodes'],
                    point_attempts=cnt['point_attempts'],
                    enhance_attempts=cnt['enhance_attempts'],
                    classes=1 if rows is not None else 0,
                    k=None)
        return rows

    if domain not in ('natural', 'positive'):
        return finish(None, 'inapplicable:domain', False)
    if (not isinstance(index, (list, tuple)) or not index
            or any(type(x) is not int or abs(x).bit_length() > 128
                   for x in index)):
        return finish(None, 'invalid_index', False)
    index = _trim_row([int(x) for x in index])
    if not _valid_row(index):
        return finish(None, 'invalid_index', False)
    from . import qinvariant
    verify_family = qinvariant.verify_family
    try:
        n_var, w_vars, atoms = _parse_goal(goal, domain)
    except ValueError as e:
        return finish(None, f'inapplicable:{e}'[:500], False)
    l = 1 if domain == 'positive' else 0
    # P 必须在采样点处于域内且严格递增（核验端同要求，采样违反即定论）。
    vals = [_index_value(index, t) for t in range(_MAX_DEGREE + 1)]
    if any(v < l for v in vals) or any(
            b <= a for a, b in zip(vals, vals[1:])):
        return finish(None, 'index_not_increasing_or_out_of_domain', True)
    solver = _PointSolver(goal, domain, atoms, n_var, w_vars, deadline, cnt)
    seen_rows = set()
    result = [None]

    def candidate_rows(assign, degree):
        rows = []
        for ci in range(solver.m):
            rows.append(_row_from_values(
                [assign[t][ci] for t in range(degree + 1)]))
        return rows

    def try_candidate(assign, degree):
        rows = candidate_rows(assign, degree)
        if any(not _valid_row(r) for r in rows):
            return False
        key = tuple(tuple(r) for r in rows)
        if key in seen_rows:
            return False
        seen_rows.add(key)
        state['tracks'] += 1
        extra_ts = sorted({degree + 1, degree + 2, degree + 3, 10})
        for tv in extra_ts:
            ntv = _index_value(index, tv)
            if ntv < l:
                return False
            pred = tuple(_eval_row(rows[ci], tv) for ci in range(solver.m))
            if any(abs(v).bit_length() > _MAX_VALUE_BITS for v in pred):
                return False
            try:
                holds = solver.holds(ntv, pred)
            except TooLarge:
                raise _Resource('validation TooLarge')
            if not holds:
                return False
        if state['trials'] >= _MAX_VERIFY_TRIALS:
            state['capped'] = True
            return False
        _check_deadline(deadline)
        state['trials'] += 1
        try:
            if verify_family(goal, domain, list(index),
                             [list(r) for r in rows]) is True:
                result[0] = [list(r) for r in rows]
                return True
        except TooLarge:
            raise _Resource('verify_family TooLarge')
        except (ValueError, TypeError, KeyError, ArithmeticError,
                RecursionError):
            return False
        return False

    def predicted_best(assign, pos):
        pred = []
        for ci in range(solver.m):
            vals = [assign[t][ci] for t in range(pos)]
            row = _row_from_values(vals)
            # 最小一致次数拟合即行裁剪后所用项数-1；用 vals 全行外推。
            pred.append(_eval_row(row, pos))
        return tuple(pred)

    try:
        for degree in range(_MAX_DEGREE + 1):
            _check_deadline(deadline)
            sol_lists = []
            for t in range(degree + 1):
                sols = solver.solutions(_index_value(index, t))
                if not sols:
                    return finish(None, 'no_points', True)
                sol_lists.append(sols)
            leaves_degree = [0]
            assign = []

            def rec(pos):
                if result[0] is not None or state['capped']:
                    return
                _check_deadline(deadline)
                # 先核限再计数：结点数停在上限，不越界。
                if state['nodes'] >= _MAX_NODES_TOTAL or (
                        leaves_degree[0] >= _MAX_LEAVES_PER_DEGREE
                        or state['leaves'] >= _MAX_LEAVES_TOTAL):
                    state['capped'] = True
                    return
                state['nodes'] += 1
                if pos == degree + 1:
                    leaves_degree[0] += 1
                    state['leaves'] += 1
                    try_candidate(list(assign), degree)
                    return
                cands = sol_lists[pos]
                if pos:
                    pred = predicted_best(assign, pos)

                    def score(tup, pred=pred):
                        dist = sum(abs(a - b) for a, b in zip(tup, pred))
                        return (0 if tup == pred else 1, dist,
                                max((abs(v - l) for v in tup), default=0),
                                sum(abs(v - l) for v in tup), tup)

                    cands = sorted(cands, key=score)
                for tup in cands:
                    assign.append(tup)
                    rec(pos + 1)
                    assign.pop()
                    if result[0] is not None or state['capped']:
                        return

            rec(0)
            if result[0] is not None:
                return finish(result[0], 'found', True)
            if state['capped']:
                break
    except _Timeout:
        state['timed_out'] = True
    except (_Resource, TooLarge):
        return finish(None, 'resource_limit', True)
    if result[0] is not None:
        return finish(result[0], 'found', True)
    reason = 'timeout' if state['timed_out'] else (
        'search_limit' if state['capped'] else 'no_family_found')
    return finish(None, reason, True)


def search(goal_f, domain='natural', deadline=None, stats=None):
    """普通目标搜索：k 从小到大，按类 fit_family 后整节点核验。

    返回经 qinvariant.verify 核验的 difference_induction 节点或 None；
    stats 记 attempted/reason/k/classes/trials 与各族真实用量汇总。
    """
    info = stats if isinstance(stats, dict) else {}
    agg = {'trials': 0, 'point_attempts': 0, 'enhance_attempts': 0,
           'tracks': 0, 'leaves': 0}

    def finish(node, reason, attempted, k=None):
        info.update(attempted=attempted, reason=reason, k=k,
                    classes=k if node is not None else 0,
                    trials=agg['trials'],
                    point_attempts=agg['point_attempts'],
                    enhance_attempts=agg['enhance_attempts'],
                    tracks=agg['tracks'], leaves=agg['leaves'])
        return node

    if domain not in ('natural', 'positive'):
        return finish(None, 'inapplicable:domain', False)
    try:
        _parse_goal(goal_f, domain)
    except ValueError as e:
        return finish(None, f'inapplicable:{e}'[:500], False)
    from . import qinvariant
    l = 1 if domain == 'positive' else 0
    last_reason = 'no_difference_found'
    for k in range(1, _MAX_K + 1):
        if deadline is not None and time.monotonic() > deadline:
            return finish(None, 'timeout', True, k)
        branches = []
        failed_reason = None
        for r in range(k):
            index = _trim_row([l + r, k])
            bstats = {}
            rows = fit_family(goal_f, domain, index, deadline, stats=bstats)
            for key in agg:
                agg[key] += int(bstats.get(key, 0) or 0)
            if rows is None:
                failed_reason = str(bstats.get('reason', 'no_family_found'))
                break
            branches.append(rows)
        if branches and len(branches) == k:
            node = {'rule': 'difference_induction', 'k': k,
                    'branches': branches}
            agg['trials'] += 1
            try:
                if deadline is not None and time.monotonic() > deadline:
                    return finish(None, 'timeout', True, k)
                if qinvariant.verify(node, (), (), goal_f, domain) is True:
                    return finish(node, 'found', True, k)
                last_reason = 'verify_failed'
            except TooLarge:
                return finish(None, 'resource_limit', True, k)
            except (ValueError, TypeError, KeyError, ArithmeticError,
                    RecursionError) as e:
                last_reason = f'verify_failed:{e}'[:500]
            continue
        last_reason = failed_reason or last_reason
        if failed_reason == 'timeout':
            return finish(None, 'timeout', True, k)
        if failed_reason == 'resource_limit':
            return finish(None, 'resource_limit', True, k)
    return finish(None, last_reason, True)


def _interval_applicable(goal_f, domain):
    """区间分类的通用适用性：域与目标形状合法且每个原子对 n 至多一次。"""
    if domain not in ('natural', 'positive'):
        return False, 'inapplicable:domain'
    try:
        n_var, _ws, atoms = _parse_goal(goal_f, domain)
    except Exception as e:
        return False, f'inapplicable:{e}'[:500]
    if any(mon.count(n_var) > 1 for p, _op in atoms for mon in p):
        return False, 'inapplicable:n_degree'
    return True, ''


def search_both(goal_f, domain='natural', deadline=None, stats=None):
    """共用总截止地依次尝试区间分类与差分轨道；返回经核验的节点或 None。

    总截止 ``deadline``（绝对单调秒，None 表示不限）由调用方给出，
    两条路线都不越过它。区间适用时先用首片（至多总剩余的 30% 且
    至多 0.6 秒）尝试 ``qinterval_search.search``；未解再用剩余时间
    尝试差分轨道 ``search``；差分已结束而区间仅因首片截止未判定时，
    用剩余时间重试区间一次。区间命中在毫秒级返回时差分不启动；
    区间先行耗尽内部限额时差分得到全部剩余时间。

    ``stats`` 顶层保持差分入口的字段（attempted/reason/k/classes/
    trials/point_attempts/enhance_attempts/tracks/leaves/time），其中
    ``time`` 为两条路线总耗时、``trials`` 为两条路线核验次数之和，
    并以 ``rule`` 区分命中路线，以 ``interval``/``difference``
    子字典分别记录两条路线的 attempted/reason/计数/时间。失败时
    ``reason`` 区分两条路线的成因（区间不适用时沿用差分原因）。
    """
    info = stats if isinstance(stats, dict) else {}
    start = time.monotonic()
    istats = {'attempted': False, 'reason': 'not_started',
              'trials': 0, 'time': 0.0}
    dstats = {'attempted': False, 'reason': 'not_started', 'k': None,
              'classes': 0, 'trials': 0, 'point_attempts': 0,
              'enhance_attempts': 0, 'tracks': 0, 'leaves': 0, 'time': 0.0}

    def finish(node, reason, rule):
        classes = 1 if rule == 'interval_induction' else int(
            dstats.get('classes', 0) or 0)
        info.update(attempted=bool(istats['attempted'] or dstats['attempted']),
                    reason=reason, rule=rule,
                    k=dstats.get('k') if rule == 'difference_induction' else None,
                    classes=classes,
                    trials=int(istats.get('trials', 0) or 0)
                    + int(dstats.get('trials', 0) or 0),
                    point_attempts=int(dstats.get('point_attempts', 0) or 0),
                    enhance_attempts=int(dstats.get('enhance_attempts', 0) or 0),
                    tracks=int(dstats.get('tracks', 0) or 0),
                    leaves=int(dstats.get('leaves', 0) or 0),
                    time=time.monotonic() - start,
                    interval=dict(istats), difference=dict(dstats))
        return node

    if domain not in ('natural', 'positive'):
        istats['reason'] = dstats['reason'] = 'inapplicable:domain'
        return finish(None, 'inapplicable:domain', None)

    def run_interval(run_deadline):
        from . import qinterval_search
        sub = {}
        t0 = time.monotonic()
        try:
            node = qinterval_search.search(goal_f, domain, run_deadline, sub)
        except TooLarge as e:
            sub = {'attempted': True,
                   'reason': ('resource_limit:TooLarge:%s' % e)[:500],
                   'trials': 0}
            node = None
        istats['attempted'] = bool(istats['attempted']
                                   or sub.get('attempted', False))
        istats['reason'] = str(sub.get('reason', 'not_found'))
        istats['trials'] = int(istats.get('trials', 0) or 0) + int(
            sub.get('trials', 0) or 0)
        istats['time'] = float(istats.get('time', 0.0) or 0.0) + (
            time.monotonic() - t0)
        return node

    def run_difference():
        sub = {}
        t0 = time.monotonic()
        try:
            node = search(goal_f, domain, deadline=deadline, stats=sub)
        except TooLarge as e:
            sub = {'attempted': True,
                   'reason': ('resource_limit:TooLarge:%s' % e)[:500]}
            node = None
        for key in ('attempted', 'reason', 'k', 'classes', 'trials',
                    'point_attempts', 'enhance_attempts', 'tracks', 'leaves'):
            if key in sub:
                dstats[key] = sub[key]
        dstats['time'] = time.monotonic() - t0
        return node

    applicable, why = _interval_applicable(goal_f, domain)
    if not applicable:
        istats['reason'] = why
    else:
        now = time.monotonic()
        if deadline is None:
            first_deadline = now + _INTERVAL_FIRST_CAP_S
        else:
            total = deadline - now
            if total <= 0:
                first_deadline = deadline
            else:
                first_deadline = min(
                    deadline,
                    now + min(_INTERVAL_FIRST_CAP_S,
                              total * _INTERVAL_FIRST_FRACTION))
        node = run_interval(first_deadline)
        if node is not None:
            return finish(node, 'found', 'interval_induction')

    dnode = run_difference()
    if dnode is not None:
        return finish(dnode, 'found', 'difference_induction')

    if applicable and istats['reason'] == 'deadline' and (
            deadline is None or time.monotonic() < deadline):
        retry_deadline = (deadline if deadline is not None
                          else time.monotonic() + _INTERVAL_RETRY_S)
        node = run_interval(retry_deadline)
        if node is not None:
            return finish(node, 'found', 'interval_induction')

    if not applicable:
        reason = str(dstats.get('reason') or 'no_difference_found')
    else:
        reason = 'interval:%s;difference:%s' % (
            istats['reason'], dstats.get('reason', 'not_started'))
    return finish(None, reason, None)


def evaluate(node, goal_f, domain, n_value):
    """先经 qinvariant.verify 核验，再以二项式式逐类求值见证元组。"""
    if type(n_value) is not int:
        raise ValueError('n_value 须为真整数')
    if domain not in ('natural', 'positive'):
        raise ValueError('差分轨道只适用于 natural/positive 域')
    from . import qinvariant
    if qinvariant.verify(node, (), (), goal_f, domain) is not True:
        raise ValueError('差分轨道节点核验未通过')
    l = 1 if domain == 'positive' else 0
    if n_value < l:
        raise ValueError('n 不在变量域内')
    k = node['k']
    r = (n_value - l) % k
    t = (n_value - l) // k
    branch = node['branches'][r]
    return tuple(_eval_row(row, t) for row in branch)


def evaluate_certificate(cert, n_value):
    """从已核验全证书前向构造 n 处见证元组（公开简易入口）。

    cert 为 qcheck 证书 dict 或 JSON 路径；内部经 compile_context +
    prepare 得到 wrapped ForAll 目标，并以 qcheck.verify 按原题复核
    （含 gamma/params 非空拒绝），通过后按证书规则分派求值：
    ``difference_induction`` 委托 ``evaluate`` 的逐类二项式求值，
    ``interval_induction`` 委托 ``qinterval_search.evaluate``
    并只返回见证元组（丢弃其区间下标 t）。
    """
    if isinstance(cert, (str, Path)):
        try:
            cert = json.loads(Path(cert).read_text(encoding='utf-8'))
        except (OSError, ValueError) as e:
            raise ValueError(f'证书文件无法读取：{e}') from None
    if not isinstance(cert, dict) or set(cert) != {'goal', 'given', 'domain', 'proof'}:
        raise ValueError('证书字段不合法，须为 goal/given/domain/proof')
    goal, given, domain = cert['goal'], cert['given'], cert['domain']
    if not isinstance(goal, str) or not isinstance(given, str) \
            or not isinstance(domain, str):
        raise ValueError('证书 goal/given/domain 应为文本')
    proof = cert['proof']
    if not isinstance(proof, dict) or set(proof) != {'kind', 'tree'} \
            or proof.get('kind') != 'proved':
        raise ValueError('须为 proved 证明证书')
    tree = proof['tree']
    if not isinstance(tree, dict) or tree.get('rule') not in (
            'difference_induction', 'interval_induction'):
        raise ValueError('非辅助不变量/区间分类证书：'
                         'proof.tree.rule 须为 difference_induction 或 '
                         'interval_induction')
    if type(n_value) is not int:
        raise ValueError('n_value 须为真整数')
    encoded, premises, _ = compile_context(goal, given)
    gamma, wrapped, params, _wrapped_vars = prepare(
        parse_formula(encoded), parse_given(premises))
    if gamma or params:
        raise ValueError('辅助不变量/区间分类不接受额外前提或自由参数')
    from . import qcheck
    if qcheck.verify(goal, cert, given=given, domain=domain) is not True:
        raise ValueError('证书核验未通过')
    if tree['rule'] == 'interval_induction':
        from . import qinterval_search
        _t, witnesses = qinterval_search.evaluate(
            tree, wrapped, domain, n_value)
        return witnesses
    return evaluate(tree, wrapped, domain, n_value)
