"""可变宽度区间分类 ``interval_induction`` 的有界搜索（不拥有证明权限）。

搜索只提议候选节点；每个候选都必须先通过 ``qinterval_check.verify``
（其内两次调用 ``qinvariant.verify_family``）才返回，核验失败、间隙或
非法外推一律丢弃。样本点只用于提议候选，绝不作为证明依据。

目标口径同核验端：``ForAll(n, Exists(w1, ..., body))``、空前提与参数、
``natural``/``positive`` 域、原子 ``=``/``>=``/``>`` 合取，且每个原子对
``n`` 至多一次。不按变量名、题目系数或某个幂次分派：变量与原子全部从
目标绑定读出。

候选生成分两相（均有局部硬限并周期检查绝对单调 ``deadline``）：

1. 相邻点链：从域下界 ``l`` 起，用有界小整数见证盒逐个 ``t`` 解对 ``n``
   至多一次的线性整系数等式/不等式交集，得到该见证的整点区间
   ``[lo,hi]``；若区间覆盖当前未覆盖起点 ``s``，取下一步起点 ``hi+1``。
   得到 ``P(t)`` 起点序列与见证值序列后，用初差分插值出低次候选。
2. 低复杂度轨道：按总复杂度递增枚举每条见证的低次初差分轨道，对每个
   ``t`` 同样解出整数区间；要求首区间始于 ``l``、诸 ``lo`` 严格增且
   相邻区间无间隙（重叠或相接允许），再由 ``lo`` 序列或 ``hi+1`` 移位
   序列插值 ``P`` 候选。

任一相找到经核验的节点即返回；耗尽限额或到期只返回 ``None``，不作任何
否定结论。``stats`` 字典写入 ``attempted``、``reason`` 与 ``trials``
（实际送核验的候选数）。
"""
from __future__ import annotations

import heapq
import math
import time
from itertools import product

from .qinterval_check import verify as _verify_interval
from .qrecurrence import _parse_goal

_MAX_SAMPLES = 10           # 提议候选用的 t=0..9 样本（不是证明）
_MAX_DEGREE = 5             # 插值候选的最高次数
_MAX_VERIFY_ATTEMPTS = 80
_MAX_DFS_NODES = 3000
_MAX_POINT_EVALUATIONS = 160000
_MAX_DFS_BRANCHES = 16
_MAX_ORBIT_JOINT = 20000
_MAX_EVAL_BITS = 2048


class _Deadline(Exception):
    pass


class _Budget(Exception):
    pass


def _seq_value(diffs, t):
    """初差分序列在 t 处的值：sum_j c_j*binom(t,j)。"""
    total = 0
    for j, c in enumerate(diffs):
        if c and t >= j:
            total += c * math.comb(t, j)
    return total


def _canonical(diffs):
    out = list(diffs)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out or [0]


def _diffs_from_values(vals):
    """由 t=0..d 的值求初差分（逐次差分的首项）。"""
    row = list(vals)
    out = []
    while row:
        out.append(row[0])
        row = [row[i + 1] - row[i] for i in range(len(row) - 1)]
    return _canonical(out)


def _matches(diffs, vals):
    return all(_seq_value(diffs, t) == v for t, v in enumerate(vals))


def _candidate_diffs(vals, deg_min, deg_max, first=None):
    """能精确重现整个样本序列的低次初差分候选（按次数递增、去重）。"""
    out, seen = [], set()
    for d in range(deg_min, deg_max + 1):
        if d >= len(vals):
            break
        diffs = _diffs_from_values(vals[:d + 1])
        if first is not None and diffs[0] != first:
            continue
        key = tuple(diffs)
        if key in seen:
            continue
        seen.add(key)
        if _matches(diffs, vals):
            out.append(diffs)
    return out


def _ceil_div(a, b):
    """ceil(a/b)，要求 b>0。"""
    return -((-a) // b)


def _interval(atoms, n_var, ws, w_vals, l):
    """固定见证值后，解对 n 至多一次的整系数原子交集。

    返回 ``(lo, hi)``（``hi is None`` 表示无上界），无整点解返回 ``None``。
    每个原子先写成 ``A*n+B``（含 ``n*w`` 乘积项在内）；``>`` 化为 ``>=1``，
    用到该式在整数点取整数值。
    """
    env = dict(zip(ws, w_vals))
    lo, hi = l, None
    for p, op in atoms:
        a_coeff = b_coeff = 0
        for mon, coeff in p.items():
            if coeff.denominator != 1:
                return None
            n_exp = mon.count(n_var)
            if n_exp > 1:
                return None
            val = coeff.numerator
            for ch in mon:
                if ch != n_var:
                    val *= env[ch]
            if n_exp:
                a_coeff += val
            else:
                b_coeff += val
        if op == '=':
            if a_coeff == 0:
                if b_coeff != 0:
                    return None
            else:
                if b_coeff % a_coeff != 0:
                    return None
                v = -b_coeff // a_coeff
                lo = max(lo, v)
                hi = v if hi is None else min(hi, v)
        else:
            if op == '>':
                b_coeff -= 1
            if a_coeff > 0:
                lo = max(lo, _ceil_div(-b_coeff, a_coeff))
            elif a_coeff < 0:
                # A<0 时 A*n+B>=0 等价于 n<=floor((-B)/A)（Python // 即 floor）。
                cand = (-b_coeff) // a_coeff
                hi = cand if hi is None else min(hi, cand)
            elif b_coeff < 0:
                return None
        if hi is not None and lo > hi:
            return None
    return lo, hi


def _component_candidates(l):
    """单个见证分量的低复杂度初差分轨道（按复杂度排序）。

    只在样本 t=0.._MAX_SAMPLES-1 上预筛：样本值低于域下界的分量不可能
    成为全称轨道的一部，直接剔除。这只是候选剪枝，最终仍由核验器判定
    对一切 t 的域条件。
    """
    raw = []

    def add(diffs):
        key = tuple(diffs)
        if key not in raw:
            raw.append(key)

    for b in range(l, l + 6):
        add((b,))
    for b in range(l, l + 4):
        for a in (-3, -2, -1, 1, 2, 3):
            add((b, a))
    for b in range(l, l + 3):
        for a in (-2, -1, 0, 1, 2):
            for c in (-2, -1, 1, 2):
                add((b, a, c))
    for b in range(l, l + 2):
        for a in (-1, 0, 1):
            for c in (-1, 0, 1):
                for d in (-6, -2, -1, 1, 2, 6):
                    add((b, a, c, d))
    out = []
    for diffs in raw:
        values = tuple(_seq_value(diffs, t) for t in range(_MAX_SAMPLES))
        if any(v < l or abs(v).bit_length() > 4096 for v in values):
            continue
        cost = (4 * (len(diffs) - 1)
                + sum(abs(x) for x in diffs[1:])
                + abs(diffs[0] - l))
        out.append((diffs, cost, values))
    out.sort(key=lambda item: (item[1], item[0]))
    return out


def _joint_indices(comp_lists):
    """按总复杂度非递减地枚举各分量候选下标的元组（堆上最近邻展开）。"""
    m = len(comp_lists)
    if m == 0 or any(not comp for comp in comp_lists):
        return
    costs = [[c[1] for c in comp] for comp in comp_lists]
    start = (0,) * m
    heap = [(sum(costs[j][0] for j in range(m)), start)]
    seen = {start}
    while heap:
        total, idx = heapq.heappop(heap)
        yield idx
        for j in range(m):
            if idx[j] + 1 < len(comp_lists[j]):
                nxt = list(idx)
                nxt[j] += 1
                nxt = tuple(nxt)
                if nxt not in seen:
                    seen.add(nxt)
                    heapq.heappush(
                        heap,
                        (total - costs[j][idx[j]] + costs[j][nxt[j]], nxt))


def search(goal, domain, deadline, stats=None):
    """返回经核验的 interval_induction 节点或 None。

    ``deadline`` 为绝对单调时钟秒（``time.monotonic()`` 基准），``None``
    表示不设截止（仍受局部硬限）。``stats`` 若为字典，写入
    ``attempted``/``reason``/``trials``。
    """
    info = stats if isinstance(stats, dict) else {}
    state = {'trials': 0, 'budget': False, 'seen': set(), 'evals': 0}

    def finish(node, reason, attempted):
        info.update(attempted=bool(attempted), reason=reason,
                    trials=state['trials'])
        return node

    if deadline is not None and (
            isinstance(deadline, bool)
            or not isinstance(deadline, (int, float))
            or (isinstance(deadline, float) and not math.isfinite(deadline))):
        return finish(None, 'inapplicable:deadline', False)

    def check_deadline():
        if deadline is not None and time.monotonic() >= deadline:
            raise _Deadline()

    if not isinstance(domain, str) or domain not in ('natural', 'positive'):
        return finish(None, 'inapplicable:domain', False)
    l = 1 if domain == 'positive' else 0
    try:
        check_deadline()
    except _Deadline:
        return finish(None, 'deadline', False)
    try:
        n_var, ws, atoms = _parse_goal(goal, domain)
    except Exception as exc:
        return finish(None, f'inapplicable:goal:{str(exc)[:60]}', False)
    if any(mon.count(n_var) > 1 for p, _op in atoms for mon in p):
        return finish(None, 'inapplicable:n_degree', False)
    m = len(ws)

    def try_node(index_diffs, rows_diffs):
        """送独立核验；通过返回节点，否则 None（去重，上限封顶）。"""
        key = (tuple(index_diffs), tuple(tuple(r) for r in rows_diffs))
        if key in state['seen']:
            return None
        state['seen'].add(key)
        if state['trials'] >= _MAX_VERIFY_ATTEMPTS:
            state['budget'] = True
            return None
        check_deadline()
        state['trials'] += 1
        node = {'rule': 'interval_induction',
                'index': list(index_diffs),
                'rows': [list(r) for r in rows_diffs]}
        try:
            if _verify_interval(node, (), (), goal, domain) is True:
                return node
        except Exception:
            return None
        return None

    def process_sequence(starts, w_seq):
        """由样本序列插值 P 与各见证分量，逐一送核验。"""
        p_cands = _candidate_diffs(starts, 1, _MAX_DEGREE, first=l)
        if not p_cands:
            return None
        f_cands = []
        for j in range(m):
            col = [w_seq[t][j] for t in range(len(w_seq))]
            cands = _candidate_diffs(col, 0, _MAX_DEGREE)
            if not cands:
                return None
            f_cands.append(cands)
        for rows_diffs in product(*f_cands):
            for index_diffs in p_cands:
                node = try_node(index_diffs, rows_diffs)
                if node is not None:
                    return node
        return None

    # -- 第一相：相邻点链（见证盒 + 区间交集 + 插值） ----------------------
    def dfs_candidates(s):
        if m == 1:
            hi_val = max(l + 64, min(s + 64, l + 8192))
        elif m == 2:
            hi_val = max(l + 20, min(s + 8, l + 56))
        else:
            hi_val = max(l + 12, min(s + 4, l + 32))
        while hi_val > l and (hi_val - l + 1) ** m > 40000:
            hi_val -= 1
        found = []
        for w_vals in product(range(l, hi_val + 1), repeat=m):
            state['evals'] += 1
            if state['evals'] > _MAX_POINT_EVALUATIONS:
                state['budget'] = True
                raise _Budget()
            if state['evals'] % 1024 == 0:
                check_deadline()
            inter = _interval(atoms, n_var, ws, w_vals, l)
            if inter is None:
                continue
            lo, hi = inter
            if hi is None or not (lo <= s <= hi):
                continue
            found.append((hi, w_vals))
        found.sort(key=lambda item: (item[0], item[1]))
        selected, per_hi = [], {}
        for hi, w_vals in found:
            if per_hi.get(hi, 0) >= 3:
                continue
            per_hi[hi] = per_hi.get(hi, 0) + 1
            selected.append((w_vals, hi))
            if len(selected) >= _MAX_DFS_BRANCHES:
                break
        return selected

    dfs_nodes = [0]

    def dfs(t, s, starts, w_seq):
        dfs_nodes[0] += 1
        if dfs_nodes[0] > _MAX_DFS_NODES:
            state['budget'] = True
            raise _Budget()
        check_deadline()
        if t == _MAX_SAMPLES:
            return process_sequence(starts, w_seq)
        for w_vals, hi in dfs_candidates(s):
            starts.append(s)
            w_seq.append(w_vals)
            got = dfs(t + 1, hi + 1, starts, w_seq)
            starts.pop()
            w_seq.pop()
            if got is not None:
                return got
        return None

    try:
        try:
            node = dfs(0, l, [], [])
        except _Budget:
            node = None
        if node is not None:
            return finish(node, 'found', True)

        # -- 第二相：低复杂度轨道枚举 -----------------------------------
        comp = _component_candidates(l)
        comp_lists = [comp] * m
        examined = 0
        for idx in _joint_indices(comp_lists):
            examined += 1
            if examined > _MAX_ORBIT_JOINT:
                state['budget'] = True
                break
            if examined % 32 == 0:
                check_deadline()
            rows_diffs = [comp_lists[j][idx[j]][0] for j in range(m)]
            cols = [comp_lists[j][idx[j]][2] for j in range(m)]
            intervals = []
            ok = True
            for t in range(_MAX_SAMPLES):
                w_vals = tuple(cols[j][t] for j in range(m))
                inter = _interval(atoms, n_var, ws, w_vals, l)
                if inter is None:
                    ok = False
                    break
                lo, hi = inter
                if t == 0:
                    if lo != l:
                        ok = False
                        break
                else:
                    prev_lo, prev_hi = intervals[-1]
                    if lo <= prev_lo:
                        ok = False
                        break
                    if prev_hi is not None and lo > prev_hi + 1:
                        ok = False  # 相邻样本区间之间有间隙
                        break
                intervals.append((lo, hi))
            if not ok:
                continue
            p_seqs = [[lo for lo, _hi in intervals]]
            if all(hi is not None for _lo, hi in intervals):
                shifted = [l] + [intervals[t - 1][1] + 1
                                  for t in range(1, _MAX_SAMPLES)]
                if all(shifted[i] < shifted[i + 1]
                       for i in range(len(shifted) - 1)):
                    p_seqs.append(shifted)
            p_cands, seen_p = [], set()
            for seq in p_seqs:
                for diffs in _candidate_diffs(seq, 1, _MAX_DEGREE, first=l):
                    if tuple(diffs) not in seen_p:
                        seen_p.add(tuple(diffs))
                        p_cands.append(diffs)
            for index_diffs in p_cands:
                node = try_node(index_diffs, rows_diffs)
                if node is not None:
                    return finish(node, 'found', True)
    except _Deadline:
        return finish(None, 'deadline', True)
    return finish(None, 'limit' if state['budget'] else 'not_found', True)


def evaluate(node, goal, domain, n_value):
    """先核验节点，再由单调性二分反求 t，输出 ``(t, 见证元组)``。

    核验不通过、``n_value`` 非真整数或不在域内、规模过大时抛 ValueError。
    二分利用已核验的 ``ΔP>=1``：``P(t)>=l+t``，故 ``t`` 落在
    ``[0, n_value-l]`` 且 ``P`` 严格递增，最大满足 ``P(t)<=n_value`` 的
    ``t`` 即所在区间下标。
    """
    if _verify_interval(node, (), (), goal, domain) is not True:
        raise ValueError('节点未通过区间分类核验')
    if type(n_value) is not int:
        raise ValueError('n_value 必须是真整数')
    if abs(n_value).bit_length() > _MAX_EVAL_BITS:
        raise ValueError('n_value 规模过大，拒绝求值')
    _n_var, ws, atoms = _parse_goal(goal, domain)
    l = 1 if domain == 'positive' else 0
    if n_value < l:
        raise ValueError('n 不在变量域内')
    index = node['index']
    lo_t, hi_t = 0, n_value - l
    while lo_t < hi_t:
        mid = (lo_t + hi_t + 1) // 2
        if _seq_value(index, mid) <= n_value:
            lo_t = mid
        else:
            hi_t = mid - 1
    witnesses = tuple(_seq_value(row, lo_t) for row in node['rows'])
    # 已核验节点应保证区间内处处成立；此处只是构造一致性检查。
    inter = _interval(atoms, _n_var, ws, witnesses, l)
    if inter is None or not (inter[0] <= n_value
                              and (inter[1] is None or n_value <= inter[1])):
        raise ValueError('构造结果不满足正文')
    return lo_t, witnesses
