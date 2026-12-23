"""实验模板。素数初始倍数的有限计数/余数碰撞局部引理：有界搜索（不拥有证明权限）。

搜索只提议证书参数（两变坐标集合、固定坐标常数与阈值），每个候选都先交
``qcollision_check.verify`` 独立重放，通过才返回。
阈值以下的素数见证用分半枚举独立寻找（``Q<p^2`` 是必要条件，故枚举在
该界内完备；找不到即是该素数处命题为假的有限证据）。

被搜索的模板只有一族（完整数学口径见核验端文档）：``pair``——两个
变坐标、区间 ``[0,(p-1)/2]``，其余坐标固定且 ``C0>0``，仅由两集合鸽巢、
差分因式、素数整除与严格界证明。原先考虑的 ``sumset`` 路线（迭代
Cauchy-Davenport 大小界）不在项目白名单中，不再搜索。

固定常数只搜索有界小值（其余坐标中恰一个取最小权重的坐标之值 1、其余
取 0），因为计数论证对目标残数无偏好，更大常数只会增大 ``C0`` 使严格
上界更难。搜索返回 ``None`` 只表示本次预算内未找到经核验的证书（或下述
小素数有限反例），不作否定性数学结论。

``discover(weights, **budgets)`` 的预算键：``deadline``（绝对单调时钟）、
``time_limit``/``timeout``（秒）、``max_candidates``（别名
``candidate_limit``/``max_attempts``）、``max_small_tuples``、
``max_threshold``、``max_constant``、``stats``（出参字典），也可传
``budgets={...}`` 字典。未知键抛 ``TypeError``，已知键取值不合法抛
``ValueError``。
"""
from __future__ import annotations

import math
import time
from itertools import combinations

from .qcollision_check import _primes_upto, _quad_ok, validate_weights, verify

_DEFAULT_TIME_LIMIT = 10.0
_DEFAULT_MAX_CANDIDATES = 400
_DEFAULT_MAX_SMALL_TUPLES = 300000
_DEFAULT_MAX_THRESHOLD = 256
_RULE = 'prime_multiple_collision'
_PRECHECK_PRIMES = (2, 3, 5, 7)

_BUDGET_KEYS = {'deadline', 'time_limit', 'timeout', 'max_candidates',
                'candidate_limit', 'max_attempts', 'candidate_budget',
                'max_small_tuples', 'small_tuple_limit', 'max_tuples',
                'tuple_limit', 'max_threshold', 'threshold_limit',
                'threshold_cap', 'max_constant', 'stats', 'budgets'}


class _Deadline(Exception):
    pass


class _Budget(Exception):
    pass


class _Found(Exception):
    pass


def _parse_budgets(budgets):
    if 'budgets' in budgets:
        nested = budgets['budgets']
        if not isinstance(nested, dict):
            raise TypeError('budgets 必须为字典')
        budgets = {**nested,
                   **{k: v for k, v in budgets.items() if k != 'budgets'}}
    unknown = set(budgets) - _BUDGET_KEYS
    if unknown:
        raise TypeError('未知预算键：%s' % ', '.join(sorted(unknown)))
    stats = budgets.get('stats')
    if stats is not None and not isinstance(stats, dict):
        raise TypeError('stats 必须为字典')

    def _limit(names, default, lo, hi, what):
        value = default
        for name in names:
            if name in budgets:
                value = budgets[name]
                break
        if type(value) is not int or not lo <= value <= hi:
            raise ValueError('%s 必须为 %d..%d 的真整数' % (what, lo, hi))
        return value

    deadline = budgets.get('deadline')
    if deadline is not None:
        if isinstance(deadline, bool) or not isinstance(deadline, (int, float)) \
                or (isinstance(deadline, float) and not math.isfinite(deadline)):
            raise ValueError('deadline 不合法')
        deadline = float(deadline)
    else:
        limit = budgets.get('time_limit', budgets.get(
            'timeout', _DEFAULT_TIME_LIMIT))
        if isinstance(limit, bool) or not isinstance(limit, (int, float)) \
                or (isinstance(limit, float) and not math.isfinite(limit)) \
                or not 0 < float(limit) <= 600:
            raise ValueError('time_limit 必须在 (0,600] 内')
        deadline = time.monotonic() + float(limit)
    return {
        'deadline': deadline,
        'stats': stats,
        'max_candidates': _limit(
            ('max_candidates', 'candidate_limit', 'max_attempts',
             'candidate_budget'),
            _DEFAULT_MAX_CANDIDATES, 0, 100000, 'max_candidates'),
        'max_small_tuples': _limit(
            ('max_small_tuples', 'small_tuple_limit', 'max_tuples',
             'tuple_limit'),
            _DEFAULT_MAX_SMALL_TUPLES, 0, 10000000, 'max_small_tuples'),
        'max_threshold': _limit(
            ('max_threshold', 'threshold_limit', 'threshold_cap'),
            _DEFAULT_MAX_THRESHOLD, 2, 10000, 'max_threshold'),
        'max_constant': _limit(
            ('max_constant',), 1, 0, 1000000, 'max_constant'),
    }


def _templates(weights, max_constant):
    """按复杂度排序的模板族（变坐标集合、fixed、distinguished）。"""
    dim = len(weights)
    out = []
    # pair：仅最小的正 C0 可能最优（同一变坐标对只取最小权重固定坐标=1）。
    for varying in combinations(range(dim), 2):
        rest = [i for i in range(dim) if i not in varying]
        if not rest or max_constant < 1:
            continue
        weight_sum = sum(weights[i] for i in varying)
        if weight_sum > 4:  # 上界二次式首项系数非正，计数模板必然失败
            continue
        chosen = min(rest, key=lambda i: (weights[i], i))
        fixed = [None if i in varying else (1 if i == chosen else 0)
                 for i in range(dim)]
        out.append((2, weight_sum, weights[chosen], varying, fixed, None,
                    'pair'))
    out.sort(key=lambda t: (t[0], t[1], t[2],
                            max(weights[i] for i in t[3]), t[3]))
    return [{'varying': list(varying), 'fixed': list(fixed),
             'distinguished': distinguished, 'family': family}
            for (_r, _s, _c, varying, fixed, distinguished, family) in out]


def _minimal_threshold(weights, template, max_threshold):
    """满足核验端计数前提的最小阈值；无则 None（与核验端公式逐字对应）。"""
    varying = template['varying']
    weight_sum = sum(weights[i] for i in varying)
    const_part = sum(weights[i] * c * c
                     for i, c in enumerate(template['fixed']) if c is not None)
    lower = max(2, max(weights[i] for i in varying))
    for threshold in range(lower, max_threshold + 1):
        start = threshold + 1
        quad = (4 - weight_sum, 2 * weight_sum,
                -weight_sum - 4 * const_part)
        if _quad_ok(quad[0], quad[1], quad[2], start):
            return threshold
    return None


class _Finder:
    """小素数直接见证的分半枚举（Q<p^2 界内完备），全局预算计数。"""

    def __init__(self, deadline, max_tuples):
        self.deadline = deadline
        self.max_tuples = max_tuples
        self.tuples = 0
        self.cache = {}

    def _check(self):
        self.tuples += 1
        if self.tuples > self.max_tuples:
            raise _Budget()
        if self.tuples % 1024 == 0 and time.monotonic() >= self.deadline:
            raise _Deadline()

    def _enumerate(self, weights_sub, limit_sq, emit):
        """递归枚举非负元组（部分 Q<limit_sq），逐个回调 emit(q, tuple)。"""

        def rec(pos, partial, current):
            self._check()
            if pos == len(weights_sub):
                emit(partial, tuple(current))
                return
            headroom = limit_sq - 1 - partial
            if headroom < 0:
                return
            top = math.isqrt(headroom // weights_sub[pos])
            for value in range(top + 1):
                current.append(value)
                rec(pos + 1, partial + weights_sub[pos] * value * value,
                    current)
                current.pop()

        rec(0, 0, [])

    def find(self, weights, prime):
        """返回 ('found', w) / ('none', None) / ('budget', None)。"""
        if prime in self.cache:
            return 'found', list(self.cache[prime])
        limit_sq = prime * prime
        split = len(weights) // 2
        left_weights, right_weights = weights[:split], weights[split:]
        best_any = {}
        best_nonzero = {}

        def emit_left(q, tup):
            residue = q % prime
            old = best_any.get(residue)
            if old is None or q < old[0]:
                best_any[residue] = (q, tup)
            if any(tup):
                old = best_nonzero.get(residue)
                if old is None or q < old[0]:
                    best_nonzero[residue] = (q, tup)

        found = []

        def emit_right(q_right, tup_right):
            need = (-q_right) % prime
            for store in (best_any, best_nonzero):
                hit = store.get(need)
                if hit is None:
                    continue
                total = hit[0] + q_right
                if 0 < total < limit_sq:
                    found.append(list(hit[1]) + list(tup_right))
                    raise _Found()
            return

        try:
            self._enumerate(left_weights, limit_sq, emit_left)
            self._enumerate(right_weights, limit_sq, emit_right)
        except _Found:
            pass
        except _Budget:
            return 'budget', None
        except _Deadline:
            return 'budget', None
        if found:
            self.cache[prime] = tuple(found[0])
            return 'found', found[0]
        return 'none', None


def discover(weights, **budgets):
    """搜索经独立核验的初始倍数碰撞证书；失败返回 None。

    ``budgets`` 见模块文档。``stats`` 字典（如提供）写入 ``attempted``、
    ``reason``、``candidates_tried``、``small_tuples_examined``。
    """
    cfg = _parse_budgets(budgets)
    stats = cfg['stats'] if isinstance(cfg['stats'], dict) else {}
    state = {'candidates': 0, 'reason': 'not_found', 'attempted': False,
             'budget_failed': False, 'threshold_none': 0}

    def finish(cert, reason):
        state['reason'] = reason
        stats.update(attempted=bool(state['attempted']), reason=reason,
                     candidates_tried=state['candidates'],
                     small_tuples_examined=finder.tuples
                     if finder is not None else 0)
        return cert

    finder = None
    try:
        wts = validate_weights(weights)
    except Exception:
        return finish(None, 'invalid_weights')

    def check_deadline():
        if time.monotonic() >= cfg['deadline']:
            raise _Deadline()

    finder = _Finder(cfg['deadline'], cfg['max_small_tuples'])
    try:
        check_deadline()
        # 小素数 2,3,5,7 的界内枚举完备：无见证即该素数处命题为假。
        for prime in _PRECHECK_PRIMES:
            status, _witness = finder.find(wts, prime)
            if status == 'none':
                state['attempted'] = True
                return finish(None, 'no_witness_prime:%d' % prime)
            if status == 'budget':
                break  # 预检不完备时仍可尝试模板（阈值以下按预算处理）
        templates = _templates(wts, cfg['max_constant'])
        for template in templates:
            check_deadline()
            if state['candidates'] >= cfg['max_candidates']:
                return finish(None, 'candidate_limit')
            state['candidates'] += 1
            state['attempted'] = True
            threshold = _minimal_threshold(
                wts, template, cfg['max_threshold'])
            if threshold is None:
                state['threshold_none'] += 1
                continue
            small = []
            failed = False
            for prime in _primes_upto(threshold):
                status, witness = finder.find(wts, prime)
                if status == 'none':
                    return finish(None, 'no_witness_prime:%d' % prime)
                if status == 'budget':
                    failed = True
                    state['budget_failed'] = True
                    break
                q = sum(a * x * x for a, x in zip(wts, witness))
                small.append([prime, list(witness), q // prime])
            if failed:
                continue
            cert = {'rule': _RULE, 'family': template['family'],
                    'varying': template['varying'],
                    'fixed': template['fixed'],
                    'distinguished': template['distinguished'],
                    'threshold': threshold, 'small': small}
            if verify(wts, cert) is True:
                return finish(cert, 'found')
    except _Deadline:
        return finish(None, 'deadline')
    if state['budget_failed']:
        reason = 'small_tuple_limit'
    elif state['candidates'] and \
            state['threshold_none'] == state['candidates']:
        reason = 'threshold_limit'
    elif state['candidates']:
        reason = state['reason']
    else:
        reason = 'no_template_candidate'
    return finish(None, reason)
