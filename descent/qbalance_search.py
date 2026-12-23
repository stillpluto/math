"""实验模板。通用余数界与具体缩小一步的有界搜索（发现侧，不拥有证明权限）。

接口（本子任务约定）：
  discover(weights, w=None, k=None, n=None, **budgets) -> JSON dict | None
  weights 同 descent.qbalance_check：list[int]，Q(x)=sum weights[i]*x_i^2，
  1<=dim<=6、正整数、拒绝 bool。非法输入返回 None，不抛异常。

模式：
  * 给定实例（w 与 k，可选 n）：对每个分量取模 k 的对称最小绝对剩余
    u（齐平取 +k/2；-k/2 同余且平方相同，核验器亦接受），作诊断
    evaluate_instance；诊断为 'descent' 时返回经独立核验的
    qbalance_instance 证书（u、k' 具体给出，便于后续与乘法恒等式
    组合），否则返回 None——单步失败是结论而非搜索不力，见
    evaluate_instance 的状态语义（最小代表元使 Q 在该剩余类中
    逐分量最小，故 Q(u_min) >= k^2 时同类无任何代表可缩小）。
  * 只给 w：依次试 k=2..max_k（预算 max_k，缺省 64）。
  * 只给 k（可选 n，固定 Q(w)/k 时须有 Q(r)=k*n）：以候选对称剩余
    向量 r（升幅枚举、预算 max_candidates 缺省 20000、时限
    time_limit_s 缺省 5 秒）取 w=r 搜索实例。
  * 不给实例：sum(weights) <= 4 时直接返回 qbalance_bound 证书
    （通用界，严格前提见 qbalance_check 文档）；sum > 4 时以剩余
    枚举（k=2..max_k 缺省 8、候选预算缺省 20000）找一个具体缩小
    实例，找不到返回 None（不作全称结论）。

预算别名：max_candidates/candidate_budget/max_trials；
time_limit_s/timeout_s/time_limit（时长，秒），deadline（单调时钟
绝对时刻，与既有搜索模块约定一致）。至少一项超出即停并返回 None。
时限一经提供必须是有限正数：<=0、nan、inf、bool、字符串或溢出
整数一律拒绝整次搜索（discover/find_counterexample 返回 None），
不回退缺省、不形成无超时截止；完全不提供时限时才用缺省 5 秒
（调用方默认行为不变）。

evaluate_instance(weights, w, k, n=None) 返回 JSON 诊断 dict（不抛
异常），status 取值：
  'descent'                         前提全满足且 0<Q(u)<k^2（可组合证书）
  'invalid_weights'/'invalid_input' 输入畸形
  'premise_n_mismatch'              给定 n 使 Q(w) != k*n
  'premise_Qw_not_divisible_by_k'   Q(w) % k != 0
  'premise_n_not_positive'          Q(w)=0（w=0）时 n=0
  'u_zero_no_positive_kprime'       u=0：Q(u)=0 给 k'=0；且由前提推论
                                    必有 k|n（全分量被 k 整除 -> k^2|Q(w)）
  'premise_k_dvd_n'                 k|n（u 非零但前提 P4 失败）
  'no_descent_equality_kprime_eq_k' Q(u)=k^2（临界等号；A=4 全半时
                                    同时有 k^2|Q(w) 的有限同余证据）
  'no_descent_q_u_gt_k2'            Q(u) > k^2
后三者与 u_zero 在同类最小性下确证该实例无缩小代表（u_zero 时同类
非零代表至少一分量 |u'_i|>=k，故 Q(u')>=k^2），但不构成对任何全称
命题的否定之外的涂写：通用界的正误仅由 sum(weights)<=4 与其反例
决定，见 find_counterexample。

find_counterexample(weights, max_k=8, max_candidates=20000, ...)
在有限枚举范围（k 与对称剩余、提升 w=r）内搜索满足前提
Q(w)=k*n、k∤n 但 Q(u_min) >= k^2 的实例，返回 evaluate 诊断加
'search' 预算记录；找到的是对'该权重通用界'的真反例（前提已逐项
验算，见测试中对其的独立重算），找不到只表示该范围无此实例。
绝不假设初始见证或乘法结构已存在：搜索只用给定/枚举的整数向量、
整除与对称剩余。
"""
from __future__ import annotations

import math
import time
from itertools import product

from . import qbalance_check as qc

_DEFAULT_MAX_CANDIDATES = 20000
_DEFAULT_TIME_LIMIT_S = 5.0


def _expired(deadline):
    return deadline is not None and time.monotonic() >= deadline


def _pop_alias(budgets, names, default=None):
    for name in names:
        if name in budgets:
            return budgets.pop(name)
    return default


def _budget_int(value, default):
    if type(value) is int and value > 0:
        return value
    return default


def _finite_positive(value):
    """有限正数（int/float，拒绝 bool）-> float；其余（含 inf/nan/<=0）-> None。"""
    if type(value) not in (int, float):
        return None
    try:
        out = float(value)
    except (OverflowError, ValueError):
        return None
    return out if math.isfinite(out) and out > 0 else None


def _deadline_from(budgets):
    """由预算别名得到单调时钟截止时刻。

    未提供任一时限时用缺省 _DEFAULT_TIME_LIMIT_S（调用方默认行为不变）。
    一旦提供了时限/deadline，必须是有限正数（拒绝 bool、字符串、
    <=0、nan、inf 及溢出整数）；不合格返回 None，由调用方拒绝整次
    搜索（discover 返回 None），绝不回退缺省、绝不形成无超时截止。
    """
    ends = []
    now = time.monotonic()
    dur = _pop_alias(budgets, ("time_limit_s", "timeout_s", "time_limit"))
    if dur is not None:
        parsed = _finite_positive(dur)
        if parsed is None:
            return None
        ends.append(now + parsed)
    else:
        ends.append(now + _DEFAULT_TIME_LIMIT_S)
    dl = budgets.pop("deadline", None)
    if dl is not None:
        parsed = _finite_positive(dl)
        if parsed is None:
            return None
        ends.append(parsed)
    return min(ends)


def _q(weights, x):
    return qc._q(weights, x)


def evaluate_instance(weights, w=None, k=None, n=None):
    """单个实例的缩小诊断（JSON dict，不抛异常，见模块 docstring 状态表）。"""
    base = {"status": "invalid_input", "weights": None, "w": None, "k": None,
            "n": None, "u": None, "q_w": None, "q_u": None,
            "k_prime_candidate": None, "sum_weights": None, "all_half": None,
            "generic_bound_sufficient": None, "reason": ""}
    ws = qc._valid_weights(weights)
    if ws is None:
        base["status"] = "invalid_weights"
        base["reason"] = "weights 必须是 1..6 维正整数列表（拒绝 bool）"
        return base
    base["weights"] = list(ws)
    base["sum_weights"] = sum(ws)
    base["generic_bound_sufficient"] = sum(ws) <= 4
    wv = qc._valid_vector(w, len(ws)) if w is not None else None
    if wv is None or not qc._is_int(k) or not (2 <= k <= qc._MAX_K) or \
            (n is not None and (not qc._is_int(n) or not (0 <= n <= qc._MAX_N))):
        base["reason"] = "w/k/n 不合法（k>1 整数，w 为同维整数向量）"
        return base
    base["w"] = list(wv)
    base["k"] = k
    u = [qc.symmetric_residue(v, k) for v in wv]
    q_w, q_u = _q(ws, wv), _q(ws, u)
    base.update({"u": list(u), "q_w": q_w, "q_u": q_u,
                 "all_half": all(2 * abs(v) == k for v in u),
                 "k_prime_candidate": q_u // k if q_u % k == 0 else None})
    if n is not None and q_w != k * n:
        base.update({"status": "premise_n_mismatch", "n": n,
                     "reason": "给定 n 使 Q(w) != k*n"})
        return base
    if q_w % k != 0:
        base.update({"status": "premise_Qw_not_divisible_by_k",
                     "reason": "Q(w) 不被 k 整除，前提 Q(w)=k*n 不可满足"})
        return base
    n_use = n if n is not None else q_w // k
    base["n"] = n_use
    if n_use <= 0:
        base.update({"status": "premise_n_not_positive",
                     "reason": "Q(w)=0（w=0）给出 n=0，非正整数"})
        return base
    if all(v == 0 for v in u):
        base.update({"status": "u_zero_no_positive_kprime",
                     "reason": "u=0 给 k'=0；且 k|w_i 全分量蕴含 "
                               "k^2|Q(w)=k*n 故 k|n，与前提 k∤n 矛盾；"
                               "同类非零代表 Q>=k^2，亦无缩小"})
        return base
    if n_use % k == 0:
        base.update({"status": "premise_k_dvd_n",
                     "reason": "k 整除 n，前提 P4 失败（全半等号与零情形由此混入）"})
        return base
    if q_u < k * k:
        # Q(u)==Q(w)==0 (mod k) 且 0<Q(u)<k^2，故 0<k'<k。
        base.update({"status": "descent",
                     "reason": "前提全满足，0<Q(u)<k^2 且 k|Q(u)："
                               "取 k'=Q(u)/k 得 0<k'<k"
                               + ("；通用界 A<=4 保证" if sum(ws) <= 4 else
                                  "；A>4 时仅靠实际余数直接验算")})
        return base
    if q_u == k * k:
        base.update({"status": "no_descent_equality_kprime_eq_k",
                     "reason": "Q(u)=k^2 给 k'=k 不缩小；A=4 全半时 "
                               "Q(w) mod k^2 应为 0（有限同余），与 k∤n 矛盾，"
                               "该状态在 A=4 全半下不应与前提共现"})
        return base
    base.update({"status": "no_descent_q_u_gt_k2",
                 "reason": "Q(u)>k^2；对称代表元逐分量最小，故同类任何 "
                           "代表 Q>=Q(u)>k^2，无缩小一步"})
    return base


def _symmetric_values(k):
    """模 k 的对称剩余代表全集（规范形：齐平取 +k/2）。"""
    return [qc.symmetric_residue(r, k) for r in range(k)]


def _search_residue_instance(weights, ks, max_candidates, deadline, expected_n=None):
    """在 w=r（r 为对称剩余向量）中找首个 descent 实例并返回证书。"""
    seen = 0
    dim = len(weights)
    for k in ks:
        values = _symmetric_values(k)
        for r in product(values, repeat=dim):
            seen += 1
            if seen > max_candidates or _expired(deadline):
                return None
            q_r = _q(weights, r)
            if q_r == 0 or q_r >= k * k or q_r % k != 0:
                continue
            if expected_n is not None and q_r != k * expected_n:
                continue
            try:
                cert = qc.instance_certificate(weights, list(r), k, n=expected_n)
            except ValueError:
                continue
            if qc.verify(weights, cert) is True:
                return cert
    return None


def find_counterexample(weights, max_k=8, max_candidates=_DEFAULT_MAX_CANDIDATES,
                        time_limit_s=_DEFAULT_TIME_LIMIT_S):
    """有限范围内找'前提满足但无缩小'的真反例诊断；无则 None（不作全称结论）。"""
    parsed_limit = _finite_positive(time_limit_s)
    ws = qc._valid_weights(weights)
    if ws is None or parsed_limit is None or \
            not qc._is_int(max_k) or not (2 <= max_k <= 64) or \
            not qc._is_int(max_candidates) or max_candidates <= 0:
        return None
    deadline = time.monotonic() + parsed_limit
    seen = 0
    dim = len(ws)
    for k in range(2, max_k + 1):
        for r in product(_symmetric_values(k), repeat=dim):
            seen += 1
            if seen > max_candidates or _expired(deadline):
                return None
            out = evaluate_instance(ws, list(r), k)
            if out["status"].startswith("no_descent"):
                out["search"] = {"max_k": max_k, "candidates_searched": seen,
                                 "max_candidates": max_candidates}
                return out
    return None


def discover(weights, w=None, k=None, n=None, **budgets):
    """发现局部缩小证书（见模块 docstring）；无则 None，绝不返回未验证书。"""
    try:
        return _discover(weights, w, k, n, budgets)
    except Exception:
        return None


def _discover(weights, w, k, n, budgets):
    # 兼容：第二位置为整数时按 k 解释；budgets/budget 字典作预算包合并。
    if type(w) is int and k is None:
        k, w = w, None
    for _key in ("budgets", "budget"):
        _nested = budgets.pop(_key, None)
        if isinstance(_nested, dict):
            for _name, _val in _nested.items():
                budgets.setdefault(_name, _val)
    if w is None:
        w = _pop_alias(budgets, ("witness", "vector", "x"))
    if k is None:
        k = _pop_alias(budgets, ("modulus", "divisor", "multiplier", "m"))
    if n is None:
        n = _pop_alias(budgets, ("target", "value"))
    max_candidates = _budget_int(
        _pop_alias(budgets, ("max_candidates", "candidate_budget", "max_trials")),
        _DEFAULT_MAX_CANDIDATES)
    deadline = _deadline_from(budgets)
    if deadline is None:  # 提供了非有限/非正时限：拒绝整次搜索，不回退缺省
        return None
    ws = qc._valid_weights(weights)
    if ws is None:
        return None
    if w is not None and k is not None:
        diag = evaluate_instance(ws, w, k, n)
        if diag["status"] != "descent":
            return None
        try:
            cert = qc.instance_certificate(ws, diag["w"], diag["k"], n=diag["n"])
        except ValueError:
            return None
        return cert if qc.verify(ws, cert) is True else None
    if w is not None:
        max_k = _budget_int(
            _pop_alias(budgets, ("max_k", "k_max", "max_modulus")), 64)
        max_k = min(max_k, 512)
        wv = qc._valid_vector(w, len(ws))
        if wv is None:
            return None
        seen = 0
        for kk in range(2, max_k + 1):
            seen += 1
            if seen > max_candidates or _expired(deadline):
                return None
            diag = evaluate_instance(ws, wv, kk)
            if diag["status"] == "descent":
                try:
                    cert = qc.instance_certificate(ws, wv, kk)
                except ValueError:
                    continue
                if qc.verify(ws, cert) is True:
                    return cert
        return None
    if k is not None:
        if not qc._is_int(k) or not (2 <= k <= qc._MAX_K):
            return None
        return _search_residue_instance(ws, [k], max_candidates, deadline,
                                        expected_n=n)
    if n is not None:
        return None
    if sum(ws) <= 4:
        try:
            cert = qc.bound_certificate(ws)
        except ValueError:
            return None
        return cert if qc.verify(ws, cert) is True else None
    max_k = _budget_int(_pop_alias(budgets, ("max_k", "k_max", "max_modulus")), 8)
    max_k = min(max_k, 64)
    return _search_residue_instance(
        ws, range(2, max_k + 1), max_candidates, deadline)


# 兼容既有搜索模块的 discover/propose 双名约定。
propose = discover
