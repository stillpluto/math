"""自主搜索双线性平方和组合恒等式（返回 JSON 证书或 None）。

目标（任意给定 weights，见 qcompose_check 的证书定义）：
找整数双线性 B 使 Q(B(x,y)) = Q(x)*Q(y)，且 B_i(x,x) = lambda_i*Q(x)。

搜索不是套用任何已知乘法公式，而是逐项求解系数方程：

1. 必要条件（由两式在 y=x 处推出）：代入得
   (sum_i weights[i]*lambda_i^2) * Q(x)^2 = Q(x)^2，
   故 sum_i weights[i]*lambda_i^2 = 1。整数解只能是：恰有一个下标
   i0 使 weights[i0]=1、lambda[i0]=±1，其余 lambda_i=0。因此权重
   中没有 1 时无解（这是可严格证明的必要条件，不是搜索伪装）。

2. 条件 (2) 等价于每个分量矩阵 M^(i)（M[i][j][k]）满足
   M^(i) + (M^(i))^T = 2*lambda_i*diag(weights)，
   即对角固定、非对角反对称。故自由量只有反对称部分：
   对 j<k 的每对与每个输出 i，一个整数 a[i][j][k]=M[i][j][k]，
   M[i][k][j] = -a[i][j][k]。

3. 条件 (1) 等价于“按 x 的二次型矩阵恒等式”
      sum_i weights[i] * v_i(x) v_i(x)^T = Q(x)*diag(weights)，
   其中 v_i(x)_k = M[i] 作用在 x 上第 k 个系数
   （即 v_i(x) = (M^(i))^T x）。
   展开 x 的系数得三组方程：
     (A) 每对 j<k、每分量指标求和：
         sum_i weights[i]*a[i][j][k]^2 = weights[j]*weights[k]；
     (B) 同一行 j 内不同列 k!=l：
         sum_i weights[i]*M[i][j][k]*M[i][j][l] = 0；
     (C) x 的不同下标 p!=q 的极化：
         sum_i weights[i]*(M[i][p][k]*M[i][q][m]
                           + M[i][p][m]*M[i][q][k]) = 0。
   (A) 给出每对 (j,k) 的整数组合候选元组（平方和精确等于目标，
   每分量由目标直接限界 |a|<=sqrt(weights[j]*weights[k]/weights[i])，
   另可再用 coeff_bound 收紧）；(B)(C) 在回溯赋值时剪枝，
   包括“已确定部分之和超出剩余项可达界”的部分界剪枝。

4. 任意 i0/lambda 分支下找到的候选，在返回前必须由
   qcompose_check.verify 独立逐系数重算通过；预算耗尽或搜索空间
   穷尽只返回 None（搜索失败不等于不存在的证明；只有第 1 步
   的 lambda 必要条件是严格排除）。

预算（**budgets，可用别名）：time_limit/time_budget_s/timeout_s/timeout
（秒，正数有限，默认 10 秒）、deadline（单调时钟绝对时刻）、
max_nodes/node_limit/max_candidates/candidate_limit（回溯节点上限，
默认 250000）、coeff_bound/coefficient_bound/max_coeff（反对称系数
绝对值上限，非负整数，默认由 (A) 的目标限界决定）。可传 stats=dict
原地记录诊断（status/nodes/branches/elapsed_s 等）；stats 不改变返回值。
"""
from __future__ import annotations

import math
import time
from math import isqrt

from .qcompose_check import valid_weights, verify as _verify

_DEFAULT_TIME_LIMIT_S = 10.0
_DEFAULT_MAX_NODES = 250000


class _BudgetExceeded(Exception):
    pass


def _is_number(v):
    return type(v) in (int, float) and math.isfinite(float(v))


def _parse_budgets(budgets):
    """返回 (deadline, max_nodes, coeff_bound) 或 None（预算不合法）。"""
    time_values = []
    for key in ("time_limit", "time_budget_s", "timeout_s", "timeout"):
        if key in budgets:
            v = budgets[key]
            if not _is_number(v) or not float(v) > 0:
                return None
            time_values.append(float(v))
    if len(set(time_values)) > 1:
        return None
    deadline = None
    if "deadline" in budgets:
        v = budgets["deadline"]
        if not _is_number(v):
            return None
        deadline = float(v)
    elif time_values:
        deadline = time.monotonic() + time_values[0]
    else:
        deadline = time.monotonic() + _DEFAULT_TIME_LIMIT_S

    node_values = []
    for key in ("max_nodes", "node_limit", "max_candidates", "candidate_limit"):
        if key in budgets:
            v = budgets[key]
            if type(v) is not int or v < 1:
                return None
            node_values.append(v)
    if len(set(node_values)) > 1:
        return None
    max_nodes = node_values[0] if node_values else _DEFAULT_MAX_NODES

    coeff_values = []
    for key in ("coeff_bound", "coefficient_bound", "max_coeff"):
        if key in budgets:
            v = budgets[key]
            if type(v) is not int or v < 0:
                return None
            coeff_values.append(v)
    if len(set(coeff_values)) > 1:
        return None
    coeff_bound = coeff_values[0] if coeff_values else None
    return deadline, max_nodes, coeff_bound


def _pair_options(weights, target, coeff_bound, deadline, counter, max_nodes):
    """所有整数组合 v（长 dim）使 sum_i weights[i]*v_i^2 == target。

    counter=[节点数] 统计生成节点，与回溯共用同一上限语义由调用方控制；
    超时以 _BudgetExceeded 传播。元组按 (非零个数, 非零下标, 值) 排序，
    使稀疏候选先行——这只是搜索次序，不改变完备性（预算内）。
    """
    dim = len(weights)
    bounds = []
    for i in range(dim):
        b = isqrt(target // weights[i])
        if coeff_bound is not None:
            b = min(b, coeff_bound)
        bounds.append(b)
    out = []
    cur = [0] * dim

    def rec(pos, rem):
        if counter[0] >= max_nodes:
            raise _BudgetExceeded()
        counter[0] += 1
        if counter[0] & 1023 == 0 and time.monotonic() >= deadline:
            raise _BudgetExceeded()
        if pos == dim:
            if rem == 0:
                out.append(tuple(cur))
            return
        wi = weights[pos]
        b = min(bounds[pos], isqrt(rem // wi))
        # 值序 0, 1, -1, 2, -2, ...（稀疏优先生成，最终还按稀疏排序）
        vals = [0]
        for t in range(1, b + 1):
            vals.append(t)
            vals.append(-t)
        for v in vals:
            cur[pos] = v
            rec(pos + 1, rem - wi * v * v)
        cur[pos] = 0

    rec(0, target)
    out.sort(key=lambda v: (sum(1 for x in v if x), tuple(i for i, x in enumerate(v) if x), v))
    return out


def _entry_ref(pair_index, lam_i, w_j, i, j, k):
    """M[i][j][k] 的参照：('c', 常量) 或 ('v', 变量号, 符号)。"""
    if j == k:
        return ("c", lam_i * w_j)
    if j < k:
        return ("v", pair_index[(j, k)] + i, 1)
    return ("v", pair_index[(k, j)] + i, -1)


def _build_equations(weights, pairs, pair_pos, lambdas):
    """(A)(B)(C) 方程：每条 (rhs, ((coeff, ref1, ref2), ...))。"""
    dim = len(weights)
    eqs = []

    def ref(i, j, k):
        return _entry_ref(pair_pos, lambdas[i], weights[j], i, j, k)

    # (A) 对角分量组（j<k）：sum_i w_i * M[i][j][k]^2 = w_j*w_k
    for (j, k) in pairs:
        terms = tuple((weights[i], ref(i, j, k), ref(i, j, k)) for i in range(dim))
        eqs.append((weights[j] * weights[k], terms))
    # (B) 同一行内不同列正交
    for j in range(dim):
        for k in range(dim):
            for l in range(k + 1, dim):
                terms = tuple((weights[i], ref(i, j, k), ref(i, j, l))
                              for i in range(dim))
                eqs.append((0, terms))
    # (C) x 两下标的极化
    for p in range(dim):
        for q in range(p + 1, dim):
            for k in range(dim):
                for m in range(k, dim):
                    terms = []
                    for i in range(dim):
                        terms.append((weights[i], ref(i, p, k), ref(i, q, m)))
                        terms.append((weights[i], ref(i, p, m), ref(i, q, k)))
                    eqs.append((0, tuple(terms)))
    eq_by_pair = [[] for _ in pairs]
    for ei, (_rhs, terms) in enumerate(eqs):
        seen_pairs = set()
        for _c, r1, r2 in terms:
            for r in (r1, r2):
                if r[0] == "v":
                    seen_pairs.add(r[1] // dim)
        for pp in seen_pairs:
            eq_by_pair[pp].append(ei)
    return eqs, eq_by_pair


def _search_branch(weights, lambdas, pair_options, pairs, deadline, max_nodes, counter, stats):
    """在固定 lambda 分支回溯；找到并通过独立核验的证书，或 None。

    counter[0] 是累计节点（选项生成 + 回溯赋值尝试）。预算耗尽抛
    _BudgetExceeded（由上层转成 None 并记录 stats）。
    """
    dim = len(weights)
    pair_pos = {pair: idx * dim for idx, pair in enumerate(pairs)}
    eqs, eq_by_pair = _build_equations(weights, pairs, pair_pos, lambdas)
    nvars = len(pairs) * dim
    assigned = [None] * nvars
    # 每个变量在所属对的候选元组中的最大绝对值（部分界剪枝用）。
    max_abs = [0] * nvars
    for pi, opts in enumerate(pair_options):
        for i in range(dim):
            max_abs[pi * dim + i] = max((abs(o[i]) for o in opts), default=0)

    def resolve(r):
        if r[0] == "c":
            return r[1], abs(r[1])
        v = r[1]
        val = assigned[v]
        if val is not None:
            return r[2] * val, abs(val)
        return None, max_abs[v]

    def eq_ok(ei):
        rhs, terms = eqs[ei]
        total = 0
        rem_bound = 0
        complete = True
        for coeff, r1, r2 in terms:
            v1, m1 = resolve(r1)
            v2, m2 = resolve(r2)
            if v1 is not None and v2 is not None:
                total += coeff * v1 * v2
            else:
                complete = False
                rem_bound += coeff * m1 * m2
        if complete:
            return total == rhs
        return abs(rhs - total) <= rem_bound

    def build_cert():
        B = [[[0] * dim for _ in range(dim)] for _ in range(dim)]
        for i in range(dim):
            for j in range(dim):
                for k in range(dim):
                    if j == k:
                        B[i][j][k] = lambdas[i] * weights[j]
                    elif j < k:
                        B[i][j][k] = assigned[pair_pos[(j, k)] + i]
                    else:
                        B[i][j][k] = -assigned[pair_pos[(k, j)] + i]
        return {"kind": "bilinear_composition", "weights": list(weights),
                "B": B, "lambda": list(lambdas)}

    def rec(pi):
        if pi == len(pairs):
            cert = build_cert()
            return cert if _verify(weights, cert) else None
        base = pi * dim
        for opt in pair_options[pi]:
            if counter[0] >= max_nodes:
                raise _BudgetExceeded()
            counter[0] += 1
            if counter[0] & 1023 == 0 and time.monotonic() >= deadline:
                raise _BudgetExceeded()
            for i in range(dim):
                assigned[base + i] = opt[i]
            ok = True
            for ei in eq_by_pair[pi]:
                if not eq_ok(ei):
                    ok = False
                    break
            if ok:
                found = rec(pi + 1)
                if found is not None:
                    return found
            for i in range(dim):
                assigned[base + i] = None
        return None

    return rec(0)


def discover(weights, **budgets):
    """搜索双线性组合证书；找到且独立核验通过返回 JSON dict，否则 None。

    budgets 见模块文档。可传 stats=dict 接收诊断记录（不改变返回值）。
    """
    stats = budgets.pop("stats", None)
    if stats is not None and type(stats) is not dict:
        stats = None
    start = time.monotonic()
    info = {"status": "unknown", "nodes": 0, "branches": [], "coeff_bound": None}

    def finish(status, result=None):
        info["status"] = status
        info["elapsed_s"] = round(time.monotonic() - start, 6)
        if isinstance(stats, dict):
            stats.update(info)
        return result

    w = valid_weights(weights)
    if w is None:
        return finish("invalid_weights")
    parsed = _parse_budgets(budgets)
    if parsed is None:
        return finish("invalid_budgets")
    deadline, max_nodes, coeff_bound = parsed
    info["coeff_bound"] = coeff_bound
    info["max_nodes"] = max_nodes
    info["weights"] = list(w)
    dim = len(w)
    pairs = [(j, k) for j in range(dim) for k in range(j + 1, dim)]

    # lambda 必要条件：sum_i weights[i]*lambda_i^2 = 1（见模块文档第 1 点）。
    i0_candidates = [i for i in range(dim) if w[i] == 1]
    if not i0_candidates:
        return finish("lambda_necessary_impossible")

    counter = [0]
    try:
        # (A) 的对候选与 lambda 分支无关，只生成一次。
        pair_options_all = []
        for (j, k) in pairs:
            opts = _pair_options(w, w[j] * w[k], coeff_bound, deadline, counter,
                                 max_nodes)
            if not opts:
                info["nodes"] = counter[0]
                return finish("exhausted")
            pair_options_all.append(opts)
        for i0 in i0_candidates:
            for sigma in (1, -1):
                if time.monotonic() >= deadline or counter[0] > max_nodes:
                    raise _BudgetExceeded()
                lambdas = [sigma if i == i0 else 0 for i in range(dim)]
                info["branches"].append({"i0": i0, "sigma": sigma})
                cert = _search_branch(w, lambdas, pair_options_all, pairs,
                                      deadline, max_nodes, counter, info)
                if cert is not None:
                    info["nodes"] = counter[0]
                    return finish("found", cert)
    except _BudgetExceeded:
        info["nodes"] = counter[0]
        return finish("budget_exceeded")
    info["nodes"] = counter[0]
    return finish("exhausted")
