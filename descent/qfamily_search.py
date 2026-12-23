"""条件多项式子族的通用提议器（部分分类诊断，不作整题结论）。

复用检查端的纯解析与给定检查函数（``descent.qfamily_check``，不重复
实现证明逻辑），见证轨道由约定的 ``descent.qinvsearch.fit_family``
求得；每族以公平时间切片调用（上限 3 秒且不超过剩余预算的 1/8），
避免单个失败指标族占满总预算。返回前整张证书经检查端 ``verify``
重验（含 ``qinvariant.verify_family`` 与给定/分界证明），失败计入
skipped，不以有限点代替证明。搜索失败只记 unknown，不表示无解。
"""
from __future__ import annotations

import time
from fractions import Fraction
from itertools import product
from math import comb

from descent.qfamily_check import (mono_direction, norm_problem,
                                   parse_problem, qf_ok, straddle_ok)
from descent.qfamily_check import verify as _check_verify
from descent.qinvsearch import fit_family
from descent.statement import evaluate

_SLICE_MAX_S = 3.0


def _eval_diff(coeffs, t):
    return sum(c * comb(t, j) for j, c in enumerate(coeffs) if t >= j)


def _trim(coeffs):
    out = list(coeffs)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out or [0]


def _diff_from_values(vals):
    coeffs, cur = [], list(vals)
    while cur:
        coeffs.append(cur[0])
        cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
    return _trim(coeffs)


def _index_candidates(l):
    """按系数和（次数间交错）从小到大列出严格递增指标族差分行。"""
    pool = []
    for c0 in range(l, l + 11):
        for c1 in range(1, 11):
            pool.append([c0, c1])
    for c0 in range(l, l + 9):
        for c1 in range(1, 9):
            for c2 in range(1, 9):
                pool.append([c0, c1, c2])
    for c0 in range(l, l + 6):
        for c1 in range(1, 7):
            for c2 in range(1, 7):
                for c3 in range(1, 7):
                    pool.append([c0, c1, c2, c3])
    for c0 in range(l, l + 4):
        for rest in product(range(1, 5), repeat=4):
            pool.append([c0, *rest])
    pool.sort(key=lambda c: (sum(abs(x) for x in c), len(c), tuple(c)))
    return pool


def _fit_boundary(ex, direction, index, l, t_var, deadline):
    """由小 t 单调搜索定整数分界值、差分插值拟合 B(t)，再精确核验夹逼。"""
    z, u = ex["z"], ex["u"]

    def u_at(b):
        return evaluate(u, {z: Fraction(b)})

    bvals = []
    for t in range(8):
        if time.monotonic() >= deadline:
            return None
        pt = _eval_diff(index, t)
        b = l
        cap = max(4096, pt + 4096)
        found = None
        while b <= cap:
            val = u_at(b)
            if direction == "up" and val >= pt:
                found = b
                break
            if direction == "down" and val <= pt:
                found = b
                break
            b += 1
        if found is None or found == l:
            return None
        bnd = found - 1
        lo, hi = u_at(bnd), u_at(found)
        if direction == "up":
            if not (lo < pt < hi):
                return None
        elif not (lo > pt > hi):
            return None
        bvals.append(bnd)
    for deg in range(4):
        bdiff = _diff_from_values(bvals[:deg + 1])
        if straddle_ok(ex, direction, index, bdiff, l, t_var):
            return bdiff
    return None


def _slice_deadline(now, global_deadline):
    remaining = global_deadline - now
    if remaining <= 0:
        return now
    span = min(_SLICE_MAX_S, max(0.4, remaining / 8.0))
    return min(global_deadline, now + span)


def discover(problem, *, time_budget_s=20.0, max_families=3, stats=None):
    """有界枚举指标族、拟合分界与见证轨道；仅报告重验通过的无限子族。"""
    if stats is None:
        stats = {}
    start = time.monotonic()
    deadline = start + float(time_budget_s)
    stats.update({"status": "running", "candidates_tried": 0, "fit_calls": 0,
                  "families_found": 0, "skipped": {},
                  "slice_max_s": _SLICE_MAX_S,
                  "time_budget_s": float(time_budget_s)})
    skip_counts = {}

    def skip(reason):
        skip_counts[reason] = skip_counts.get(reason, 0) + 1

    base = {"problem": problem, "certificate": None, "families": [],
            "coverage": {"kind": "conditional_subfamilies", "complete": False,
                         "note": "仅报告已验证无限子族；其余参数未分类，不冒充全称证明"},
            "omissions": ["未覆盖参数：不在已报告多项式子族中的参数值（搜索失败不表示无解）"],
            "stats": stats}
    try:
        spec = norm_problem(problem)
        parsed = parse_problem(spec)
    except ValueError as exc:
        stats.update(status="unsupported", reason=str(exc)[:300],
                     elapsed_s=round(time.monotonic() - start, 3))
        base.update(problem=problem, status="unsupported",
                    omissions=["不支持的输入形式：%s" % str(exc)[:200]])
        return base
    l = 1 if spec["domain"] == "positive" else 0
    stats.update(param=parsed["param"], witnesses=list(parsed["witnesses"]))
    base["problem"] = spec
    directions = [mono_direction(ex["u"], ex["z"], l, parsed["s_var"])
                  for ex in parsed["exclusions"]]
    if any(d is None for d in directions):
        stats.update(status="unknown",
                     reason="排除给定中的 u 在域上非单调，不予处理",
                     elapsed_s=round(time.monotonic() - start, 3))
        base.update(status="unknown",
                    omissions=["排除给定的单调分界不适用，未报告任何族"])
        return base

    families = []
    for index in _index_candidates(l):
        now = time.monotonic()
        if len(families) >= max(1, int(max_families)) or now >= deadline:
            break
        cand_deadline = _slice_deadline(now, deadline)
        stats["candidates_tried"] += 1
        if not qf_ok(parsed, index, l):
            skip("given_qf")
            continue
        boundaries, ok = [], True
        for ex, direction in zip(parsed["exclusions"], directions):
            bdiff = _fit_boundary(ex, direction, index, l,
                                  parsed["t_var"], cand_deadline)
            if bdiff is None:
                skip("boundary")
                ok = False
                break
            boundaries.append(bdiff)
        if not ok:
            continue
        sub_stats = {}
        raw = fit_family(parsed["wrapped_goal"], spec["domain"], list(index),
                         cand_deadline, sub_stats)
        stats["fit_calls"] += 1
        for key in ("trials", "nodes", "point_attempts"):
            val = sub_stats.get(key)
            if type(val) is int:
                stats[key + "_total"] = stats.get(key + "_total", 0) + val
        if raw is None:
            skip("no_witness_orbit")
            continue
        fam = {"index": list(index), "rows": [list(r) for r in raw],
               "guards": [{"boundary": list(b)} for b in boundaries]}
        cert = {"kind": "conditional_family", "problem": spec,
                "param": parsed["param"], "witnesses": list(parsed["witnesses"]),
                "families": families + [fam], "conclusion": "conditional_family"}
        if _check_verify(spec, cert)["status"] != "verified":
            skip("internal_verify_failed")
            continue
        families.append(fam)
        stats["families_found"] = len(families)

    stats.update(skipped=dict(sorted(skip_counts.items())),
                 elapsed_s=round(time.monotonic() - start, 3),
                 status="complete" if time.monotonic() < deadline else "deadline")
    if families:
        cert = {"kind": "conditional_family", "problem": spec,
                "param": parsed["param"], "witnesses": list(parsed["witnesses"]),
                "families": families, "conclusion": "conditional_family"}
        base.update(status="conditional_families", certificate=cert,
                    families=families)
    else:
        base.update(status="unknown")
    base["coverage"].update(families_found=len(families),
                            candidates_tried=stats["candidates_tried"])
    return base
