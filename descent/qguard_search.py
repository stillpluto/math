"""从递推残差自动发现分类条件的搜索器（研究性诊断，不作整题结论）。

可证伪假设：对任意原方程，先用上一轮通用算法找到并核验一个参数
变换 n -> K*n（基变换，余数 0，禁止读取既有目标证书），再枚举新
余数 0<r<K 与任意小平移向量：按支撑大小递增流式枚举每个分量取
-1、0、1 的稀疏向量（默认覆盖全维，硬限与阶段 deadline 保护；
support_max=1 即保留单分量消融模式）。用基变换的
原乘子消去旧等式后，若残余是非零仿射函数且各方程残余成比例，则
规范化后的残余即候选附加条件 G=0：新变换只对原域中满足旧等式且
满足 G=0 的旧解有效；不满足条件时尚不知，条件是否可始终保持亦不
主张。不预选任何具体字母、系数、方程、分类或答案。

候选须同时满足：条件涉及至少一个旧见证、非矛盾（至少给出一个
在原域内满足旧等式、条件且给定前提可求值的具体旧例子，找不到
则拒绝该分支）、不与单条旧等式成比例（非整个目标重述）。natural
域中某见证在每条等式中均为偶次时，该分量可无损取绝对值以满足
域要求；正数域不使用。残余为零者是无条件情形，不计作有条件发现。

本模块只产生候选证书，最终结论须由独立检查端重放。时间/基数/
例子搜索预算耗尽只记为 unknown，绝不解释为不存在有条件分支。
不改既有模块；解析复用既有语法层与上一轮的 _parse_problem，
多项式运算复用 statement 稀疏字典。基变换至多保留按发现顺序的
前 3 个不同倍率 K 的首个已核验者，以控制规模（局限见 stats）。
每组 (K, r, 规范化条件) 只保留首个已核验分支，避免平移向量膨胀。
"""
from __future__ import annotations

import copy
import math
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd

from descent.qformula import (And, Atom, FalseF, Imp, Not, Or, compile_context,
                              parse_given, poly_from_json, poly_to_json)
from descent.qlift_check import _norm_problem, _parse_problem
from descent.qlift_check import verify as _verify_base
from descent.qlift_search import iter_candidates
from descent.statement import ONE, add, evaluate, mono, mul, power, scale

_MAX_BASES = 3
_MAX_BASE_CANDIDATES = 64


class _Unverifiable(ValueError):
    pass


def _is_positive_finite(value):
    return type(value) in (int, float) and math.isfinite(value) and value > 0


def _iter_translation_vectors(width, support_max):
    """按支撑大小递增流式产生平移支撑元组 ((下标, 平移), ...)。"""
    for size in range(1, min(width, support_max) + 1):
        for indices in combinations(range(width), size):
            for deltas in product((-1, 1), repeat=size):
                yield tuple(zip(indices, deltas))


def _perturbation_json(support):
    if len(support) == 1:
        idx, delta = support[0]
        return {"index": idx, "delta": delta}
    return {"support": [[idx, delta] for idx, delta in support]}


def _normalize_affine(poly, order):
    if not poly or any(v.denominator != 1 for v in poly.values()):
        return None, 0
    if any(len(m) > 1 for m in poly):
        return None, 0
    g = 0
    for v in poly.values():
        g = gcd(g, abs(int(v)))
    first = next((m for m in order if poly.get(m)), None)
    if first is None or g == 0:
        return None, 0
    sign = 1 if poly[first] > 0 else -1
    out = {m: Fraction(int(v) // g * sign) for m, v in poly.items() if v}
    return out, g * sign


def _substituted(eq, param_int, witnesses_int, k, r, f_polys):
    param_sub = scale(mono(param_int), Fraction(k))
    if r:
        param_sub = add(param_sub, scale(ONE, Fraction(r)))
    out = {}
    for mono_str, coeff in eq.items():
        term = scale(ONE, coeff)
        e_param = mono_str.count(param_int)
        if e_param:
            term = mul(term, power(param_sub, e_param))
        for idx, w_int in enumerate(witnesses_int):
            e = mono_str.count(w_int)
            if e:
                term = mul(term, power(f_polys[idx], e))
        out = add(out, term)
    return out


def _shifted_positive(poly, variables_int, offset, positive_domain):
    shifted = {}
    for mono_str, coeff in poly.items():
        term = scale(ONE, coeff)
        for v in variables_int:
            e = mono_str.count(v)
            if e:
                base_v = add(mono(v), ONE) if offset else mono(v)
                term = mul(term, power(base_v, e))
        shifted = add(shifted, term)
    if any(v < 0 for v in shifted.values()):
        return False
    return not positive_domain or shifted.get("", Fraction(0)) > 0


def _eval_ground(f, env):
    if isinstance(f, Atom):
        for mono_str in f.p:
            for ch in mono_str:
                if ch not in env:
                    raise _Unverifiable("赋值缺少变量")
        val = evaluate(f.p, env)
        if f.op == "|":
            if type(f.modulus) is not int or f.modulus <= 0 or val.denominator != 1:
                raise _Unverifiable("整除值非整数")
            return int(val) % f.modulus == 0
        return {"=": val == 0, "!=": val != 0,
                ">=": val >= 0, ">": val > 0}[f.op]
    if isinstance(f, And):
        return _eval_ground(f.left, env) and _eval_ground(f.right, env)
    if isinstance(f, Or):
        return _eval_ground(f.left, env) or _eval_ground(f.right, env)
    if isinstance(f, Not):
        return not _eval_ground(f.sub, env)
    if isinstance(f, Imp):
        return (not _eval_ground(f.left, env)) or _eval_ground(f.right, env)
    if isinstance(f, FalseF):
        return False
    raise _Unverifiable("含不可求值结构")


def _const_poly(value):
    return {"": Fraction(value)} if value else {}


def _find_positivity(idx, delta, f_prime, base_entry, g_poly, eqs, even_i,
                     domain, variables_int):
    """在小整数条件倍数内寻找可由平移系数证明的正性改写。"""
    offset = 0 if domain == "natural" else 1
    positive = domain == "positive"
    zeros = lambda: [dict() for _ in eqs]  # noqa: E731
    if domain == "natural" and even_i:
        return {"poly": f_prime, "multipliers": zeros(),
                "condition_multiplier": {}, "abs_value": True}
    base_poly, base_qs, base_abs = base_entry
    attempts = []
    if not base_abs:
        attempts.append((add(base_poly, scale(ONE, Fraction(delta))),
                         [dict(q) for q in base_qs], {}))
    attempts.append((f_prime, zeros(), {}))
    for c in (-2, -1, 1, 2):
        if not base_abs:
            attempts.append((
                add(add(base_poly, scale(ONE, Fraction(delta))),
                    scale(g_poly, Fraction(-c))),
                [dict(q) for q in base_qs], _const_poly(c)))
        attempts.append((add(f_prime, scale(g_poly, Fraction(-c))),
                         zeros(), _const_poly(c)))
    for gp_poly, qs, cm in attempts:
        if _shifted_positive(gp_poly, variables_int, offset, positive):
            return {"poly": gp_poly, "multipliers": qs,
                    "condition_multiplier": cm, "abs_value": False}
    return None


def _find_example(spec, parsed, eqs, g_poly, f_prime, positivity, k, r,
                  given_fs, bound, deadline=None):
    param, witnesses = parsed["param"], parsed["witnesses"]
    param_int, witnesses_int = parsed["param_int"], parsed["witnesses_int"]
    lo = 0 if spec["domain"] == "natural" else 1
    values = list(range(lo, lo + int(bound) + 1))
    for nontrivial_first in (True, False):
        for wit_vals in product(values, repeat=len(witnesses)):
            if nontrivial_first and all(v == lo for v in wit_vals):
                continue
            for param_val in values:
                if deadline is not None and time.monotonic() >= deadline:
                    return None
                env = {param_int: param_val}
                env.update(dict(zip(witnesses_int, wit_vals)))
                if evaluate(g_poly, env) != 0:
                    continue
                if any(evaluate(eq, env) != 0 for eq in eqs):
                    continue
                try:
                    if not all(_eval_ground(f, env) for f in given_fs):
                        continue
                except _Unverifiable:
                    return None  # 该分支的例子前提不可验证，拒绝分支
                new_wit, ok = [], True
                for i, entry in enumerate(positivity):
                    val = evaluate(f_prime[i], env)
                    if val.denominator != 1:
                        ok = False
                        break
                    iv = abs(int(val)) if entry["abs_value"] else int(val)
                    new_wit.append(iv)
                new_param = k * param_val + r
                if not ok or any(v < lo for v in new_wit) or new_param < lo:
                    continue
                env_new = {param_int: new_param}
                env_new.update(dict(zip(witnesses_int, new_wit)))
                if any(evaluate(eq, env_new) != 0 for eq in eqs):
                    continue
                example = {param: param_val}
                example.update(dict(zip(witnesses, wit_vals)))
                return example
    return None


def iter_guarded(problem, *, time_budget_s=10.0, enum_budget=25000,
                 example_bound=4, support_max=None, translation_limit=8192,
                 guarded_time_budget_s=None, stats=None):
    """按确定性顺序产生有条件提升候选证书；stats 原地更新。"""
    if stats is None:
        stats = {}
    start = time.monotonic()
    stats.update({
        "status": "running", "candidates_yielded": 0, "base_candidates_seen": 0,
        "base_rejected": 0, "base_nonzero_r_skipped": 0, "bases_k": [],
        "guarded_evaluated": 0, "translation_evaluated": 0,
        "translation_truncated": False, "deadline_exceeded": False,
        "support_evaluated_by_size": {}, "support_emitted_by_size": {},
        "residual_non_affine": 0, "residual_zero": 0,
        "residual_not_proportional": 0, "condition_rejected": 0,
        "positivity_missing": 0, "example_missing": 0, "duplicates_skipped": 0,
        "time_budget_s": time_budget_s, "enum_budget": enum_budget,
        "example_bound": example_bound, "support_max": support_max,
        "translation_limit": translation_limit,
        "guarded_time_budget_s": guarded_time_budget_s,
        "time_budget_scope": "overall"})
    try:
        try:
            if not _is_positive_finite(time_budget_s) \
                    or not _is_positive_finite(enum_budget) \
                    or not _is_positive_finite(example_bound):
                raise ValueError("预算参数不合法")
            overall_deadline = start + float(time_budget_s)
            if type(translation_limit) is not int or translation_limit <= 0:
                raise ValueError("平移向量硬限不合法")
            if support_max is not None \
                    and (type(support_max) is not int or support_max < 1):
                raise ValueError("支撑大小上限不合法")
            if guarded_time_budget_s is not None \
                    and not _is_positive_finite(guarded_time_budget_s):
                raise ValueError("有条件阶段时间预算不合法")
            spec = _norm_problem(problem)
            parsed = _parse_problem(spec)
            _, encoded_given, _ = compile_context(spec["goal"], list(spec["given"]))
            given_fs = parse_given(encoded_given)
        except Exception as exc:
            stats.update({"status": "unsupported", "reason": str(exc)[:300]})
            return
        param, witnesses = parsed["param"], parsed["witnesses"]
        param_int, witnesses_int = parsed["param_int"], parsed["witnesses_int"]
        eqs = parsed["eq_polys"]
        ne = len(eqs)
        variables_int = [param_int] + list(witnesses_int)
        order = variables_int + [""]
        even_flags = tuple(
            all(m.count(w) % 2 == 0 for eq in eqs for m in eq)
            for w in witnesses_int)
        stats.update({"param": param, "witnesses": list(witnesses)})
        support_eff = len(witnesses) if support_max is None \
            else min(len(witnesses), support_max)
        stats["support_max_effective"] = support_eff

        # 基变换：调用上一轮通用算法，只取首个已核验的 r=0 变换（每 K 一个）；
        # 基阶段只消耗全程预算的剩余部分，与后续阶段共用同一截止时间。
        base_stats = {}
        bases = {}
        base_truncated = False
        remaining = overall_deadline - time.monotonic()
        if remaining > 0:
            gen = iter_candidates(
                spec, time_budget_s=remaining, enum_budget=int(enum_budget),
                stats=base_stats, max_per_branch_layer=1,
                max_total_candidates=_MAX_BASE_CANDIDATES)
            for base_cert in gen:
                stats["base_candidates_seen"] += 1
                if base_cert.get("r") != 0:
                    stats["base_nonzero_r_skipped"] += 1
                    continue
                bk = base_cert.get("k")
                if bk in bases:
                    continue
                if _verify_base(spec, base_cert).get("status") != "verified":
                    stats["base_rejected"] += 1
                    continue
                bases[bk] = base_cert
                if len(bases) >= _MAX_BASES:
                    base_truncated = True
                    gen.close()
                    break
        else:
            stats["deadline_exceeded"] = True
            base_stats = {"status": "deadline"}
        stats["base_truncated"] = base_truncated
        stats["bases_k"] = sorted(bases)
        stats["base_status"] = base_stats.get("status")
        stats["base_elapsed_s"] = base_stats.get("elapsed_s")
        stats["base_coverage_counts"] = dict(sorted(Counter(
            e.get("status", "") for e in base_stats.get("coverage", [])).items()))
        stats["ablation"] = {
            "base_unconditional_k": sorted(bases),
            "guarded_requires_nonzero_affine_residual": True,
            "base_branches_not_counted_as_guarded": True}
        if not bases:
            if time.monotonic() >= overall_deadline:
                stats["deadline_exceeded"] = True
                stats["status"] = "truncated"
            else:
                stats["status"] = "unknown"
            return

        seen = set()
        guarded_start = time.monotonic()
        guarded_deadline = overall_deadline
        if guarded_time_budget_s is not None:
            guarded_deadline = min(
                overall_deadline,
                guarded_start + float(guarded_time_budget_s))
        stats["guarded_time_budget_s"] = round(
            max(0.0, guarded_deadline - guarded_start), 6)
        stop = False
        for k in sorted(bases):
            if stop:
                break
            base_cert = bases[k]
            try:
                base_f = [poly_from_json(f) for f in base_cert["F"]]
                base_pos = [(poly_from_json(e["poly"]),
                             [poly_from_json(q) for q in e["multipliers"]],
                             bool(e["abs_value"]))
                            for e in base_cert["positivity"]]
                base_mults = [[poly_from_json(m) for m in row]
                              for row in base_cert["multipliers"]]
            except Exception:
                stats["base_rejected"] += 1
                continue
            for r_new in range(1, k):
                if stop:
                    break
                for support in _iter_translation_vectors(len(witnesses),
                                                         support_eff):
                        if stats["translation_evaluated"] >= translation_limit:
                            stats["translation_truncated"] = True
                            stop = True
                            break
                        if time.monotonic() >= guarded_deadline:
                            stats["deadline_exceeded"] = True
                            stop = True
                            break
                        stats["guarded_evaluated"] += 1
                        stats["translation_evaluated"] += 1
                        size_key = str(len(support))
                        stats["support_evaluated_by_size"][size_key] = \
                            stats["support_evaluated_by_size"].get(size_key, 0) + 1
                        support_map = dict(support)
                        f_prime = [dict(f) for f in base_f]
                        for p_idx, delta in support:
                            f_prime[p_idx] = add(
                                f_prime[p_idx], scale(ONE, Fraction(delta)))
                        try:
                            residuals = []
                            for j, eq in enumerate(eqs):
                                sub = _substituted(eq, param_int, witnesses_int,
                                                   k, r_new, f_prime)
                                combo = {}
                                for t in range(ne):
                                    if base_mults[j][t]:
                                        combo = add(combo, mul(base_mults[j][t],
                                                               eqs[t]))
                                residuals.append(add(sub, combo, -1))
                        except Exception:
                            stats["residual_non_affine"] += 1
                            continue
                        if not all(all(len(m) <= 1 for m in res)
                                   for res in residuals):
                            stats["residual_non_affine"] += 1
                            continue
                        if not any(residuals):
                            stats["residual_zero"] += 1
                            continue
                        first = next(res for res in residuals if res)
                        g_poly, _ = _normalize_affine(first, order)
                        if g_poly is None:
                            stats["residual_non_affine"] += 1
                            continue
                        cond_scales, proportional = [], True
                        for res in residuals:
                            if not res:
                                cond_scales.append(0)
                                continue
                            norm, scale_factor = _normalize_affine(res, order)
                            if norm != g_poly:
                                proportional = False
                                break
                            cond_scales.append(scale_factor)
                        if not proportional:
                            stats["residual_not_proportional"] += 1
                            continue
                        if not any(m in witnesses_int for m in g_poly):
                            stats["condition_rejected"] += 1
                            continue
                        restated = False
                        for eq in eqs:
                            if eq and all(len(m) <= 1 for m in eq):
                                eq_norm, _ = _normalize_affine(eq, order)
                                if eq_norm == g_poly:
                                    restated = True
                        if restated:
                            stats["condition_rejected"] += 1
                            continue
                        g_json = tuple(sorted(poly_to_json(g_poly).items()))
                        dedupe_key = (k, r_new, g_json)
                        if dedupe_key in seen:
                            stats["duplicates_skipped"] += 1
                            continue
                        positivity = []
                        for i in range(len(witnesses)):
                            entry = _find_positivity(
                                i, support_map.get(i, 0), f_prime[i],
                                base_pos[i], g_poly, eqs,
                                even_flags[i], spec["domain"], variables_int)
                            if entry is None:
                                break
                            positivity.append(entry)
                        if len(positivity) != len(witnesses):
                            stats["positivity_missing"] += 1
                            continue
                        example = _find_example(
                            spec, parsed, eqs, g_poly, f_prime, positivity,
                            k, r_new, given_fs, example_bound,
                            deadline=guarded_deadline)
                        if example is None:
                            stats["example_missing"] += 1
                            continue
                        seen.add(dedupe_key)
                        cert = {
                            "kind": "guarded_lift",
                            "problem": {"goal": spec["goal"],
                                        "given": list(spec["given"]),
                                        "domain": spec["domain"]},
                            "param": param, "witnesses": list(witnesses),
                            "k": k, "r": r_new,
                            "base": copy.deepcopy(base_cert),
                            "perturbation": _perturbation_json(support),
                            "F": [poly_to_json(f) for f in f_prime],
                            "multipliers": copy.deepcopy(
                                base_cert["multipliers"]),
                            "condition": {
                                "poly": poly_to_json(g_poly),
                                "multipliers": [_const_poly(c) and
                                                poly_to_json(_const_poly(c))
                                                for c in cond_scales]},
                            "positivity": [{
                                "poly": poly_to_json(e["poly"]),
                                "multipliers": [poly_to_json(q)
                                                for q in e["multipliers"]],
                                "condition_multiplier": poly_to_json(
                                    e["condition_multiplier"]),
                                "abs_value": bool(e["abs_value"])}
                                for e in positivity],
                            "example": example,
                            "external_premises_not_propagated": list(
                                spec["given"]),
                            "conclusion": "guarded_lift",
                        }
                        stats["candidates_yielded"] += 1
                        stats["support_emitted_by_size"][size_key] = \
                            stats["support_emitted_by_size"].get(size_key, 0) + 1
                        yield cert
        stats["guarded_elapsed_s"] = round(time.monotonic() - guarded_start, 3)
        if stats["translation_truncated"] or stats["deadline_exceeded"]:
            stats["status"] = "truncated"
        else:
            stats["status"] = "complete" if stats["candidates_yielded"] else "unknown"
    finally:
        stats["elapsed_s"] = round(time.monotonic() - start, 3)


def search_guarded(problem, **budgets):
    """收集候选并返回诊断结果；无候选时 status 为 unknown（不表示不存在）。"""
    stats = {}
    candidates = []
    try:
        for cert in iter_guarded(problem, stats=stats, **budgets):
            candidates.append(cert)
    except Exception as exc:
        stats.update({"status": "error", "reason": str(exc)[:300]})
    if stats.get("status") in ("unsupported", "error"):
        status = stats["status"]
    elif candidates:
        status = "candidates_found"
    else:
        status = "unknown"
    return {"status": status, "candidates": candidates, "stats": stats}
