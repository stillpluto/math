"""从递推残差自动发现分类条件的搜索器（研究性诊断，不作整题结论）。

可证伪假设：对任意原方程，先用上一轮通用算法找到并核验参数
变换 n -> K*n（基变换，余数 0，禁止读取既有目标证书），再枚举新
余数 0<r<K 与任意小平移向量：按支撑大小递增流式枚举稀疏向量
（默认每分量取 -1、0、1，覆盖全维，硬限与阶段 deadline 保护；
support_max=1 即保留单分量消融模式）。显式扩展（默认均关闭，
保持旧行为）：translation_bound>1 允许每分量绝对值不超过该界的
非零平移（上限 3，与独立核验器的接受界一致）；bases_per_k>1 对
同倍率保留多个非等价基变换（按分量符号/顺序规范化去重，见
_base_canonical_key；此去重只是搜索截断启发式，不作排除结论）；
feedback 传入已核验分支表（仅作候选排序信号，见下）。

缺口反馈（feedback，显式启用）：调用方须先用独立核验器验证
feedback 分支；本模块按通用规则由其 (K,r,G) 与旧等式导出旧参
数侧模缺口——对由现有倍率素因子幂导出的旧模数 m，枚举满足旧
等式组的 (n,见证) 余数解，统计每组 (K,r) 已有 G 支持的 n 余数
集合，其补集即信号。同组候选按其 G 新支持的缺口余数数降序先做
例子搜索，分数相同保持原枚举序；零分后排但不剪除，截止时未处
理者记为 deferred（截断），绝不解释为不存在。模数由倍率导出，
不写死任何具体模数、余数或目标。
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
多项式运算复用 statement 稀疏字典。基变换默认（bases_per_k=1）
至多保留按发现顺序的前 3 个不同倍率 K 的首个已核验者，以控制
规模（局限见 stats）；bases_per_k>1 时每倍率至多保留该数目的
规范化互异已核验者，不同倍率数仍至多 3。每组 (K, r, 规范化
条件) 只保留首个已核验分支，避免平移向量膨胀。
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
_MAX_BASE_CANDIDATES_EXTENDED = 8192
_MAX_TRANSLATION_BOUND = 3


class _Unverifiable(ValueError):
    pass


def _is_positive_finite(value):
    return type(value) in (int, float) and math.isfinite(value) and value > 0


def _iter_translation_vectors(width, support_max, translation_bound=1):
    """按支撑大小递增流式产生平移支撑元组 ((下标, 平移), ...)。

    平移取值按绝对值递增排列 [−1, 1, −2, 2, ...]；translation_bound=1
    时与旧版枚举顺序完全一致。
    """
    choices = [d for a in range(1, translation_bound + 1) for d in (-a, a)]
    for size in range(1, min(width, support_max) + 1):
        for indices in combinations(range(width), size):
            for deltas in product(choices, repeat=size):
                yield tuple(zip(indices, deltas))


def _base_canonical_key(cert, order):
    """基变换的规范键：abs 分量按首项为正定向、整体分量排序。

    仅在 natural 域且标 abs 的分量上定向符号（检查端独立核对），
    其余分量原样；分量排序把输出分量置换视为同一类。此键只用于
    同倍率多基选择时的搜索去重截断，不参与任何证书结论。
    """
    parts = []
    for f_json, pos in zip(cert.get("F") or [], cert.get("positivity") or []):
        poly = poly_from_json(f_json)
        if isinstance(pos, dict) and pos.get("abs_value") is True and poly:
            first = next((m for m in order if poly.get(m)), None)
            if first is not None and poly[first] < 0:
                poly = {m: -v for m, v in poly.items()}
        parts.append(tuple(sorted(poly.items())))
    return tuple(sorted(parts))


def _lcm(a, b):
    return a * b // gcd(a, b)


def _prime_factors(n):
    out, x, p = set(), n, 2
    while p * p <= x:
        while x % p == 0:
            out.add(p)
            x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        out.add(x)
    return out


def _affine_coeffs(poly, param_int, witnesses_int):
    """把整数仿射多项式拆为 (常数, 参数系数, 见证系数元组)；否则 None。"""
    g0, gn = 0, 0
    gw = [0] * len(witnesses_int)
    if not poly:
        return None
    for mono_str, coeff in poly.items():
        if coeff.denominator != 1:
            return None
        coeff = int(coeff)
        if mono_str == "":
            g0 += coeff
        elif len(mono_str) == 1 and mono_str == param_int:
            gn += coeff
        elif len(mono_str) == 1 and mono_str in witnesses_int:
            gw[witnesses_int.index(mono_str)] += coeff
        else:
            return None
    return g0, gn, tuple(gw)


def _mod_solutions(eqs, variables_int, m):
    """枚举满足全部旧等式 (mod m) 的 (参数余数, 见证元组) 列表。

    调用方已以工作量上限把关；等式系数须为整数（解析层保证）。
    """
    terms = []
    for eq in eqs:
        eq_terms = []
        for mono_str, coeff in eq.items():
            if coeff.denominator != 1:
                return None
            eq_terms.append((int(coeff), tuple(mono_str.count(v)
                                                 for v in variables_int)))
        terms.append(eq_terms)
    out = []
    for vals in product(range(m), repeat=len(variables_int)):
        env = dict(zip(variables_int, vals))
        ok = True
        for eq_terms in terms:
            total = 0
            for coeff, exps in eq_terms:
                term = coeff % m
                for v, e in zip(variables_int, exps):
                    if e:
                        term = term * pow(env[v], e, m) % m
                total = (total + term) % m
            if total != 0:
                ok = False
                break
        if ok:
            out.append((vals[0], vals[1:]))
    return out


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
                 guarded_time_budget_s=None, stats=None,
                 translation_bound=1, bases_per_k=1, feedback=None,
                 feedback_old_cap=16, feedback_work_cap=250000):
    """按确定性顺序产生有条件提升候选证书；stats 原地更新。

    新增参数均为显式扩展，默认值与旧版完全一致：
    translation_bound=1（每分量平移绝对值上限，1..3）、bases_per_k=1
    （同倍率保留基变换数）、feedback=None（已核验分支表，元素为
    {"k", "r", "condition"} 且 condition 为证书多项式 JSON；非空时
    同组候选按缺口余数信号降序做例子搜索，零分后排不剪除）。
    """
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
        "translation_bound": translation_bound, "bases_per_k": bases_per_k,
        "base_canonical_duplicates_skipped": 0, "base_per_k_skipped": 0,
        "bases_selected_by_k": {}, "feedback_deferred": 0,
        "feedback_scored": 0, "feedback": {"enabled": feedback is not None},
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
            if type(translation_bound) is not int \
                    or not (1 <= translation_bound <= _MAX_TRANSLATION_BOUND):
                raise ValueError("平移绝对值上限不合法")
            if type(bases_per_k) is not int or not (1 <= bases_per_k <= 16):
                raise ValueError("同倍率基变换数不合法")
            for _cap in (feedback_old_cap, feedback_work_cap):
                if type(_cap) is not int or _cap <= 0:
                    raise ValueError("反馈预算上限不合法")
            if feedback is not None and not isinstance(feedback, (list, tuple)):
                raise ValueError("feedback 须为分支表列表或 None")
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

        # 反馈分支表结构校验（仅排序信号；调用方须先独立核验，
        # 本模块不导入核验器，校验失败按不支持处理而非静默忽略）。
        feedback_branches = []
        if feedback is not None:
            try:
                allowed_fb = set(variables_int) | {""}
                for entry in feedback:
                    if not isinstance(entry, dict) \
                            or set(entry) != {"k", "r", "condition"}:
                        raise ValueError("feedback 分支字段不合法")
                    fk, fr = entry["k"], entry["r"]
                    if type(fk) is not int or type(fr) is not int \
                            or not (2 <= fk <= 10 ** 6) or not (0 <= fr < fk):
                        raise ValueError("feedback 分支 k/r 不合法")
                    f_poly = poly_from_json(entry["condition"])
                    if _affine_coeffs(f_poly, param_int, witnesses_int) is None \
                            or not set(f_poly) <= allowed_fb:
                        raise ValueError("feedback 分支条件非整数仿射或含未知变量")
                    feedback_branches.append((fk, fr, f_poly))
            except Exception as exc:
                stats.update({"status": "unsupported", "reason": str(exc)[:300]})
                return
            stats["feedback"] = {"enabled": True,
                                 "branch_count": len(feedback_branches)}

        # 基变换：调用上一轮通用算法，取已核验的 r=0 变换（默认每 K
        # 首个；bases_per_k>1 时每 K 至多该数目的规范化互异者）；
        # 基阶段只消耗全程预算的剩余部分，与后续阶段共用同一截止时间。
        base_stats = {}
        bases = {}  # k -> [已核验基证书（发现序）]
        base_keys = {}  # k -> {规范键}
        base_truncated = False
        if bases_per_k == 1:
            _layer_cap, _total_cap = 1, _MAX_BASE_CANDIDATES
        else:
            _total_cap = min(_MAX_BASE_CANDIDATES_EXTENDED,
                             max(_MAX_BASE_CANDIDATES, bases_per_k * 1024))
            _layer_cap = _total_cap
        remaining = overall_deadline - time.monotonic()
        if remaining > 0:
            gen = iter_candidates(
                spec, time_budget_s=remaining, enum_budget=int(enum_budget),
                stats=base_stats, max_per_branch_layer=_layer_cap,
                max_total_candidates=_total_cap)
            for base_cert in gen:
                stats["base_candidates_seen"] += 1
                if base_cert.get("r") != 0:
                    stats["base_nonzero_r_skipped"] += 1
                    continue
                bk = base_cert.get("k")
                if type(bk) is not int or bk < 2:
                    stats["base_rejected"] += 1
                    continue
                if len(bases.get(bk, ())) >= bases_per_k:
                    stats["base_per_k_skipped"] += 1
                    continue
                try:
                    ckey = _base_canonical_key(base_cert, order)
                except Exception:
                    stats["base_rejected"] += 1
                    continue
                if ckey in base_keys.get(bk, set()):
                    stats["base_canonical_duplicates_skipped"] += 1
                    continue
                if _verify_base(spec, base_cert).get("status") != "verified":
                    stats["base_rejected"] += 1
                    continue
                bases.setdefault(bk, []).append(base_cert)
                base_keys.setdefault(bk, set()).add(ckey)
                if len(bases) >= _MAX_BASES and all(
                        len(v) >= bases_per_k for v in bases.values()):
                    base_truncated = True
                    gen.close()
                    break
        else:
            stats["deadline_exceeded"] = True
            base_stats = {"status": "deadline"}
        # 传播底层截断：底层搜索撞总候选上限会自行停止且其 status 可能
        # 误标 complete（见 qlift_search 结尾归一化），本层按已见候选数
        # 核对；底层 deadline 同样传播。任一成立都使整体不得称完备。
        if base_stats.get("status") == "deadline":
            base_truncated = True
            stats["deadline_exceeded"] = True
        if stats["base_candidates_seen"] >= _total_cap:
            base_truncated = True
        stats["base_truncated"] = base_truncated
        stats["bases_k"] = sorted(bases)
        stats["bases_selected_by_k"] = {
            str(bk): len(bases[bk]) for bk in sorted(bases)}
        stats["base_candidate_cap"] = (
            _MAX_BASE_CANDIDATES if bases_per_k == 1 else _total_cap)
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
            stats["status"] = "truncated" if (
                stats["deadline_exceeded"] or base_truncated) else "unknown"
            return

        # 缺口反馈上下文：由反馈分支倍率导出旧模数（素因子幂，封顶
        # feedback_old_cap），逐模数枚举旧等式余数解并统计每 (K,r)
        # 已支持的旧参数余数；补集只是排序信号。工作量超上限的模数
        # 直接跳过（记录，不作排除），全部跳过时分数恒 0、保持原序。
        fb_ctx = None
        if feedback is not None:
            fb_ctx = {"sols_by_m": {}, "missing": {}, "tried": [],
                      "skipped": [], "cache": {}}
            try:
                big_l = 1
                for _k in sorted({b[0] for b in feedback_branches} | set(bases)):
                    big_l = _lcm(big_l, _k)
                old_moduli = {1}
                for _p in _prime_factors(big_l):
                    _v = _p
                    while _v <= feedback_old_cap:
                        old_moduli.add(_v)
                        if _v > feedback_old_cap // _p:
                            break
                        _v *= _p
                for _m in sorted(old_moduli):
                    if _m == 1:
                        continue
                    if _m ** (len(variables_int)) > feedback_work_cap:
                        fb_ctx["skipped"].append(_m)
                        continue
                    _sols = _mod_solutions(eqs, variables_int, _m)
                    if _sols is None:
                        fb_ctx["skipped"].append(_m)
                        continue
                    fb_ctx["sols_by_m"][_m] = _sols
                    fb_ctx["tried"].append(_m)
                for _m, _sols in fb_ctx["sols_by_m"].items():
                    for (_fk, _fr, _fpoly) in feedback_branches:
                        _ac = _affine_coeffs(_fpoly, param_int, witnesses_int)
                        _sup = fb_ctx["missing"].setdefault((_fk, _fr, _m), set())
                        # 先收集支持集再取补，避免边写边读
                        _hit = set()
                        for (_a, _w) in _sols:
                            if (_ac[0] + _ac[1] * _a
                                    + sum(c * x for c, x in zip(_ac[2], _w))) % _m == 0:
                                _hit.add(_a)
                        _sup.update(_hit)
                    for _key in list(fb_ctx["missing"]):
                        if _key[2] == _m:
                            fb_ctx["missing"][_key] = set(range(_m)) - fb_ctx["missing"][_key]
                stats["feedback"].update({
                    "old_moduli_tried": fb_ctx["tried"],
                    "old_moduli_skipped_work_cap": fb_ctx["skipped"],
                    "missing_by_old_modulus": [
                        [kk, rr, mm, len(vv)]
                        for (kk, rr, mm), vv in sorted(fb_ctx["missing"].items())],
                    "semantics": ("旧参数侧模缺口（排序信号）；零分后排不剪除，"
                                  "跳过模数不作排除")})
            except Exception as exc:  # 反馈计算失败只降级为无信号排序
                fb_ctx = None
                stats["feedback"].update({"enabled": True,
                                          "error": str(exc)[:200],
                                          "old_moduli_tried": [],
                                          "old_moduli_skipped_work_cap": [],
                                          "missing_by_old_modulus": []})

        def _feedback_score(kk, rr, g_poly):
            if fb_ctx is None:
                return 0
            key = (kk, rr, tuple(sorted(poly_to_json(g_poly).items())))
            if key in fb_ctx["cache"]:
                return fb_ctx["cache"][key]
            ac = _affine_coeffs(g_poly, param_int, witnesses_int)
            total = 0
            if ac is not None:
                for _m, _sols in fb_ctx["sols_by_m"].items():
                    _hit = set()
                    for (_a, _w) in _sols:
                        if (ac[0] + ac[1] * _a
                                + sum(c * x for c, x in zip(ac[2], _w))) % _m == 0:
                            _hit.add(_a)
                    _missing = fb_ctx["missing"].get((kk, rr, _m),
                                                      set(range(_m)))
                    total += len(_hit & _missing)
            fb_ctx["cache"][key] = total
            return total

        seen = set()
        guarded_start = time.monotonic()
        guarded_deadline = overall_deadline
        if guarded_time_budget_s is not None:
            guarded_deadline = min(
                overall_deadline,
                guarded_start + float(guarded_time_budget_s))
        stats["guarded_time_budget_s"] = round(
            max(0.0, guarded_deadline - guarded_start), 6)
        def _build_cert(base_cert, kk, rr, support, f_prime, cond_scales,
                        g_poly, positivity, example):
            return {
                "kind": "guarded_lift",
                "problem": {"goal": spec["goal"],
                            "given": list(spec["given"]),
                            "domain": spec["domain"]},
                "param": param, "witnesses": list(witnesses),
                "k": kk, "r": rr,
                "base": copy.deepcopy(base_cert),
                "perturbation": _perturbation_json(support),
                "F": [poly_to_json(f) for f in f_prime],
                "multipliers": copy.deepcopy(base_cert["multipliers"]),
                "condition": {
                    "poly": poly_to_json(g_poly),
                    "multipliers": [poly_to_json(_const_poly(c))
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
                "external_premises_not_propagated": list(spec["given"]),
                "conclusion": "guarded_lift",
            }

        stop = False
        for k, base_cert in ((kk, bc) for kk in sorted(bases)
                             for bc in bases[kk]):
            if stop:
                break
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
                group, group_seen = [], set()
                for support in _iter_translation_vectors(
                        len(witnesses), support_eff, translation_bound):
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
                        if dedupe_key in seen or (
                                fb_ctx is not None and dedupe_key in group_seen):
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
                        if fb_ctx is not None:
                            group_seen.add(dedupe_key)
                            group.append({
                                "order": len(group), "support": support,
                                "f_prime": f_prime, "cond_scales": cond_scales,
                                "g_poly": g_poly, "positivity": positivity,
                                "dedupe_key": dedupe_key, "size_key": size_key,
                                "score": _feedback_score(k, r_new, g_poly)})
                            stats["feedback_scored"] += 1
                            continue
                        example = _find_example(
                            spec, parsed, eqs, g_poly, f_prime, positivity,
                            k, r_new, given_fs, example_bound,
                            deadline=guarded_deadline)
                        if example is None:
                            stats["example_missing"] += 1
                            continue
                        seen.add(dedupe_key)
                        cert = _build_cert(base_cert, k, r_new, support,
                                           f_prime, cond_scales, g_poly,
                                           positivity, example)
                        stats["candidates_yielded"] += 1
                        stats["support_emitted_by_size"][size_key] = \
                            stats["support_emitted_by_size"].get(size_key, 0) + 1
                        yield cert
                if fb_ctx is not None and group:
                    if stats["deadline_exceeded"]:
                        stats["feedback_deferred"] += len(group)
                    else:
                        ordered = sorted(
                            group, key=lambda e: (-e["score"], e["order"]))
                        for _pos, _item in enumerate(ordered):
                            if time.monotonic() >= guarded_deadline:
                                stats["deadline_exceeded"] = True
                                stats["feedback_deferred"] += \
                                    len(ordered) - _pos
                                stop = True
                                break
                            _example = _find_example(
                                spec, parsed, eqs, _item["g_poly"],
                                _item["f_prime"], _item["positivity"], k,
                                r_new, given_fs, example_bound,
                                deadline=guarded_deadline)
                            if _example is None:
                                stats["example_missing"] += 1
                                continue
                            seen.add(_item["dedupe_key"])
                            cert = _build_cert(
                                base_cert, k, r_new, _item["support"],
                                _item["f_prime"], _item["cond_scales"],
                                _item["g_poly"], _item["positivity"], _example)
                            stats["candidates_yielded"] += 1
                            _sk = _item["size_key"]
                            stats["support_emitted_by_size"][_sk] = \
                                stats["support_emitted_by_size"].get(_sk, 0) + 1
                            yield cert
        stats["guarded_elapsed_s"] = round(time.monotonic() - guarded_start, 3)
        if stats["translation_truncated"] or stats["deadline_exceeded"] \
                or base_truncated:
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
