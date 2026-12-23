"""缺口反馈对比：基线、扩展无反馈、扩展有反馈（三模式同预算）。

从普通 spec（{"goal", "given", "domain"} JSON，可供后续盲测）出发：
基线分支取已核验归档（--baseline-archive，经 guarded_lifts
verify_archive 完整重验）或以旧默认参数现跑；扩展模式显式开启
小平移界（translation_bound）与同倍率多基（bases_per_k），有反馈
模式另把基线已核验分支表作为排序信号传入通用搜索（信号只影响
例子搜索顺序，零分后排不剪除，截断记 deferred）。三模式固定相同
总时限与平移评估硬限，逐模式以独立核验器重放全部候选。

输出：spec 命中 guarded-lifts 冻结用例时写完整 guarded-lifts/2
归档（其余用例取基线归档条目，目标用例为原分支+选中增量去重，
保持 verify_archive 可校验）；否则写 guarded-feedback/1 精简表。
顶层 feedback_comparison 含逐模式计数/计时/截断、模覆盖
（guarded_obstructions 对各分支表重算）与有限实际单步诊断
（仅当从原式检测到四见证平方和结构时按旧覆盖口径枚举，不命中
则如实记 skipped；焦点目标由 --focus-target 显式给出，不写死）。
本脚本不作整题结论：原题仍 UNKNOWN（除非另有完整证书）。

用法（仓库根目录）：
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_feedback \
      --spec <spec.json> --baseline-archive <guarded_lifts.json> \
      --out results/four/feedback_lifts.json --focus-target 449 \
      --time-budget-s 120 --translation-limit 8192 \
      --translation-bound 2 --bases-per-k 3 --step-max 500
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_feedback \
      --verify <feedback 输出>
"""
from __future__ import annotations

import argparse
import copy
import json
import sys
from itertools import permutations
from pathlib import Path

from benchmarks import guarded_lifts
from benchmarks.guarded_coverage import unordered_solutions
from benchmarks.guarded_lifts import run_problem, verify_archive
from benchmarks.guarded_obstructions import analyze_archive
from descent.qformula import compile_context
from descent.qguard_check import verify as _verify_guarded
from descent.qlift_check import _norm_problem, _parse_problem

_FEEDBACK_SCHEMAS = ("guarded-lifts/2", "guarded-feedback/1")


def load_spec(path):
    """读取普通 spec JSON 并归一为题目 dict。"""
    data = json.loads(Path(path).expanduser().read_text(encoding="utf-8"))
    if not isinstance(data, dict) or not isinstance(data.get("goal"), str):
        raise ValueError("spec 须为含 goal 的对象")
    given = data.get("given") or []
    if isinstance(given, str):
        given = [ln.strip() for ln in given.splitlines() if ln.strip()]
    if not isinstance(given, list) or not all(isinstance(g, str) for g in given):
        raise ValueError("spec.given 不合法")
    if data.get("domain") not in ("natural", "positive"):
        raise ValueError("spec.domain 不合法")
    case_id = data.get("case_id") if isinstance(data.get("case_id"), str) \
        else "feedback-spec"
    return {"case_id": case_id, "goal": data["goal"], "given": list(given),
            "domain": data["domain"]}


def _spec_of(case):
    return {"goal": case["goal"], "given": list(case["given"]),
            "domain": case["domain"]}


def _branch_key(branch):
    return (branch["k"], branch["r"],
            json.dumps(branch["condition"], sort_keys=True))


def _feedback_branches(entry):
    out, seen = [], set()
    for branch in entry.get("guarded_branches") or []:
        cert = branch["certificate"]
        item = {"k": cert["k"], "r": cert["r"],
                "condition": cert["condition"]["poly"]}
        key = (item["k"], item["r"],
               json.dumps(item["condition"], sort_keys=True))
        if key not in seen:
            seen.add(key)
            out.append(item)
    return out


def _mode_summary(entry):
    stats = entry.get("stats") or {}
    keep = ("status", "elapsed_s", "base_elapsed_s", "guarded_elapsed_s",
            "candidates_yielded", "translation_evaluated",
            "translation_limit", "translation_bound", "bases_per_k",
            "bases_k", "bases_selected_by_k", "base_truncated",
            "translation_truncated", "deadline_exceeded",
            "example_missing", "duplicates_skipped",
            "base_canonical_duplicates_skipped", "feedback_scored",
            "feedback_deferred", "residual_non_affine",
            "residual_not_proportional", "condition_rejected")
    branches = entry.get("guarded_branches") or []
    return {
        "status": entry.get("status"),
        "branches": len(branches),
        "branch_keys": sorted({(b["k"], b["r"]) for b in branches}),
        "conditions": len({json.dumps(b["condition"], sort_keys=True)
                           for b in branches}),
        "elapsed_s": entry.get("elapsed_s"),
        "stats": {k: stats.get(k) for k in keep},
        "feedback": stats.get("feedback"),
    }


def _increments(entry, baseline_entry):
    base_keys = {_branch_key(b) for b in baseline_entry.get("guarded_branches") or []}
    out = []
    for branch in entry.get("guarded_branches") or []:
        if _branch_key(branch) not in base_keys:
            out.append([branch["k"], branch["r"], branch["condition_display"]])
    return sorted(out)


def _modular_summary(entry):
    try:
        result = analyze_archive(
            {"schema": "guarded-lifts/2", "problems": [copy.deepcopy(entry)]})
        rec = result["problems"][0]
        return {
            "status": rec.get("status"),
            "branch_count": rec.get("branch_count"),
            "smallest_gap_modulus": rec.get("smallest_gap_modulus"),
            "unreachable_ranges_at_smallest_gap":
                rec.get("unreachable_ranges_at_smallest_gap"),
            "progression": [
                {"target_modulus": p["target_modulus"],
                 "reachable_count": p["reachable_count"],
                 "unreachable_count": p["unreachable_count"],
                 "unreachable_ranges": p["unreachable_ranges"],
                 "resource_limited_branches": p["resource_limited_branches"]}
                for p in rec.get("progression") or []],
        }
    except Exception as exc:
        return {"status": "skipped", "reason": str(exc)[:300]}


def _is_sum_of_four_squares(spec):
    """从解析后的原等式检测单位系数四平方和结构（不按题号/名称）。"""
    try:
        parsed = _parse_problem(spec)
    except Exception:
        return None
    if len(parsed["eq_polys"]) != 1 or len(parsed["witnesses"]) != 4:
        return None
    eq = parsed["eq_polys"][0]
    expect = {parsed["param_int"]: -1}
    for w in parsed["witnesses_int"]:
        expect[w + w] = 1
    from fractions import Fraction
    got = {m: c for m, c in eq.items() if c}
    if got != {m: Fraction(v) for m, v in expect.items()}:
        return None
    return parsed


def _condition_coeffs(cond_poly, inverse, param, witnesses):
    """把条件 JSON 拆为 (常数, 参数系数, 见证系数元组)（按原变量序）。"""
    g0, gn = 0, 0
    gw = [0] * len(witnesses)
    for mono, coeff_text in cond_poly.items():
        coeff = int(coeff_text)
        if mono == "":
            g0 += coeff
        elif len(mono) == 1 and inverse[mono] == param:
            gn += coeff
        elif len(mono) == 1 and inverse[mono] in witnesses:
            gw[witnesses.index(inverse[mono])] += coeff
        else:
            return None
    return g0, gn, tuple(gw)


def actual_step_diagnostic(spec, entries, *, step_max=500, focus_targets=()):
    """有限实际单步覆盖诊断（仅四平方和检测命中时），区分模覆盖。

    每模式：奇数目标 1..step_max 中能由一条已核验分支从某个具体
    旧解一步得到的数目；焦点目标逐 (K,r) 前驱报告满足情况。
    这是有限枚举诊断，不是覆盖证明。
    """
    # 域/前提门槛：枚举的旧表示分量非负（含 0），只适用于 natural 域
    # 且无给定前提的规格；positive 域（含 0 分量）或带前提时旧表示
    # 未必是合法旧解，直接跳过，绝不误报覆盖。
    if spec.get("domain") != "natural" or spec.get("given"):
        return {"status": "skipped",
                "reason": ("规格域非 natural 或带给定前提，跳过有限实际单步"
                           "诊断（旧表示枚举未按该域/前提过滤）")}
    parsed = _is_sum_of_four_squares(spec)
    if parsed is None:
        return {"status": "skipped",
                "reason": ("未检测到四见证平方和结构，跳过有限实际单步诊断"
                           "（模覆盖仍由 guarded_obstructions 口径报告）")}
    inverse = parsed["inverse"]
    param = parsed["param"]
    witnesses = parsed["witnesses"]
    unordered_cache, ordered_cache = {}, {}

    def unordered(target):
        if target not in unordered_cache:
            unordered_cache[target] = unordered_solutions(target)
        return unordered_cache[target]

    def ordered(target):
        if target not in ordered_cache:
            seen = set()
            for tup in unordered(target):
                seen.update(permutations(tup))
            ordered_cache[target] = sorted(seen)
        return ordered_cache[target]

    modes = {}
    for label, entry in entries.items():
        units, seen, skipped_non_affine = [], set(), 0
        for branch in entry.get("guarded_branches") or []:
            key = _branch_key(branch)
            if key in seen:
                continue
            seen.add(key)
            coeffs = _condition_coeffs(branch["condition"], inverse, param,
                                       witnesses)
            if coeffs is None:
                skipped_non_affine += 1
                continue  # 非仿射条件不进入单步诊断
            units.append({"k": branch["k"], "r": branch["r"],
                          "coeffs": coeffs,
                          "condition_display": branch["condition_display"]})
        satisfying_cache = {}

        def satisfying(unit_index, target_n):
            key = (unit_index, target_n)
            if key not in satisfying_cache:
                g0, gn, gw = units[unit_index]["coeffs"]
                base = g0 + gn * target_n
                hits = [0, 0]  # [有序满足数, 涉及的无序组数近似以组计]
                hit_groups = set()
                for tup in ordered(target_n):
                    if base + sum(c * x for c, x in zip(gw, tup)) == 0:
                        hits[0] += 1
                        hit_groups.add(tuple(sorted(tup)))
                satisfying_cache[key] = (sorted(hit_groups), hits[0])
            return satisfying_cache[key]

        def covered(target):
            for u in units:
                if target < u["r"] or (target - u["r"]) % u["k"]:
                    continue
                n = (target - u["r"]) // u["k"]
                g0, gn, gw = u["coeffs"]
                base = g0 + gn * n
                if any(base + sum(c * x for c, x in zip(gw, tup)) == 0
                       for tup in ordered(n)):
                    return True
            return False

        odd_targets = list(range(1, step_max + 1, 2))
        uncovered = [t for t in odd_targets if not covered(t)]
        focus = []
        for target in focus_targets:
            preds = {}
            for i, u in enumerate(units):
                if target < u["r"] or (target - u["r"]) % u["k"]:
                    continue
                n = (target - u["r"]) // u["k"]
                pred = preds.setdefault((u["k"], u["r"], n), {
                    "k": u["k"], "r": u["r"], "n": n,
                    "old_representations": len(unordered(n)),
                    "branch_results": []})
                hits, ordered_count = satisfying(i, n)
                pred["branch_results"].append({
                    "condition_display": u["condition_display"],
                    "unordered_satisfying": len(hits),
                    "ordered_satisfying": ordered_count})
            focus.append({
                "target": target, "covered": covered(target),
                "predecessors": [preds[k] for k in sorted(preds)]})
        modes[label] = {
            "branches_used": len(units),
            "skipped_non_affine": skipped_non_affine,
            "odd_range": [1, step_max],
            "covered_odd": len(odd_targets) - len(uncovered),
            "uncovered_odd": uncovered,
            "focus": focus}
    return {"status": "done",
            "method": ("有限奇数单步诊断：分支 (K,r,G) 需旧参数 "
                       "n=(N-r)/K 为整数且某旧解排列满足 G=0；"
                       "与模可达（必要条件）严格区分，不作全称主张"),
            "modes": modes}


def verify_feedback_archive(path):
    """重验 feedback 输出：/2 委托 guarded_lifts.verify_archive，其余逐证重验。"""
    try:
        data = json.loads(Path(path).expanduser().read_text(encoding="utf-8"))
    except Exception as exc:
        print("ERROR: 无法读取 JSON: %s" % exc, file=sys.stderr)
        return 2
    if not isinstance(data, dict) or data.get("schema") not in _FEEDBACK_SCHEMAS:
        print("ERROR: schema 非法或缺失", file=sys.stderr)
        return 2
    if data.get("schema") == "guarded-lifts/2":
        if verify_archive(str(path)) != 0:
            return 2
        print("verify-ok: guarded-lifts/2 全量重验通过", flush=True)
        return 0
    problems = data.get("problems")
    if not isinstance(problems, list) or not problems:
        print("ERROR: problems 缺失", file=sys.stderr)
        return 2
    # /1 与 /2 同口径逐条严格重算（普通 spec 亦然）：条目字段、题目与
    # 参数解析、每分支字段集、k/r 类型与范围、证书 k/r 一致、(k,r,G)
    # 去重、F/condition/example/perturbation 与证书一致、展示串由证书
    # 按原变量映射重算、checker 与本次重验逐字一致。空分支表合法。
    total = 0
    seen_case_ids = set()
    for entry in problems:
        def fail(msg):
            print("ERROR: %s" % msg, file=sys.stderr)
            return 2

        if not isinstance(entry, dict):
            return fail("problems 条目不是对象")
        case_id = entry.get("case_id")
        if not isinstance(case_id, str) or case_id in seen_case_ids:
            return fail("case_id 缺失或重复")
        seen_case_ids.add(case_id)
        required = {"case_id", "problem", "status",
                    "external_premises_not_propagated", "param", "witnesses",
                    "guarded_branches", "branch_keys_covered"}
        if not required <= set(entry):
            return fail("%s 记录缺少字段" % case_id)
        try:
            spec = _norm_problem(entry["problem"])
            parsed = _parse_problem(spec)
        except Exception as exc:
            return fail("%s problem 不可解析: %s" % (case_id, exc))
        if entry["problem"] != spec:
            return fail("%s 的 problem 与规范化规格不一致" % case_id)
        if entry["external_premises_not_propagated"] != spec["given"]:
            return fail("%s 的未传播前提与规格不一致" % case_id)
        if entry.get("param") != parsed["param"] \
                or entry.get("witnesses") != parsed["witnesses"]:
            return fail("%s param/witnesses 与规格不一致" % case_id)
        branches = entry["guarded_branches"]
        if not isinstance(branches, list):
            return fail("%s guarded_branches 非法" % case_id)
        if entry["status"] != ("guarded_lifts_found" if branches else "unknown"):
            return fail("%s 的 status 与分支记录不一致" % case_id)
        try:
            _, _, mapping = compile_context(spec["goal"], list(spec["given"]))
            inverse = {internal: original for original, internal in mapping.items()}
        except Exception as exc:
            return fail("%s 变量映射失败: %s" % (case_id, exc))
        seen_keys = set()
        for branch in branches:
            if not isinstance(branch, dict) \
                    or set(branch) != guarded_lifts._BRANCH_FIELDS:
                return fail("%s 分支记录字段非法或缺失" % case_id)
            k, r = branch["k"], branch["r"]
            if type(k) is not int or type(r) is not int or not (0 < r < k):
                return fail("%s 非法 k/r: %r/%r" % (case_id, k, r))
            cert = branch["certificate"]
            if not isinstance(cert, dict) or type(cert.get("k")) is not int \
                    or type(cert.get("r")) is not int \
                    or cert.get("k") != k or cert.get("r") != r:
                return fail("%s 证书 k/r 与分支记录不一致" % case_id)
            if not isinstance(cert.get("condition"), dict) \
                    or branch.get("condition") != cert["condition"].get("poly"):
                return fail("%s 分支 condition 与证书不一致" % case_id)
            cond_key = json.dumps(cert["condition"].get("poly"), sort_keys=True)
            key = (k, r, cond_key)
            if key in seen_keys:
                return fail("%s 分支重复: %r" % (case_id, key[:2]))
            seen_keys.add(key)
            if branch.get("F") != cert.get("F"):
                return fail("%s 分支 F 与证书不一致" % case_id)
            if branch.get("example") != cert.get("example"):
                return fail("%s 分支 example 与证书不一致" % case_id)
            if branch.get("perturbation") != cert.get("perturbation"):
                return fail("%s 分支 perturbation 与证书不一致" % case_id)
            fresh = _verify_guarded(spec, cert)
            if fresh.get("status") != "verified":
                return fail("%s 证书重验失败 k=%d r=%d: %s" % (
                    case_id, k, r, fresh.get("reason", "")))
            if branch.get("checker") != fresh:
                return fail("%s checker 记录与本次重验结果不一致" % case_id)
            if branch.get("F_display") != guarded_lifts._f_display(cert, inverse):
                return fail("%s F_display 与证书重算不一致" % case_id)
            if branch.get("condition_display") \
                    != guarded_lifts._condition_display(cert, inverse):
                return fail("%s condition_display 与证书重算不一致" % case_id)
            total += 1
        expected_keys = sorted({(b["k"], b["r"]) for b in branches})
        if entry.get("branch_keys_covered") != [[kk, rr] for kk, rr in expected_keys]:
            return fail("%s branch_keys_covered 与分支记录不一致" % case_id)
    print("verify-ok: %d 张证书经独立重验通过" % total, flush=True)
    return 0


def _baseline_entry(spec, baseline_data, case, budgets):
    if baseline_data is not None:
        for entry in baseline_data.get("problems") or []:
            if isinstance(entry, dict) and entry.get("problem") == spec:
                return copy.deepcopy(entry)
    return run_problem(case, time_budget_s=budgets["time_budget_s"],
                       enum_budget=budgets["enum_budget"],
                       example_bound=budgets["example_bound"],
                       support_max=budgets["support_max"],
                       translation_limit=budgets["translation_limit"])


def build(spec, *, baseline_data=None, budgets, extended, step_max,
          focus_targets):
    case = {"case_id": budgets.get("case_id") or "feedback-spec",
            "goal": spec["goal"], "given": list(spec["given"]),
            "domain": spec["domain"]}
    baseline = _baseline_entry(spec, baseline_data, case, budgets)
    fb = _feedback_branches(baseline)
    ext_args = dict(time_budget_s=budgets["time_budget_s"],
                    enum_budget=budgets["enum_budget"],
                    example_bound=budgets["example_bound"],
                    support_max=budgets["support_max"],
                    translation_limit=budgets["translation_limit"],
                    translation_bound=extended["translation_bound"],
                    bases_per_k=extended["bases_per_k"])
    ext_no_feedback = run_problem(case, feedback=None, **ext_args)
    ext_feedback = run_problem(case, feedback=fb, **ext_args)

    base_keys = {_branch_key(b) for b in baseline.get("guarded_branches") or []}
    increments = [copy.deepcopy(b)
                  for b in ext_feedback.get("guarded_branches") or []
                  if _branch_key(b) not in base_keys]
    increments.sort(key=lambda b: (b["k"], b["r"], b["condition_display"],
                                   json.dumps(b["F"], sort_keys=True)))
    merged = copy.deepcopy(baseline)
    merged["guarded_branches"] = list(baseline.get("guarded_branches") or []) \
        + increments
    merged["status"] = "guarded_lifts_found" if merged["guarded_branches"] \
        else "unknown"
    merged["branch_keys_covered"] = [
        [k, r] for k, r in sorted({(b["k"], b["r"])
                                    for b in merged["guarded_branches"]})]
    merged["feedback_selection"] = {
        "source_mode": "extended_feedback",
        "dedupe_key": "(k,r,condition)",
        "baseline_branches": len(baseline.get("guarded_branches") or []),
        "selected_increments": len(increments),
        "note": "原分支在前，增量为扩展有反馈模式中不在基线键集内的已核验分支"}
    # 合并条目沿用基线条目的 stats/elapsed_s 字段（verify_archive 只要求
    # 字段存在），必须明确标注来源，防止被当作合并搜索统计。
    merged["stats_provenance"] = {
        "source": "baseline_entry",
        "meaning": ("stats/elapsed_s 原样保留自基线条目，不是合并后搜索统计；"
                    "合并分支数见 guarded_branches 条数，扩展模式搜索统计"
                    "见顶层 feedback_comparison.modes.extended_feedback")}

    entries = {"baseline": baseline, "extended_no_feedback": ext_no_feedback,
               "extended_feedback": ext_feedback, "merged": merged}
    comparison = {
        "modes": {label: _mode_summary(entry) for label, entry in entries.items()},
        "increments_vs_baseline": {
            "extended_no_feedback": _increments(ext_no_feedback, baseline),
            "extended_feedback": _increments(ext_feedback, baseline),
            "merged_selected": [[b["k"], b["r"], b["condition_display"]]
                                for b in increments]},
        "modular_coverage": {label: _modular_summary(entry)
                             for label, entry in entries.items()},
        "actual_single_step": actual_step_diagnostic(
            spec, entries, step_max=step_max, focus_targets=focus_targets),
        "timing_note": ("三模式同每题总时限与平移硬限（见 budget）；"
                        "基线取归档时不再计时，计时对比仅含现跑模式"),
        "conclusion": ("原题仍 UNKNOWN：本表只含逐分支 guarded_lift 与有限"
                       "诊断，不构成整题证书"),
    }
    comparison["modes"]["merged"]["stats_source"] = \
        "baseline_entry_stats_not_merged_totals"
    return baseline_data, merged, comparison, entries


def _full_archive(spec, merged, baseline_data, comparison, budgets, extended):
    selected = guarded_lifts.selected_cases()
    by_id = {}
    if baseline_data is not None:
        by_id = {e.get("case_id"): e for e in baseline_data.get("problems") or []
                 if isinstance(e, dict)}
    problems = []
    for case in selected:
        case_spec = _spec_of(case)
        entry = None
        for prob in [merged]:
            if prob.get("problem") == case_spec:
                entry = copy.deepcopy(prob)
                entry["case_id"] = case["case_id"]
                break
        if entry is None and case["case_id"] in by_id:
            entry = copy.deepcopy(by_id[case["case_id"]])
        if entry is None:
            entry = run_problem(case, time_budget_s=budgets["time_budget_s"],
                                enum_budget=budgets["enum_budget"],
                                example_bound=budgets["example_bound"],
                                support_max=budgets["support_max"],
                                translation_limit=budgets["translation_limit"])
        problems.append(entry)
    return {
        "schema": "guarded-lifts/2",
        "source": ("benchmarks.guarded_feedback：基线归档条目 + 扩展有反馈"
                   "选中增量（目标用例），其余用例为基线条目"),
        "budget": {**budgets, "extended": extended},
        "conclusion_scope": ("逐分支 guarded_lift：仅对满足附加条件 G=0 的"
                             "旧解有效；不冒充整题 PROVED"),
        "feedback_comparison": comparison,
        "problems": problems,
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--spec", default=None, help="普通 spec JSON 路径")
    ap.add_argument("--baseline-archive", default=None,
                    help="已核验 guarded-lifts 归档（复用基线条目）")
    ap.add_argument("--out", default=None, help="输出 JSON（拒绝覆盖）")
    ap.add_argument("--verify", dest="verify_path", default=None, metavar="JSON",
                    help="重验已生成 feedback 输出（不能与 --out 同用）")
    ap.add_argument("--time-budget-s", type=float, default=30.0,
                    help="每模式搜索总时限秒数（默认 30）")
    ap.add_argument("--enum-budget", type=int, default=25000)
    ap.add_argument("--example-bound", type=int, default=4)
    ap.add_argument("--support-max", type=int, default=None)
    ap.add_argument("--translation-limit", type=int, default=8192)
    ap.add_argument("--translation-bound", type=int, default=2,
                    help="扩展模式平移绝对值上限（默认 2；基线恒 1）")
    ap.add_argument("--bases-per-k", type=int, default=3,
                    help="扩展模式同倍率基变换数（默认 3；基线恒 1）")
    ap.add_argument("--step-max", type=int, default=500,
                    help="有限实际单步诊断的奇数目标上限（默认 500）")
    ap.add_argument("--focus-target", type=int, action="append", default=[],
                    help="诊断焦点目标（可重复；仅诊断输入，不进入搜索）")
    args = ap.parse_args(argv)
    if args.verify_path:
        if args.out or args.spec:
            ap.error("--verify 不能与 --out/--spec 同时使用")
        return verify_feedback_archive(args.verify_path)
    if not args.spec or not args.out:
        ap.error("--spec 与 --out 必填（或使用 --verify）")
    target = Path(args.out).expanduser()
    if target.exists():
        print("ERROR: 输出已存在，拒绝覆盖: %s" % target, file=sys.stderr)
        return 2
    try:
        case = load_spec(args.spec)
    except Exception as exc:
        print("ERROR: spec 读取失败: %s" % exc, file=sys.stderr)
        return 2
    spec = _spec_of(case)
    baseline_data = None
    if args.baseline_archive:
        if verify_archive(args.baseline_archive) != 0:
            print("ERROR: 基线归档重验失败，拒绝使用", file=sys.stderr)
            return 2
        baseline_data = json.loads(
            Path(args.baseline_archive).expanduser().read_text(encoding="utf-8"))
    budgets = {"time_budget_s": args.time_budget_s,
               "enum_budget": args.enum_budget,
               "example_bound": args.example_bound,
               "support_max": args.support_max,
               "translation_limit": args.translation_limit,
               "case_id": case["case_id"]}
    extended = {"translation_bound": args.translation_bound,
                "bases_per_k": args.bases_per_k}
    baseline_data, merged, comparison, _entries = build(
        spec, baseline_data=baseline_data, budgets=budgets, extended=extended,
        step_max=args.step_max, focus_targets=args.focus_target)
    matches_selected = any(_spec_of(c) == spec
                           for c in guarded_lifts.selected_cases())
    if matches_selected:
        data = _full_archive(spec, merged, baseline_data, comparison,
                             budgets, extended)
    else:
        data = {
            "schema": "guarded-feedback/1",
            "source": "benchmarks.guarded_feedback（普通 spec 现跑三模式）",
            "budget": {**budgets, "extended": extended},
            "conclusion_scope": ("逐分支 guarded_lift：仅对满足附加条件 "
                                 "G=0 的旧解有效；不冒充整题 PROVED"),
            "feedback_comparison": comparison,
            "problems": [merged],
        }
    target.parent.mkdir(parents=True, exist_ok=True)
    try:
        with target.open("x", encoding="utf-8") as handle:
            handle.write(json.dumps(data, ensure_ascii=False, sort_keys=True,
                                    separators=(",", ":")) + "\n")
    except FileExistsError:
        print("ERROR: 输出已存在，拒绝覆盖: %s" % target, file=sys.stderr)
        return 2
    for label, summary in comparison["modes"].items():
        print("[%s] status=%s branches=%d elapsed=%s trunc=%s/%s" % (
            label, summary["status"], summary["branches"],
            summary["elapsed_s"],
            summary["stats"].get("translation_truncated"),
            summary["stats"].get("deadline_exceeded")), flush=True)
    print("written %s increments=%d" % (
        target, len(comparison["increments_vs_baseline"]["merged_selected"])),
        flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
