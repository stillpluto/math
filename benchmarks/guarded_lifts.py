"""从 MAIN_PROBLEMS 原样读取第 9、10 题并作有条件提升诊断（另加迁移组）。

每题以 descent.qguard_search 通用搜索产生候选（基变换来自上一轮
通用算法，禁止读取既有目标证书），再由独立的 descent.qguard_check
逐张重放；仅核验通过的分支被报告。每张证书只主张：对原域中满足
旧等式且满足附加仿射条件 G=0 的旧解有效。不满足条件时尚不知，
不主张条件可始终保持、不认为覆盖一类参数、不作整题 PROVED，
也不传播外部前提。与历史无条件结果的计时与覆盖严格区分：本归档
每分支均需非零仿射残差与条件倍式。

用法（仓库根目录）：
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_lifts \
      --out <全新路径> [--time-budget-s 10]
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_lifts \
      --verify <result.json>

--out 拒绝覆盖已存在的结果文件。--verify 只读回归档并以原始
MAIN_PROBLEMS 与本文件冻结的迁移组独立重验，不再次搜索，
也不验证搜索穷尽/完备性。
"""
from __future__ import annotations

import argparse
import copy
import json
import sys
import time
from pathlib import Path

from benchmarks.witness_benchmark import MAIN_PROBLEMS
from descent.qformula import compile_context
from descent.qguard_check import verify
from descent.qguard_search import iter_guarded
from descent.qlift_check import _parse_problem

# 冻结的迁移组：与主组不同的方程结构，算法本身不含样例特化信息。
MIGRATION_CASES = [
    {"case_id": "mig-guarded-two-squares", "suite": "migration",
     "goal": "exists a: exists b: a^2+b^2=n", "given": [], "domain": "natural"},
    {"case_id": "mig-guarded-product", "suite": "migration",
     "goal": "exists a: exists b: a*b=n", "given": [], "domain": "natural"},
    {"case_id": "mig-guarded-square-linear", "suite": "migration",
     "goal": "exists a: exists b: a^2+b=n", "given": [], "domain": "natural"},
    {"case_id": "mig-guarded-linear", "suite": "migration",
     "goal": "exists a: exists b: a+b=n", "given": [], "domain": "natural"},
]

_BRANCH_FIELDS = {"k", "r", "F", "F_display", "condition", "condition_display",
                  "example", "perturbation", "certificate", "checker"}


def _display_poly(poly_json, inverse=None):
    parts = []
    for mono in sorted(poly_json, key=lambda m: (-len(m), m)):
        coeff = int(poly_json[mono])
        factors = []
        i = 0
        while i < len(mono):
            j = i
            while j < len(mono) and mono[j] == mono[i]:
                j += 1
            name = (inverse or {}).get(mono[i], mono[i])
            factors.append(name if j - i == 1 else "%s^%d" % (name, j - i))
            i = j
        body = "*".join(factors)
        term = body if abs(coeff) == 1 and body else str(abs(coeff))
        if body and abs(coeff) != 1:
            term = "%d*%s" % (abs(coeff), body)
        if not parts:
            parts.append(("-" if coeff < 0 else "") + term)
        else:
            parts.append((" - " if coeff < 0 else " + ") + term)
    return "".join(parts) or "0"


def _f_display(cert, inverse=None):
    out = []
    positivity = cert.get("positivity") if isinstance(cert, dict) else None
    for i, poly in enumerate(cert.get("F") or []):
        text = _display_poly(poly, inverse)
        entry = positivity[i] if isinstance(positivity, list) and i < len(positivity) else None
        if isinstance(entry, dict) and entry.get("abs_value") is True:
            text = "|%s|" % text
        out.append(text)
    return out


def _condition_display(cert, inverse=None):
    poly = (cert.get("condition") or {}).get("poly") or {}
    return "%s = 0" % _display_poly(poly, inverse)


def selected_cases():
    main = [{"case_id": c["case_id"], "suite": "main", "goal": c["goal"],
             "given": list(c["given"]), "domain": c["domain"]}
            for c in MAIN_PROBLEMS if c.get("id") in (9, 10)]
    return main + copy.deepcopy(MIGRATION_CASES)


def _original_spec(case):
    return {"goal": case["goal"], "given": list(case["given"]),
            "domain": case["domain"]}


def run_problem(case, *, time_budget_s=10.0, enum_budget=25000, example_bound=4,
                support_max=None, translation_limit=8192,
                guarded_time_budget_s=None, translation_bound=1,
                bases_per_k=1, feedback=None,
                feedback_old_cap=16, feedback_work_cap=250000):
    spec = _original_spec(case)
    stats = {}
    branches = {}
    rejected = []
    try:
        _, _, mapping = compile_context(spec["goal"], list(spec["given"]))
        inverse = {internal: original for original, internal in mapping.items()}
    except Exception:
        inverse = {}
    start = time.monotonic()
    for cert in iter_guarded(spec, time_budget_s=time_budget_s,
                             enum_budget=enum_budget, example_bound=example_bound,
                             support_max=support_max,
                             translation_limit=translation_limit,
                             guarded_time_budget_s=guarded_time_budget_s,
                             translation_bound=translation_bound,
                             bases_per_k=bases_per_k, feedback=feedback,
                             feedback_old_cap=feedback_old_cap,
                             feedback_work_cap=feedback_work_cap,
                             stats=stats):
        result = verify(spec, cert)
        # 每组 (k, r, 规范化条件) 至多一分支（搜索端亦按此去重）
        key = (cert.get("k"), cert.get("r"),
               json.dumps((cert.get("condition") or {}).get("poly"),
                          sort_keys=True))
        if result.get("status") == "verified":
            if key not in branches:
                branches[key] = {
                    "k": cert["k"], "r": cert["r"],
                    "F": cert["F"],
                    "F_display": _f_display(cert, inverse),
                    "condition": cert["condition"]["poly"],
                    "condition_display": _condition_display(cert, inverse),
                    "example": cert["example"],
                    "perturbation": copy.deepcopy(cert["perturbation"]),
                    "certificate": cert,
                    "checker": result,
                }
        elif len(rejected) < 20:
            rejected.append({"k": cert.get("k"), "r": cert.get("r"),
                             "reason": str(result.get("reason", ""))[:300]})
    ordered = sorted(branches.values(), key=lambda b: (b["k"], b["r"],
                                                       b["condition_display"],
                                                       json.dumps(b["F"], sort_keys=True)))
    keys_covered = sorted({(b["k"], b["r"]) for b in ordered})
    return {
        "case_id": case.get("case_id"),
        "name": case.get("name"),
        "problem": spec,
        "status": "guarded_lifts_found" if ordered else "unknown",
        "conclusion_scope": (
            "仅当旧解在原域内满足旧等式且满足附加条件 G=0 时，"
            "构造给出新参数下方程的解；不满足条件时尚不知"),
        "not_claimed": (
            "不冒充整题 PROVED；不主张条件可始终保持；"
            "不认为覆盖一类参数；不传播原始参数的附加前提"),
        "external_premises_not_propagated": list(spec["given"]),
        "param": stats.get("param"),
        "witnesses": stats.get("witnesses"),
        "guarded_branches": ordered,
        "branch_keys_covered": [[k, r] for (k, r) in keys_covered],
        "coverage_note": (
            "同一 (k,r) 可有多个扰动/条件不同的分支；未出现的键仅指"
            "本次预算内无经独立核验的有条件分支，不表示无解"),
        "checker_rejected": rejected,
        "stats": stats,
        "elapsed_s": round(time.monotonic() - start, 3),
    }


def verify_archive(path):
    """读回归档并以原始题目逐证书独立重验，不再次搜索。成功 0，非法 2。"""
    def fail(msg):
        print("ERROR: %s" % msg, file=sys.stderr)
        return 2

    try:
        data = json.loads(Path(path).expanduser().read_text(encoding="utf-8"))
    except Exception as exc:
        return fail("无法读取归档 JSON: %s" % exc)
    if not isinstance(data, dict) \
            or data.get("schema") not in ("guarded-lifts/1", "guarded-lifts/2"):
        return fail("归档 schema 非法或缺失")
    problems = data.get("problems")
    if not isinstance(problems, list):
        return fail("归档 problems 缺失或非法")
    cases = selected_cases()
    by_id = {c["case_id"]: c for c in cases}
    seen_ids = [p.get("case_id") if isinstance(p, dict) else None for p in problems]
    if len(problems) != len(cases) or set(seen_ids) != set(by_id):
        return fail("归档问题记录缺失或重复（须恰含主组第9、10题与迁移组各一条）")

    for entry in problems:
        case = by_id[entry["case_id"]]
        spec = _original_spec(case)
        required = {"case_id", "problem", "status",
                    "external_premises_not_propagated", "param", "witnesses",
                    "guarded_branches", "branch_keys_covered"}
        if not required <= set(entry):
            return fail("%s 记录缺少字段" % entry["case_id"])
        if entry["problem"] != spec:
            return fail("%s 的 problem 与原始题目不一致" % entry["case_id"])
        if entry["external_premises_not_propagated"] != spec["given"]:
            return fail("%s 的未传播前提与原始给定不一致" % entry["case_id"])
        branches = entry["guarded_branches"]
        if not isinstance(branches, list):
            return fail("%s 的 guarded_branches 非法" % entry["case_id"])
        expected_status = "guarded_lifts_found" if branches else "unknown"
        if entry["status"] != expected_status:
            return fail("%s 的 status 与分支记录不一致" % entry["case_id"])
        try:
            parsed = _parse_problem(spec)
        except Exception as exc:
            return fail("%s 解析原始题目失败: %s" % (entry["case_id"], exc))
        if entry.get("param") != parsed["param"] \
                or entry.get("witnesses") != parsed["witnesses"]:
            return fail("%s param/witnesses 与原始题目不一致" % entry["case_id"])
        try:
            _, _, mapping = compile_context(spec["goal"], list(spec["given"]))
            inverse = {internal: original for original, internal in mapping.items()}
        except Exception as exc:
            return fail("%s 变量映射失败: %s" % (entry["case_id"], exc))
        seen_keys = set()
        for branch in branches:
            if not isinstance(branch, dict) or set(branch) != _BRANCH_FIELDS:
                return fail("%s 分支记录字段非法或缺失" % entry["case_id"])
            k, r = branch["k"], branch["r"]
            if type(k) is not int or type(r) is not int or not (0 < r < k):
                return fail("%s 非法 k/r: %r/%r" % (entry["case_id"], k, r))
            cert = branch["certificate"]
            if not isinstance(cert, dict) or type(cert.get("k")) is not int \
                    or type(cert.get("r")) is not int \
                    or cert.get("k") != k or cert.get("r") != r:
                return fail("%s 证书 k/r 与分支记录不一致" % entry["case_id"])
            cond_key = json.dumps(
                (cert.get("condition") or {}).get("poly")
                if isinstance(cert.get("condition"), dict) else None,
                sort_keys=True)
            # /2 每组条件至多一分支；/1 旧归档按完整 F 去重（兼容保留）
            key = (k, r, cond_key) if data.get("schema") == "guarded-lifts/2" \
                else (k, r, json.dumps(cert.get("F"), sort_keys=True), cond_key)
            if key in seen_keys:
                return fail("%s 分支重复: %r" % (entry["case_id"], key[:2]))
            seen_keys.add(key)
            if branch.get("F") != cert.get("F"):
                return fail("%s 分支 F 与证书不一致" % entry["case_id"])
            if not isinstance(cert.get("condition"), dict) \
                    or branch.get("condition") != cert["condition"].get("poly"):
                return fail("%s 分支 condition 与证书不一致" % entry["case_id"])
            if branch.get("example") != cert.get("example"):
                return fail("%s 分支 example 与证书不一致" % entry["case_id"])
            if branch.get("perturbation") != cert.get("perturbation"):
                return fail("%s 分支 perturbation 与证书不一致" % entry["case_id"])
            fresh = verify(spec, cert)
            if fresh.get("status") != "verified":
                return fail("%s 证书重验失败 k=%d r=%d: %s" % (
                    entry["case_id"], k, r, fresh.get("reason", "")))
            if branch.get("checker") != fresh:
                return fail("%s checker 记录与本次重验结果不一致" % entry["case_id"])
            if branch.get("F_display") != _f_display(cert, inverse):
                return fail("%s F_display 与证书及 abs 标记不一致" % entry["case_id"])
            if branch.get("condition_display") != _condition_display(cert, inverse):
                return fail("%s condition_display 与证书条件不一致" % entry["case_id"])
        expected_keys = sorted({(b["k"], b["r"]) for b in branches})
        if entry.get("branch_keys_covered") != [[kk, rr] for (kk, rr) in expected_keys]:
            return fail("%s branch_keys_covered 与分支记录不一致" % entry["case_id"])
        conds = sorted({b["condition_display"] for b in branches})
        print("[%s] guarded=%d conditions=%s" % (
            entry["case_id"], len(branches), ",".join(conds) or "-"), flush=True)
    print("verify-ok: 全部证书经独立重验通过；不验证搜索穷尽/完备性", flush=True)
    return 0


def _target_for_out(out_arg):
    out = Path(out_arg).expanduser()
    return out if out.suffix == ".json" else out / "guarded_lifts.json"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", default=None,
                    help="输出目录（写入 guarded_lifts.json）或 .json 文件；拒绝覆盖已存在数据")
    ap.add_argument("--verify", dest="verify_path", default=None, metavar="JSON",
                    help="读回以往结果 JSON 并独立重验（不搜索；不能与 --out 同用）")
    ap.add_argument("--time-budget-s", type=float, default=10.0,
                    help="每题全程搜索时间预算秒数（默认 10）")
    ap.add_argument("--enum-budget", type=int, default=25000,
                    help="每分支层枚举预算（默认 25000）")
    ap.add_argument("--example-bound", type=int, default=4,
                    help="例子搜索取值上限偏移（默认 4）")
    ap.add_argument("--support-max", type=int, default=None,
                    help="平移支撑大小上限（默认全维；1 为单项消融模式）")
    ap.add_argument("--translation-limit", type=int, default=8192,
                    help="平移向量评估硬限（默认 8192）")
    ap.add_argument("--guarded-time-budget-s", type=float, default=None,
                    help="有条件阶段附加时间上限秒数（默认无附加上限，仍受全程截止限制）")
    ap.add_argument("--translation-bound", type=int, default=1,
                    help="显式扩展：每分量平移绝对值上限 1..3（默认 1 即旧版）")
    ap.add_argument("--bases-per-k", type=int, default=1,
                    help="显式扩展：同倍率保留的规范化互异基变换数（默认 1 即旧版）")
    args = ap.parse_args(argv)
    if args.verify_path:
        if args.out:
            ap.error("--verify 不能与 --out 同时使用")
        return verify_archive(args.verify_path)
    if not args.out:
        ap.error("--out 必填（或使用 --verify）")
    target = _target_for_out(args.out)
    out_path = Path(args.out).expanduser()
    if out_path.exists() and out_path.suffix != ".json" and not out_path.is_dir():
        print("ERROR: --out 已存在且不是目录，拒绝覆盖: %s" % out_path, file=sys.stderr)
        return 2
    if target.exists():
        print("ERROR: 输出已存在，拒绝覆盖: %s" % target, file=sys.stderr)
        return 2
    results = []
    failures = []
    for case in selected_cases():
        entry = run_problem(case, time_budget_s=args.time_budget_s,
                            enum_budget=args.enum_budget,
                            example_bound=args.example_bound,
                            support_max=args.support_max,
                            translation_limit=args.translation_limit,
                            guarded_time_budget_s=args.guarded_time_budget_s,
                            translation_bound=args.translation_bound,
                            bases_per_k=args.bases_per_k)
        results.append(entry)
        if entry["stats"].get("status") == "unsupported":
            failures.append({"case_id": case.get("case_id"),
                             "reason": entry["stats"].get("reason", "")})
        conds = sorted({b["condition_display"] for b in entry["guarded_branches"]})
        print("[%s] status=%s guarded=%d conditions=%s elapsed=%.3fs" % (
            case.get("case_id"), entry["status"],
            len(entry["guarded_branches"]), ",".join(conds) or "-",
            entry["elapsed_s"]), flush=True)
    summary = {
        "schema": "guarded-lifts/2",
        "source": ("benchmarks.witness_benchmark.MAIN_PROBLEMS 第9、10题原样读取，"
                   "另加本文件冻结的4题不同结构迁移组"),
        "budget": {"time_budget_s_per_problem": args.time_budget_s,
                   "time_budget_scope": "overall",
                   "enum_budget_per_branch_layer": args.enum_budget,
                   "example_bound": args.example_bound,
                   "guarded_time_budget_s": args.guarded_time_budget_s,
                   "base_transform": "每 K 首个已核验 r=0 变换，至多 3 个不同 K（bases_per_k>1 时每 K 至多该数目的规范化互异者）",
                   "translation_bound": args.translation_bound,
                   "bases_per_k": args.bases_per_k,
                   "new_remainder": "0<r<K",
                   "perturbation": ("支撑大小递增的 {-1,0,1} 平移向量"
                                    "（support_max=%r，1 为单项消融）" % args.support_max),
                   "translation_limit": args.translation_limit,
                   "retention": "每组 (K,r,规范化条件) 至多保留一个已核验分支",
                   "abs_components": "仅 natural 域且该见证在每条等式中均为偶次时可标记，检查端独立核对"},
        "conclusion_scope": ("逐分支 guarded_lift：仅对满足附加条件 G=0 的旧解有效；"
                             "不满足时未知，不冒充整题 PROVED 或覆盖一类参数"),
        "comparison_note": (
            "与历史无条件结果严格区分：本归档每分支的残余非零且须条件倍式，"
            "基分支仅作构造来源；计时为本次运行的基搜索与有条件枚举分别记录于 stats"),
        "problems": results,
    }
    if target.exists():
        print("ERROR: 输出已存在，拒绝覆盖: %s" % target, file=sys.stderr)
        return 2
    target.parent.mkdir(parents=True, exist_ok=True)
    try:
        with target.open("x", encoding="utf-8") as handle:
            handle.write(json.dumps(summary, ensure_ascii=False, sort_keys=True,
                                    separators=(",", ":")) + "\n")
    except FileExistsError:
        print("ERROR: 输出已存在，拒绝覆盖: %s" % target, file=sys.stderr)
        return 2
    print("written %s branches=%d" % (
        target, sum(len(e["guarded_branches"]) for e in results)), flush=True)
    return 2 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
