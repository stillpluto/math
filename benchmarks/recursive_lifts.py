"""从 witness_benchmark.MAIN_PROBLEMS 原样读取第 9、10 题的递推分支诊断。

每题用 descent.qlift_search 产生候选，再由独立的 descent.qlift_check
逐张重放；仅核验通过的分支被报告。结论严格限于
“若已知原域中一个解，则构造出新参数下方程的解”，不冒充整题 PROVED，
也不传播原始参数的附加前提。未覆盖分支仅指本次预算/稀疏度层内未找到
经核验的候选，不表示无解。

用法（仓库根目录）：
  PYTHONHASHSEED=0 python3 -B -m benchmarks.recursive_lifts \
      --out <output-dir> [--time-budget-s 10]
  PYTHONHASHSEED=0 python3 -B -m benchmarks.recursive_lifts \
      --verify <result.json>

--out 拒绝覆盖已存在的结果文件。--verify 只读回证书并以原始
MAIN_PROBLEMS 独立重验，不再次搜索，也不验证搜索穷尽/完备性。
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter
from pathlib import Path

from benchmarks.witness_benchmark import MAIN_PROBLEMS
from descent.qformula import compile_context
from descent.qlift_check import verify
from descent.qlift_search import iter_candidates

ALL_BRANCHES = [(k, r) for k in range(2, 7) for r in range(k)]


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
    """按 positivity[i]['abs_value'] 渲染各分量：标记为绝对值时外包 |...|。"""
    out = []
    positivity = cert.get("positivity") if isinstance(cert, dict) else None
    for i, poly in enumerate(cert.get("F") or []):
        text = _display_poly(poly, inverse)
        entry = positivity[i] if isinstance(positivity, list) and i < len(positivity) else None
        if isinstance(entry, dict) and entry.get("abs_value") is True:
            text = "|%s|" % text
        out.append(text)
    return out


def run_problem(case, *, time_budget_s=10.0, enum_budget=25000):
    spec = {"goal": case["goal"], "given": list(case["given"]), "domain": case["domain"]}
    stats = {}
    verified = {}
    rejected = []
    try:
        _, _, mapping = compile_context(spec["goal"], list(spec["given"]))
        inverse = {internal: original for original, internal in mapping.items()}
    except Exception:
        inverse = {}
    start = time.monotonic()
    for cert in iter_candidates(spec, time_budget_s=time_budget_s,
                                enum_budget=enum_budget, stats=stats):
        result = verify(spec, cert)
        branch = (cert.get("k"), cert.get("r"))
        if result.get("status") == "verified":
            if branch not in verified:
                verified[branch] = {
                    "k": branch[0], "r": branch[1],
                    "F": cert["F"],
                    "F_display": _f_display(cert, inverse),
                    "certificate": cert,
                    "checker": result,
                }
        elif len(rejected) < 20:
            rejected.append({"k": branch[0], "r": branch[1],
                             "reason": str(result.get("reason", ""))[:300]})
    uncovered = [{"k": k, "r": r} for (k, r) in ALL_BRANCHES if (k, r) not in verified]
    coverage_counts = Counter(e["status"] for e in stats.get("coverage", []))
    tier_counts = Counter((e.get("tier", ""), e["status"])
                          for e in stats.get("coverage", []))
    return {
        "case_id": case.get("case_id"),
        "name": case.get("name"),
        "problem": spec,
        "status": "conditional_lifts_found" if verified else "unknown",
        "conclusion_scope": "若已知原域中一个解，则构造出新参数下方程的解（逐分支）",
        "not_claimed": "不冒充所有参数存在性，不传播原始参数的附加前提",
        "external_premises_not_propagated": list(case["given"]),
        "param": stats.get("param"),
        "witnesses": stats.get("witnesses"),
        "verified_branches": [verified[b] for b in sorted(verified)],
        "uncovered_branches": uncovered,
        "uncovered_note": "限本次搜索预算与稀疏度层内未找到经独立核验的分支；不表示无解",
        "candidates_tried": stats.get("candidates_yielded", 0),
        "checker_rejected": rejected,
        "coverage_counts": dict(sorted(coverage_counts.items())),
        "coverage_by_tier_counts": {
            "%s:%s" % key: tier_counts[key] for key in sorted(tier_counts)},
        "stats": stats,
        "elapsed_s": round(time.monotonic() - start, 3),
    }


def selected_cases():
    return [c for c in MAIN_PROBLEMS if c.get("id") in (9, 10)]


def _original_spec(case):
    return {"goal": case["goal"], "given": list(case["given"]),
            "domain": case["domain"]}


def verify_archive(path):
    """读回归档并逐证书以原始 MAIN_PROBLEMS 独立重验，不再次搜索。

    成功返回 0；非法、缺失或不一致返回 2。本函数不验证搜索穷尽/完备性。
    """
    def fail(msg):
        print("ERROR: %s" % msg, file=sys.stderr)
        return 2

    try:
        data = json.loads(Path(path).expanduser().read_text(encoding="utf-8"))
    except Exception as exc:
        return fail("无法读取归档 JSON: %s" % exc)
    if not isinstance(data, dict) or data.get("schema") != "recursive-lifts/1":
        return fail("归档 schema 非法或缺失")
    problems = data.get("problems")
    if not isinstance(problems, list):
        return fail("归档 problems 缺失或非法")
    cases = selected_cases()
    by_id = {c["case_id"]: c for c in cases}
    seen_ids = [p.get("case_id") if isinstance(p, dict) else None for p in problems]
    if len(problems) != len(cases) or set(seen_ids) != set(by_id):
        return fail("归档问题记录缺失或重复（须恰含第9、10题各一条）")

    for entry in problems:
        case = by_id[entry["case_id"]]
        spec = _original_spec(case)
        required = {"case_id", "problem", "status",
                    "external_premises_not_propagated", "param", "witnesses",
                    "verified_branches", "uncovered_branches"}
        if not required <= set(entry):
            return fail("%s 记录缺少字段" % entry["case_id"])
        if entry["problem"] != spec:
            return fail("%s 的 problem 与原始 MAIN_PROBLEMS 不一致" % entry["case_id"])
        if entry["external_premises_not_propagated"] != spec["given"]:
            return fail("%s 的未传播前提与原始给定不一致" % entry["case_id"])
        branches = entry["verified_branches"]
        if not isinstance(branches, list):
            return fail("%s 的 verified_branches 非法" % entry["case_id"])
        expected_status = "conditional_lifts_found" if branches else "unknown"
        if entry["status"] != expected_status:
            return fail("%s 的 status 与分支记录不一致" % entry["case_id"])
        try:
            _, _, mapping = compile_context(spec["goal"], list(spec["given"]))
            inverse = {internal: original for original, internal in mapping.items()}
        except Exception as exc:
            return fail("%s 变量映射失败: %s" % (entry["case_id"], exc))
        seen_branches = set()
        for branch in branches:
            if not isinstance(branch, dict) \
                    or set(branch) != {"k", "r", "F", "F_display", "certificate", "checker"}:
                return fail("%s 分支记录字段非法或缺失" % entry["case_id"])
            k, r = branch["k"], branch["r"]
            if type(k) is not int or type(r) is not int or (k, r) not in ALL_BRANCHES:
                return fail("%s 非法 k/r: %r/%r" % (entry["case_id"], k, r))
            if (k, r) in seen_branches:
                return fail("%s 分支重复: k=%d r=%d" % (entry["case_id"], k, r))
            seen_branches.add((k, r))
            cert = branch["certificate"]
            if not isinstance(cert, dict) or type(cert.get("k")) is not int \
                    or type(cert.get("r")) is not int \
                    or cert.get("k") != k or cert.get("r") != r:
                return fail("%s 证书 k/r 与分支记录不一致" % entry["case_id"])
            if branch.get("F") != cert.get("F"):
                return fail("%s 分支 F 与证书不一致" % entry["case_id"])
            fresh = verify(spec, cert)
            if fresh.get("status") != "verified":
                return fail("%s 证书重验失败 k=%d r=%d: %s" % (
                    entry["case_id"], k, r, fresh.get("reason", "")))
            if branch.get("checker") != fresh:
                return fail("%s checker 记录与本次重验结果不一致" % entry["case_id"])
            if entry.get("param") != fresh.get("param") \
                    or entry.get("witnesses") != fresh.get("witnesses"):
                return fail("%s param/witnesses 与重验结果不一致" % entry["case_id"])
            if branch.get("F_display") != _f_display(cert, inverse):
                return fail("%s F_display 与证书及 abs 标记不一致" % entry["case_id"])
        expected_uncovered = [{"k": kk, "r": rr} for (kk, rr) in ALL_BRANCHES
                              if (kk, rr) not in seen_branches]
        if entry.get("uncovered_branches") != expected_uncovered:
            return fail("%s uncovered_branches 与分支记录不一致" % entry["case_id"])
        labels = ["%d*%s+%d" % (kk, entry.get("param") or "n", rr) if rr
                  else "%d*%s" % (kk, entry.get("param") or "n")
                  for (kk, rr) in sorted(seen_branches)]
        print("[%s] verified=%s" % (entry["case_id"], ",".join(labels) or "-"),
              flush=True)
    print("verify-ok: 全部证书经独立重验通过；不验证搜索穷尽/完备性", flush=True)
    return 0


def _target_for_out(out_arg):
    out = Path(out_arg).expanduser()
    return out if out.suffix == ".json" else out / "recursive_lifts.json"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", default=None,
                    help="输出目录（写入 recursive_lifts.json）或 .json 文件；拒绝覆盖已存在数据")
    ap.add_argument("--verify", dest="verify_path", default=None, metavar="JSON",
                    help="读回以往结果 JSON 并独立重验（不搜索；不能与 --out 同用）")
    ap.add_argument("--time-budget-s", type=float, default=10.0,
                    help="每题搜索时间上限秒数（默认 10）")
    ap.add_argument("--enum-budget", type=int, default=25000,
                    help="每分支层 MITM/回溯枚举预算（默认 25000）")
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
                            enum_budget=args.enum_budget)
        results.append(entry)
        if entry["stats"].get("status") == "unsupported":
            failures.append({"case_id": case.get("case_id"),
                             "reason": entry["stats"].get("reason", "")})
        pname = entry.get("param") or "n"
        branches = ["%d*%s+%d" % (e["k"], pname, e["r"]) if e["r"]
                    else "%d*%s" % (e["k"], pname)
                    for e in entry["verified_branches"]]
        print("[%s] status=%s verified=%s elapsed=%.3fs" % (
            case.get("case_id"), entry["status"],
            ",".join(branches) or "-", entry["elapsed_s"]), flush=True)
    for entry in results:  # 归档精简：coverage 明细已汇总为计数，写盘时剔除明细表
        entry["stats"] = {k: v for k, v in entry["stats"].items() if k != "coverage"}
    summary = {
        "schema": "recursive-lifts/1",
        "source": "benchmarks.witness_benchmark.MAIN_PROBLEMS 第9、10题（原样读取）",
        "budget": {"time_budget_s_per_problem": args.time_budget_s,
                   "enum_budget_per_branch_layer": args.enum_budget,
                   "k_range": [2, 6], "max_terms_per_F": 2,
                   "tiers": ["deg1_coeff1", "deg2_coeff2"],
                   "abs_components": "仅 natural 域且该见证在每条等式中均为偶次时可标记，检查端独立核对"},
        "conclusion_scope": "逐分支 conditional_lift；不冒充整题 PROVED 或所有参数存在性",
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
    print("written %s" % target, flush=True)
    return 2 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
