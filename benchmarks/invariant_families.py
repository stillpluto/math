"""从 witness_benchmark.MAIN_PROBLEMS 原样读取第 9、10 题的条件子族诊断。

每题用 descent.qfamily_search 通用枚举指标族并拟合见证轨道/排除分界，
再由独立的 descent.qfamily_check 逐证书重放；仅重验通过的族被报告。
结论严格限于“已列参数子族满足原方程体、域与全部给定”，不冒充整题
PROVED，也不主张其余参数。未报告不表示无解。

用法（仓库根目录）：
  PYTHONHASHSEED=0 python3 -B -m benchmarks.invariant_families \
      --out <新目录或新 .json 文件> [--time-budget-s 20]
  PYTHONHASHSEED=0 python3 -B -m benchmarks.invariant_families \
      --verify <result.json>

--out 拒绝覆盖已存在的结果文件。--verify 只读回并以原始 MAIN_PROBLEMS
独立重验，不再次搜索，也不验证搜索穷尽/完备性；篡改问题、给定、域、
族、见证、分界、绑定或删题均拒绝。
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

from benchmarks.witness_benchmark import MAIN_PROBLEMS
from descent.qfamily_check import verify
from descent.qfamily_search import discover


def selected_cases():
    return [c for c in MAIN_PROBLEMS if c.get("id") in (9, 10)]


def run_problem(case, *, time_budget_s=20.0, max_families=3):
    spec = {"goal": case["goal"], "given": list(case["given"]),
            "domain": case["domain"]}
    start = time.monotonic()
    result = discover(spec, time_budget_s=time_budget_s,
                      max_families=max_families)
    cert = result.get("certificate")
    checker = verify(spec, cert) if cert else None
    families = result.get("families") or []
    if cert is not None and (checker is None or checker.get("status") != "verified"):
        status = "verify_failed"
    elif cert is not None:
        status = "conditional_families_found"
    else:
        status = result.get("status") or "unknown"
    return {
        "case_id": case.get("case_id"),
        "name": case.get("name"),
        "problem": spec,
        "status": status,
        "conclusion_scope": "已列族满足原方程体、域与全部给定；未列参数不作主张",
        "not_claimed": "不冒充整题 PROVED，不主张其余参数存在性",
        "param": (cert or {}).get("param") or result.get("stats", {}).get("param"),
        "witnesses": (cert or {}).get("witnesses")
                     or result.get("stats", {}).get("witnesses"),
        "families": families,
        "coverage": result.get("coverage", {}),
        "omissions": result.get("omissions", []),
        "certificate": cert,
        "checker": checker,
        "stats": result.get("stats", {}),
        "elapsed_s": round(time.monotonic() - start, 3),
    }


def verify_archive(path):
    """读回归档并逐题以原始 MAIN_PROBLEMS 独立重验，不再次搜索。成功 0，否则 2。"""

    def fail(msg):
        print("ERROR: %s" % msg, file=sys.stderr)
        return 2

    try:
        data = json.loads(Path(path).expanduser().read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return fail("无法读取归档 JSON: %s" % exc)
    if not isinstance(data, dict) or data.get("schema") != "invariant-families/1":
        return fail("归档 schema 非法或缺失")
    problems = data.get("problems")
    if not isinstance(problems, list):
        return fail("归档 problems 缺失或非法")
    cases = selected_cases()
    by_id = {c["case_id"]: c for c in cases}
    seen = [p.get("case_id") if isinstance(p, dict) else None for p in problems]
    if len(problems) != len(cases) or set(seen) != set(by_id):
        return fail("归档须恰含第9、10题各一条（缺失/重复/多余拒绝）")

    for entry in problems:
        case = by_id[entry["case_id"]]
        spec = {"goal": case["goal"], "given": list(case["given"]),
                "domain": case["domain"]}
        required = {"case_id", "problem", "status", "param", "witnesses",
                    "families", "certificate", "checker"}
        if not required <= set(entry):
            return fail("%s 记录缺少字段" % entry["case_id"])
        if entry["problem"] != spec:
            return fail("%s 的 problem 与原始 MAIN_PROBLEMS 不一致" % entry["case_id"])
        cert = entry["certificate"]
        families = entry["families"]
        if cert is None:
            if families or entry["status"] not in ("unknown", "unsupported"):
                return fail("%s 无证书时 families/status 不一致" % entry["case_id"])
            continue
        if entry["status"] != "conditional_families_found":
            return fail("%s status 与证书记录不一致" % entry["case_id"])
        if not isinstance(cert, dict) or cert.get("problem") != spec:
            return fail("%s 证书 problem 与原始输入不一致" % entry["case_id"])
        if families != cert.get("families"):
            return fail("%s 记录 families 与证书不一致（漏族/篡改拒绝）" % entry["case_id"])
        if not families:
            return fail("%s 漏分类：证书无族" % entry["case_id"])
        fresh = verify(spec, cert)
        if fresh.get("status") != "verified":
            return fail("%s 证书重验失败: %s" % (entry["case_id"], fresh.get("reason", "")))
        if entry.get("checker") != fresh:
            return fail("%s checker 记录与本次重验结果不一致" % entry["case_id"])
        if entry.get("param") != fresh.get("param") \
                or entry.get("witnesses") != fresh.get("witnesses"):
            return fail("%s param/witnesses 与重验结果不一致" % entry["case_id"])
        print("[%s] families=%d guards=%d" % (
            entry["case_id"], fresh.get("families_count", 0),
            fresh.get("guards_count", 0)), flush=True)
    print("verify-ok: 全部证书经独立重验通过；不验证搜索穷尽/完备性", flush=True)
    return 0


def _target_for_out(out_arg):
    out = Path(out_arg).expanduser()
    return out if out.suffix == ".json" else out / "invariant_families.json"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", default=None,
                    help="输出目录（写入 invariant_families.json）或 .json 文件；拒绝覆盖已存在数据")
    ap.add_argument("--verify", dest="verify_path", default=None, metavar="JSON",
                    help="读回以往结果并独立重验（不搜索；不能与 --out 同用）")
    ap.add_argument("--time-budget-s", type=float, default=20.0,
                    help="每题搜索时间上限秒数（默认 20）")
    ap.add_argument("--max-families", type=int, default=3,
                    help="每题最多报告的已验证子族数（默认 3）")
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

    results, failures = [], []
    for case in selected_cases():
        entry = run_problem(case, time_budget_s=args.time_budget_s,
                            max_families=args.max_families)
        results.append(entry)
        if entry["status"] in ("unsupported", "verify_failed"):
            failures.append({"case_id": entry["case_id"], "status": entry["status"]})
        print("[%s] status=%s families=%d elapsed=%.3fs" % (
            entry["case_id"], entry["status"], len(entry["families"]),
            entry["elapsed_s"]), flush=True)
    summary = {
        "schema": "invariant-families/1",
        "source": "benchmarks.witness_benchmark.MAIN_PROBLEMS 第9、10题（原样读取）",
        "budget": {"time_budget_s_per_problem": args.time_budget_s,
                   "max_families_per_problem": args.max_families},
        "conclusion_scope": "逐族 conditional_family；不冒充整题 PROVED 或其余参数存在性",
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
