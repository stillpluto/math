"""递归构造冻结基准：主组原题(1/9/10) + 旧成功回归 + 独立迁移真题 + 近邻假目标。

用法：PYTHONHASHSEED=0 python3 -B -m benchmarks.recursive_witness_benchmark
  --out <全新或空目录> [--suite all|main|migration|regression]
主组与旧回归题直接引用 witness_benchmark 原 dict（goal/given/domain
不改字），走 route_api；主组另走 route_cli，证书经独立 CLI verify。
note/expected 仅元数据，route 只传 goal/given/domain（不输入答案）。
状态：PROVED/DISPROVED/UNKNOWN/REJECTED/ERROR/TIMEOUT/VERIFY_FAILED。
递归只记两件确切事：API stats['recurrence']['attempted']→
recurrence_tried（无 stats/字段为 None），证书中 rule 精确等于
recursive_witness 的节点数/明细；CLI 无 stats，只记后者，其余留空。
内部核验失败记 internal_verify_error 并计 problems（退出 2）。
"""
from __future__ import annotations
import argparse, hashlib, json, subprocess, sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
from benchmarks.witness_benchmark import (  # noqa: E402
    BAD_STATUSES, BUDGET, MAIN_PROBLEMS,
    MIGRATION_PROBLEMS as OLD_MIGRATION, route_api, route_cli)

MAIN_IDS = ("main-01", "main-09", "main-10")
OLD_REGRESSION_IDS = ("mig-div-1", "mig-nonlin-3")
MAIN_CASES = [c for c in MAIN_PROBLEMS if c["case_id"] in MAIN_IDS]
OLD_REGRESSION = [c for c in OLD_MIGRATION if c["case_id"] in OLD_REGRESSION_IDS]
# 独立冻结迁移题：goal/given 无题号/答案/提示；note 不传入求解器。
NEW_CASES = [
    {"case_id": "rec-a", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists x: exists y: 5*x+7*y=35*n+12", "note": "非整除线性：x=7n+1,y=1"},
    {"case_id": "rec-b", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists x: exists y: y^2-x^2=2*n+1 ∧ y=x+1", "note": "相邻平方差：x=n,y=n+1"},
    {"case_id": "rec-c", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists q: exists r: n=5*q+r ∧ r<5", "note": "商余+界：带余除法 q=n//5,r=n%5"},
    {"case_id": "rec-d", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists x: exists y: exists z: x+y=2*n+2 ∧ y+z=2*n+3 ∧ x+z=2*n+1", "note": "三量联立：x=n,y=n+2,z=n+1"},
    {"case_id": "rec-e", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists x: exists y: x+y=3*n ∧ x*y=2*n^2", "note": "混合次数联立：{x,y}={n,2n}"},
    {"case_id": "rec-f", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists x: 2*x=n^2+n", "note": "奇偶/归纳：n(n+1)恒偶，见证分段非固定平移"},
    {"case_id": "rec-g", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists x: exists y: exists z: x^2+y^2=z^2 ∧ z=n^2+2*n+2", "note": "勾股参数化(m=n+1)：x=m^2-1,y=2m,z=m^2+1"},
    {"case_id": "rec-h", "suite": "migration", "expected": "true", "domain": "positive", "given": [], "goal": "exists x: exists y: x^2-2*y^2=1 ∧ y>n", "note": "难例：D=2 Pell 无穷正解 y 无界，见证非 n 多项式"},
    {"case_id": "rec-i", "suite": "migration", "expected": "false", "domain": "natural", "given": [], "goal": "exists x: exists y: 2*x+2*y=2*n+1", "note": "负对照：反例 n=0；左偶右奇矛盾"},
    {"case_id": "rec-j", "suite": "migration", "expected": "false", "domain": "natural", "given": [], "goal": "exists x: exists y: y^2-x^2=2*n+2 ∧ y=x+1", "note": "负对照(近rec-b)：反例 n=0；平方差2x+1奇≠2偶"},
    {"case_id": "rec-k", "suite": "migration", "expected": "false", "domain": "positive", "given": [], "goal": "exists q: exists r: n=5*q+r ∧ r<5", "note": "负对照(同rec-c改正域)：反例 n=1；正域右>=6>1"},
]
ALL_CASES = MAIN_CASES + OLD_REGRESSION + NEW_CASES
REGRESSION_IDS = ("main-01",) + OLD_REGRESSION_IDS


def _sha(obj):
    return hashlib.sha256(json.dumps(obj, ensure_ascii=False, sort_keys=True,
                                     separators=(",", ":")).encode()).hexdigest()


def frozen_sha256(cases=None):
    return _sha([{"case_id": c["case_id"], "expected": c.get("expected", ""), "domain": c["domain"],
                  "given": list(c["given"]), "goal": c["goal"], "note": c.get("note", "")}
                 for c in (cases or ALL_CASES)])


def _input_sha(c):
    return _sha({"case_id": c["case_id"], "domain": c["domain"], "given": list(c["given"]), "goal": c["goal"]})


def _head():
    try:
        r = subprocess.run(["git", "rev-parse", "HEAD"], cwd=str(REPO), capture_output=True, text=True, timeout=5)
        return r.stdout.strip() if r.returncode == 0 else None
    except Exception:
        return None


def _recursive_witness_nodes(cert):
    """精确命中：仅 dict 且 rule=='recursive_witness' 的证书节点（不查文本）。"""
    nodes, stack = [], [cert]
    while stack:
        obj = stack.pop()
        if isinstance(obj, dict):
            if obj.get("rule") == "recursive_witness":
                nodes.append({"mode": obj.get("mode"), "k": obj.get("k")})
            stack.extend(obj.values())
        elif isinstance(obj, list):
            stack.extend(obj)
    return nodes


def _augment(seg):
    seg, stats = dict(seg), seg.get("stats") or {}
    rec = stats.get("recurrence") if isinstance(stats.get("recurrence"), dict) else None
    nodes = None
    cert_path = (seg.get("certificate") or {}).get("path")
    if cert_path and Path(cert_path).is_file():
        try: nodes = _recursive_witness_nodes(json.loads(Path(cert_path).read_text(encoding="utf-8")))
        except Exception: nodes = None
    prove_seg = seg.get("prove") or seg.get("run") or {}
    verify_seg = seg.get("verify") or {}
    stats_reason, rec_reason = str(stats.get("reason") or ""), str((rec or {}).get("reason") or "")
    if seg.get("status") == "VERIFY_FAILED":
        internal_error = seg.get("substatus", "")
    elif stats_reason.startswith("内部核验未通过"):
        internal_error = stats_reason
    elif rec_reason.startswith("verify_failed"):
        internal_error = rec_reason
    else:
        internal_error = None
    seg.update(nodes=stats.get("nodes"), candidates=stats.get("candidates"), solver_time_s=stats.get("time"),
               prove_elapsed_s=prove_seg.get("elapsed_s"), verify_elapsed_s=verify_seg.get("elapsed_s"),
               elapsed_s=prove_seg.get("elapsed_s"), recurrence=rec,
               recurrence_tried=(rec.get("attempted") if rec is not None else None),
               recursive_witness_hits=(len(nodes) if nodes is not None else None),
               recursive_witness_hit=(len(nodes) > 0 if nodes is not None else None),
               recursive_witness_nodes=nodes, internal_verify_error=internal_error,
               failure_reason=seg.get("substatus", "") if seg.get("status") in ("PROVED", "DISPROVED")
               else (stats.get("reason") or seg.get("substatus", "")))
    return seg


def _role(c):
    if c["case_id"] in ("main-09", "main-10"): return "target"
    if c["case_id"] in REGRESSION_IDS: return "regression"
    return "negative_control" if c.get("expected") == "false" else "migration_true"


def _collect_problems(results):
    ps = []
    for e in results:
        for route in ("api", "cli"):
            seg = e.get(route)
            if seg and seg["status"] in BAD_STATUSES:
                ps.append({"case_id": e["case_id"], "route": route, "status": seg["status"], "substatus": seg.get("substatus", "")})
            if seg and seg.get("internal_verify_error") and seg["status"] != "VERIFY_FAILED":
                ps.append({"case_id": e["case_id"], "route": route, "status": "INTERNAL_VERIFY_ERROR", "substatus": str(seg["internal_verify_error"])[:500]})
            if seg and seg["status"] == "PROVED" and e.get("expected") == "false":
                ps.append({"case_id": e["case_id"], "route": route, "status": "EXPECTED_FALSE_BUT_PROVED", "substatus": ""})
            if seg and seg["status"] == "DISPROVED" and e.get("expected") == "true":
                ps.append({"case_id": e["case_id"], "route": route, "status": "EXPECTED_TRUE_BUT_DISPROVED", "substatus": ""})
        if "cli" in e and e["cli"]["status"] != e["api"]["status"]:
            ps.append({"case_id": e["case_id"], "route": "both", "status": "ENTRY_MISMATCH",
                       "substatus": "api=%s cli=%s" % (e["api"]["status"], e["cli"]["status"])})
    return ps


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", required=True, help="全新或空的输出目录（非空拒绝）")
    ap.add_argument("--suite", choices=("all", "main", "migration", "regression"), default="all")
    args = ap.parse_args(argv)
    out = Path(args.out).expanduser().resolve()
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        print("ERROR: --out 必须是新建或空目录: %s" % out, file=sys.stderr); return 2
    out.mkdir(parents=True, exist_ok=True)
    certs_dir = out / "certs"; certs_dir.mkdir(exist_ok=True)
    selected = {"all": ALL_CASES, "main": MAIN_CASES, "migration": NEW_CASES,
                "regression": [c for c in ALL_CASES if c["case_id"] in REGRESSION_IDS]}[args.suite]
    summary = {"schema": "recursive-witness-benchmark/1", "suite": args.suite, "base_head": _head(),
               "frozen_inputs_sha256": frozen_sha256(), "budget": BUDGET, "results": [], "problems": []}
    def flush():
        summary["problems"] = _collect_problems(summary["results"])
        (out / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    for case in selected:
        print("[%s] api start" % case["case_id"], flush=True)
        entry = dict(case); entry.update(role=_role(case), input_sha256=_input_sha(case))
        entry["api"] = _augment(route_api(case, certs_dir)); entry["status"] = entry["api"]["status"]
        entry["substatus"] = entry["api"].get("substatus", "")
        if case["case_id"] in MAIN_IDS: entry["cli"] = _augment(route_cli(case, certs_dir))
        summary["results"].append(entry); flush()
        print("[%s] done %s cli=%s rec_tried=%s rw_hits=%s" % (case["case_id"], entry["status"],
              entry["cli"]["status"] if "cli" in entry else "-", entry["api"].get("recurrence_tried"),
              entry["api"].get("recursive_witness_hits")), flush=True)
    flush()
    print("done cases=%d problems=%d frozen=%s" % (len(summary["results"]), len(summary["problems"]), summary["frozen_inputs_sha256"]), flush=True)
    return 2 if summary["problems"] else 0


if __name__ == "__main__":
    sys.exit(main())
