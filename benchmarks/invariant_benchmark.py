"""辅助不变量/分类发现冻结基准：主组原题(9/10) + 旧回归 + 独立迁移真题 + 近邻假目标。

用法：PYTHONHASHSEED=0 python3 -B -m benchmarks.invariant_benchmark
  --out <全新或空目录> [--suite all|main|migration|regression]
主组 9/10 与旧回归题直接引用 recursive_witness_benchmark 原 dict（goal/given/
domain 不改字），走 route_api；主组 9/10 另走 route_cli，证书经独立 CLI verify。
note/expected 仅元数据，route 只传 goal/given/domain（不输入答案）。
状态：PROVED/DISPROVED/UNKNOWN/REJECTED/ERROR/TIMEOUT/VERIFY_FAILED。
归因只记确切字段：API stats['invariants'] 约定含 attempted/reason/k/classes/
trials/point_attempts/enhance_attempts/tracks/leaves/time（无 stats/字段为
None），证书中 rule 精确等于 difference_induction 的节点只记 k 与
len(branches)、interval_induction 只记 index 与 len(rows)；CLI 无 stats 只记
证书侧。不用文本匹配、不猜其他格式。内部核验失败记 internal_verify_error
并计 problems（退出 2）。
"""
from __future__ import annotations
import argparse, hashlib, json, subprocess, sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
from benchmarks.witness_benchmark import BAD_STATUSES, BUDGET, route_api, route_cli  # noqa: E402
from benchmarks.recursive_witness_benchmark import (  # noqa: E402
    MAIN_CASES as _REC_MAIN_CASES, NEW_CASES as _REC_NEW_CASES)

TARGET_IDS = ("main-09", "main-10")
REGRESSION_IDS = ("main-01", "rec-c", "rec-f", "rec-g", "rec-h")
TARGET_CASES = [c for c in _REC_MAIN_CASES if c["case_id"] in TARGET_IDS]
REGRESSION_CASES = [c for c in _REC_MAIN_CASES + _REC_NEW_CASES
                    if c["case_id"] in REGRESSION_IDS]
assert [c["case_id"] for c in TARGET_CASES] == list(TARGET_IDS), TARGET_CASES
assert [c["case_id"] for c in REGRESSION_CASES] == list(REGRESSION_IDS), REGRESSION_CASES
# 独立冻结迁移题（编写时定版，frozen hash 生成后不得替换）：goal/given 无答案/提示，
# note 不传入求解器。新题域 natural/positive，单一隐式全称参数 n，exists 后为
# 整系数 =、>=、> 合取。
NEW_CASES = [
    {"case_id": "inv-a", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists x: n>=x^2 ∧ x^2+2*x>=n", "note": "平方根余数分支：x=floor(sqrt(n))，余数 n-x^2 在 [0,2x]，平移量随 x 变"},
    {"case_id": "inv-b", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists x: exists y: x*y+n*x=2*n^3+2*n^2 ∧ y=n+2 ∧ x>=n^2", "note": "参数与存在变量混合项：x=n^2,y=n+2，x*y+n*x=2n^3+2n^2"},
    {"case_id": "inv-c", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists x: 6*x=2*n^3+3*n^2+n", "note": "非线性整数值序列：x=sum_{i=1}^n i^2=n(n+1)(2n+1)/6，整系数多项式但见证仅整值"},
    {"case_id": "inv-d", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists x: exists y: exists z: x^2+y^2=z^2 ∧ z=n^4+2*n^2+2 ∧ z>x", "note": "多元多项式轨道（四次）：m=n^2+1，x=m^2-1,y=2m,z=m^2+1，勾股恒等式"},
    {"case_id": "inv-e", "suite": "migration", "expected": "true", "domain": "positive", "given": [], "goal": "exists x: exists y: x^2-3*y^2=1 ∧ y>=n ∧ x>y", "note": "难例 D=3 Pell：(2+sqrt(3))^k 给出 y 无界正解，见证非 n 多项式"},
    {"case_id": "inv-f", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists q: exists r: exists x: n=4*q+r ∧ x=q^2+r ∧ 4>r ∧ x>=q", "note": "余数分支+商的二次轨道：q=n//4,r=n%4,x=q^2+r，分支平移随商变"},
    {"case_id": "inv-g", "suite": "migration", "expected": "true", "domain": "positive", "given": [], "goal": "exists x: n>=x^3 ∧ x^3+3*x^2+3*x+1>n", "note": "立方根余数分支（正域）：x=floor(n^(1/3))>=1，n-x^3 在 [0,3x^2+3x]"},
    {"case_id": "inv-h", "suite": "migration", "expected": "true", "domain": "natural", "given": [], "goal": "exists x: exists y: x^2+x*y+y^2=n^4+n^3+2*n^2+2*n+1 ∧ x>=n ∧ y>=n", "note": "多元多项式轨道（范数型）：x=n^2,y=n+1，x^2+xy+y^2 展开即右式"},
    {"case_id": "inv-i", "suite": "migration", "expected": "false", "domain": "natural", "given": [], "goal": "exists x: n>=x^2 ∧ x^2+100>=n", "note": "近邻假目标（初始长段成立）：n<=2701 时 x=floor(sqrt(n)) 见证成立；反例 n=2702，x^2<=2702 蕴 x<=51，x^2+100<=2701<2702"},
    {"case_id": "inv-j", "suite": "migration", "expected": "false", "domain": "natural", "given": [], "goal": "exists q: exists r: exists x: n=4*q+r ∧ x=q^2+r ∧ 2>=r ∧ x>=q", "note": "近邻假目标（漏 r=3 类）：反例 n=3，带余除法唯一须 q=0,r=3，但 2>=r 不容"},
    {"case_id": "inv-k", "suite": "migration", "expected": "false", "domain": "positive", "given": [], "goal": "exists q: exists r: exists x: n=4*q+r ∧ x=q^2+r ∧ 4>r ∧ x>=q", "note": "近邻假目标（正域边界，同 inv-f 改正域）：反例 n=1，正域 q,r>=1 蕴 n=4q+r>=5>1 无见证"},
]
ALL_CASES = TARGET_CASES + REGRESSION_CASES + NEW_CASES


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


def _cert_rule_nodes(cert):
    """精确命中两类证书节点（不查文本、不猜字段）：

    difference_induction 只记 k 与 len(branches)（branches 非 list 时为 None）；
    interval_induction 只记 index 与 len(rows)（rows 非 list 时为 None）。"""
    di_nodes, ii_nodes, stack = [], [], [cert]
    while stack:
        obj = stack.pop()
        if isinstance(obj, dict):
            rule = obj.get("rule")
            if rule == "difference_induction":
                branches = obj.get("branches")
                di_nodes.append({"k": obj.get("k"),
                                 "branch_count": len(branches) if isinstance(branches, list) else None})
            elif rule == "interval_induction":
                rows = obj.get("rows")
                ii_nodes.append({"index": obj.get("index"),
                                 "row_count": len(rows) if isinstance(rows, list) else None})
            stack.extend(obj.values())
        elif isinstance(obj, list):
            stack.extend(obj)
    return di_nodes, ii_nodes


def _augment(seg):
    seg, stats = dict(seg), seg.get("stats") or {}
    inv = stats.get("invariants") if isinstance(stats.get("invariants"), dict) else None
    di_nodes = ii_nodes = None
    cert_path = (seg.get("certificate") or {}).get("path")
    if cert_path and Path(cert_path).is_file():
        try: di_nodes, ii_nodes = _cert_rule_nodes(json.loads(Path(cert_path).read_text(encoding="utf-8")))
        except Exception: di_nodes = ii_nodes = None
    prove_seg = seg.get("prove") or seg.get("run") or {}
    verify_seg = seg.get("verify") or {}
    stats_reason = str(stats.get("reason") or "")
    inv_reason = str((inv or {}).get("reason") or "")
    if seg.get("status") == "VERIFY_FAILED":
        internal_error = seg.get("substatus", "")
    elif stats_reason.startswith("内部核验未通过"):
        internal_error = stats_reason
    elif inv_reason.startswith("verify_failed") or inv_reason.startswith("内部核验未通过"):
        internal_error = inv_reason
    else:
        internal_error = None
    seg.update(nodes=stats.get("nodes"), candidates=stats.get("candidates"), solver_time_s=stats.get("time"),
               prove_elapsed_s=prove_seg.get("elapsed_s"), verify_elapsed_s=verify_seg.get("elapsed_s"),
               elapsed_s=prove_seg.get("elapsed_s"), invariants=inv,
               invariants_attempted=(inv.get("attempted") if inv is not None else None),
               invariants_reason=(inv.get("reason") if inv is not None else None),
               invariants_k=(inv.get("k") if inv is not None else None),
               invariants_classes=(inv.get("classes") if inv is not None else None),
               invariants_trials=(inv.get("trials") if inv is not None else None),
               invariants_point_attempts=(inv.get("point_attempts") if inv is not None else None),
               invariants_enhance_attempts=(inv.get("enhance_attempts") if inv is not None else None),
               invariants_tracks=(inv.get("tracks") if inv is not None else None),
               invariants_leaves=(inv.get("leaves") if inv is not None else None),
               invariants_time=(inv.get("time") if inv is not None else None),
               difference_induction_hits=(len(di_nodes) if di_nodes is not None else None),
               difference_induction_hit=(len(di_nodes) > 0 if di_nodes is not None else None),
               difference_induction_nodes=di_nodes,
               interval_induction_hits=(len(ii_nodes) if ii_nodes is not None else None),
               interval_induction_hit=(len(ii_nodes) > 0 if ii_nodes is not None else None),
               interval_induction_nodes=ii_nodes, internal_verify_error=internal_error,
               failure_reason=seg.get("substatus", "") if seg.get("status") in ("PROVED", "DISPROVED")
               else (stats.get("reason") or seg.get("substatus", "")))
    return seg


def _role(c):
    if c["case_id"] in TARGET_IDS: return "target"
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
    selected = {"all": ALL_CASES, "main": TARGET_CASES, "migration": NEW_CASES,
                "regression": REGRESSION_CASES}[args.suite]
    summary = {"schema": "invariant-benchmark/1", "suite": args.suite, "base_head": _head(),
               "frozen_inputs_sha256": frozen_sha256(), "budget": BUDGET, "results": [], "problems": []}
    def flush():
        summary["problems"] = _collect_problems(summary["results"])
        (out / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    for case in selected:
        print("[%s] api start" % case["case_id"], flush=True)
        entry = dict(case); entry.update(role=_role(case), input_sha256=_input_sha(case))
        entry["api"] = _augment(route_api(case, certs_dir)); entry["status"] = entry["api"]["status"]
        entry["substatus"] = entry["api"].get("substatus", "")
        if case["case_id"] in TARGET_IDS: entry["cli"] = _augment(route_cli(case, certs_dir))
        summary["results"].append(entry); flush()
        print("[%s] done %s cli=%s inv_tried=%s di_hits=%s ii_hits=%s" % (case["case_id"], entry["status"],
              entry["cli"]["status"] if "cli" in entry else "-", entry["api"].get("invariants_attempted"),
              entry["api"].get("difference_induction_hits"), entry["api"].get("interval_induction_hits")), flush=True)
    flush()
    print("done cases=%d problems=%d frozen=%s" % (len(summary["results"]), len(summary["problems"]), summary["frozen_inputs_sha256"]), flush=True)
    return 2 if summary["problems"] else 0


if __name__ == "__main__":
    sys.exit(main())
