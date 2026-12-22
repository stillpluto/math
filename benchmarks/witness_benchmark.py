"""完整原题（1/9/10）+ 独立迁移组的只读验证基准。

全部题目冻结在本文件：主组三道完整原题无提示、无子项替代；
迁移组 8 题（整除及线性组合、多参数非线性联合存在、假目标对照）
在编写时冻结，运行时仅计算规范 JSON 的 sha256 写入结果，不参与求解。

用法（仓库根目录）：
  PYTHONHASHSEED=0 python3 -B -m benchmarks.witness_benchmark \
      --out <干净输出目录> [--suite main|migration|all]

--out 必须是新建或空目录（非空直接拒绝，不复用旧证书/结果）。
每题在新子进程以默认预算调用 descent.qsearch.prove（不传预算参数）；
主组另走实际 CLI 入口。每张证书用独立新进程 CLI verify 重放；
仅 claimed 与证书 kind 配对一致且 verify 通过才记 PROVED/DISPROVED。
状态区分 UNKNOWN / REJECTED / DISPROVED / PROVED / VERIFY_FAILED / ERROR。
退出码：无问题为 0；出现 ERROR、VERIFY_FAILED、REJECTED、TIMEOUT、
假阳性（假目标被证/真目标被反例）或 API/CLI 入口不一致为 2，
详情见 summary.json 的 problems 列表。

--api-worker 是内部子进程模式（stdin 一行 JSON -> stdout 一行 JSON；
异常回报 status="error"，绝不写成 unknown）。
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
TIMEOUT_S = 90.0
# qsearch.prove 的库默认预算，仅记录（调用时不传参）。
BUDGET = {"time_budget_s": 10.0, "node_budget": 2048, "witness_budget": 96,
          "exists_budget": "library default", "quantifier_budget": "library default"}
BAD_STATUSES = ("ERROR", "VERIFY_FAILED", "REJECTED", "TIMEOUT")

MAIN_PROBLEMS = [
    {"case_id": "main-01", "id": 1, "suite": "main", "expected": "true",
     "name": "裴蜀定理（二元一次丢番图方程可解性定理）", "domain": "integer",
     "given": ["a!=0 ∨ b!=0"],
     "goal": "((exists x: exists y: a*x+b*y=c) => gcd(a,b)|c) ∧ (gcd(a,b)|c => exists x: exists y: a*x+b*y=c)"},
    {"case_id": "main-09", "id": 9, "suite": "main", "expected": "true",
     "name": "佩尔方程解存在性定理", "domain": "positive",
     "given": ["forall t: D!=t^2"],
     "goal": "exists x: exists y: x^2-D*y^2=1"},
    {"case_id": "main-10", "id": 10, "suite": "main", "expected": "true",
     "name": "拉格朗日四平方和定理", "domain": "natural",
     "given": [],
     "goal": "exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n"},
]

# 独立设计的迁移组（8 题），冻结于本文件。expected 仅作对照标记。
MIGRATION_PROBLEMS = [
    {"case_id": "mig-div-1", "suite": "migration", "expected": "true", "domain": "integer",
     "given": ["2|a", "2|b"], "goal": "exists x: a+b=2*x"},
    {"case_id": "mig-div-2", "suite": "migration", "expected": "true", "domain": "integer",
     "given": ["6|a"], "goal": "(2|a) ∧ (3|a)"},
    {"case_id": "mig-div-3", "suite": "migration", "expected": "true", "domain": "integer",
     "given": ["7|a", "11|b"], "goal": "exists x: exists y: a+b=7*x+11*y"},
    {"case_id": "mig-nonlin-1", "suite": "migration", "expected": "true", "domain": "natural",
     "given": [], "goal": "exists a: exists b: a^2+b^2=25"},
    {"case_id": "mig-nonlin-2", "suite": "migration", "expected": "true", "domain": "natural",
     "given": [], "goal": "exists a: exists b: exists c: a^2+b^2+c^2=14"},
    {"case_id": "mig-nonlin-3", "suite": "migration", "expected": "true", "domain": "integer",
     "given": [], "goal": "exists a: exists b: a+b=5 ∧ a*b=6"},
    {"case_id": "mig-false-1", "suite": "migration", "expected": "false", "domain": "integer",
     "given": ["2|a"], "goal": "3|a"},
    {"case_id": "mig-false-2", "suite": "migration", "expected": "false", "domain": "integer",
     "given": ["2|a"], "goal": "exists x: a=2*x+1"},
]

ALL_PROBLEMS = MAIN_PROBLEMS + MIGRATION_PROBLEMS


def frozen_sha256():
    canon = json.dumps(ALL_PROBLEMS, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


def run_cmd(cmd, input_text=None):
    env = dict(os.environ)
    env["PYTHONHASHSEED"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    start = time.monotonic()
    try:
        r = subprocess.run(cmd, cwd=str(REPO), env=env, timeout=TIMEOUT_S,
                           input=input_text, capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
        return {"cmd": cmd, "elapsed_s": round(time.monotonic() - start, 3),
                "exit_code": r.returncode, "stdout": r.stdout or "",
                "stderr": r.stderr or "", "timed_out": False}
    except subprocess.TimeoutExpired as e:
        def _t(v):
            return v.decode("utf-8", "replace") if isinstance(v, bytes) else (v or "")
        return {"cmd": cmd, "elapsed_s": round(time.monotonic() - start, 3),
                "exit_code": None, "stdout": _t(e.stdout), "stderr": _t(e.stderr),
                "timed_out": True}


def compact(res, with_stdout=True):
    seg = {"cmd": res["cmd"], "elapsed_s": res["elapsed_s"], "exit_code": res["exit_code"],
           "timed_out": res["timed_out"], "stderr_tail": res["stderr"][-2000:]}
    if with_stdout:
        seg["stdout_tail"] = res["stdout"][-2000:]
    return seg


def given_text(case):
    return "\n".join(case["given"])


def cert_kind(cert):
    proof = cert.get("proof") if isinstance(cert, dict) else None
    return proof.get("kind") if isinstance(proof, dict) else None


def save_cert(certs_dir, name, cert):
    path = certs_dir / name
    path.write_text(json.dumps(cert, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    data = path.read_bytes()
    return path, {"path": str(path), "kind": cert_kind(cert),
                  "sha256": hashlib.sha256(data).hexdigest()}


def verify_cert(case, cert, claimed, certs_dir, cert_name):
    """先查 claimed 与 kind 配对、证书与题目一致，再新进程 CLI verify。

    返回 (status, substatus, segment)。任何不一致记 VERIFY_FAILED，
    不以 verify 的退出码掩盖 claimed/kind 矛盾。
    """
    seg = {}
    kind = cert_kind(cert)
    paired = (claimed == "proved" and kind in ("proved", "roots")) or \
             (claimed == "disproved" and kind == "counterexample")
    if not paired:
        return ("VERIFY_FAILED", "claimed_kind_mismatch claimed=%r kind=%r" % (claimed, kind), seg)
    cert_given = cert.get("given", "")
    if isinstance(cert_given, list):
        cert_given = "\n".join(cert_given)
    if cert.get("goal") != case["goal"] or cert.get("domain") != case["domain"] \
            or cert_given != given_text(case):
        return ("VERIFY_FAILED", "certificate_case_mismatch", seg)
    path, info = save_cert(certs_dir, cert_name, cert)
    seg["certificate"] = info
    cmd = [sys.executable, "-B", "-m", "descent", "verify", case["goal"]]
    for g in case["given"]:
        cmd += ["--given", g]
    cmd += ["--domain", case["domain"], str(path)]
    res = run_cmd(cmd)
    seg["verify"] = compact(res)
    if res["timed_out"]:
        return ("VERIFY_FAILED", "verify_timeout", seg)
    if res["exit_code"] != 0:
        return ("VERIFY_FAILED", "verify_exit_%s" % res["exit_code"], seg)
    out = res["stdout"]
    if kind == "counterexample":
        if "反例成立" in out and "命题成立" not in out:
            return ("DISPROVED", "prove+verify_exit0_counterexample", seg)
    elif "命题成立" in out and "反例成立" not in out:
        return ("PROVED", "prove+verify_exit0", seg)
    return ("VERIFY_FAILED", "verify_wording_mismatch", seg)


def route_api(case, certs_dir):
    """新子进程调用 qsearch.prove 默认预算。返回 segment（含 status/substatus）。"""
    payload = json.dumps({"goal": case["goal"], "given": case["given"], "domain": case["domain"]})
    res = run_cmd([sys.executable, "-B", "-m", "benchmarks.witness_benchmark", "--api-worker"],
                  input_text=payload + "\n")
    seg = {"run": compact(res, with_stdout=False)}
    if res["timed_out"]:
        seg.update(status="TIMEOUT", substatus="api_worker_timeout")
        return seg
    if res["exit_code"] != 0:
        seg.update(status="ERROR", substatus="api_worker_exit_%s" % res["exit_code"])
        return seg
    result = None
    for line in reversed(res["stdout"].splitlines()):
        try:
            result = json.loads(line)
            break
        except Exception:
            continue
    if not isinstance(result, dict) or "status" not in result:
        seg.update(status="ERROR", substatus="api_worker_bad_output")
        return seg
    seg["stats"] = result.get("stats") or {}
    claimed = result["status"]
    if claimed == "error":
        seg.update(status="ERROR", substatus=str(result.get("error", "api_worker_error"))[:500])
        return seg
    if claimed not in ("proved", "disproved", "unknown"):
        seg.update(status="ERROR", substatus="unknown_worker_status=%r" % (claimed,))
        return seg
    cert = result.get("certificate")
    if claimed in ("proved", "disproved"):
        if not isinstance(cert, dict):
            seg.update(status="VERIFY_FAILED", substatus="claimed_but_no_certificate")
            return seg
        status, substatus, vseg = verify_cert(
            case, cert, claimed, certs_dir, case["case_id"] + "-api.proof.json")
        seg.update(vseg)
        seg.update(status=status, substatus=substatus)
        return seg
    # claimed == "unknown"
    if cert is not None:
        seg.update(status="ERROR", substatus="unknown_with_certificate")
        return seg
    reason = str(seg["stats"].get("reason", ""))
    seg.update(status="REJECTED" if reason.startswith("拒绝") else "UNKNOWN", substatus=reason)
    return seg


def route_cli(case, certs_dir):
    """实际 CLI 入口 prove；成功须有新证书并经独立 verify。返回 segment。"""
    cert_path = certs_dir / (case["case_id"] + "-cli.proof.json")
    if cert_path.exists():
        cert_path.unlink()
    cmd = [sys.executable, "-B", "-m", "descent", "prove", case["goal"],
           "--domain", case["domain"]]
    for g in case["given"]:
        cmd += ["--given", g]
    cmd += ["--proof", str(cert_path)]
    res = run_cmd(cmd)
    seg = {"run": compact(res)}
    if res["timed_out"]:
        seg.update(status="TIMEOUT", substatus="cli_prove_timeout")
        return seg
    if res["exit_code"] == 1 and "UNKNOWN" in res["stdout"]:
        lines = [ln for ln in res["stdout"].strip().splitlines() if ln.strip()]
        reason = lines[-1] if lines else "UNKNOWN"
        seg.update(status="REJECTED" if "拒绝" in res["stdout"] else "UNKNOWN",
                   substatus=reason[-500:])
        return seg
    if res["exit_code"] == 2:
        seg.update(status="REJECTED", substatus="cli_exit_2: " + (res["stderr"] or res["stdout"]).strip()[-500:])
        return seg
    if res["exit_code"] != 0:
        seg.update(status="ERROR", substatus="cli_exit_%s" % res["exit_code"])
        return seg
    cert = None
    if cert_path.is_file():
        try:
            cert = json.loads(cert_path.read_text(encoding="utf-8"))
        except Exception:
            cert = None
    if not isinstance(cert, dict):
        seg.update(status="VERIFY_FAILED", substatus="cli_exit0_no_certificate")
        return seg
    if "已核验反例" in res["stdout"]:
        claimed = "disproved"
    elif "已证明并核验" in res["stdout"]:
        claimed = "proved"
    else:
        claimed = None
    # route_cli 已把证书写在 cert_path；verify_cert 会按同名重写（内容不变）。
    status, substatus, vseg = verify_cert(
        case, cert, claimed, certs_dir, case["case_id"] + "-cli.proof.json")
    seg.update(vseg)
    seg.update(status=status, substatus=substatus)
    return seg


def api_worker():
    try:
        req = json.loads(sys.stdin.readline())
        from descent.qsearch import prove
        result = prove(req["goal"], "\n".join(req.get("given") or []), req["domain"])
        print(json.dumps(result, ensure_ascii=False))
    except Exception as e:
        print(json.dumps({"status": "error", "error": "%s: %s" % (type(e).__name__, e)},
                         ensure_ascii=False))
    return 0


def collect_problems(results):
    problems = []
    for e in results:
        for route in ("api", "cli"):
            seg = e.get(route)
            if not seg:
                continue
            if seg["status"] in BAD_STATUSES:
                problems.append({"case_id": e["case_id"], "route": route,
                                 "status": seg["status"], "substatus": seg["substatus"]})
            if seg["status"] == "PROVED" and e["expected"] == "false":
                problems.append({"case_id": e["case_id"], "route": route,
                                 "status": "EXPECTED_FALSE_BUT_PROVED", "substatus": ""})
            if seg["status"] == "DISPROVED" and e["expected"] == "true":
                problems.append({"case_id": e["case_id"], "route": route,
                                 "status": "EXPECTED_TRUE_BUT_DISPROVED", "substatus": ""})
        if "cli" in e and e["cli"]["status"] != e["api"]["status"]:
            problems.append({"case_id": e["case_id"], "route": "both",
                             "status": "ENTRY_MISMATCH",
                             "substatus": "api=%s cli=%s" % (e["api"]["status"], e["cli"]["status"])})
    return problems


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", default=None, help="新建或空的输出目录（非空拒绝）；worker 模式除外")
    ap.add_argument("--suite", choices=("main", "migration", "all"), default="main")
    ap.add_argument("--api-worker", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args(argv)
    if args.api_worker:
        return api_worker()
    if not args.out:
        ap.error("--out 必填（新建或空目录）")
    out = Path(args.out).expanduser().resolve()
    if out.exists():
        if not out.is_dir() or any(out.iterdir()):
            print("ERROR: --out 必须是新建或空目录: %s" % out, file=sys.stderr)
            return 2
    else:
        out.mkdir(parents=True)
    certs_dir = out / "certs"
    certs_dir.mkdir()
    selected = [c for c in ALL_PROBLEMS if args.suite == "all" or c["suite"] == args.suite]
    summary = {"schema": "witness-benchmark/1", "suite": args.suite,
               "frozen_inputs_sha256": frozen_sha256(), "budget": BUDGET,
               "timeout_s_per_subprocess": TIMEOUT_S, "results": [], "problems": []}

    def flush():
        summary["problems"] = collect_problems(summary["results"])
        (out / "summary.json").write_text(
            json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    for case in selected:
        print("[%s] api prove start" % case["case_id"], flush=True)
        entry = dict(case)
        entry["api"] = route_api(case, certs_dir)
        entry["status"] = entry["api"]["status"]
        entry["substatus"] = entry["api"]["substatus"]
        if case["suite"] == "main":
            entry["cli"] = route_cli(case, certs_dir)
        summary["results"].append(entry)
        flush()
        print("[%s] done status=%s cli=%s" % (
            case["case_id"], entry["status"],
            entry["cli"]["status"] if "cli" in entry else "-"), flush=True)
    flush()
    print("done cases=%d problems=%d" % (len(summary["results"]), len(summary["problems"])), flush=True)
    return 2 if summary["problems"] else 0


if __name__ == "__main__":
    sys.exit(main())
