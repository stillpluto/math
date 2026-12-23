#!/usr/bin/env python3
"""公开对照（非盲测）：main 与集成版的直接见证能力，逐题同条件比较。

仅使用输入副本中每题的 id/domain/goal（本目录 problems.json，
共 10 题，不含任何其他字段，不读任何答案键）。每题每版本各一次：

  fresh subprocess: descent.qsearch.prove(goal, "", domain,
                        discovery=True, qrep=False, time_budget=4.0)
  对非 UNKNOWN 结论再以 fresh subprocess 主干核验：
                        descent.qcheck.verify(goal, cert, given="",
                                              domain=domain, qrep=False)

"直接见证成功" = 状态 PROVED/DISPROVED 且独立核验通过。
--out 必须为新路径（已有内容拒绝覆盖）。--dry-run 只校验输入/仓库
与散列、不调用任何证明/核验（集成冻结前准备用）。
本脚本为公开开发对照，结果不得冒充盲测。
将来用法（集成冻结通知后）：
  python3 run_controlled.py --main-repo <MAIN> --integrated-repo <UNIFIED> --out <NEW_OUT>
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

TIME_BUDGET_S = 4.0
WORKER_TIMEOUT_S = 30.0

PROVE_WORKER = r"""
import json, sys, time
d = json.loads(sys.stdin.read())
from descent.qsearch import prove
t = time.monotonic()
try:
    r = prove(d["goal"], d["given"], d["domain"], discovery=True, qrep=False, time_budget=4.0)
    st = r.get("stats") or {}
    print(json.dumps({"status": r.get("status"), "certificate": r.get("certificate"),
                      "stats_time": st.get("time"), "reason": str(st.get("reason", ""))[:300],
                      "elapsed": time.monotonic() - t}))
except Exception as e:
    print(json.dumps({"status": "ERROR", "certificate": None,
                      "error": type(e).__name__ + ":" + str(e)[:500],
                      "elapsed": time.monotonic() - t}))
"""

VERIFY_WORKER = r"""
import json, sys, time
d = json.loads(sys.stdin.read())
from descent.qcheck import verify
t = time.monotonic()
try:
    ok = verify(d["goal"], d["certificate"], given=d["given"], domain=d["domain"], qrep=False)
    print(json.dumps({"ok": ok is True, "elapsed": time.monotonic() - t}))
except Exception as e:
    print(json.dumps({"ok": False, "error": type(e).__name__ + ":" + str(e)[:500],
                      "elapsed": time.monotonic() - t}))
"""


def sha256_file(path: Path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def git_head(repo: Path):
    try:
        r = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"],
                           capture_output=True, text=True, timeout=10)
        return r.stdout.strip() if r.returncode == 0 else None
    except (OSError, subprocess.SubprocessError):
        return None


def repo_info(label: str, repo: Path):
    return {
        "label": label,
        "repo": str(repo),
        "repo_head": git_head(repo),
        "qsearch_sha256": sha256_file(repo / "descent" / "qsearch.py"),
        "qwitness_poly_sha256": sha256_file(repo / "descent" / "qwitness_poly.py"),
        "qcheck_sha256": sha256_file(repo / "descent" / "qcheck.py"),
    }


def load_problems(path: Path):
    """只投影 id/domain/goal，其余字段一律不读不用。"""
    data = json.loads(path.read_text(encoding="utf-8"))
    items = data["problems"] if isinstance(data, dict) else data
    if not isinstance(items, list) or not items:
        raise ValueError("problems must be a non-empty list")
    projected = []
    for item in items:
        if not isinstance(item, dict):
            raise ValueError("each problem must be an object")
        pid, domain, goal = item["id"], item["domain"], item["goal"]
        if not (isinstance(pid, str) and isinstance(domain, str) and isinstance(goal, str)):
            raise ValueError("id/domain/goal must be strings")
        projected.append({"id": pid, "domain": domain, "goal": goal})
    return projected


def run_worker(code: str, payload: dict, repo: Path):
    env = dict(os.environ)
    env["PYTHONHASHSEED"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    start = time.monotonic()
    try:
        proc = subprocess.run([sys.executable, "-B", "-c", code],
                              input=json.dumps(payload), capture_output=True, text=True,
                              cwd=str(repo), env=env, timeout=WORKER_TIMEOUT_S)
    except subprocess.TimeoutExpired as exc:
        tail = exc.stderr[-500:] if isinstance(exc.stderr, str) else ""
        return {"_timed_out": True, "_wall_s": round(time.monotonic() - start, 3),
                "_stderr_tail": tail}
    wall = round(time.monotonic() - start, 3)
    if proc.returncode != 0:
        return {"_rc": proc.returncode, "_wall_s": wall,
                "_stderr_tail": (proc.stderr or "")[-1000:]}
    lines = [ln for ln in (proc.stdout or "").splitlines() if ln.strip()]
    if not lines:
        return {"_rc": proc.returncode, "_wall_s": wall,
                "_stderr_tail": (proc.stderr or "")[-1000:]}
    try:
        out = json.loads(lines[-1])
    except ValueError:
        return {"_rc": proc.returncode, "_wall_s": wall,
                "_stdout_tail": (proc.stdout or "")[-1000:]}
    out["_wall_s"] = wall
    out["_rc"] = proc.returncode
    return out


def run_one(item, label, repo: Path, cert_dir: Path):
    payload = {"goal": item["goal"], "given": "", "domain": item["domain"]}
    res = run_worker(PROVE_WORKER, payload, repo)
    status = str(res.get("status", "ERROR")).upper()
    if res.get("_timed_out"):
        status = "TIMEOUT"
    cert = res.get("certificate")
    verify_ok = None
    verify_error = None
    cert_file = None
    if status not in ("UNKNOWN", "ERROR", "TIMEOUT") and cert is not None and res.get("_rc", 0) == 0:
        cert_dir.mkdir(parents=True, exist_ok=True)
        cp = cert_dir / f"{item['id']}.json"
        cp.write_text(json.dumps(cert, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        cert_file = cp.name
        vres = run_worker(VERIFY_WORKER, {**payload, "certificate": cert}, repo)
        if vres.get("_timed_out"):
            verify_ok, verify_error = False, "verify_timeout"
        elif vres.get("_rc", 0) != 0:
            verify_ok, verify_error = False, "rc=%s" % vres.get("_rc")
        else:
            verify_ok = vres.get("ok") is True
            verify_error = vres.get("error")
    elif status not in ("UNKNOWN", "ERROR", "TIMEOUT"):
        verify_ok, verify_error = False, "search_worker_failed"
    return {
        "id": item["id"], "domain": item["domain"], "label": label,
        "status": status, "verify_ok": verify_ok, "verify_error": verify_error,
        "verified_witness": bool(status in ("PROVED", "DISPROVED") and verify_ok is True),
        "certificate_file": cert_file,
        "wall_s": res.get("_wall_s"), "stats_time_s": res.get("stats_time"),
        "reason": res.get("reason"), "error": res.get("error"),
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description="公开对照：main vs 集成版直接见证能力（同 4s）")
    ap.add_argument("--main-repo", type=Path, required=True)
    ap.add_argument("--integrated-repo", type=Path, required=True)
    ap.add_argument("--problems", type=Path,
                    default=Path(__file__).resolve().parent / "problems.json")
    ap.add_argument("--out", type=Path, required=True,
                    help="new output path; must not exist with content (never overwritten)")
    ap.add_argument("--dry-run", action="store_true",
                    help="只校验输入/仓库/散列，不调用 prove/verify")
    args = ap.parse_args(argv)

    out = args.out.expanduser().resolve()
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        print(f"ERROR: --out 已存在，拒绝覆盖: {out}", file=sys.stderr)
        return 2
    main_repo = args.main_repo.expanduser().resolve()
    int_repo = args.integrated_repo.expanduser().resolve()
    if main_repo == int_repo:
        print("ERROR: --main-repo 与 --integrated-repo 不能是同一路径", file=sys.stderr)
        return 2
    for label, repo in (("main", main_repo), ("integrated", int_repo)):
        if not (repo / "descent" / "qsearch.py").is_file() \
                or not (repo / "descent" / "qcheck.py").is_file():
            print(f"ERROR: {label} 仓库缺少 descent/qsearch.py 或 descent/qcheck.py: {repo}",
                  file=sys.stderr)
            return 2
    try:
        problems = load_problems(args.problems.expanduser().resolve())
    except (OSError, ValueError, KeyError, json.JSONDecodeError) as e:
        print(f"ERROR: 无法读取 problems 输入: {e}", file=sys.stderr)
        return 2

    repos = [repo_info("main", main_repo), repo_info("integrated", int_repo)]
    out.mkdir(parents=True, exist_ok=True)
    cert_root = out / "certs"
    summary = {
        "kind": "dioval_controlled_public_comparison",
        "mode": "dry_run" if args.dry_run else "measurement",
        "note": "公开开发对照，不冒充盲测；仅用 id/domain/goal，given 固定为空串",
        "time_budget_s": TIME_BUDGET_S,
        "worker_timeout_s": WORKER_TIMEOUT_S,
        "entry": "descent.qsearch.prove(goal, '', domain, discovery=True, qrep=False, time_budget=4.0)",
        "verify_entry": "descent.qcheck.verify(goal, cert, given='', domain, qrep=False) fresh subprocess per claim",
        "problems_file": str(args.problems.expanduser().resolve()),
        "problems_sha256": sha256_file(args.problems.expanduser().resolve()),
        "problems_n": len(problems),
        "script_sha256": sha256_file(Path(__file__).resolve()),
        "repos": repos,
        "argv": [str(Path(__file__).resolve())] + list(sys.argv[1:] if argv is None else argv),
        "records": [],
        "comparison": [],
    }
    if not args.dry_run:
        for label, repo in (("main", main_repo), ("integrated", int_repo)):
            for item in problems:  # 串行
                rec = run_one(item, label, repo, cert_root / label)
                summary["records"].append(rec)
                print(f"[{label}] {item['id']} {rec['status']} verify={rec['verify_ok']} "
                      f"wall={rec['wall_s']}s", flush=True)
        by_id = {}
        for rec in summary["records"]:
            by_id.setdefault(rec["id"], {})[rec["label"]] = rec
        for item in problems:
            m = by_id[item["id"]]["main"]
            g = by_id[item["id"]]["integrated"]
            if m["verified_witness"] and g["verified_witness"]:
                cat = "both_verified"
            elif g["verified_witness"]:
                cat = "integrated_only_verified"
            elif m["verified_witness"]:
                cat = "main_only_verified"
            else:
                cat = "neither_verified"
            summary["comparison"].append({
                "id": item["id"], "domain": item["domain"], "category": cat,
                "main_status": m["status"], "main_verify_ok": m["verify_ok"],
                "integrated_status": g["status"], "integrated_verify_ok": g["verify_ok"],
            })
        summary["counts"] = {
            "main_verified": sum(1 for r in summary["records"]
                                 if r["label"] == "main" and r["verified_witness"]),
            "integrated_verified": sum(1 for r in summary["records"]
                                       if r["label"] == "integrated" and r["verified_witness"]),
        }
    (out / "summary.json").write_text(
        json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print("wrote", out / "summary.json", "mode=", summary["mode"], flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
