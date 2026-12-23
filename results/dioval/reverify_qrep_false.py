#!/usr/bin/env python3
"""基线两期证书 qrep=False 复验（不重跑测量、不覆盖基线结果）。

对 results/dioval/before/{default,discover} 中已记录的 PROVED/DISPROVED
条目，量化形状证书（键恰为 {goal,given,domain,proof}）逐个以新进程
descent.qcheck.verify(goal, cert, given, domain, qrep=False) 复核；
非量化形状（如旧 elementary 证书）标记跳过（其结论以基线 CLI verify 为准）。
discover 期 CLI verify 本就是 qrep=False，此处统一独立复核两期。

用法：
  python3 results/dioval/reverify_qrep_false.py --repo /Users/pluto/math --out results/dioval/reverify
--out 须为新路径（已有内容拒绝覆盖）。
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

WORKER = r"""
import json, sys
d = json.loads(sys.stdin.read())
from descent.qcheck import verify
try:
    with open(d["certificate_path"], encoding="utf-8") as f:
        cert = json.load(f)
    ok = verify(d["goal"], cert, given=d["given"], domain=d["domain"], qrep=False)
    print(json.dumps({"ok": ok is True}))
except Exception as e:
    print(json.dumps({"ok": False, "error": type(e).__name__ + ":" + str(e)[:500]}))
"""


def is_quantified(data):
    if not isinstance(data, dict) or set(data) != {"goal", "given", "domain", "proof"}:
        return False
    proof = data.get("proof")
    return isinstance(proof, dict) and proof.get("kind") in ("proved", "counterexample", "roots")


def normalize_given(value):
    if value is None:
        return []
    if isinstance(value, str):
        return value.splitlines() if value else []
    if isinstance(value, (list, tuple)):
        return [str(x) for x in value]
    return [str(value)]


def run_worker(payload, repo, env, timeout_s):
    start = time.monotonic()
    try:
        proc = subprocess.run(["python3", "-B", "-c", WORKER], input=json.dumps(payload),
                              capture_output=True, text=True, encoding="utf-8",
                              errors="replace", cwd=str(repo), env=env, timeout=timeout_s)
        return {"exit_code": proc.returncode, "stdout": proc.stdout or "",
                "stderr": proc.stderr or "", "timed_out": False,
                "elapsed_s": round(time.monotonic() - start, 3)}
    except subprocess.TimeoutExpired as e:
        def _t(v):
            return v.decode("utf-8", "replace") if isinstance(v, bytes) else (v or "")
        return {"exit_code": None, "stdout": _t(e.stdout), "stderr": _t(e.stderr),
                "timed_out": True, "elapsed_s": round(time.monotonic() - start, 3)}


def worker_ok(res):
    if res["timed_out"] or res["exit_code"] != 0:
        return False
    lines = [ln for ln in res["stdout"].splitlines() if ln.strip()]
    if not lines:
        return False
    try:
        return json.loads(lines[-1]).get("ok") is True
    except (ValueError, AttributeError):
        return False


def main(argv=None):
    ap = argparse.ArgumentParser(description="基线两期量化证书 qrep=False 复验")
    ap.add_argument("--repo", type=Path, default=None,
                    help="被核验代码所在仓库（默认本脚本三层上目录）")
    ap.add_argument("--before", type=Path, default=None,
                    help="基线根目录（默认 <repo>/results/dioval/before）")
    ap.add_argument("--out", type=Path, required=True, help="新输出目录（拒绝覆盖）")
    ap.add_argument("--timeout", type=int, default=90)
    args = ap.parse_args(argv)
    if args.timeout <= 0:
        ap.error("--timeout 须为正数")
    here = Path(__file__).resolve()
    repo = args.repo.expanduser().resolve() if args.repo else here.parents[2]
    before = args.before.expanduser().resolve() if args.before else repo / "results/dioval/before"
    out = args.out.expanduser().resolve()
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        print(f"ERROR: --out 已存在，拒绝覆盖: {out}", file=sys.stderr)
        return 2
    if not (repo / "descent").is_dir():
        print(f"ERROR: --repo 不是含 descent/ 的工作树: {repo}", file=sys.stderr)
        return 2
    summaries = {}
    for mode in ("default", "discover"):
        path = before / mode / "summary.json"
        if not path.is_file():
            print(f"ERROR: 缺少基线 summary: {path}", file=sys.stderr)
            return 2
        summaries[mode] = json.loads(path.read_text(encoding="utf-8"))
    env = dict(os.environ)
    env["PYTHONHASHSEED"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    out.mkdir(parents=True, exist_ok=True)
    result = {
        "kind": "dioval_baseline_qrep_false_reverify",
        "repo": str(repo),
        "before": str(before),
        "qsearch_or_qcheck_note": "descent.qcheck.verify(..., qrep=False) fresh subprocess per quantified cert",
        "modes": {},
    }
    for mode, summary in summaries.items():
        records = []
        for entry in sorted(summary.get("results", []), key=lambda e: e["id"]):
            if entry.get("status") not in ("PROVED", "DISPROVED"):
                continue
            rel = (entry.get("certificate") or {}).get("relpath") \
                or f"certs/q{entry['id']:02d}.proof.json"
            cert_path = before / mode / rel
            rec = {"id": entry["id"], "mode": mode, "status": entry["status"],
                   "certificate_file": rel}
            if not cert_path.is_file():
                rec.update(category="certificate_missing", qrep_false_ok=False)
                records.append(rec)
                continue
            cert = json.loads(cert_path.read_text(encoding="utf-8"))
            rec["certificate_sha256"] = hashlib.sha256(cert_path.read_bytes()).hexdigest()
            if not is_quantified(cert):
                rec.update(category="not_quantified_skipped", qrep_false_ok=None)
                records.append(rec)
                continue
            binding_ok = (cert.get("goal") == entry.get("goal")
                          and cert.get("domain") == entry.get("domain")
                          and normalize_given(cert.get("given")) == list(entry.get("given") or []))
            rec["binding_matches"] = binding_ok
            payload = {"goal": entry["goal"], "given": "\n".join(entry.get("given") or []),
                       "domain": entry["domain"], "certificate_path": str(cert_path)}
            res = run_worker(payload, repo, env, args.timeout)
            ok = worker_ok(res)
            rec.update(category="quantified", qrep_false_ok=ok,
                       verify_exit_code=res["exit_code"], verify_timed_out=res["timed_out"],
                       verify_stdout=res["stdout"], verify_stderr=res["stderr"],
                       elapsed_s=res["elapsed_s"])
            records.append(rec)
            print(f"[{mode}] q{entry['id']:02d} quantified qrep_false_ok={ok}", flush=True)
        result["modes"][mode] = {
            "benchmark_script_sha256": summary.get("benchmark_script_sha256"),
            "bench_sha256": summary.get("bench_sha256"),
            "records": records,
            "quantified_n": sum(1 for r in records if r["category"] == "quantified"),
            "qrep_false_ok_n": sum(1 for r in records if r.get("qrep_false_ok") is True),
            "not_quantified_skipped_n": sum(
                1 for r in records if r["category"] == "not_quantified_skipped"),
            "failed": [r["id"] for r in records if r.get("qrep_false_ok") is False],
        }
    (out / "summary.json").write_text(
        json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print("wrote", out / "summary.json", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
