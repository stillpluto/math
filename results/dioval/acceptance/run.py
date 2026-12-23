#!/usr/bin/env python3
"""Milestone acceptance rerun (public groups only).

Serial, single pass, fresh subprocess per case:
  descent.qsearch.prove(goal, "\\n".join(given), domain,
                        discovery=True, qrep=False, time_budget=5)
  then, for every non-UNKNOWN claim, a fresh subprocess
  descent.qcheck.verify(goal, cert, given, domain, qrep=False).

Claims are compared item-by-item against the previously recorded
public summaries.  A separate block re-runs, once, the unified
entry at the same 5s budget on the case that timed out in the old
reference record (selected automatically below, with no per-case
branching), verified through descent.proofcheck.verify.

Default inputs and old records are same-tree relative paths; every
input accepts an explicit override.  --out is required and must name
a new path: an existing output is never overwritten.  No benchmark
statement, answer, or per-case logic is embedded in this file:
all case data is read at runtime from the input files.  The embedded
expected source hashes correspond to the current source version;
update them together with any source change.

Dioval copy (prepared before integration freeze; this unified-tree
copy's two freeze entries refreshed to the #41 measured hashes
qsearch.py=2febd466..., qwitness_poly.py=f8bd2d5d... at integration;
the dioval original and frozen baseline untouched): this file is a copy of
results/projcost/acceptance/run.py (itself the projcost-scheduling
update of the frozen milestone-check runner), placed under
results/dioval/acceptance/ so the projcost original, its archived
summaries and the frozen inputs stay untouched.  Versus that
original the ONLY changes are:

  1. the expected hash of descent/qsearch.py below, refreshed for
     the current engine (main@518dd25; the projcost scheduling
     change is already in that tree, so the value is confirmed
     unchanged -- recomputed from the current tree at preparation);
  2. one added expected hash for the new source module
     descent/qwitness_poly.py (snapshot hash taken from the
     diowitness candidate tree at preparation time), also listed
     in EXPERIMENTAL_NOT_KERNEL below.

Every other expected source hash, all EXPECTED_INPUT_SHA256 values
(I/K/N), the no-overwrite --out protection and all run/compare
logic are unchanged.  FREEZE-TIME STEP (before any measurement
run): once the unified tree is frozen, recompute the sha256 of
descent/qsearch.py and descent/qwitness_poly.py in that tree and
update the two entries above to those actual values (the other
listed source files are not modified by the candidate changes,
so their hashes must still match); only then run this script in
the unified tree, on the public I/K/N groups only (102 cases).
See PREPARATION.md in this directory.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]

# Expected source hashes for the current source version; checked
# at runtime, kernel frozenness separately via
# descent.frozen.verify_frozen.  qsearch/qwitness_poly entries must
# be refreshed to the unified tree's actual hashes at freeze time
# (see docstring); all other entries are unchanged from projcost.
EXPECTED_SOURCE_SHA256 = {
    "descent/__main__.py": "e4d23d280325ee31df9da51d90928633a05279c045782411181d8648dccbd169",
    "descent/qsearch.py": "2febd46675591903642a65a91afb9e472effb95b0a3cad2c992e13aafd06a151",
    "descent/qwitness_poly.py": "f8bd2d5d4580cab577915a36e85cf5af5e1ce339e1ce5c5d4c3d8de8f561f561",
    "descent/qcheck.py": "e46373a81e74fc69245c7215ed80147b292c40d9561dc983dfafdce41fcaffb8",
    "descent/whitelist.py": "a43253040ef7acbead0a28476a883facbc8747bfa0688dc5181a6e9ab35cb447",
    "descent/frozen.py": "30973009c360f4c2c43f681193bc18ab285f226ac9a1dae3add5f5e1c8ee90a8",
    "descent/qcombine.py": "be0b86f562303b4fae700e87c4f3e2ea0abb54bb2c9a4abe57d5edf79deb75a1",
    "descent/qdirection.py": "a9ec93bbae637584f6ee628401b602c41ad359bf54780f56918fa3a2aae870b7",
    "descent/qbranch.py": "407180986b9957221e056096ab7967df0847f3216ddecb31dd5da3c43b123fc3",
    "descent/qproject.py": "0c4215ff8dd4c1715e9611c5a633008d857d9a567cf40ec9d55237ac1c5fd978",
    "descent/qconflict.py": "495ae52a25d77c7a28dc5066ed8ffd09c230f7281c355e23b5176c206012a4e5",
    "descent/proofengine.py": "1053d8227101a7b52ff21f9df064570cb6816dd19868dd3516b07c53178e2234",
}
EXPECTED_INPUT_SHA256 = {
    "I": "7e928e25f8ab81cae6011f43821c96f0aa6e76c8ab95f9a33f59c16e237d2586",
    "K": "b7e03eff0556ada2ed951a5582ef46bdc3d242120f7daab1fd614584b632fec4",
    "N": "77d7c183ade12504b3c7f639bcf9348463b1845786cb1f3d3ead82afb2e8fa6f",
}
# Experimental search modules that must stay outside the frozen
# trusted kernel closure.
EXPERIMENTAL_NOT_KERNEL = [
    "descent/__main__.py", "descent/qsearch.py", "descent/qcombine.py",
    "descent/qdirection.py", "descent/qbranch.py", "descent/qproject.py",
    "descent/qconflict.py", "descent/qwitness_poly.py",
]

SEARCH_WORKER = r"""
import json, sys, time
d = json.loads(sys.stdin.read())
from descent.qsearch import prove
t = time.monotonic()
try:
    r = prove(d["goal"], d["given"], d["domain"], discovery=True, qrep=False, time_budget=5.0)
    st = r.get("stats") or {}
    print(json.dumps({"status": r.get("status"), "certificate": r.get("certificate"),
                      "stats_time": st.get("time"), "reason": str(st.get("reason", ""))[:300],
                      "elapsed": time.monotonic() - t}))
except Exception as e:
    print(json.dumps({"status": "ERROR", "certificate": None,
                      "error": type(e).__name__ + ":" + str(e)[:500],
                      "elapsed": time.monotonic() - t}))
"""

VERIFY_QCHECK_WORKER = r"""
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

UNIFIED_WORKER = r"""
import json, sys, time
d = json.loads(sys.stdin.read())
from descent.unified import prove_unified
t = time.monotonic()
try:
    r = prove_unified(d["goal"], d["given"], d["domain"], time_budget=5.0)
    st = r.get("stats") or {}
    print(json.dumps({"status": r.get("status"), "certificate": r.get("certificate"),
                      "stats_elapsed": st.get("elapsed_s", st.get("time")),
                      "reason": str(st.get("reason", ""))[:300],
                      "elapsed": time.monotonic() - t}))
except Exception as e:
    print(json.dumps({"status": "ERROR", "certificate": None,
                      "error": type(e).__name__ + ":" + str(e)[:500],
                      "elapsed": time.monotonic() - t}))
"""

VERIFY_PROOFCHECK_WORKER = r"""
import json, sys, time
d = json.loads(sys.stdin.read())
from descent.proofcheck import verify
t = time.monotonic()
try:
    res = verify(d["goal"], d["certificate"], d["given"], d["domain"])
    print(json.dumps({"ok": True, "result": res if isinstance(res, int) else None,
                      "elapsed": time.monotonic() - t}))
except Exception as e:
    print(json.dumps({"ok": False, "error": type(e).__name__ + ":" + str(e)[:500],
                      "elapsed": time.monotonic() - t}))
"""


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def display_path(path: Path) -> str:
    try:
        return str(path.resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def run_worker(code: str, payload: dict, timeout_s: float):
    env = dict(os.environ)
    env["PYTHONHASHSEED"] = "0"
    start = time.monotonic()
    try:
        proc = subprocess.run(
            [sys.executable, "-B", "-c", code],
            input=json.dumps(payload), capture_output=True, text=True,
            cwd=str(ROOT), env=env, timeout=timeout_s)
    except subprocess.TimeoutExpired as exc:
        return {"_timed_out": True, "_wall_s": time.monotonic() - start,
                "_stderr_tail": (exc.stderr or "")[-500:] if isinstance(exc.stderr, str) else ""}
    wall = time.monotonic() - start
    if proc.returncode != 0:
        return {"_rc": proc.returncode, "_wall_s": wall,
                "_stderr_tail": (proc.stderr or "")[-1000:],
                "_stdout_tail": (proc.stdout or "")[-1000:]}
    lines = [ln for ln in (proc.stdout or "").splitlines() if ln.strip()]
    if not lines:
        return {"_rc": proc.returncode, "_wall_s": wall, "_stderr_tail": (proc.stderr or "")[-1000:]}
    try:
        out = json.loads(lines[-1])
    except ValueError:
        return {"_rc": proc.returncode, "_wall_s": wall,
                "_stdout_tail": (proc.stdout or "")[-1000:]}
    out["_wall_s"] = wall
    out["_rc"] = proc.returncode
    return out


def given_text(item) -> str:
    given = item.get("given", "")
    if isinstance(given, (list, tuple)):
        return "\n".join(str(g) for g in given)
    return str(given)


def load_benchmark(path: Path):
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, list):
        raise ValueError(f"benchmark is not a list: {path}")
    return data


def load_old_status_by_case(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    runs = data.get("runs") or {}
    on = runs.get("on") or []
    out = {}
    for rec in on:
        if isinstance(rec, dict) and rec.get("case_id") is not None:
            out[str(rec["case_id"])] = str(rec.get("status", "")).upper()
    return out


def load_old_k(path: Path):
    data = json.loads(path.read_text(encoding="utf-8"))
    rec = data.get("recorded_new_run") or {}
    statuses = [str(s).upper() for s in (rec.get("status_by_index") or [])]
    verify_ok = rec.get("verify_ok_by_index") or []
    return statuses, verify_ok, rec.get("run_parameters") or {}


def source_and_frozen_check():
    sources = {}
    for rel, expected in EXPECTED_SOURCE_SHA256.items():
        p = ROOT / rel
        actual = sha256_file(p) if p.exists() else None
        sources[rel] = {"expected": expected, "actual": actual, "ok": actual == expected}
    sys.path.insert(0, str(ROOT))
    from descent.frozen import KERNEL_FILES, verify_frozen
    bad = verify_frozen(str(ROOT))
    return {
        "sources": sources,
        "sources_ok": all(v["ok"] for v in sources.values()),
        "frozen_bad": bad,
        "frozen_ok": len(bad) == 0,
        "kernel_file_count": len(KERNEL_FILES),
        "experimental_not_in_kernel": {
            rel: (rel not in KERNEL_FILES) for rel in EXPERIMENTAL_NOT_KERNEL},
    }


def run_group(label, items, old_status_for_index):
    records = []
    for idx, item in enumerate(items):
        case_id = str(item.get("case_id", idx))
        payload = {"goal": item["goal"], "given": given_text(item), "domain": item["domain"]}
        res = run_worker(SEARCH_WORKER, payload, timeout_s=30.0)
        status = str(res.get("status", "ERROR")).upper()
        cert = res.get("certificate")
        verify_ok = None
        verify_error = None
        if status not in ("UNKNOWN", "ERROR") and "_timed_out" not in res and res.get("_rc", 0) == 0:
            vpayload = {"goal": item["goal"], "given": given_text(item),
                        "domain": item["domain"], "certificate": cert}
            vres = run_worker(VERIFY_QCHECK_WORKER, vpayload, timeout_s=30.0)
            verify_ok = vres.get("ok") is True
            verify_error = vres.get("error") or (
                "verify_timeout" if vres.get("_timed_out") else
                ("rc=%s %s" % (vres.get("_rc"), (vres.get("_stderr_tail") or "")[:300]))
                if vres.get("_rc", 0) != 0 else None)
        elif status not in ("UNKNOWN", "ERROR"):
            verify_ok = False
            verify_error = "search_worker_failed"
        if res.get("_timed_out"):
            status, verify_ok = "ERROR", False
            verify_error = "search_timeout"
        old_status = old_status_for_index(idx, case_id)
        rec = {
            "index": idx,
            "case_id": case_id,
            "status": status,
            "old_status": old_status,
            "match_old": (old_status is not None and old_status == status),
            "verify_ok": verify_ok,
            "verify_error": verify_error,
            "wall_s": round(float(res.get("_wall_s", 0.0)), 3),
            "stats_time_s": res.get("stats_time"),
            "reason": res.get("reason"),
            "error": res.get("error"),
        }
        records.append(rec)
        print(f"[{label}] {idx + 1}/{len(items)} {case_id} {status} "
              f"old={old_status} verify={verify_ok} wall={rec['wall_s']}s", flush=True)
    return records


def unified_timeout_probe(old_path: Path, input_path: Path):
    data = json.loads(old_path.read_text(encoding="utf-8"))
    records = data.get("records") or []
    timeouts = [r for r in records if isinstance(r, dict) and r.get("status") == "TIMEOUT"]
    result = {
        "selection_rule": "first record with status TIMEOUT in old reference records, in file order; no per-case branching",
        "old_timeout_count": len(timeouts),
        "old_path": display_path(old_path),
        "input_path": display_path(input_path),
        "input_sha256": sha256_file(input_path) if input_path.exists() else None,
    }
    if not timeouts:
        result.update({"status": "NO_TIMEOUT_CASE_FOUND"})
        return result
    target_case = str(timeouts[0].get("case_id"))
    result["case_id"] = target_case
    result["old_status"] = timeouts[0].get("status")
    result["old_substatus"] = timeouts[0].get("substatus")
    items = load_benchmark(input_path)
    match = [it for it in items if str(it.get("case_id")) == target_case]
    if len(match) != 1:
        result.update({"status": "CASE_NOT_FOUND_OR_AMBIGUOUS", "matches": len(match)})
        return result
    item = match[0]
    payload = {"goal": item["goal"], "given": given_text(item), "domain": item["domain"]}
    res = run_worker(UNIFIED_WORKER, payload, timeout_s=60.0)
    claimed = str(res.get("status", "ERROR")).upper()
    cert = res.get("certificate")
    proofcheck_ok = None
    proofcheck_error = None
    if claimed not in ("UNKNOWN", "ERROR") and cert is not None and res.get("_rc", 0) == 0 and not res.get("_timed_out"):
        vpayload = {"goal": item["goal"], "given": given_text(item),
                    "domain": item["domain"], "certificate": cert}
        vres = run_worker(VERIFY_PROOFCHECK_WORKER, vpayload, timeout_s=60.0)
        proofcheck_ok = vres.get("ok") is True
        proofcheck_error = vres.get("error") or (
            "verify_timeout" if vres.get("_timed_out") else
            ("rc=%s %s" % (vres.get("_rc"), (vres.get("_stderr_tail") or "")[:300]))
            if vres.get("_rc", 0) != 0 else None)
    stats_elapsed = res.get("stats_elapsed")
    wall = float(res.get("_wall_s", 0.0))
    overtime_by_stats = (isinstance(stats_elapsed, (int, float)) and stats_elapsed > 5.0)
    result.update({
        "claimed_status": claimed,
        "wall_s": round(wall, 3),
        "stats_elapsed_s": stats_elapsed,
        "overtime_by_stats_gt_5s": bool(overtime_by_stats),
        "certificate_present": cert is not None,
        "proofcheck_ok": proofcheck_ok,
        "proofcheck_error": proofcheck_error,
        "error": res.get("error"),
        "reason": res.get("reason"),
        "search_timed_out": bool(res.get("_timed_out")),
        "counted_as_within_budget_success": bool(
            claimed in ("PROVED", "DISPROVED") and proofcheck_ok is True
            and not overtime_by_stats),
        "note": "same 5s budget as the old record; an overtime return is reported as-is and not counted as a within-budget success",
    })
    print(f"[O-probe] {target_case} claimed={claimed} proofcheck={proofcheck_ok} "
          f"wall={result['wall_s']}s stats_elapsed={stats_elapsed}", flush=True)
    return result


def main(argv=None):
    ap = argparse.ArgumentParser(description="Milestone acceptance rerun")
    ap.add_argument("--i-input", type=Path, default=ROOT / "benchmarks/dir_sealed_i.json")
    ap.add_argument("--k-input", type=Path, default=ROOT / "benchmarks/dir_sealed_k.json")
    ap.add_argument("--n-input", type=Path, default=ROOT / "benchmarks/dir_sealed_n.json")
    ap.add_argument("--i-old", type=Path, default=ROOT / "results/directions/trials/i/on/summary.json")
    ap.add_argument("--k-old", type=Path, default=ROOT / "results/directions/portfolio-regression/summary.json")
    ap.add_argument("--n-old", type=Path,
                    default=ROOT / "results/directions/trials/n/on/summary.json")
    ap.add_argument("--o-old", type=Path,
                    default=ROOT / "results/directions/reference/o/summary.json")
    ap.add_argument("--o-input", type=Path, default=ROOT / "benchmarks/dir_sealed_o.json")
    ap.add_argument("--out", type=Path, required=True,
                    help="new output path; must not already exist (existing outputs are never overwritten)")
    args = ap.parse_args(argv)

    if args.out.exists():
        ap.error("--out already exists, refusing to overwrite: %s" % args.out)

    started = time.monotonic()
    n_input = args.n_input
    n_old = args.n_old
    i_old = args.i_old
    k_old = args.k_old
    o_old = args.o_old
    o_input = args.o_input
    required_inputs = {
        "I input": args.i_input, "K input": args.k_input, "N input": n_input,
        "I old record": i_old, "K old record": k_old, "N old record": n_old,
        "O old record": o_old, "O input": o_input,
    }
    missing = ["%s: %s" % (label, display_path(path))
               for label, path in required_inputs.items() if not path.exists()]
    if missing:
        ap.error("missing required input(s): " + "; ".join(missing))

    inputs = {
        "I": args.i_input, "K": args.k_input, "N": n_input,
    }
    input_info = {}
    for label, path in inputs.items():
        sha = sha256_file(path) if path.exists() else None
        input_info[label] = {"path": display_path(path), "sha256": sha,
                             "expected_sha256": EXPECTED_INPUT_SHA256[label],
                             "sha_ok": sha == EXPECTED_INPUT_SHA256[label]}

    old_i = load_old_status_by_case(i_old)
    old_n = load_old_status_by_case(n_old)
    old_k_statuses, old_k_verify, old_k_params = load_old_k(k_old)

    benchmarks = {label: load_benchmark(path) for label, path in inputs.items()}

    groups = {}
    groups["I"] = {
        "input": input_info["I"], "old_path": display_path(i_old),
        "old_counts": dict(Counter(old_i.values())),
        "records": run_group("I", benchmarks["I"], lambda idx, cid: old_i.get(cid)),
    }
    groups["K"] = {
        "input": input_info["K"], "old_path": display_path(k_old),
        "old_counts": dict(Counter(old_k_statuses)),
        "old_run_parameters": old_k_params,
        "old_verify_ok_by_index": old_k_verify,
        "records": run_group(
            "K", benchmarks["K"],
            lambda idx, cid: old_k_statuses[idx] if idx < len(old_k_statuses) else None),
    }
    groups["N"] = {
        "input": input_info["N"], "old_path": display_path(n_old),
        "old_counts": dict(Counter(old_n.values())),
        "records": run_group("N", benchmarks["N"], lambda idx, cid: old_n.get(cid)),
    }

    def effective(rec):
        if rec["status"] in ("PROVED", "DISPROVED") and rec["verify_ok"] is not True:
            return "VERIFY_FAILED"
        return rec["status"]

    counts_raw, counts_verified, diffs = {}, {}, []
    for label, grp in groups.items():
        counts_raw[label] = dict(Counter(r["status"] for r in grp["records"]))
        counts_verified[label] = dict(Counter(effective(r) for r in grp["records"]))
        for r in grp["records"]:
            if not r["match_old"]:
                diffs.append({"group": label, "case_id": r["case_id"],
                              "old_status": r["old_status"], "status": r["status"],
                              "verify_ok": r["verify_ok"]})
    total_raw = Counter()
    total_verified = Counter()
    for label in groups:
        total_raw.update(counts_raw[label])
        total_verified.update(counts_verified[label])
    counts_raw["TOTAL"] = dict(total_raw)
    counts_verified["TOTAL"] = dict(total_verified)

    probe = unified_timeout_probe(o_old, o_input)

    summary = {
        "schema": "milestone-check/1",
        "argv": sys.argv,
        "generated_by": display_path(Path(__file__).resolve()),
        "parameters": {
            "entry": "descent.qsearch.prove(goal, given_text, domain, discovery=True, qrep=False, time_budget=5)",
            "given_join": "\\n",
            "verify_entry": "descent.qcheck.verify(goal, cert, given_text, domain, qrep=False) in a fresh subprocess per non-UNKNOWN claim",
            "fresh_process_per_case": True,
            "serial": True,
            "single_run_per_case": True,
            "hashseed": "0",
            "scope": "public acceptance rerun of previously released groups; not a new-benchmark score",
        },
        "source_and_frozen": source_and_frozen_check(),
        "input_info": input_info,
        "counts_raw_claimed": counts_raw,
        "counts_verified_effective": counts_verified,
        "n_total": sum(len(g["records"]) for g in groups.values()),
        "differences_vs_old": diffs,
        "groups": groups,
        "o_timeout_probe_separate": probe,
        "extra_challenge_note": "separate regression observation only; see reports/directions-milestone-check.md (not counted in the 102)",
        "total_elapsed_s": round(time.monotonic() - started, 3),
    }
    out_path = args.out
    if out_path.exists():
        ap.error("--out already exists, refusing to overwrite: %s" % out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print("wrote", out_path, flush=True)
    print("counts_raw", counts_raw, flush=True)
    print("counts_verified", counts_verified, flush=True)
    print("differences", len(diffs), diffs, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
