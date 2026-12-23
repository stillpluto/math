"""Single integrated run (assignment #48): frozen 12 problems, original order,
qsearch.prove(discovery=True, qrep=False, time_budget=5) per problem, using
ONLY the frozen /Users/pluto/math-diounify tree as the searcher source.
Aborts before any prove call if the two frozen file hashes differ.
Writes integrated_results.json + integrated_certificates.json here.
Verification is a separate new process (verify_integrated_certs.py)."""
import hashlib
import json
import sys
import time
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SEARCHER_ROOT = Path("/Users/pluto/math-diounify")
EXPECTED = {
    "descent/qsearch.py": "2febd46675591903642a65a91afb9e472effb95b0a3cad2c992e13aafd06a151",
    "descent/qwitness_poly.py": "f8bd2d5d4580cab577915a36e85cf5af5e1ce339e1ce5c5d4c3d8de8f561f561",
}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rule_counts(node, counter):
    if isinstance(node, dict):
        if isinstance(node.get("rule"), str):
            counter[node["rule"]] += 1
        for v in node.values():
            rule_counts(v, counter)
    elif isinstance(node, list):
        for v in node:
            rule_counts(v, counter)
    return counter


def stats_summary(stats):
    disc = stats.get("discovery") or {}
    pick_disc = {k: disc.get(k) for k in
                 ("enabled", "status", "triggered", "atom_actions", "branch_actions",
                  "local_witnesses_added", "local_used_in_final", "final_direct",
                  "final_compose", "gated", "errors")}
    pick_disc["final_used_count"] = len(disc.get("final_used") or [])
    pick_disc["project"] = {k: (disc.get("project") or {}).get(k) for k in
                            ("started", "rejected", "passed", "skipped_no_env", "skipped_budget")}
    routes = {}
    for name in ("recurrence", "invariants", "refute", "legacy", "conflict", "qrep"):
        sub = stats.get(name) or {}
        routes[name] = {"attempted": sub.get("attempted"),
                        "reason": sub.get("reason") or sub.get("stage"),
                        "status": sub.get("status"), "mode": sub.get("mode")}
    return {"nodes": stats.get("nodes"), "candidates": stats.get("candidates"),
            "time": stats.get("time"), "reason": str(stats.get("reason", ""))[:200],
            "discovery": pick_disc, "routes": routes}


def main():
    hashes = {rel: sha256(SEARCHER_ROOT / rel) for rel in EXPECTED}
    assert hashes == EXPECTED, f"frozen searcher hash mismatch: {hashes}"
    sys.path.insert(0, str(SEARCHER_ROOT))
    from descent import qsearch  # noqa: E402
    assert Path(qsearch.__file__).is_relative_to(SEARCHER_ROOT), qsearch.__file__

    problems = json.loads((HERE / "problems.json").read_text(encoding="utf-8"))["problems"]
    results, certificates = [], {}
    for p in problems:  # original order, unchanged
        t0 = time.monotonic()
        try:
            r = qsearch.prove(p["goal"], p["given"], domain=p["domain"],
                              discovery=True, qrep=False, time_budget=5)
            status, cert, err = r["status"], r["certificate"], None
            summary = stats_summary(r["stats"])
        except Exception as e:
            status, cert, err = "unknown", None, f"{type(e).__name__}: {e}"
            summary = {}
        rules = {}
        if cert is not None:
            certificates[p["id"]] = cert
            rules = dict(rule_counts(cert.get("proof", {}), Counter()))
        results.append({
            "id": p["id"], "category": p["category"], "domain": p["domain"],
            "status": status, "elapsed_s": round(time.monotonic() - t0, 3),
            "has_certificate": cert is not None,
            "cert_kind": (cert or {}).get("proof", {}).get("kind"),
            "cert_rules": rules,
            "stats": summary, "error": err,
        })
        print(p["id"], status, flush=True)
    meta = {"searcher_root": str(SEARCHER_ROOT), "searcher_file": qsearch.__file__,
            "frozen_hashes": hashes,
            "qcheck_sha256": sha256(SEARCHER_ROOT / "descent/qcheck.py"),
            "params": {"discovery": True, "qrep": False, "time_budget": 5},
            "order": [p["id"] for p in problems]}
    (HERE / "integrated_results.json").write_text(
        json.dumps({"meta": meta, "results": results}, ensure_ascii=False,
                   indent=2, default=str) + "\n", encoding="utf-8")
    (HERE / "integrated_certificates.json").write_text(
        json.dumps(certificates, ensure_ascii=False, indent=2, default=str) + "\n",
        encoding="utf-8")
    print("status counts:", dict(Counter(r["status"] for r in results)))


if __name__ == "__main__":
    main()
