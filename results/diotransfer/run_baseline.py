"""Baseline run on the frozen set: qsearch.prove(discovery=True, qrep=False,
time_budget=5) per problem. Writes baseline_results.json and
certificates.json. Verification is a separate process (verify_certs.py)."""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
HERE = Path(__file__).resolve().parent

from descent import qsearch  # noqa: E402


def main():
    problems = json.loads((HERE / "problems.json").read_text(encoding="utf-8"))["problems"]
    results, certificates = [], {}
    for p in problems:
        t0 = time.monotonic()
        try:
            r = qsearch.prove(p["goal"], p["given"], domain=p["domain"],
                              discovery=True, qrep=False, time_budget=5)
            status, cert, stats = r["status"], r["certificate"], r["stats"]
            err = None
        except Exception as e:  # prove normally returns unknown; record escapes
            status, cert, stats, err = "unknown", None, {}, f"{type(e).__name__}: {e}"
        if cert is not None:
            certificates[p["id"]] = cert
        results.append({
            "id": p["id"], "category": p["category"], "domain": p["domain"],
            "status": status,
            "elapsed_s": round(time.monotonic() - t0, 3),
            "has_certificate": cert is not None,
            "reason": str(stats.get("reason", ""))[:200],
            "nodes": stats.get("nodes"), "error": err,
        })
        print(p["id"], status, flush=True)
    (HERE / "baseline_results.json").write_text(
        json.dumps({"base_commit": "518dd25fbae136ed2275a6e279402f419450ef89",
                    "results": results}, ensure_ascii=False, indent=2, default=str) + "\n",
        encoding="utf-8")
    (HERE / "certificates.json").write_text(
        json.dumps(certificates, ensure_ascii=False, indent=2, default=str) + "\n",
        encoding="utf-8")
    from collections import Counter
    print("status counts:", dict(Counter(r["status"] for r in results)))


if __name__ == "__main__":
    main()
