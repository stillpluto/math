"""Baseline (main@518dd25) vs integrated (frozen diounify) comparison.
No searcher calls: reads the landed result/certificate/verification files
and the answer key, checks domains, and attributes gained/lost outcomes
to certificate kind/rules and recorded discovery stats. Writes comparison.json."""
import json
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load(name):
    return json.loads((HERE / name).read_text(encoding="utf-8"))


def main():
    base = {r["id"]: r for r in load("baseline_results.json")["results"]}
    integ_doc = load("integrated_results.json")
    integ = {r["id"]: r for r in integ_doc["results"]}
    keys = {k["id"]: k for k in load("answer_key.json")["keys"]}
    problems = {p["id"]: p for p in load("problems.json")["problems"]}
    base_ver = {r["id"]: r for r in load("baseline_verification.json")["results"]}
    int_ver = {r["id"]: r for r in load("integrated_verification.json")["results"]}
    base_certs = load("certificates.json")
    int_certs = load("integrated_certificates.json")

    rows = []
    for pid in sorted(problems):
        b, i, k = base[pid], integ[pid], keys[pid]
        transition = ("gained" if b["status"] == "unknown" and i["status"] != "unknown"
                      else "lost" if b["status"] != "unknown" and i["status"] == "unknown"
                      else "changed" if b["status"] != i["status"] else "unchanged")
        cert_equal = None
        if pid in base_certs and pid in int_certs:
            cert_equal = (json.dumps(base_certs[pid], sort_keys=True, default=str)
                          == json.dumps(int_certs[pid], sort_keys=True, default=str))
        rows.append({
            "id": pid, "category": problems[pid]["category"],
            "domain": problems[pid]["domain"],
            "domain_matches_key": problems[pid]["domain"] == k["domain"],
            "expected": k["expected"],
            "baseline_status": b["status"], "integrated_status": i["status"],
            "transition": transition,
            "baseline_match": b["status"] == k["expected"],
            "integrated_match": i["status"] == k["expected"],
            "wrong_direction": i["status"] not in ("unknown", k["expected"]),
            "baseline_verified": base_ver[pid]["verified"],
            "integrated_verified": int_ver[pid]["verified"],
            "integrated_bound": int_ver[pid]["bound"],
            "retained_cert_identical": cert_equal,
            "integrated_cert_kind": i.get("cert_kind"),
            "integrated_cert_rules": i.get("cert_rules"),
            "integrated_discovery": (i.get("stats") or {}).get("discovery"),
            "integrated_routes_attempted": {
                n: (i.get("stats") or {}).get("routes", {}).get(n, {}).get("attempted")
                for n in ("recurrence", "invariants", "refute", "conflict", "qrep")},
            "integrated_reason": (i.get("stats") or {}).get("reason"),
        })

    def agg(group_key):
        out = {}
        for val in sorted({r[group_key] for r in rows}):
            rs = [r for r in rows if r[group_key] == val]
            out[val] = {
                "n": len(rs),
                "baseline_match": sum(r["baseline_match"] for r in rs),
                "integrated_match": sum(r["integrated_match"] for r in rs),
                "gained": sum(r["transition"] == "gained" for r in rs),
                "lost": sum(r["transition"] == "lost" for r in rs),
                "wrong_direction": sum(r["wrong_direction"] for r in rs),
                "integrated_statuses": dict(Counter(r["integrated_status"] for r in rs)),
            }
        return out

    doc = {"meta": integ_doc["meta"],
           "totals": {
               "baseline_statuses": dict(Counter(r["baseline_status"] for r in rows)),
               "integrated_statuses": dict(Counter(r["integrated_status"] for r in rows)),
               "gained": [r["id"] for r in rows if r["transition"] == "gained"],
               "lost": [r["id"] for r in rows if r["transition"] == "lost"],
               "changed": [r["id"] for r in rows if r["transition"] == "changed"],
               "wrong_direction": [r["id"] for r in rows if r["wrong_direction"]],
               "integrated_verified_true": sum(r["integrated_verified"] is True for r in rows),
               "integrated_bad": [r["id"] for r in rows
                                  if r["integrated_verified"] is False
                                  or r["integrated_bound"] is False
                                  or not r["domain_matches_key"]],
           },
           "by_category": agg("category"), "by_domain": agg("domain"), "rows": rows}
    (HERE / "comparison.json").write_text(
        json.dumps(doc, ensure_ascii=False, indent=2, default=str) + "\n", encoding="utf-8")
    print(json.dumps(doc["totals"], ensure_ascii=False))
    print("by_category:", json.dumps(doc["by_category"], ensure_ascii=False))
    print("by_domain:", json.dumps(doc["by_domain"], ensure_ascii=False))
    for r in rows:
        if r["transition"] in ("gained", "lost", "changed"):
            print(r["id"], r["transition"], r["baseline_status"], "->", r["integrated_status"],
                  "kind=", r["integrated_cert_kind"], "rules=", r["integrated_cert_rules"],
                  "disc=", r["integrated_discovery"])


if __name__ == "__main__":
    main()
