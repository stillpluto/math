"""New-process binding check: for every certificate from run_baseline.py,
re-verify it against the original frozen problem with qcheck.verify
(qrep=False). Writes baseline_verification.json."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
HERE = Path(__file__).resolve().parent

from descent import qcheck  # noqa: E402


def main():
    by_id = {p["id"]: p for p in
             json.loads((HERE / "problems.json").read_text(encoding="utf-8"))["problems"]}
    certs = json.loads((HERE / "certificates.json").read_text(encoding="utf-8"))
    out = []
    for pid, p in by_id.items():
        cert = certs.get(pid)
        if cert is None:
            out.append({"id": pid, "verified": None, "detail": "no certificate (unknown)"})
            continue
        bound = (cert.get("goal") == p["goal"] and cert.get("given") == p["given"]
                 and cert.get("domain") == p["domain"])
        try:
            ok = qcheck.verify(p["goal"], cert, given=p["given"],
                               domain=p["domain"], qrep=False)
            out.append({"id": pid, "verified": bool(ok), "bound": bound,
                        "detail": "qcheck.verify returned True"})
        except Exception as e:
            out.append({"id": pid, "verified": False, "bound": bound,
                        "detail": f"{type(e).__name__}: {e}"[:300]})
    (HERE / "baseline_verification.json").write_text(
        json.dumps({"results": out}, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    bad = [r["id"] for r in out if r["verified"] is False or r.get("bound") is False]
    print("verified:", sum(r["verified"] is True for r in out),
          "certificates;", "bad:", bad)


if __name__ == "__main__":
    main()
