"""New-process binding check for the integrated run: verify each certificate
in integrated_certificates.json against the original frozen problem with
qcheck.verify(..., qrep=False), importing qcheck from the frozen
/Users/pluto/math-diounify tree. Writes integrated_verification.json."""
import hashlib
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SEARCHER_ROOT = Path("/Users/pluto/math-diounify")
sys.path.insert(0, str(SEARCHER_ROOT))

from descent import qcheck  # noqa: E402


def main():
    assert Path(qcheck.__file__).is_relative_to(SEARCHER_ROOT), qcheck.__file__
    by_id = {p["id"]: p for p in
             json.loads((HERE / "problems.json").read_text(encoding="utf-8"))["problems"]}
    keys = {k["id"]: k for k in
            json.loads((HERE / "answer_key.json").read_text(encoding="utf-8"))["keys"]}
    certs = json.loads((HERE / "integrated_certificates.json").read_text(encoding="utf-8"))
    out = []
    for pid, p in by_id.items():
        cert = certs.get(pid)
        domain_ok = (p["domain"] == keys[pid]["domain"])
        if cert is None:
            out.append({"id": pid, "verified": None, "bound": None,
                        "domain_matches_key": domain_ok,
                        "detail": "no certificate (unknown)"})
            continue
        bound = (cert.get("goal") == p["goal"] and cert.get("given") == p["given"]
                 and cert.get("domain") == p["domain"])
        try:
            ok = qcheck.verify(p["goal"], cert, given=p["given"],
                               domain=p["domain"], qrep=False)
            out.append({"id": pid, "verified": bool(ok), "bound": bound,
                        "domain_matches_key": domain_ok,
                        "detail": "qcheck.verify returned True"})
        except Exception as e:
            out.append({"id": pid, "verified": False, "bound": bound,
                        "domain_matches_key": domain_ok,
                        "detail": f"{type(e).__name__}: {e}"[:300]})
    meta = {"qcheck_file": qcheck.__file__,
            "qcheck_sha256": hashlib.sha256(
                (SEARCHER_ROOT / "descent/qcheck.py").read_bytes()).hexdigest()}
    (HERE / "integrated_verification.json").write_text(
        json.dumps({"meta": meta, "results": out}, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8")
    bad = [r["id"] for r in out if r["verified"] is False or r.get("bound") is False
           or not r["domain_matches_key"]]
    print("verified:", sum(r["verified"] is True for r in out),
          "certificates; bad:", bad)


if __name__ == "__main__":
    main()
