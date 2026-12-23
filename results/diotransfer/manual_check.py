"""Manual-check the frozen diotransfer set: parse, domains, counts, residues,
witness substitution on samples, and brute nonexistence at the outer
counterexamples. Analytic bases live in answer_key.json. No searcher (prove)
is called here."""
import json
import sys
from collections import Counter
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
HERE = Path(__file__).resolve().parent

from descent.qformula import And, Atom, Exists, ForAll, Imp, compile_context, parse_formula  # noqa: E402


def poly_value(atom, env):
    total = 0
    for monomial, coeff in atom.poly:
        term = coeff
        for var, power in Counter(monomial).items():
            term *= env[var] ** power
        total += term
    return total


def ev(f, env, ranges):
    if isinstance(f, Atom):
        v = poly_value(f, env)
        return {"=": v == 0, "!=": v != 0, "<": v < 0, "<=": v <= 0,
                ">": v > 0, ">=": v >= 0}[f.op]
    if isinstance(f, And):
        return ev(f.left, env, ranges) and ev(f.right, env, ranges)
    if isinstance(f, Imp):
        return (not ev(f.left, env, ranges)) or ev(f.right, env, ranges)
    if isinstance(f, (ForAll, Exists)):
        if f.var in env:
            return ev(f.body, env, ranges)
        vals = ranges[f.var]
        results = (ev(f.body, {**env, f.var: v}, ranges) for v in vals)
        return all(results) if isinstance(f, ForAll) else any(results)
    raise TypeError(type(f).__name__)


def unwrap(f):
    while isinstance(f, (ForAll, Exists)):
        f = f.body
    return f


def main():
    problems = json.loads((HERE / "problems.json").read_text(encoding="utf-8"))["problems"]
    keys = {k["id"]: k for k in
            json.loads((HERE / "answer_key.json").read_text(encoding="utf-8"))["keys"]}
    assert len(problems) == 12 and len(keys) == 12
    assert [p["category"] for p in problems] == (
        ["A_mod"] * 4 + ["B_nested"] * 4 + ["C_witness_highparam"] * 4)
    assert sum(k["expected"] == "disproved" for k in keys.values()) >= 4
    assert all(p["domain"] in ("integer", "natural") for p in problems)
    assert all(p["domain"] == keys[p["id"]]["domain"] for p in problems)

    report = {}
    for p in problems:
        k = keys[p["id"]]
        f = parse_formula(compile_context(p["goal"], p["given"])[0])
        if k["expected"] == "proved" and "modulus" in k:
            m = k["modulus"]
            atom = unwrap(f)
            assert isinstance(atom, Atom), p["id"]
            for tup in product(range(m), repeat=len(k["residue_vars"])):
                env = dict(zip(k["residue_vars"], tup))
                assert poly_value(atom, env) % m != 0, (p["id"], env)
            report[p["id"]] = f"residue-exhaustive mod {m} over {k['residue_vars']}: never 0"
        elif k["expected"] == "proved":
            sample = range(0, 7) if p["domain"] == "natural" else range(-6, 7)
            for n in sample:
                env = {"n": n}
                for var, expr in k["witness"].items():
                    env[var] = eval(expr, {"__builtins__": {}}, {"n": n})  # key-local formulas
                assert ev(f, env, {}) is True, (p["id"], env)
            report[p["id"]] = f"witnesses {k['witness']} verified in formula for n in sample"
        elif "counterexample" in k:
            assert ev(f, dict(k["counterexample"]), {}) is False, p["id"]
            report[p["id"]] = "ground counterexample evaluates the goal to False"
        else:
            env = dict(k["outer_counterexample"])
            ranges = {v: range(-30, 31) for v in ("x", "y")}
            assert ev(f, env, ranges) is False, p["id"]
            report[p["id"]] = f"outer {env}: no witness in [-30,30] brute box (analytic basis in key)"
        if "modulus" in k and k["expected"] == "disproved":
            m = k["modulus"]
            atom = unwrap(f)
            for tup in product(range(m), repeat=len(k["residue_vars"])):
                env2 = dict(zip(k["residue_vars"], tup))
                assert poly_value(atom, env2) % m != 0, (p["id"], env2)
            report[p["id"]] += f"; residue-exhaustive mod {m} confirms no solution"
    out = {"ok": True, "n": len(report), "checks": report}
    (HERE / "manual_check.json").write_text(
        json.dumps(out, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
