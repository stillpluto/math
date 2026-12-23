"""整数重放的翻译边界、证书变异与真实 Lean 编译测试。

真实证书由 prove_unified 搜索；变异只改副本并断言被拒，不弱化核验。
"""
import copy
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from descent.unified import prove_unified
from lean_replay.emit import Rejected, Unsupported
from lean_replay.integer import emit_integer

CASES = [
    ("int_identity", "n*n=n^2", "integer"),
    ("int_sos", "n^2>=0", "integer"),
    ("int_dvd6", "6|n^3-n", "integer"),
    ("int_dvd8", "8|(2*n+1)^2-1", "integer"),
    ("int_sq", "n^2>=n", "integer"),
    ("int_prod", "n*(n+1)>=0", "integer"),
    ("pos_ge1", "x>=1", "positive"),
    ("nat_ge0", "x>=0", "natural"),
    ("int_dvd6_renamed", "6|m^3-m", "integer"),
]
COEFF = {"rule": "coeff", "multiplier": None}


def real_cert(goal, domain):
    result = prove_unified(goal, "", domain, time_budget=10)
    assert result["status"] == "proved", (goal, result)
    return json.loads(json.dumps(result["certificate"]))


def sign_cert():
    """n*(n+1)>=0 的 sign_int 证书（两分支展开均为 a^2+a）。"""
    return {
        "goal": "n*(n+1)>=0",
        "given": [],
        "domain": "integer",
        "proof": {
            "rule": "case_split",
            "split": "sign_int",
            "var": "n",
            "cases": [
                {"pattern": "pos", "new_var": "a", "subst": {"a": "1"},
                 "domains": {"a": "nnint"}, "child": dict(COEFF)},
                {"pattern": "neg", "new_var": "a",
                 "subst": {"a": "-1", "": "-1"},
                 "domains": {"a": "nnint"}, "child": dict(COEFF)},
            ],
        },
    }


def nested_cert():
    """在 n^2>=n 零分类的 shift_pos 支内再对新变量作 sign_int 分类。"""
    cert = real_cert("n^2>=n", "integer")
    cert["proof"]["cases"][1]["child"] = {
        "rule": "case_split",
        "split": "sign_int",
        "var": "a",
        "cases": [
            {"pattern": "pos", "new_var": "b", "subst": {"b": "1"},
             "domains": {"b": "nnint"}, "child": dict(COEFF)},
            {"pattern": "neg", "new_var": "b",
             "subst": {"b": "-1", "": "-1"},
             "domains": {"b": "nnint"}, "child": dict(COEFF)},
        ],
    }
    return cert


def emit_for(name, goal, domain, cert=None):
    return emit_integer(goal, cert if cert is not None else real_cert(goal, domain),
                        name, domain=domain, given="")


class GenerationTests(unittest.TestCase):
    def test_real_cases_structure(self):
        for name, goal, domain in CASES:
            with self.subTest(name=name):
                source = emit_for(name, goal, domain)
                self.assertIn(f"theorem {name} ", source)
                self.assertIn(f"#check {name}", source)
                self.assertIn(f"#print axioms {name}", source)
                self.assertIn("import Mathlib.Tactic.Ring", source)
                self.assertNotRegex(source, r"\b(sorry|admit|native_decide)\b")
                self.assertNotRegex(source, r"(?m)^\s*axiom\b")
                if domain == "natural":
                    self.assertIn("(hnn_x : (0 : ℤ) ≤ x_x)", source)
                elif domain == "positive":
                    self.assertIn("(hpos_x : (0 : ℤ) < x_x)", source)
                else:
                    self.assertNotIn("hnn_", source)
                    self.assertNotIn("hpos_", source)
                if "|" in goal:
                    self.assertIn("Int.ediv_add_emod", source)
                    self.assertIn("use ", source)
                if goal in ("n^2>=n", "n*(n+1)>=0"):
                    self.assertIn("rcases", source)

    def test_sign_and_nested_generate(self):
        sign = emit_integer("n*(n+1)>=0", sign_cert(), "int_prod_sign",
                            domain="integer", given="")
        self.assertIn("∃ t", sign)
        nested = emit_integer("n^2>=n", nested_cert(), "int_sq_nested",
                              domain="integer", given="")
        self.assertEqual(nested.count("rcases"), 2)


class MutationTests(unittest.TestCase):
    def mutated(self, goal, domain, edit):
        cert = real_cert(goal, domain)
        edit(cert)
        return cert

    def assertRejected(self, goal, cert_domain, cert, name="mutant", **kwargs):
        kwargs.setdefault("domain", cert_domain)
        kwargs.setdefault("given", "")
        with self.assertRaises(Rejected):
            emit_integer(goal, cert, name, **kwargs)

    def assertUnsupported(self, goal, cert_domain, cert, name="mutant", **kwargs):
        kwargs.setdefault("domain", cert_domain)
        kwargs.setdefault("given", "")
        with self.assertRaises(Unsupported):
            emit_integer(goal, cert, name, **kwargs)

    def test_binding_and_domains(self):
        cert = real_cert("6|n^3-n", "integer")
        self.assertRejected("6|n^3-n+1", "integer", copy.deepcopy(cert))
        self.assertRejected("6|n^3-n", "integer", copy.deepcopy(cert), domain="natural")
        bad = copy.deepcopy(cert)
        bad["domain"] = "natural"
        self.assertRejected("6|n^3-n", "integer", bad)
        self.assertUnsupported("6|n^3-n", "integer", copy.deepcopy(cert), domain="real")
        self.assertUnsupported("6|n^3-n", "integer", copy.deepcopy(cert), given="n>=0")
        bad = copy.deepcopy(cert)
        bad["given"] = ["n>=0"]
        self.assertRejected("6|n^3-n", "integer", bad)
        self.assertUnsupported("6|n^3-n", "integer", copy.deepcopy(cert), name="bad name")

    def test_residue_mutations(self):
        goal, domain = "6|n^3-n", "integer"

        def edit_modulus(cert):
            cert["proof"]["modulus"] = 5

        cases = [
            ("modulus", edit_modulus, Rejected),
            ("declared missing", lambda c: c["proof"]["residues"].pop(), Rejected),
            ("case missing", lambda c: c["proof"]["cases"].pop(), Rejected),
            ("subst const", lambda c: c["proof"]["cases"][1]["subst"].__setitem__("", "2"), Rejected),
            ("subst fraction", lambda c: c["proof"]["cases"][1]["subst"].__setitem__("a", "3/2"), Rejected),
            ("child coeff", lambda c: c["proof"]["cases"][0].__setitem__("child", dict(COEFF)), Unsupported),
            ("unknown rule", lambda c: c["proof"].__setitem__("rule", "unregistered"), Unsupported),
            ("sos for divisibility", lambda c: c["proof"].__setitem__("rule", "sos"), Rejected),
            ("fresh reuse", lambda c: c["proof"]["cases"][0].__setitem__("new_var", "n"), Rejected),
        ]
        for label, edit, error in cases:
            with self.subTest(label=label):
                cert = self.mutated(goal, domain, edit)
                with self.assertRaises(error):
                    emit_integer(goal, cert, "mutant", domain=domain, given="")

        def duplicate(cert):
            cert["proof"]["cases"][5]["residue"] = 1
            cert["proof"]["cases"][5]["subst"] = {"a": "6", "": "1"}

        self.assertRejected(goal, domain, self.mutated(goal, domain, duplicate))

    def test_case_shift_coeff_mutations(self):
        sq, pos, nat = ("n^2>=n", "integer"), ("x>=1", "positive"), ("x>=0", "natural")
        rejected = [
            ("delete zero case", sq, lambda c: c["proof"]["cases"].pop(0)),
            ("declared posint", sq, lambda c: c["proof"]["cases"][1].__setitem__("domains", {"a": "posint"})),
            ("neg subst sign", sq, lambda c: c["proof"]["cases"][2]["subst"].__setitem__("a", "1")),
            ("shift reuse var", pos, lambda c: c["proof"].__setitem__("new_var", "x")),
            ("shift long var", pos, lambda c: c["proof"].__setitem__("new_var", "aa")),
            ("coeff missing field", nat, lambda c: c["proof"].pop("multiplier")),
            ("coeff bare on int", ("n*(n+1)>=0", "integer"),
             lambda c: c.__setitem__("proof", dict(COEFF))),
        ]
        for label, (goal, domain), edit in rejected:
            with self.subTest(label=label):
                self.assertRejected(goal, domain, self.mutated(goal, domain, edit))

        cert = self.mutated(*nat, lambda c: c["proof"].__setitem__(
            "multiplier", {"kind": "sum_power", "vars": ["x"], "power": 1}))
        self.assertUnsupported(nat[0], nat[1], cert)

        # shift 前提变量须为 posint：自然数域 x>=0 的 shift 证书必须被拒。
        bad_shift = {
            "goal": "x>=0", "given": [], "domain": "natural",
            "proof": {"rule": "shift", "var": "x", "new_var": "a", "child": dict(COEFF)},
        }
        self.assertRejected("x>=0", "natural", bad_shift)

    def test_division_in_goal(self):
        cert = {"goal": "x>=1/2", "given": [], "domain": "natural", "proof": dict(COEFF)}
        self.assertUnsupported("x>=1/2", "natural", cert)


class LeanCompileTests(unittest.TestCase):
    def test_real_certificates_compile(self):
        if shutil.which("lean") is None:
            self.skipTest("lean 不在 PATH 中")
        sources, names = [], []
        for name, goal, domain in CASES:
            sources.append(emit_for(name, goal, domain))
            names.append(name)
        sources.append(emit_integer("n*(n+1)>=0", sign_cert(), "int_prod_sign",
                                     domain="integer", given=""))
        names.append("int_prod_sign")
        sources.append(emit_integer("n^2>=n", nested_cert(), "int_sq_nested",
                                     domain="integer", given=""))
        names.append("int_sq_nested")
        imports = sorted({line for src in sources for line in src.splitlines()
                          if line.startswith("import ")})
        body = "\n".join(line for src in sources for line in src.splitlines()
                         if not line.startswith("import "))
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "integer_batch.lean"
            path.write_text("\n".join(imports) + "\n" + body + "\n", encoding="utf-8")
            proc = subprocess.run(["lean", str(path)], stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, timeout=300)
        output = proc.stdout
        self.assertEqual(proc.returncode, 0, output)
        self.assertNotIn("sorryAx", output)
        self.assertNotIn("warning:", output)
        self.assertNotIn("error:", output)
        for name in names:
            self.assertIn(f"'{name}' depends on axioms:", output)


if __name__ == "__main__":
    unittest.main()
