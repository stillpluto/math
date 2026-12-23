"""qlift 通用递推分支发现实验测试。

搜索端与检查端分离：候选一律再经独立的 qlift_check.verify 重放，
只有 verified 的 conditional_lift 分支才计为命中；整题不作 PROVED。
迁移样例使用与主组不同的方程结构，搜索算法本身不含样例特化信息。
"""
import copy
import json
import tempfile
import unittest
from pathlib import Path

from benchmarks import recursive_lifts
from benchmarks.witness_benchmark import MAIN_PROBLEMS
from descent import qlift_check, qlift_search

ROOT = Path(__file__).resolve().parents[1]


def verified_by_branch(spec, **budgets):
    budgets.setdefault("time_budget_s", 10.0)
    found = {}
    for cert in qlift_search.iter_candidates(spec, **budgets):
        result = qlift_check.verify(spec, cert)
        if result["status"] == "verified":
            found.setdefault((cert["k"], cert["r"]), cert)
    return found


def spec_of(case_id):
    case = next(c for c in MAIN_PROBLEMS if c["case_id"] == case_id)
    return case, {"goal": case["goal"], "given": list(case["given"]),
                  "domain": case["domain"]}


class TestMainProblems(unittest.TestCase):
    def test_benchmark_reads_original_9_and_10(self):
        cases = recursive_lifts.selected_cases()
        self.assertEqual([c["id"] for c in cases], [9, 10])
        for case, original in zip(cases, [c for c in MAIN_PROBLEMS if c["id"] in (9, 10)]):
            self.assertEqual(case["goal"], original["goal"])
            self.assertEqual(case["given"], original["given"])
            self.assertEqual(case["domain"], original["domain"])

    def test_main_09_conditional_branch_only(self):
        case, spec = spec_of("main-09")
        entry = recursive_lifts.run_problem(case, time_budget_s=10.0)
        self.assertNotEqual(entry["status"], "PROVED")
        self.assertEqual(spec["given"], ["forall t: D!=t^2"])
        self.assertEqual(entry["external_premises_not_propagated"], spec["given"])
        branches = {(e["k"], e["r"]): e for e in entry["verified_branches"]}
        self.assertIn((4, 0), branches)
        self.assertEqual(branches[(4, 0)]["F_display"], ["2*x^2 - 1", "x*y"])
        self.assertEqual(branches[(4, 0)]["certificate"]["conclusion"],
                         "conditional_lift")
        self.assertEqual(branches[(4, 0)]["checker"]["conclusion"],
                         "conditional_lift")
        uncovered = {(e["k"], e["r"]) for e in entry["uncovered_branches"]}
        self.assertIn((2, 0), uncovered)
        self.assertNotIn((4, 0), uncovered)

    def test_main_10_conditional_branch_only(self):
        case, spec = spec_of("main-10")
        entry = recursive_lifts.run_problem(case, time_budget_s=10.0)
        self.assertNotEqual(entry["status"], "PROVED")
        branches = {(e["k"], e["r"]): e for e in entry["verified_branches"]}
        self.assertEqual(set(branches), {(2, 0), (4, 0)})
        self.assertEqual(len(entry["uncovered_branches"]), 18)
        self.assertEqual(entry["external_premises_not_propagated"], [])
        # k=2 分支靠通用符号对称：减号分量显式 abs 标记（natural 域、偶次见证）
        k2 = branches[(2, 0)]
        self.assertEqual(set(k2["F_display"]),
                         {"a + b", "|a - b|", "c + d", "|c - d|"})
        self.assertEqual(k2["checker"]["abs_components"], ["b", "d"])


class TestVerifyArchive(unittest.TestCase):
    def _archive_fixture(self):
        entries = []
        for case in recursive_lifts.selected_cases():
            spec = {"goal": case["goal"], "given": list(case["given"]),
                    "domain": case["domain"]}
            if case["id"] == 9:
                f = [{"": "-1", "xx": "2"}, {"xy": "1"}]
                cert = {
                    "kind": "conditional_lift", "problem": dict(spec),
                    "param": "D", "witnesses": ["x", "y"], "k": 4, "r": 0,
                    "F": f, "multipliers": [[{"xx": "4"}]],
                    "positivity": [{"poly": f[i], "multipliers": [{}],
                                    "abs_value": False} for i in range(2)],
                    "external_premises_not_propagated": list(spec["given"]),
                    "conclusion": "conditional_lift",
                }
                display = ["2*x^2 - 1", "x*y"]
            else:
                f = [{"a": "1", "b": "1"}, {"a": "1", "b": "-1"},
                     {"c": "1", "d": "1"}, {"c": "1", "d": "-1"}]
                cert = {
                    "kind": "conditional_lift", "problem": dict(spec),
                    "param": "n", "witnesses": ["a", "b", "c", "d"],
                    "k": 2, "r": 0, "F": f,
                    "multipliers": [[{"": "2"}]],
                    "positivity": [{"poly": f[i], "multipliers": [{}],
                                    "abs_value": i in (1, 3)} for i in range(4)],
                    "external_premises_not_propagated": [],
                    "conclusion": "conditional_lift",
                }
                display = ["a + b", "|a - b|", "c + d", "|c - d|"]
            checker = qlift_check.verify(spec, cert)
            self.assertEqual(checker["status"], "verified", checker)
            branch = {"k": cert["k"], "r": cert["r"], "F": f,
                      "F_display": display, "certificate": cert,
                      "checker": checker}
            entries.append({
                "case_id": case["case_id"], "problem": spec,
                "status": "conditional_lifts_found",
                "external_premises_not_propagated": list(spec["given"]),
                "param": checker["param"], "witnesses": checker["witnesses"],
                "verified_branches": [branch],
                "uncovered_branches": [
                    {"k": k, "r": r} for (k, r) in recursive_lifts.ALL_BRANCHES
                    if (k, r) != (cert["k"], cert["r"])],
            })
        return {"schema": "recursive-lifts/1", "source": "fixture",
                "budget": {}, "conclusion_scope": "fixture",
                "problems": entries}

    def test_verify_archive_roundtrip_and_tampers(self):
        with tempfile.TemporaryDirectory() as td:
            good = Path(td) / "good.json"
            good.write_text(json.dumps(self._archive_fixture()), encoding="utf-8")
            self.assertEqual(recursive_lifts.verify_archive(str(good)), 0)

            def variant(mutate, name):
                data = self._archive_fixture()
                mutate(data)
                path = Path(td) / name
                path.write_text(json.dumps(data), encoding="utf-8")
                return recursive_lifts.verify_archive(str(path))

            # 展示式去掉 abs 竖线必须被拒绝
            self.assertNotEqual(variant(
                lambda d: d["problems"][1]["verified_branches"][0]
                ["F_display"].__setitem__(1, "a - b"), "disp.json"), 0)
            # 缺失一题记录必须被拒绝
            self.assertNotEqual(
                variant(lambda d: d["problems"].pop(), "miss.json"), 0)
            # 证书乘子篡改必须被拒绝
            def tamper_cert(d):
                d["problems"][0]["verified_branches"][0] \
                    ["certificate"]["multipliers"] = [[{"xx": "5"}]]
            self.assertNotEqual(variant(tamper_cert, "cert.json"), 0)
            # 缺失文件必须被拒绝
            self.assertNotEqual(
                recursive_lifts.verify_archive(str(Path(td) / "nope.json")), 0)

    def test_out_rejects_existing_data(self):
        with tempfile.TemporaryDirectory() as td:
            target = Path(td) / "result.json"
            target.write_text("sentinel", encoding="utf-8")
            self.assertEqual(recursive_lifts.main(["--out", str(target)]), 2)
            self.assertEqual(target.read_text(encoding="utf-8"), "sentinel")
            outdir = Path(td) / "out"
            outdir.mkdir()
            existing = outdir / "recursive_lifts.json"
            existing.write_text("sentinel2", encoding="utf-8")
            self.assertEqual(recursive_lifts.main(["--out", str(outdir)]), 2)
            self.assertEqual(existing.read_text(encoding="utf-8"), "sentinel2")

    def test_verify_and_out_mutually_exclusive(self):
        with self.assertRaises(SystemExit):
            recursive_lifts.main(["--verify", "x.json", "--out", "y"])


class TestMigrationStructures(unittest.TestCase):
    def assert_branch(self, spec, branch):
        found = verified_by_branch(spec)
        self.assertIn(branch, found, "未找到经独立核验的分支 %r: %r" % (branch, spec))
        # JSON 往返后仍可独立重放
        cert = json.loads(json.dumps(found[branch]))
        self.assertEqual(qlift_check.verify(spec, cert)["status"], "verified")
        return found[branch]

    def test_two_squares_scaling(self):
        spec = {"goal": "exists a: exists b: a^2+b^2=n", "given": [],
                "domain": "natural"}
        found = verified_by_branch(spec)
        # 单项层 k=4；deg1_coeff1 层加符号对称得 k=2；更高层得 k=5
        for branch in ((2, 0), (4, 0), (5, 0)):
            self.assertIn(branch, found)
        self.assertTrue(any(p["abs_value"]
                            for p in found[(2, 0)]["positivity"]))

    def test_multichar_names_real_binding(self):
        spec = {"goal": "exists alpha: exists beta: alpha^2+beta^2=total",
                "given": ["total>=0"], "domain": "natural"}
        cert = self.assert_branch(spec, (4, 0))
        self.assertEqual(cert["param"], "total")
        self.assertEqual(cert["witnesses"], ["alpha", "beta"])

    def test_product_cross_term(self):
        self.assert_branch(
            {"goal": "exists a: exists b: a*b=n", "given": [],
             "domain": "natural"}, (2, 0))

    def test_quadratic_cross_term(self):
        self.assert_branch(
            {"goal": "exists a: exists b: a^2+a*b+b^2=n", "given": [],
             "domain": "natural"}, (4, 0))

    def test_linear_with_remainder_branch(self):
        self.assert_branch(
            {"goal": "exists a: exists b: a+b=n", "given": [],
             "domain": "natural"}, (2, 1))

    def test_three_squares(self):
        self.assert_branch(
            {"goal": "exists a: exists b: exists c: a^2+b^2+c^2=n",
             "given": [], "domain": "natural"}, (4, 0))

    def test_positive_weighted(self):
        self.assert_branch(
            {"goal": "exists a: exists b: 2*a^2+b^2=n", "given": ["n>=3"],
             "domain": "positive"}, (4, 0))

    def test_multiple_equations(self):
        self.assert_branch(
            {"goal": "exists a: exists b: a+b=n ∧ a^2+b^2=n*a", "given": [],
             "domain": "natural"}, (2, 0))


class TestCheckerTampering(unittest.TestCase):
    def setUp(self):
        self.spec = {"goal": "exists a: exists b: a^2+b^2=n", "given": [],
                     "domain": "natural"}
        found = verified_by_branch(self.spec)
        self.cert = found[(4, 0)]
        self.assertEqual(qlift_check.verify(self.spec, self.cert)["status"],
                         "verified")

    def tampered_unknown(self, mutate):
        cert = copy.deepcopy(self.cert)
        mutate(cert)
        result = qlift_check.verify(self.spec, cert)
        self.assertEqual(result["status"], "unknown", result)

    def test_tamper_F_coefficient(self):
        def mutate(c):
            mono = next(iter(c["F"][0]))
            c["F"][0][mono] = "3"
        self.tampered_unknown(mutate)

    def test_tamper_multiplier(self):
        def mutate(c):
            c["multipliers"][0][0] = {"": "5"}
        self.tampered_unknown(mutate)

    def test_tamper_k(self):
        self.tampered_unknown(lambda c: c.update({"k": 2, "r": 0}))

    def test_tamper_problem_binding(self):
        cert = copy.deepcopy(self.cert)
        other = dict(self.spec, domain="positive")
        self.assertEqual(qlift_check.verify(other, cert)["status"], "unknown")

    def test_tamper_conclusion_and_extra_field(self):
        self.tampered_unknown(lambda c: c.update({"conclusion": "PROVED"}))
        self.tampered_unknown(lambda c: c.update({"extra": 1}))
        self.tampered_unknown(lambda c: c.update({"kind": "proved"}))

    def test_tamper_positivity_rewrite(self):
        def mutate(c):
            c["positivity"][0]["poly"] = {"a": "1"}
        self.tampered_unknown(mutate)

    def test_tamper_fraction_bool_undeclared_wrong_param(self):
        self.tampered_unknown(
            lambda c: c["multipliers"].__setitem__(0, [{"": "1/2"}]))
        self.tampered_unknown(lambda c: c.update({"k": True}))
        self.tampered_unknown(lambda c: c["F"].__setitem__(0, {"z": "2"}))
        self.tampered_unknown(lambda c: c.update({"param": "b"}))

    def test_abs_marking_wrong_variable(self):
        # a 在等式中均为偶次（可标记），b 出现一次项 b（不可标记）
        spec = {"goal": "exists a: exists b: a^2+b=n", "given": [],
                "domain": "natural"}

        def cert_with_mark(marked):
            # F=(a, a^2+2b)：a^2+(a^2+2b)-2n = 2*(a^2+b-n)
            f = [{"a": "1"}, {"aa": "1", "b": "2"}]
            return {
                "kind": "conditional_lift",
                "problem": dict(spec),
                "param": "n",
                "witnesses": ["a", "b"],
                "k": 2, "r": 0,
                "F": f,
                "multipliers": [[{"": "2"}]],
                "positivity": [{"poly": f[i], "multipliers": [{}],
                                "abs_value": i == marked} for i in range(2)],
                "external_premises_not_propagated": [],
                "conclusion": "conditional_lift",
            }

        self.assertEqual(qlift_check.verify(spec, cert_with_mark(0))["status"],
                         "verified")
        self.assertEqual(qlift_check.verify(spec, cert_with_mark(1))["status"],
                         "unknown")

    def test_abs_marking_rejected_in_positive_domain(self):
        spec = {"goal": "exists x: exists y: x^2-D*y^2=1",
                "given": ["forall t: D!=t^2"], "domain": "positive"}
        f = [{"": "-1", "xx": "2"}, {"xy": "1"}]

        def cert_with_mark(marked):
            return {
                "kind": "conditional_lift",
                "problem": dict(spec),
                "param": "D",
                "witnesses": ["x", "y"],
                "k": 4, "r": 0,
                "F": f,
                "multipliers": [[{"xx": "4"}]],
                "positivity": [{"poly": f[i], "multipliers": [{}],
                                "abs_value": i == marked} for i in range(2)],
                "external_premises_not_propagated": list(spec["given"]),
                "conclusion": "conditional_lift",
            }

        # 对照：不标记时同一证书成立；正数域标记 abs 必须拒绝
        self.assertEqual(qlift_check.verify(spec, cert_with_mark(-1))["status"],
                         "verified")
        self.assertEqual(qlift_check.verify(spec, cert_with_mark(0))["status"],
                         "unknown")

    def test_positivity_specific_rejection(self):
        # 恒等式成立（2 倍旧等式）但 a-b 平移后系数为负，自然域下不能证明非负。
        spec = {"goal": "exists a: exists b: exists c: exists d: "
                        "a^2+b^2+c^2+d^2=n",
                "given": [], "domain": "natural"}
        f = [{"a": "1", "b": "1"}, {"a": "1", "b": "-1"},
             {"c": "1", "d": "1"}, {"c": "1", "d": "-1"}]
        cert = {
            "kind": "conditional_lift",
            "problem": spec,
            "param": "n",
            "witnesses": ["a", "b", "c", "d"],
            "k": 2, "r": 0,
            "F": f,
            "multipliers": [[{"": "2"}]],
            "positivity": [{"poly": g, "multipliers": [{}], "abs_value": False}
                           for g in f],
            "external_premises_not_propagated": [],
            "conclusion": "conditional_lift",
        }
        self.assertEqual(qlift_check.verify(spec, cert)["status"], "unknown")

    def test_F_class_bound_rejection(self):
        spec = {"goal": "exists a: exists b: a^2+b^2=n", "given": [],
                "domain": "natural"}
        cert = copy.deepcopy(self.cert)
        cert["k"] = 9
        cert["F"] = [{"a": "3"}, {"b": "3"}]
        cert["multipliers"] = [[{"": "9"}]]
        cert["positivity"] = [{"poly": f, "multipliers": [{}], "abs_value": False}
                              for f in cert["F"]]
        self.assertEqual(qlift_check.verify(spec, cert)["status"], "unknown")


class TestSearchLimitsAndSeparation(unittest.TestCase):
    def test_unsupported_two_params(self):
        result = qlift_search.search_lifts(
            {"goal": "exists a: a^2=n+m", "given": [], "domain": "natural"},
            time_budget_s=2.0)
        self.assertEqual(result["status"], "unsupported")
        self.assertEqual(result["candidates"], [])

    def test_unsupported_domain_and_shape(self):
        for spec in (
                {"goal": "exists a: a^2=n", "given": [], "domain": "integer"},
                {"goal": "a^2=n", "given": [], "domain": "natural"}):
            result = qlift_search.search_lifts(spec, time_budget_s=2.0)
            self.assertEqual(result["status"], "unsupported", spec)

    def test_tiny_budget_returns_unknown_not_no_solution(self):
        result = qlift_search.search_lifts(
            {"goal": "exists x: exists y: x^2-D*y^2=1", "given": [],
             "domain": "positive"},
            time_budget_s=5.0, enum_budget=1)
        self.assertEqual(result["status"], "unknown")
        self.assertTrue(any(e["status"] == "budget_exceeded"
                            for e in result["stats"]["coverage"]))

    def test_checker_independent_of_search(self):
        check_src = (ROOT / "descent" / "qlift_check.py").read_text(encoding="utf-8")
        self.assertNotIn("qlift_search", check_src)

    def test_no_own_tokenizer_parser_and_uses_qformula(self):
        for name in ("qlift_search.py", "qlift_check.py"):
            src = (ROOT / "descent" / name).read_text(encoding="utf-8")
            for required in ("compile_context", "parse_formula", "parse_given",
                             "check_domain", "free_vars"):
                self.assertIn(required, src, (name, required))
            for forbidden in ("_TOKEN_RE", "class _Parser", "_ast_poly",
                              "_ast_vars"):
                self.assertNotIn(forbidden, src, (name, forbidden))

    def test_no_absolute_paths_in_modules(self):
        for rel in ("descent/qlift_search.py", "descent/qlift_check.py",
                    "benchmarks/recursive_lifts.py"):
            src = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn("/tmp/", src, rel)
            self.assertNotIn("/Users/", src, rel)

    def test_unsupported_capture_fractional_and_division_goals(self):
        for goal in ("exists a: exists a: a^2=n",
                     "exists a: exists b: 0.5*a^2+b^2=n",
                     "exists a: a^2/2=n"):
            result = qlift_search.search_lifts(
                {"goal": goal, "given": [], "domain": "natural"},
                time_budget_s=2.0)
            self.assertEqual(result["status"], "unsupported", goal)

    def test_no_problem_specific_hardcoding_in_search_or_check(self):
        for name in ("qlift_search.py", "qlift_check.py"):
            src = (ROOT / "descent" / name).read_text(encoding="utf-8")
            for forbidden in ("main-09", "main-10", "x^2-D*y^2=1",
                              "a^2+b^2+c^2+d^2=n", "裴", "拉格朗日"):
                self.assertNotIn(forbidden, src, (name, forbidden))


if __name__ == "__main__":
    unittest.main()
