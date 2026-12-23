"""有条件提升（guarded_lifts）实验测试。

搜索端候选一律经独立的 qguard_check 重放，只有 verified 的
guarded_lift 才计为命中；整题不作 PROVED。迁移样例使用与主组
不同的方程结构，搜索算法本身不含样例特化信息。
"""
import copy
import json
import tempfile
import unittest
from pathlib import Path

from benchmarks import guarded_coverage, guarded_lifts
from benchmarks.witness_benchmark import MAIN_PROBLEMS
from descent import qguard_check, qguard_search
from descent.qlift_check import verify as _qlift_verify

ROOT = Path(__file__).resolve().parents[1]
RUN_CACHE = {}


def run_cached(case_id):
    if case_id not in RUN_CACHE:
        case = next(c for c in guarded_lifts.selected_cases()
                    if c["case_id"] == case_id)
        RUN_CACHE[case_id] = guarded_lifts.run_problem(case, time_budget_s=10.0)
    return RUN_CACHE[case_id]


def spec_of(case_id):
    case = next(c for c in MAIN_PROBLEMS if c["case_id"] == case_id)
    return case, {"goal": case["goal"], "given": list(case["given"]),
                  "domain": case["domain"]}


def support_of(cert):
    pert = cert["perturbation"]
    if "support" in pert:
        return [(idx, delta) for idx, delta in pert["support"]]
    return [(pert["index"], pert["delta"])]


def verified_certs(spec, **budgets):
    budgets.setdefault("time_budget_s", 10.0)
    result = qguard_search.search_guarded(spec, **budgets)
    out = []
    for cert in result["candidates"]:
        fresh = json.loads(json.dumps(cert))
        if qguard_check.verify(spec, fresh)["status"] == "verified":
            out.append(fresh)
    return result, out


SPEC_2SQ = {"goal": "exists a: exists b: a^2+b^2=n", "given": [],
            "domain": "natural"}
SPEC_PROD = {"goal": "exists a: exists b: a*b=n", "given": [],
             "domain": "natural"}
SPEC_SQLIN = {"goal": "exists a: exists b: a^2+b=n", "given": [],
              "domain": "natural"}
SPEC_LIN = {"goal": "exists a: exists b: a+b=n", "given": [],
            "domain": "natural"}


class TestMainProblems(unittest.TestCase):
    def test_benchmark_reads_original_9_10_and_migrations(self):
        cases = guarded_lifts.selected_cases()
        self.assertEqual([c["case_id"] for c in cases[:2]],
                         ["main-09", "main-10"])
        for case, original in zip(cases[:2],
                                  [c for c in MAIN_PROBLEMS if c["id"] in (9, 10)]):
            self.assertEqual(case["goal"], original["goal"])
            self.assertEqual(case["given"], original["given"])
            self.assertEqual(case["domain"], original["domain"])
        mig_goals = {c["goal"] for c in cases[2:]}
        self.assertEqual(len(cases[2:]), 4)
        self.assertNotIn(cases[0]["goal"], mig_goals)
        self.assertNotIn(cases[1]["goal"], mig_goals)

    def test_main_09_no_affine_guarded_branch(self):
        case, spec = spec_of("main-09")
        entry = run_cached(case["case_id"])
        self.assertNotEqual(entry["status"], "PROVED")
        self.assertEqual(spec["given"], ["forall t: D!=t^2"])
        self.assertEqual(entry["external_premises_not_propagated"], spec["given"])
        self.assertEqual(entry["guarded_branches"], [])
        self.assertEqual(entry["status"], "unknown")
        # 全部候选残差均非仿射（如实的可证伪阴性结果，不是无解结论）
        self.assertGreater(entry["stats"]["residual_non_affine"], 0)

    def test_main_10_guarded_conditions_found(self):
        case, spec = spec_of("main-10")
        entry = run_cached(case["case_id"])
        self.assertNotEqual(entry["status"], "PROVED")
        branches = entry["guarded_branches"]
        self.assertGreaterEqual(len(branches), 8)
        conditions = {b["condition_display"] for b in branches}
        self.assertIn("a - b = 0", conditions)
        self.assertIn("a = 0", conditions)
        target = [b for b in branches
                  if b["k"] == 2 and b["r"] == 1
                  and b["condition_display"] == "a - b = 0"]
        self.assertTrue(target)
        # 每组 (k, r, 条件) 至多保留一个分支
        keys = {(b["k"], b["r"], json.dumps(b["condition"], sort_keys=True))
                for b in branches}
        self.assertEqual(len(keys), len(branches))
        for b in branches:
            self.assertEqual(b["certificate"]["conclusion"], "guarded_lift")
            self.assertEqual(b["checker"]["conclusion"], "guarded_lift")
            self.assertEqual(b["checker"]["status"], "verified")
            self.assertFalse(b["checker"]["condition_preservation_claimed"])
            self.assertFalse(b["checker"]["covers_all_parameters"])

    def test_out_rejects_existing_data(self):
        with tempfile.TemporaryDirectory() as td:
            target = Path(td) / "result.json"
            target.write_text("sentinel", encoding="utf-8")
            self.assertEqual(guarded_lifts.main(["--out", str(target)]), 2)
            self.assertEqual(target.read_text(encoding="utf-8"), "sentinel")

    def test_verify_and_out_mutually_exclusive(self):
        with self.assertRaises(SystemExit):
            guarded_lifts.main(["--verify", "x.json", "--out", "y"])


class TestMigrationStructures(unittest.TestCase):
    def test_two_squares_guarded(self):
        result, certs = verified_certs(SPEC_2SQ)
        self.assertEqual(result["status"], "candidates_found")
        self.assertTrue(any(
            c["k"] == 2 and c["r"] == 1
            and c["condition"]["poly"] == {"a": "1", "b": "-1"}
            for c in certs))

    def test_product_guarded(self):
        result, certs = verified_certs(SPEC_PROD)
        self.assertEqual(result["status"], "candidates_found")
        self.assertTrue(any(
            c["k"] == 2 and c["r"] == 1
            and c["condition"]["poly"] == {"": "-1", "a": "1"}
            and c["example"].get("a") == 1
            for c in certs))

    def test_square_linear_guarded(self):
        result, certs = verified_certs(SPEC_SQLIN)
        self.assertEqual(result["status"], "candidates_found")
        self.assertTrue(any(c["condition"]["poly"] == {"a": "1"}
                            for c in certs))

    def test_multi_support_and_single_ablation(self):
        _, certs = verified_certs(SPEC_2SQ)
        self.assertTrue(any(len(support_of(c)) >= 2 for c in certs))
        keys = {(c["k"], c["r"],
                 json.dumps(c["condition"]["poly"], sort_keys=True))
                for c in certs}
        self.assertEqual(len(keys), len(certs))
        _, single = verified_certs(SPEC_2SQ, support_max=1)
        self.assertTrue(single)
        self.assertTrue(all(len(support_of(c)) == 1 for c in single))

    def test_translation_limit_and_deadline_truncate(self):
        limited = qguard_search.search_guarded(
            SPEC_2SQ, time_budget_s=10.0, translation_limit=1)
        self.assertEqual(limited["stats"]["translation_evaluated"], 1)
        self.assertTrue(limited["stats"]["translation_truncated"])
        timed = qguard_search.search_guarded(
            SPEC_2SQ, time_budget_s=10.0, guarded_time_budget_s=0.000001)
        self.assertTrue(timed["stats"]["deadline_exceeded"])
        self.assertLess(timed["stats"]["translation_evaluated"], 64)

    def test_overall_time_budget_validated_and_global(self):
        for bad in (True, 0, -1, float("inf"), float("nan"), "10"):
            result = qguard_search.search_guarded(SPEC_2SQ, time_budget_s=bad)
            self.assertEqual(result["status"], "unsupported", bad)
            self.assertEqual(result["candidates"], [], bad)
        for bad in (True, float("inf")):
            result = qguard_search.search_guarded(
                SPEC_2SQ, time_budget_s=10.0, guarded_time_budget_s=bad)
            self.assertEqual(result["status"], "unsupported", bad)
        tiny = qguard_search.search_guarded(SPEC_2SQ, time_budget_s=0.05)
        self.assertTrue(tiny["stats"]["deadline_exceeded"])
        self.assertEqual(tiny["stats"]["status"], "truncated")
        self.assertEqual(tiny["stats"]["translation_evaluated"], 0)
        self.assertLess(tiny["stats"]["elapsed_s"], 2.0)

    def test_deadline_retains_prior_verified_candidates(self):
        result = qguard_search.search_guarded(
            SPEC_2SQ, time_budget_s=10.0, guarded_time_budget_s=0.01)
        self.assertTrue(result["stats"]["deadline_exceeded"])
        self.assertEqual(result["stats"]["status"], "truncated")
        self.assertLess(result["stats"]["translation_evaluated"], 64)
        self.assertTrue(result["candidates"])
        for cert in result["candidates"]:
            fresh = json.loads(json.dumps(cert))
            self.assertEqual(
                qguard_check.verify(SPEC_2SQ, fresh)["status"], "verified")

    def test_linear_constant_residuals_rejected(self):
        result = qguard_search.search_guarded(SPEC_LIN, time_budget_s=10.0)
        self.assertEqual(result["status"], "unknown")
        self.assertEqual(result["candidates"], [])
        self.assertGreater(result["stats"]["condition_rejected"], 0)


class TestCheckerTampering(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _, certs = verified_certs(SPEC_2SQ)
        cls.cert = next(c for c in certs
                        if c["k"] == 2 and c["r"] == 1
                        and len(support_of(c)) == 1
                        and support_of(c)[0][0] == 1
                        and c["condition"]["poly"] == {"a": "1", "b": "-1"})
        cls.multi_cert = next(
            c for c in certs
            if len(support_of(c)) >= 2
            and len({d for _, d in support_of(c)}) == 2)
        _, prod_certs = verified_certs(SPEC_PROD)
        cls.prod_cert = prod_certs[0]

    def tampered_unknown(self, mutate, spec=None, cert=None):
        bad = copy.deepcopy(cert or self.cert)
        mutate(bad)
        result = qguard_check.verify(spec or SPEC_2SQ, bad)
        self.assertEqual(result["status"], "unknown", result)

    def test_tamper_condition_classification(self):
        self.tampered_unknown(
            lambda c: c["condition"].__setitem__("poly", {"a": "1", "b": "1"}))

    def test_tamper_condition_not_normalized(self):
        self.tampered_unknown(
            lambda c: c["condition"].__setitem__("poly", {"a": "2", "b": "-2"}))

    def test_tamper_remainder(self):
        self.tampered_unknown(lambda c: c.update({"r": 0}))

        def flip_delta(c):
            c["perturbation"]["delta"] = -c["perturbation"]["delta"]
        self.tampered_unknown(flip_delta)

    def test_legacy_single_format_and_multi_support_tampers(self):
        # 单分量旧式仍被接受（setUp 证书即旧式）
        self.assertEqual(set(self.cert["perturbation"]), {"index", "delta"})
        self.assertEqual(
            qguard_check.verify(SPEC_2SQ, copy.deepcopy(self.cert))["status"],
            "verified")
        multi = self.multi_cert

        def reversed_support(c):
            c["perturbation"]["support"] = list(
                reversed(c["perturbation"]["support"]))

        def duplicate_index(c):
            c["perturbation"]["support"] = [[0, -1], [0, 1]]

        def zero_delta(c):
            c["perturbation"]["support"][0][1] = 0

        def bool_delta(c):
            c["perturbation"]["support"][0][1] = True

        def tuple_item(c):
            c["perturbation"]["support"][0] = tuple(
                c["perturbation"]["support"][0])

        def swapped_deltas(c):
            sup = c["perturbation"]["support"]
            sup[0][1], sup[1][1] = sup[1][1], sup[0][1]

        for mutate in (reversed_support, duplicate_index, zero_delta,
                       bool_delta, tuple_item, swapped_deltas):
            self.tampered_unknown(mutate, cert=multi)

    def test_tamper_domain_binding(self):
        other = dict(SPEC_2SQ, domain="positive")
        self.assertEqual(qguard_check.verify(other, self.cert)["status"],
                         "unknown")

    def test_tamper_example_old_solution_and_domain(self):
        def break_eq(c):
            c["example"]["b"] = c["example"]["b"] + 1
        self.tampered_unknown(break_eq)
        self.tampered_unknown(lambda c: c["example"].__setitem__("a", -1))

    def test_tamper_given_violation_example(self):
        spec2 = dict(SPEC_2SQ, given=["n>=2"])
        cert2 = copy.deepcopy(self.cert)
        for holder in (cert2, cert2["base"]):
            holder["problem"] = dict(holder["problem"], given=["n>=2"])
            holder["external_premises_not_propagated"] = ["n>=2"]
        self.assertEqual(qguard_check.verify(spec2, cert2)["status"], "verified")
        # 全零例子满足旧等式与条件，但违反给定前提 n>=2
        cert2["example"] = {"n": 0, "a": 0, "b": 0}
        self.assertEqual(qguard_check.verify(spec2, cert2)["status"], "unknown")

    def test_tamper_base_and_multipliers(self):
        self.tampered_unknown(
            lambda c: c["base"]["multipliers"].__setitem__(0, [{"": "3"}]))
        self.tampered_unknown(
            lambda c: c["multipliers"].__setitem__(0, [{"": "3"}]))
        self.tampered_unknown(
            lambda c: c["condition"]["multipliers"].__setitem__(0, {"": "3"}))

    def test_tamper_F_conclusion_and_fields(self):
        def break_f(c):
            mono_key = next(iter(c["F"][0]))
            c["F"][0][mono_key] = "3"
        self.tampered_unknown(break_f)
        self.tampered_unknown(lambda c: c.update({"conclusion": "PROVED"}))
        self.tampered_unknown(lambda c: c.update({"extra": 1}))

    def test_abs_marking_odd_witness_rejected(self):
        # 乘积方程中见证次数为奇次，abs 标记不可无损使用
        bad = copy.deepcopy(self.prod_cert)
        bad["positivity"][0]["abs_value"] = True
        result = qguard_check.verify(SPEC_PROD, bad)
        self.assertEqual(result["status"], "unknown", result)

    def test_condition_restating_old_equation_rejected(self):
        spec = dict(SPEC_LIN)
        base = {
            "kind": "conditional_lift", "problem": dict(spec),
            "param": "n", "witnesses": ["a", "b"], "k": 2, "r": 0,
            "F": [{"n": "1"}, {"n": "1"}],
            "multipliers": [[{}]],
            "positivity": [{"poly": {"n": "1"}, "multipliers": [{}],
                            "abs_value": False} for _ in range(2)],
            "external_premises_not_propagated": [],
            "conclusion": "conditional_lift",
        }
        self.assertEqual(_qlift_verify(spec, base)["status"], "verified")
        cert = {
            "kind": "guarded_lift", "problem": dict(spec),
            "param": "n", "witnesses": ["a", "b"], "k": 2, "r": 1,
            "base": base,
            "perturbation": {"index": 0, "delta": 1},
            "F": [{"": "1", "n": "1"}, {"n": "1"}],
            "multipliers": [[{"": "1"}]],
            # 条件 n-a-b=0 恰与旧等式 a+b-n=0 成比例，属目标重述
            "condition": {"poly": {"a": "-1", "b": "-1", "n": "1"},
                          "multipliers": [{"": "1"}]},
            "positivity": [
                {"poly": {"": "1", "n": "1"}, "multipliers": [{}],
                 "condition_multiplier": {}, "abs_value": False},
                {"poly": {"n": "1"}, "multipliers": [{}],
                 "condition_multiplier": {}, "abs_value": False}],
            "example": {"n": 2, "a": 1, "b": 1},
            "external_premises_not_propagated": [],
            "conclusion": "guarded_lift",
        }
        self.assertEqual(qguard_check.verify(spec, cert)["status"], "unknown")


class TestGuardedCoverageScript(unittest.TestCase):
    def test_load_units_checks_original_and_dedupes(self):
        entry = copy.deepcopy(run_cached("main-10"))
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "archive.json"
            path.write_text(json.dumps(
                {"schema": "guarded-lifts/2", "problems": [entry]}),
                encoding="utf-8")
            _, loaded_entry, units = guarded_coverage.load_units(str(path))
            case, spec = spec_of("main-10")
            self.assertEqual(loaded_entry["problem"], spec)
            expected = {(b["k"], b["r"],
                         json.dumps(b["condition"], sort_keys=True))
                        for b in entry["guarded_branches"]}
            self.assertEqual(len(units), len(expected))
            entry["problem"] = dict(entry["problem"], goal="exists a: a^2=n")
            path.write_text(json.dumps(
                {"schema": "guarded-lifts/2", "problems": [entry]}),
                encoding="utf-8")
            with self.assertRaises(ValueError):
                guarded_coverage.load_units(str(path))

    def test_unordered_solutions_exact(self):
        self.assertEqual(guarded_coverage.unordered_solutions(0), [(0, 0, 0, 0)])
        self.assertEqual(guarded_coverage.unordered_solutions(2), [(0, 0, 1, 1)])
        for tup in guarded_coverage.unordered_solutions(25):
            self.assertEqual(sum(v * v for v in tup), 25)
            self.assertEqual(list(tup), sorted(tup))

    def test_script_rejects_invalid_archive_without_output(self):
        with tempfile.TemporaryDirectory() as td:
            bad = Path(td) / "bad.json"
            bad.write_text(json.dumps({"schema": "nope", "problems": []}),
                           encoding="utf-8")
            out = Path(td) / "coverage.json"
            rc = guarded_coverage.main(
                ["--single", str(bad), "--multi", str(bad), "--out", str(out)])
            self.assertEqual(rc, 2)
            self.assertFalse(out.exists())

    def test_solver_does_not_import_coverage_script(self):
        for rel in ("descent/qguard_search.py", "descent/qguard_check.py",
                    "benchmarks/guarded_lifts.py"):
            src = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn("guarded_coverage", src, rel)


class TestVerifyArchive(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entries = [copy.deepcopy(run_cached(c["case_id"]))
                       for c in guarded_lifts.selected_cases()]

    def _archive(self):
        return {"schema": "guarded-lifts/2", "source": "fixture",
                "budget": {}, "conclusion_scope": "fixture",
                "problems": copy.deepcopy(self.entries)}

    def test_verify_archive_roundtrip_and_tampers(self):
        with tempfile.TemporaryDirectory() as td:
            good = Path(td) / "good.json"
            good.write_text(json.dumps(self._archive()), encoding="utf-8")
            self.assertEqual(guarded_lifts.verify_archive(str(good)), 0)

            def variant(mutate, name):
                data = self._archive()
                mutate(data)
                path = Path(td) / name
                path.write_text(json.dumps(data), encoding="utf-8")
                return guarded_lifts.verify_archive(str(path))

            def tamper_condition_display(d):
                for p in d["problems"]:
                    for b in p["guarded_branches"]:
                        if b["condition_display"] == "a - b = 0":
                            b["condition_display"] = "a + b = 0"
                            return
                raise AssertionError("fixture 中无该条件分支")

            def tamper_abs_display(d):
                for p in d["problems"]:
                    for b in p["guarded_branches"]:
                        for i, text in enumerate(b["F_display"]):
                            if "|" in text:
                                b["F_display"][i] = text.replace("|", "")
                                return
                raise AssertionError("fixture 中无 abs 分支")

            def tamper_cert_condition(d):
                b = d["problems"][1]["guarded_branches"][0]
                b["certificate"]["condition"]["poly"] = {"a": "1"}

            def tamper_cert_example(d):
                b = d["problems"][1]["guarded_branches"][0]
                w = b["certificate"]["witnesses"][0]
                b["certificate"]["example"][w] += 1

            self.assertNotEqual(variant(tamper_condition_display, "cond.json"), 0)
            self.assertNotEqual(variant(tamper_abs_display, "abs.json"), 0)
            self.assertNotEqual(variant(tamper_cert_condition, "ccond.json"), 0)
            self.assertNotEqual(variant(tamper_cert_example, "cex.json"), 0)
            self.assertNotEqual(variant(
                lambda d: d["problems"][1].__setitem__("branch_keys_covered", []),
                "keys.json"), 0)
            self.assertNotEqual(variant(lambda d: d["problems"].pop(), "miss.json"), 0)
            self.assertNotEqual(
                guarded_lifts.verify_archive(str(Path(td) / "nope.json")), 0)


class TestSeparationAndLimits(unittest.TestCase):
    def test_checker_independent_of_search(self):
        src = (ROOT / "descent" / "qguard_check.py").read_text(encoding="utf-8")
        for forbidden in ("qguard_search", "qlift_search", "iter_candidates",
                          "iter_guarded"):
            self.assertNotIn(forbidden, src)

    def test_search_does_not_import_guarded_checker(self):
        src = (ROOT / "descent" / "qguard_search.py").read_text(encoding="utf-8")
        self.assertNotIn("qguard_check", src)

    def test_reuses_parse_and_statement_no_own_parser(self):
        for name in ("qguard_search.py", "qguard_check.py"):
            src = (ROOT / "descent" / name).read_text(encoding="utf-8")
            self.assertIn("_parse_problem", src, name)
            self.assertIn("descent.statement", src, name)
            for forbidden in ("_TOKEN_RE", "class _Parser", "_ast_poly"):
                self.assertNotIn(forbidden, src, (name, forbidden))

    def test_no_absolute_paths_in_modules(self):
        for rel in ("descent/qguard_search.py", "descent/qguard_check.py",
                    "benchmarks/guarded_lifts.py"):
            src = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn("/tmp/", src, rel)
            self.assertNotIn("/Users/", src, rel)

    def test_no_problem_specific_hardcoding_in_search_or_check(self):
        for name in ("qguard_search.py", "qguard_check.py"):
            src = (ROOT / "descent" / name).read_text(encoding="utf-8")
            for forbidden in ("main-09", "main-10", "x^2-D*y^2=1",
                              "a^2+b^2+c^2+d^2=n", "裴", "拉格朗日"):
                self.assertNotIn(forbidden, src, (name, forbidden))

    def test_unsupported_two_params(self):
        result = qguard_search.search_guarded(
            {"goal": "exists a: a^2=n+m", "given": [], "domain": "natural"},
            time_budget_s=2.0)
        self.assertEqual(result["status"], "unsupported")
        self.assertEqual(result["candidates"], [])


if __name__ == "__main__":
    unittest.main()
