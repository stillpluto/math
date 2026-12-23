"""缺口反馈扩展测试：小平移界、同倍率多基与反馈排序。

扩展参数均为显式opt-in，默认旧行为由 test_guarded_lifts 覆盖；
这里只断言扩展搜索产生的候选经独立核验器重放、界外平移被拒、
反馈信号只影响顺序语义（统计可查）而非结论强度。整题不作 PROVED。
"""
import copy
import json
import shutil
import tempfile
import unittest
from pathlib import Path

from benchmarks import guarded_feedback
from descent import qguard_check, qguard_search

SPEC_4SQ = {"goal": "exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n",
            "given": [], "domain": "natural"}
SPEC_2SQ = {"goal": "exists a: exists b: a^2+b^2=n", "given": [],
            "domain": "natural"}
SPEC_3SQ = {"goal": "exists a: exists b: exists c: a^2+b^2+c^2=n",
            "given": [], "domain": "natural"}

CACHE = {}


def search_cached(name, spec, **budgets):
    if name not in CACHE:
        CACHE[name] = qguard_search.search_guarded(spec, **budgets)
    return CACHE[name]


def support_list(cert):
    pert = cert["perturbation"]
    if "support" in pert:
        return [list(x) for x in pert["support"]]
    return [[pert["index"], pert["delta"]]]


def verified(spec, cert):
    fresh = json.loads(json.dumps(cert))
    return qguard_check.verify(spec, fresh)["status"] == "verified"


class TestTranslationBound(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = search_cached(
            "four_bound2", SPEC_4SQ, time_budget_s=60.0,
            translation_bound=2, support_max=2)
        cls.big = [c for c in cls.result["candidates"]
                   if any(abs(d) == 2 for _, d in support_list(c))]

    def test_delta2_candidates_verified(self):
        self.assertEqual(self.result["stats"]["translation_bound"], 2)
        self.assertTrue(self.big, "未找到 |delta|=2 的候选")
        for cert in self.big:
            self.assertTrue(verified(SPEC_4SQ, cert), cert["perturbation"])
        self.assertTrue(all(verified(SPEC_4SQ, c)
                            for c in self.result["candidates"]))

    def test_default_bound_is_one(self):
        result = search_cached("two_default", SPEC_2SQ, time_budget_s=15.0)
        self.assertEqual(result["stats"]["translation_bound"], 1)
        # 基阶段达到 3 个不同倍率即早停：必须传播为截断而非完备
        self.assertTrue(result["stats"]["base_truncated"])
        self.assertEqual(result["stats"]["status"], "truncated")
        self.assertTrue(all(abs(d) == 1
                            for c in result["candidates"]
                            for _, d in support_list(c)))

    def test_invalid_bounds_unsupported(self):
        for bad in (0, 4, True, 2.0, "2"):
            result = qguard_search.search_guarded(
                SPEC_2SQ, time_budget_s=5.0, translation_bound=bad)
            self.assertEqual(result["status"], "unsupported", bad)
            self.assertEqual(result["candidates"], [], bad)
        for bad in (0, True, 17):
            result = qguard_search.search_guarded(
                SPEC_2SQ, time_budget_s=5.0, bases_per_k=bad)
            self.assertEqual(result["status"], "unsupported", bad)

    def test_checker_rejects_delta_beyond_bound(self):
        cert = copy.deepcopy(self.big[0])
        sup = support_list(cert)
        idx, delta = next((i, d) for i, d in sup if abs(d) == 2)
        new_delta = 4 if delta > 0 else -4

        def set_delta(c, value):
            pert = c["perturbation"]
            if "support" in pert:
                for item in pert["support"]:
                    if item[0] == idx:
                        item[1] = value
            else:
                pert["delta"] = value

        # 一致篡改：delta 与 F 常数同步改到界外，仍须被界拒绝
        bad = copy.deepcopy(cert)
        set_delta(bad, new_delta)
        fpoly = bad["F"][idx]
        fpoly[""] = str(int(fpoly.get("", "0")) + (new_delta - delta))
        self.assertEqual(qguard_check.verify(SPEC_4SQ, bad)["status"],
                         "unknown")
        # 未同步篡改：delta=2 但 F 不一致
        bad2 = copy.deepcopy(cert)
        set_delta(bad2, -delta)
        self.assertEqual(qguard_check.verify(SPEC_4SQ, bad2)["status"],
                         "unknown")
        # 浮点平移与布尔平移
        for value in (2.0, True):
            bad3 = copy.deepcopy(cert)
            set_delta(bad3, value)
            self.assertEqual(qguard_check.verify(SPEC_4SQ, bad3)["status"],
                             "unknown", value)
        # 原证书仍通过（旧 ±1 与新 ±2 同属接受集）
        self.assertTrue(verified(SPEC_4SQ, cert))


class TestMultipleBasesPerK(unittest.TestCase):
    def test_four_squares_multiple_pairing_bases(self):
        result = search_cached(
            "four_bases3", SPEC_4SQ, time_budget_s=60.0, bases_per_k=3,
            support_max=1)
        self.assertGreaterEqual(
            result["stats"]["bases_selected_by_k"].get("2", 0), 2)
        self.assertTrue(all(verified(SPEC_4SQ, c)
                            for c in result["candidates"]))
        used = {json.dumps(c["base"]["F"], sort_keys=True)
                for c in result["candidates"] if c["k"] == 2}
        self.assertGreaterEqual(len(used), 2)


class TestFeedback(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.baseline = search_cached("two_base", SPEC_2SQ, time_budget_s=15.0)
        cls.fb = [{"k": c["k"], "r": c["r"],
                   "condition": c["condition"]["poly"]}
                  for c in cls.baseline["candidates"]]

    def test_feedback_stats_and_verified(self):
        result = qguard_search.search_guarded(
            SPEC_2SQ, time_budget_s=15.0, feedback=self.fb)
        fb = result["stats"]["feedback"]
        self.assertTrue(fb["enabled"])
        self.assertEqual(fb["branch_count"], len(self.fb))
        self.assertTrue(fb["old_moduli_tried"])
        self.assertGreater(result["stats"]["feedback_scored"], 0)
        self.assertTrue(all(verified(SPEC_2SQ, c)
                            for c in result["candidates"]))
        # 完整枚举（无截断）时集合应与无反馈一致：信号只排序不剪除
        base_keys = {(c["k"], c["r"],
                      json.dumps(c["condition"]["poly"], sort_keys=True))
                     for c in self.baseline["candidates"]}
        got_keys = {(c["k"], c["r"],
                     json.dumps(c["condition"]["poly"], sort_keys=True))
                    for c in result["candidates"]}
        self.assertEqual(base_keys, got_keys)

    def test_empty_feedback_same_set(self):
        with_fb = qguard_search.search_guarded(
            SPEC_2SQ, time_budget_s=15.0, feedback=[])
        self.assertEqual(with_fb["stats"]["feedback"]["branch_count"], 0)
        self.assertTrue(all(verified(SPEC_2SQ, c)
                            for c in with_fb["candidates"]))
        self.assertEqual(
            {(c["k"], c["r"],
              json.dumps(c["condition"]["poly"], sort_keys=True))
             for c in with_fb["candidates"]},
            {(c["k"], c["r"],
              json.dumps(c["condition"]["poly"], sort_keys=True))
             for c in self.baseline["candidates"]})

    def test_invalid_feedback_unsupported(self):
        for bad_fb in (
                [{"k": 2, "r": 1, "condition": {"a^2": "1"}}],
                [{"k": 2, "r": 1, "condition": {"z": "1"}}],
                [{"k": 2, "r": 2, "condition": {"a": "1"}}],
                [{"k": 2, "r": 1}],
                [{"k": True, "r": 1, "condition": {"a": "1"}}],
        ):
            result = qguard_search.search_guarded(
                SPEC_2SQ, time_budget_s=5.0, feedback=bad_fb)
            self.assertEqual(result["status"], "unsupported", bad_fb)
            self.assertEqual(result["candidates"], [], bad_fb)

    def test_feedback_no_hardcoded_four_squares(self):
        src = (Path(__file__).resolve().parents[1]
               / "descent" / "qguard_search.py").read_text(encoding="utf-8")
        for forbidden in ("449", "main-10", "a^2+b^2+c^2+d^2=n"):
            self.assertNotIn(forbidden, src)


class TestActualStepDomainGate(unittest.TestCase):
    def _diag(self, spec):
        branch = {"k": 2, "r": 1, "condition": {"a": "1", "": "-1"},
                  "condition_display": "a - 1 = 0"}
        return guarded_feedback.actual_step_diagnostic(
            spec, {"x": {"guarded_branches": [branch]}},
            step_max=3, focus_targets=[3])

    def test_positive_domain_skipped(self):
        # 前驱 n=1 的旧表示 (1,0,0,0) 含 0 分量，非 positive 域合法旧解
        result = self._diag(
            dict(SPEC_4SQ, domain="positive"))
        self.assertEqual(result["status"], "skipped")
        self.assertNotIn("modes", result)

    def test_given_premise_skipped(self):
        result = self._diag(dict(SPEC_4SQ, given=["n>=1"]))
        self.assertEqual(result["status"], "skipped")
        self.assertNotIn("modes", result)

    def test_natural_no_given_still_diagnosed(self):
        result = self._diag(SPEC_4SQ)
        self.assertEqual(result["status"], "done")
        self.assertTrue(result["modes"]["x"]["focus"][0]["covered"])


class TestFeedbackVerifyStrict(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = Path(tempfile.mkdtemp())
        spec_path = cls.tmp / "spec.json"
        cls.archive = cls.tmp / "feedback.json"
        spec_path.write_text(json.dumps(SPEC_3SQ), encoding="utf-8")
        rc = guarded_feedback.main(
            ["--spec", str(spec_path), "--out", str(cls.archive),
             "--time-budget-s", "8", "--translation-limit", "400",
             "--translation-bound", "2", "--bases-per-k", "2",
             "--step-max", "50"])
        assert rc == 0
        cls.data = json.loads(cls.archive.read_text(encoding="utf-8"))

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def _verify_variant(self, mutate):
        data = copy.deepcopy(self.data)
        mutate(data["problems"][0])
        path = self.tmp / "variant.json"
        path.write_text(json.dumps(data), encoding="utf-8")
        return guarded_feedback.verify_feedback_archive(str(path))

    def test_legit_archive_passes(self):
        self.assertEqual(
            guarded_feedback.verify_feedback_archive(str(self.archive)), 0)

    def test_legit_empty_table_passes(self):
        def empty(entry):
            entry["guarded_branches"] = []
            entry["status"] = "unknown"
            entry["branch_keys_covered"] = []
        self.assertEqual(self._verify_variant(empty), 0)

    def test_tampered_branch_rejected(self):
        def bad_kr(entry):
            entry["guarded_branches"][0].update({"k": 999, "r": 888})
        def bad_f_display(entry):
            entry["guarded_branches"][0]["F_display"][0] = "FAKE"
        def bad_condition_display(entry):
            entry["guarded_branches"][0]["condition_display"] = "FAKE"
        def bad_checker(entry):
            entry["guarded_branches"][0]["checker"] = {"status": "verified"}
        def duplicate(entry):
            entry["guarded_branches"].append(
                copy.deepcopy(entry["guarded_branches"][0]))
        def bad_keys(entry):
            entry["branch_keys_covered"] = []
        for mutate in (bad_kr, bad_f_display, bad_condition_display,
                       bad_checker, duplicate, bad_keys):
            self.assertNotEqual(self._verify_variant(mutate), 0, mutate.__name__)


class TestBaseTruncationPropagation(unittest.TestCase):
    def _run_with_fake(self, fake):
        original = qguard_search.iter_candidates
        qguard_search.iter_candidates = fake
        try:
            return qguard_search.search_guarded(SPEC_2SQ, time_budget_s=5.0)
        finally:
            qguard_search.iter_candidates = original

    def test_total_cap_not_complete(self):
        def fake(problem, *, time_budget_s, enum_budget, stats,
                 max_per_branch_layer, max_total_candidates):
            stats.update({"status": "complete", "coverage": [],
                          "elapsed_s": 0.0})
            for _ in range(max_total_candidates):
                yield {"k": 2, "r": 1}
        result = self._run_with_fake(fake)
        self.assertTrue(result["stats"]["base_truncated"])
        self.assertEqual(result["stats"]["status"], "truncated")
        self.assertEqual(result["candidates"], [])

    def test_underlying_deadline_propagated(self):
        def fake(problem, *, time_budget_s, enum_budget, stats,
                 max_per_branch_layer, max_total_candidates):
            stats.update({"status": "deadline", "coverage": [],
                          "elapsed_s": 0.0})
            yield {"k": 2, "r": 1}
        result = self._run_with_fake(fake)
        self.assertTrue(result["stats"]["base_truncated"])
        self.assertEqual(result["stats"]["status"], "truncated")


class TestFeedbackScript(unittest.TestCase):
    def test_blind_spec_roundtrip(self):
        with tempfile.TemporaryDirectory() as td:
            spec_path = Path(td) / "spec.json"
            out_path = Path(td) / "feedback.json"
            spec_path.write_text(json.dumps(SPEC_3SQ), encoding="utf-8")
            rc = guarded_feedback.main(
                ["--spec", str(spec_path), "--out", str(out_path),
                 "--time-budget-s", "8", "--translation-limit", "400",
                 "--translation-bound", "2", "--bases-per-k", "2",
                 "--step-max", "50"])
            self.assertEqual(rc, 0)
            data = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(data["schema"], "guarded-feedback/1")
            comparison = data["feedback_comparison"]
            for mode in ("baseline", "extended_no_feedback",
                         "extended_feedback", "merged"):
                self.assertIn(mode, comparison["modes"])
                self.assertIn(mode, comparison["modular_coverage"])
            self.assertEqual(
                comparison["actual_single_step"]["status"], "skipped")
            self.assertEqual(
                guarded_feedback.verify_feedback_archive(str(out_path)), 0)
            # 拒绝覆盖
            self.assertEqual(guarded_feedback.main(
                ["--spec", str(spec_path), "--out", str(out_path)]), 2)
            self.assertEqual(guarded_feedback.verify_feedback_archive(
                str(spec_path)), 2)


if __name__ == "__main__":
    unittest.main()
