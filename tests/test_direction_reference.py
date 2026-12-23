"""direction_reference 单元/集成测试（临时文件只用系统临时目录）。

集成样例为通用小题：普通证明、量化证明、普通反例，全部经真实搜索 +
独立核验子进程；篡改用例取真实量化证书改树、以及构造不成立的反例
证书，均须被独立核验拒绝。不跑任何未分配题单。
"""
import copy
import json
import tempfile
import unittest
from pathlib import Path

from benchmarks import direction_reference as ref

REPO = Path(__file__).resolve().parent.parent


def _problem(goal, given, domain):
    return {"case_id": "t", "goal": goal, "given": list(given), "domain": domain}


class ClassifyTests(unittest.TestCase):
    def test_plain_unknown(self):
        status, _sub, cert, claimed = ref.classify_worker_result(
            {"status": "unknown", "certificate": None, "stats": {"reason": ""}})
        self.assertEqual(status, "UNKNOWN")
        self.assertIsNone(cert)
        self.assertIsNone(claimed)

    def test_program_rejection_is_separate_lane(self):
        status, sub, _c, _cl = ref.classify_worker_result(
            {"status": "unknown", "certificate": None,
             "stats": {"reason": "拒绝：参数错误"}})
        self.assertEqual(status, "REJECTED")
        self.assertIn("拒绝", sub)

    def test_dependency_error_is_error_lane(self):
        status, sub, _c, _cl = ref.classify_worker_result(
            {"status": "error", "error": "ModuleNotFoundError: descent.unified"})
        self.assertEqual(status, "ERROR")
        self.assertTrue(sub.startswith("dependency_error:"))

    def test_worker_exception_is_error_not_unknown(self):
        status, sub, _c, _cl = ref.classify_worker_result(
            {"status": "error", "error": "ValueError: boom"})
        self.assertEqual(status, "ERROR")
        self.assertTrue(sub.startswith("worker_error:"))

    def test_unknown_with_certificate_is_protocol_error(self):
        status, _s, _c, _cl = ref.classify_worker_result(
            {"status": "unknown", "certificate": {"goal": "x>=0"}, "stats": {}})
        self.assertEqual(status, "ERROR")

    def test_claimed_without_certificate(self):
        status, sub, _c, claimed = ref.classify_worker_result(
            {"status": "proved", "certificate": None, "stats": {}})
        self.assertEqual(status, "VERIFY_FAILED")
        self.assertEqual(sub, "claimed_but_no_certificate")
        self.assertEqual(claimed, "proved")

    def test_qrep_attempted_refused(self):
        status, sub, _c, _cl = ref.classify_worker_result(
            {"status": "proved", "certificate": {"proof": {}},
             "stats": {"qrep": {"attempted": True}}})
        self.assertEqual(status, "ERROR")
        self.assertEqual(sub, "qrep_attempted")

    def test_bad_output(self):
        self.assertEqual(ref.classify_worker_result(None)[0], "ERROR")
        self.assertEqual(ref.classify_worker_result({"nope": 1})[0], "ERROR")


class ShapeBindingTests(unittest.TestCase):
    def test_ordinary_shapes(self):
        self.assertEqual(ref.cert_shape({"proof": {"rule": "sos"}}),
                         ("ordinary_proved", "proved"))
        self.assertEqual(ref.cert_shape({"proof": {"rule": "counterexample"}}),
                         ("ordinary_counterexample", "disproved"))

    def test_kind_shapes(self):
        self.assertEqual(ref.cert_shape({"proof": {"kind": "proved"}}),
                         ("kind_proved", "proved"))
        self.assertEqual(ref.cert_shape({"proof": {"kind": "counterexample"}}),
                         ("kind_counterexample", "disproved"))
        self.assertEqual(ref.cert_shape({"proof": {"kind": "roots"}}),
                         ("kind_roots", "proved"))
        self.assertEqual(ref.cert_shape({"proof": {"kind": "bogus"}}), (None, None))
        self.assertEqual(ref.cert_shape({"proof": {}}), (None, None))

    def test_needs_qcheck_only_for_kind_shape(self):
        self.assertTrue(ref.cert_needs_qcheck({"proof": {"kind": "proved"}}))
        self.assertTrue(ref.cert_needs_qcheck({"proof": {"kind": "roots"}}))
        self.assertFalse(ref.cert_needs_qcheck({"proof": {"rule": "sos"}}))
        self.assertFalse(ref.cert_needs_qcheck({"proof": {"rule": "counterexample"}}))

    def test_binding_list_given_and_exact_goal(self):
        problem = _problem("a+c=b+c", ["a=b", "c>=0"], "integer")
        cert = {"goal": "a+c=b+c", "given": ["a=b", "c>=0"], "domain": "integer",
                "proof": {"rule": "given_combination"}}
        self.assertIsNone(ref.binding_error(problem, cert, "proved"))

    def test_binding_rejects_tampered_goal_domain_given(self):
        problem = _problem("a+c=b+c", ["a=b", "c>=0"], "integer")
        base = {"goal": "a+c=b+c", "given": "a=b\nc>=0", "domain": "integer",
                "proof": {"rule": "given_combination"}}
        for field, value in (("goal", "a+c=b"), ("domain", "real"),
                             ("given", "a=b")):
            cert = copy.deepcopy(base)
            cert[field] = value
            self.assertEqual(ref.binding_error(problem, cert, "proved"),
                             "certificate_case_mismatch", field)

    def test_binding_rejects_claimed_shape_mismatch(self):
        problem = _problem("x>=0", [], "integer")
        cert = {"goal": "x>=0", "given": "", "domain": "integer",
                "proof": {"kind": "counterexample", "env": {"x": "-1"}}}
        self.assertIsNotNone(ref.binding_error(problem, cert, "proved"))
        self.assertIsNone(ref.binding_error(problem, cert, "disproved"))
        ordinary = {"goal": "x>=0", "given": [], "domain": "integer",
                    "proof": {"rule": "counterexample", "values": {"x": "-1"}}}
        self.assertIsNone(ref.binding_error(problem, ordinary, "disproved"))


class OvertimeTests(unittest.TestCase):
    def test_overtime_wall_and_stats(self):
        self.assertTrue(ref._is_overtime(7.5, None))
        self.assertTrue(ref._is_overtime(0.1, 5.5))
        self.assertFalse(ref._is_overtime(6.0, 5.1))
        self.assertFalse(ref._is_overtime(0.1, None))


class IntegrationTests(unittest.TestCase):
    """真实统一入口 + 独立核验子进程（样例小而快）。"""

    def _run_cases(self, td):
        cases = [
            {"case_id": "t-ordinary", "goal": "a+c=b+c",
             "given": ["a=b", "c>=0"], "domain": "integer"},
            {"case_id": "t-quantified", "goal": "exists y: y=x+1",
             "given": [], "domain": "integer"},
            {"case_id": "t-counter", "goal": "x>=0",
             "given": [], "domain": "integer"},
        ]
        cases_path = Path(td) / "cases.json"
        cases_path.write_text(json.dumps(cases), encoding="utf-8")
        out = Path(td) / "out"
        code = ref.main(["--cases", str(cases_path), "--out", str(out),
                         "--worktree", str(REPO)])
        summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
        return code, out, summary

    def test_end_to_end_ordinary_quantified_counterexample(self):
        with tempfile.TemporaryDirectory() as td:
            code, out, summary = self._run_cases(td)
            self.assertEqual(code, 0, summary["problems"])
            by_id = {r["case_id"]: r for r in summary["records"]}
            self.assertEqual(by_id["t-ordinary"]["status"], "PROOF_CANDIDATE")
            self.assertEqual(by_id["t-quantified"]["status"], "PROOF_CANDIDATE")
            self.assertEqual(by_id["t-counter"]["status"], "COUNTEREXAMPLE_CANDIDATE")
            # 普通证书只走 proofcheck；量化（kind 形）两核验都走且都通过。
            self.assertEqual(by_id["t-ordinary"]["checkers"],
                             {"proofcheck": "verified", "qcheck": "not_required"})
            self.assertEqual(by_id["t-quantified"]["checkers"],
                             {"proofcheck": "verified", "qcheck": "verified"})
            self.assertEqual(by_id["t-counter"]["checkers"].get("qcheck"),
                             "not_required")
            for rec in by_id.values():
                cert_rel = rec["certificate"]["path"]
                cert_file = out / cert_rel
                self.assertTrue(cert_file.is_file(), cert_rel)
                self.assertEqual(rec["certificate"]["sha256"],
                                 ref._file_sha256(cert_file))
                self.assertTrue(rec["imports"])
                self.assertTrue(all(
                    ref._origin_ok(p, str(REPO)) for p in rec["imports"].values()))
            self.assertEqual(summary["target"]["descent_snapshot"]
                             ["combined_sha256"],
                             ref.descent_snapshot(REPO)["combined_sha256"])
            self.assertEqual(summary["target"]["head"],
                             summary["target"]["head"])  # head 非空由集成 pt 跑出
            self.assertTrue(summary["target"]["head"])

    def test_tampered_quantified_cert_rejected_by_independent_verify(self):
        with tempfile.TemporaryDirectory() as td:
            _code, out, summary = self._run_cases(td)
            by_id = {r["case_id"]: r for r in summary["records"]}
            cert = json.loads(
                (out / by_id["t-quantified"]["certificate"]["path"])
                .read_text(encoding="utf-8"))
            tampered = copy.deepcopy(cert)
            tampered["proof"]["tree"] = {}
            problem = _problem("exists y: y=x+1", [], "integer")
            status, sub, seg = ref.verify_certificate(
                problem, tampered, "proved", REPO, Path(td) / "tampered.json")
            self.assertEqual(status, "VERIFY_FAILED", sub)
            self.assertTrue(sub.startswith("verify_rejected:"), sub)
            self.assertEqual(seg["checkers"]["proofcheck"], "rejected")
            self.assertIn("verify", seg)  # 确实进了独立核验子进程

    def test_false_counterexample_cert_rejected_by_proofcheck(self):
        with tempfile.TemporaryDirectory() as td:
            problem = _problem("x>=0", [], "integer")
            cert = {"goal": "x>=0", "given": "", "domain": "integer",
                    "proof": {"rule": "counterexample", "values": {"x": "1"}}}
            status, sub, seg = ref.verify_certificate(
                problem, cert, "disproved", REPO, Path(td) / "fake.json")
            self.assertEqual(status, "VERIFY_FAILED", sub)
            self.assertTrue(sub.startswith("verify_rejected:"), sub)
            self.assertEqual(seg["checkers"]["proofcheck"], "rejected")

    def test_tampered_binding_rejected_without_counting(self):
        with tempfile.TemporaryDirectory() as td:
            problem = _problem("x>=0", [], "integer")
            cert = {"goal": "x>0", "given": "", "domain": "integer",
                    "proof": {"rule": "counterexample", "values": {"x": "-1"}}}
            status, sub, _seg = ref.verify_certificate(
                problem, cert, "disproved", REPO, Path(td) / "bind.json")
            self.assertEqual(status, "VERIFY_FAILED")
            self.assertEqual(sub, "certificate_case_mismatch")

    def test_input_sha_mismatch_runs_no_search(self):
        with tempfile.TemporaryDirectory() as td:
            cases_path = Path(td) / "cases.json"
            cases_path.write_text("[]", encoding="utf-8")
            out = Path(td) / "out"
            code = ref.main(["--cases", str(cases_path), "--out", str(out),
                             "--worktree", str(REPO),
                             "--expect-input-sha256", "0" * 64])
            self.assertEqual(code, 2)
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["records"], [])
            self.assertEqual(summary["problems"][0]["status"], "INPUT_SHA_MISMATCH")

    def test_nonempty_out_refused_and_preserved(self):
        with tempfile.TemporaryDirectory() as td:
            cases_path = Path(td) / "cases.json"
            cases_path.write_text("[]", encoding="utf-8")
            out = Path(td) / "out"
            out.mkdir()
            keep = out / "keep.txt"
            keep.write_text("keep", encoding="utf-8")
            code = ref.main(["--cases", str(cases_path), "--out", str(out),
                             "--worktree", str(REPO)])
            self.assertEqual(code, 2)
            self.assertEqual(keep.read_text(encoding="utf-8"), "keep")
            self.assertFalse((out / "summary.json").exists())


if __name__ == "__main__":
    unittest.main()
