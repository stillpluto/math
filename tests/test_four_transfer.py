"""four_transfer 测量器验收：公开小题正例 + 伪造证书负例 + 边界区分。

不读取任何盲题内容；搜索一律经目标树的正式入口子进程。
"""
import copy
import json
import tempfile
import unittest
from pathlib import Path

from benchmarks import four_transfer as ft

REPO = Path(__file__).resolve().parent.parent

# 公开开发小题（witness_benchmark 迁移组口径）：2|a, 2|b => exists x: a+b=2x
TINY = {"case_id": "t-div", "goal": "exists x: a+b=2*x",
        "given": ["2|a", "2|b"], "domain": "integer"}
TWO_SQUARES = {"case_id": "t-two-sq", "goal": "exists a: exists b: a^2+b^2=n",
               "given": [], "domain": "natural"}


def normal_problem(case):
    return ft.normalise_case(dict(case), 0)


class PayloadAndLoadingTests(unittest.TestCase):
    def test_payload_only_goal_given_domain(self):
        case = dict(TINY, expected="true", name="伪装答案", answer="proved", id=99)
        problem = normal_problem(case)
        payload = ft.search_payload(problem)
        self.assertEqual(set(payload), {"goal", "given", "domain"})
        self.assertEqual(payload["goal"], TINY["goal"])
        self.assertEqual(payload["given"], TINY["given"])
        self.assertEqual(payload["domain"], "integer")
        self.assertNotIn("expected", json.dumps(payload))

    def test_load_cases_list_dict_and_jsonl(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "list.json"
            p.write_text(json.dumps([TINY, {"goal": "x>=0", "given": "x>=0", "domain": "integer"},
                                     {"case_id": "bad"}, dict(TINY)]), encoding="utf-8")
            entries, sha = ft.load_cases(p)
            self.assertEqual(len(sha), 64)
            self.assertEqual(entries[0]["problem"]["given"], TINY["given"])
            self.assertEqual(entries[1]["problem"]["given"], ["x>=0"])  # 字符串归一为列表
            self.assertIsNone(entries[2]["problem"])
            self.assertEqual(entries[2]["invalid_reason"], "missing_goal")
            self.assertEqual(entries[3]["invalid_reason"], "duplicate_case_id")

            p2 = Path(td) / "wrapped.json"
            p2.write_text(json.dumps({"cases": [TWO_SQUARES]}), encoding="utf-8")
            entries2, _ = ft.load_cases(p2)
            self.assertEqual(entries2[0]["problem"]["domain"], "natural")

            p3 = Path(td) / "lines.jsonl"
            p3.write_text(json.dumps(TINY) + "\n" + json.dumps(TWO_SQUARES) + "\n", encoding="utf-8")
            entries3, _ = ft.load_cases(p3)
            self.assertEqual([e["case_id"] for e in entries3], ["t-div", "t-two-sq"])

    def test_invalid_entry_never_searches(self):
        with tempfile.TemporaryDirectory() as td:
            record = ft.measure_entry(
                {"case_id": "bad", "problem": None, "invalid_reason": "missing_goal"},
                REPO, Path(td))
            self.assertEqual(record["status"], "INVALID_CASE")
            self.assertIsNone(record["elapsed_s"])


class PureClassificationTests(unittest.TestCase):
    def test_classify_worker_result(self):
        self.assertEqual(ft.classify_worker_result({"status": "unknown", "stats": {"reason": "节点预算耗尽"}})[:2],
                         ("UNKNOWN", "节点预算耗尽"))
        self.assertEqual(ft.classify_worker_result({"status": "unknown", "stats": {"reason": "拒绝：坏输入"}})[0],
                         "REJECTED")
        self.assertEqual(ft.classify_worker_result({"status": "error", "error": "boom"})[:2],
                         ("ERROR", "boom"))
        self.assertEqual(ft.classify_worker_result({"status": "unknown", "certificate": {}, "stats": {}})[0],
                         "ERROR")
        self.assertEqual(ft.classify_worker_result({"status": "proved"})[:2],
                         ("VERIFY_FAILED", "claimed_but_no_certificate"))
        self.assertEqual(ft.classify_worker_result(None)[0], "ERROR")
        status, claimed, cert = ft.classify_worker_result(
            {"status": "disproved", "certificate": {"proof": {"kind": "counterexample"}}})
        self.assertEqual((status, claimed), ("CLAIMED", "disproved"))
        self.assertIsNotNone(cert)

    def test_preregistration_constants(self):
        self.assertEqual(ft.PROCESS_TIMEOUT_S, 90.0)
        self.assertEqual(ft.SEALED_INPUT_SHA256,
                         "611b7cf427ce7762a16ca7affb74d74b791045c54882b64baa176ec7512deab8")
        self.assertEqual(ft.LOCAL_TIME_BUDGET_S, 10.0)

    def test_diff_records(self):
        base = [{"case_id": "a", "status": "UNKNOWN", "elapsed_s": 1.0},
                {"case_id": "b", "status": "PROVED", "elapsed_s": 2.0}]
        fin = [{"case_id": "a", "status": "PROVED", "elapsed_s": 3.0},
               {"case_id": "b", "status": "PROVED", "elapsed_s": 2.5}]
        rows = {r["case_id"]: r for r in ft.diff_records(base, fin)}
        self.assertTrue(rows["a"]["changed"])
        self.assertFalse(rows["b"]["changed"])
        self.assertEqual(rows["a"]["final_elapsed_s"], 3.0)

    def test_timeout_helper(self):
        import sys
        res = ft.run_process([sys.executable, "-c", "import time; time.sleep(5)"],
                             cwd=REPO, worktree=REPO, timeout_s=0.3)
        self.assertTrue(res["timed_out"])


class RealCertTests(unittest.TestCase):
    """真实小题：搜索子进程取证，伪造证书走独立核验子进程应被拒。"""

    @classmethod
    def setUpClass(cls):
        cls.problem = normal_problem(TINY)
        cls._td = tempfile.TemporaryDirectory()
        cls.certs = Path(cls._td.name)
        cls.measured = ft.measure_search(cls.problem, REPO, cls.certs)
        cls.cert_path = cls.certs / "t-div.proof.json"

    @classmethod
    def tearDownClass(cls):
        cls._td.cleanup()

    def test_real_case_proved_and_replayed(self):
        self.assertEqual(self.measured["status"], "PROVED", self.measured)
        cert = json.loads(self.cert_path.read_text(encoding="utf-8"))
        self.assertIsNone(ft.binding_error(self.problem, cert, "proved"))
        self.assertEqual(self.measured["certificate"]["sha256"],
                         ft.hashlib.sha256(self.cert_path.read_bytes()).hexdigest())

    def test_forged_goal_binding_rejected(self):
        cert = json.loads(self.cert_path.read_text(encoding="utf-8"))
        forged = copy.deepcopy(cert)
        forged["goal"] = "exists x: a+b=2*x+1"  # 篡改原题绑定
        status, sub, _ = ft.verify_certificate(
            self.problem, forged, "proved", REPO, self.certs / "forged1.json")
        self.assertEqual((status, sub), ("VERIFY_FAILED", "certificate_case_mismatch"))

    def test_forged_tree_rejected_by_independent_verify(self):
        cert = json.loads(self.cert_path.read_text(encoding="utf-8"))
        forged = copy.deepcopy(cert)
        forged["proof"]["tree"] = {"rule": "bogus_rule"}  # 伪造证明树
        status, sub, seg = ft.verify_certificate(
            self.problem, forged, "proved", REPO, self.certs / "forged2.json")
        self.assertEqual(status, "VERIFY_FAILED")
        self.assertTrue(sub.startswith("verify_exit_"), seg)

    def test_claimed_kind_mismatch_rejected(self):
        cert = json.loads(self.cert_path.read_text(encoding="utf-8"))
        status, sub, _ = ft.verify_certificate(
            self.problem, cert, "disproved", REPO, self.certs / "forged3.json")
        self.assertEqual(status, "VERIFY_FAILED")
        self.assertTrue(sub.startswith("claimed_kind_mismatch"))

    def test_worker_runs_from_foreign_cwd(self):
        """基线树不含本文件时也能运行：模块按路径加载、descent 只从目标树导入。"""
        with tempfile.TemporaryDirectory() as td:
            payload = json.dumps(ft.search_payload(self.problem)) + "\n"
            res = ft.run_process(
                [ft.sys.executable, "-B", str(ft.THIS_FILE), "--search-worker"],
                cwd=td, worktree=REPO, input_text=payload)
            self.assertEqual(res["exit_code"], 0, res["stderr"])
            result = ft._last_json_line(res["stdout"])
            self.assertEqual(result["status"], "proved")

    def test_local_transform_separate_scope(self):
        record = ft.run_local_transform(normal_problem(TWO_SQUARES), REPO,
                                        local_time_budget_s=3.0)
        self.assertEqual(record["scope"], "local_guarded_lift_only")
        self.assertTrue(record["not_whole_problem"])
        self.assertIn(record["status"], ("local_verified", "local_unknown"))
        self.assertNotIn(record["status"], ("PROVED", "DISPROVED"))


if __name__ == "__main__":
    unittest.main()
