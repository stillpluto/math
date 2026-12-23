"""题单格式与候选状态分类。"""
import json
import tempfile
import unittest
from pathlib import Path

from benchmarks import cases


TINY = {"case_id": "t-div", "goal": "exists x: a+b=2*x",
        "given": ["2|a", "2|b"], "domain": "integer"}
TWO_SQUARES = {"case_id": "t-two-sq", "goal": "exists a: exists b: a^2+b^2=n",
               "given": [], "domain": "natural"}


class CaseTests(unittest.TestCase):
    def test_load_cases_list_dict_and_jsonl(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "list.json"
            p.write_text(json.dumps([TINY, {"goal": "x>=0", "given": "x>=0", "domain": "integer"},
                                     {"case_id": "bad"}, dict(TINY)]), encoding="utf-8")
            entries, sha = cases.load_cases(p)
            self.assertEqual(len(sha), 64)
            self.assertEqual(entries[0]["problem"]["given"], TINY["given"])
            self.assertEqual(entries[1]["problem"]["given"], ["x>=0"])  # 字符串归一为列表
            self.assertIsNone(entries[2]["problem"])
            self.assertEqual(entries[2]["invalid_reason"], "missing_goal")
            self.assertEqual(entries[3]["invalid_reason"], "duplicate_case_id")

            p2 = Path(td) / "wrapped.json"
            p2.write_text(json.dumps({"cases": [TWO_SQUARES]}), encoding="utf-8")
            entries2, _ = cases.load_cases(p2)
            self.assertEqual(entries2[0]["problem"]["domain"], "natural")

            p3 = Path(td) / "lines.jsonl"
            p3.write_text(json.dumps(TINY) + "\n" + json.dumps(TWO_SQUARES) + "\n", encoding="utf-8")
            entries3, _ = cases.load_cases(p3)
            self.assertEqual([e["case_id"] for e in entries3], ["t-div", "t-two-sq"])

    def test_classify_worker_result(self):
        self.assertEqual(cases.classify_worker_result({"status": "unknown", "stats": {"reason": "节点预算耗尽"}})[:2],
                         ("UNKNOWN", "节点预算耗尽"))
        self.assertEqual(cases.classify_worker_result({"status": "unknown", "stats": {"reason": "拒绝：坏输入"}})[0],
                         "REJECTED")
        self.assertEqual(cases.classify_worker_result({"status": "error", "error": "boom"})[:2],
                         ("ERROR", "boom"))
        self.assertEqual(cases.classify_worker_result({"status": "unknown", "certificate": {}, "stats": {}})[0],
                         "ERROR")
        self.assertEqual(cases.classify_worker_result({"status": "proved"})[:2],
                         ("VERIFY_FAILED", "claimed_but_no_certificate"))
        self.assertEqual(cases.classify_worker_result(None)[0], "ERROR")
        status, claimed, cert = cases.classify_worker_result(
            {"status": "disproved", "certificate": {"proof": {"kind": "counterexample"}}})
        self.assertEqual((status, claimed), ("CLAIMED", "disproved"))
        self.assertIsNotNone(cert)
