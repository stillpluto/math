"""diophantine_benchmark 冻结测量器回归：转写、旗标对称、拒覆盖、
证书绑定与 REJECTED/TIMEOUT/FAILED/UNKNOWN 分类。不跑真实搜索。"""
import copy
import hashlib
import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from benchmarks import diophantine_benchmark as db

PROB5 = next(p for p in db.PROBLEMS if p["id"] == 5)
PROB1 = next(p for p in db.PROBLEMS if p["id"] == 1)


def _pr(exit_code=0, stdout="已证明并核验。", timed_out=False):
    return {"exit_code": exit_code, "stdout": stdout, "stderr": "", "timed_out": timed_out,
            "elapsed_s": 0.1}


def _vr(exit_code=0, stdout="核验通过。命题成立。", timed_out=False):
    return {"exit_code": exit_code, "stdout": stdout, "stderr": "", "timed_out": timed_out,
            "elapsed_s": 0.1}


def _cinfo(prob=PROB1, kind="proved", goal=None, domain=None, given=None):
    data = {"goal": prob["goal"] if goal is None else goal,
            "domain": prob["domain"] if domain is None else domain,
            "given": "\n".join(prob["given"]) if given is None else given,
            "proof": {"kind": kind}}
    return {"exists": True, "binding_matches": not db.binding_reasons(data, prob),
            "binding_reasons": db.binding_reasons(data, prob),
            "conclusion": db.cert_kind_conclusion(data)[1],
            "certificate_kind": db.cert_kind_conclusion(data)[0]}


class TranscriptionTest(unittest.TestCase):
    def test_ids_and_q5_single_step_only(self):
        self.assertEqual([p["id"] for p in db.PROBLEMS], list(range(1, 11)))
        self.assertFalse(PROB5["formal_complete"])
        self.assertIn("单步", PROB5["note"])
        self.assertNotIn("提示", json.dumps(db.PROBLEMS, ensure_ascii=False))

    def test_commands_symmetric_and_no_qrep(self):
        for mode, flag in (("default", []), ("discover", ["--discover"])):
            prove = db.build_prove_cmd(PROB1, mode, Path("/x/q01.proof.json"))
            verify = db.build_verify_cmd(PROB1, mode, Path("/x/q01.proof.json"))
            self.assertEqual(prove[5:5 + len(flag)], flag)
            self.assertEqual(verify[5:5 + len(flag)], flag)
            self.assertNotIn("--experimental-qrep", prove + verify)
            self.assertIn(PROB1["goal"], prove)
            self.assertIn(PROB1["goal"], verify)
            self.assertIn(PROB1["domain"], prove)
            self.assertIn(PROB1["domain"], verify)
            for g in PROB1["given"]:
                self.assertIn(g, prove)
                self.assertIn(g, verify)


class ClassificationTest(unittest.TestCase):
    def test_proved_and_disproved(self):
        self.assertEqual(db.classify_result(PROB1, _pr(), _cinfo(), _vr())[0], "PROVED")
        self.assertEqual(
            db.classify_result(PROB1, _pr(stdout="已核验反例。"),
                               _cinfo(kind="counterexample"),
                               _vr(stdout="核验通过。反例成立。"))[0], "DISPROVED")

    def test_lean_verdict_requires_matching_certificate(self):
        for rule, verdict, text in [('sos', 'PROVED', '命题成立'),
                                    ('counterexample', 'DISPROVED', '反例成立')]:
            _, conclusion = db.cert_kind_conclusion({'proof': {'rule': rule}})
            info = dict(_cinfo(), conclusion=conclusion)
            message = f'{verdict}，Lean 4 核验通过。{text}。'
            status, _ = db.classify_result(PROB1, _pr(stdout=message), info, _vr(stdout=message))
            self.assertEqual(status, verdict)
            info['conclusion'] = 'disproved' if verdict == 'PROVED' else 'proved'
            status, _ = db.classify_result(PROB1, _pr(stdout=message), info, _vr(stdout=message))
            self.assertEqual(status, 'REJECTED')

    def test_unknown_not_success(self):
        cinfo = {"exists": False, "binding_matches": False, "conclusion": None}
        status, _ = db.classify_result(
            PROB1, _pr(exit_code=1, stdout="UNKNOWN，未能证明"), cinfo, None)
        self.assertEqual(status, "UNKNOWN")

    def test_rejected_variants(self):
        # 绑定不符：证书 goal 与原题不同
        self.assertEqual(db.classify_result(
            PROB1, _pr(), _cinfo(goal="x!=y"), _vr())[0], "REJECTED")
        # 独立 verify 拒绝
        self.assertEqual(db.classify_result(
            PROB1, _pr(), _cinfo(), _vr(exit_code=2, stdout=""))[0], "REJECTED")
        # 结论不符：证书 proved 但 verify 说反例成立
        self.assertEqual(db.classify_result(
            PROB1, _pr(), _cinfo(), _vr(stdout="核验通过。反例成立。"))[0], "REJECTED")
        # given 归一化：列表与换行字符串等价
        self.assertEqual(db.normalize_given(["a!=0 ∨ b!=0"]),
                         db.normalize_given("a!=0 ∨ b!=0"))

    def test_timeout_and_failed_separate(self):
        cinfo = _cinfo()
        self.assertEqual(db.classify_result(
            PROB1, _pr(timed_out=True), cinfo, None)[0], "TIMEOUT")
        self.assertEqual(db.classify_result(
            PROB1, _pr(), cinfo, _vr(timed_out=True))[0], "TIMEOUT")
        missing = {"exists": False, "binding_matches": False, "conclusion": None}
        self.assertEqual(db.classify_result(
            PROB1, _pr(exit_code=0), missing, None)[0], "FAILED")
        self.assertEqual(db.classify_result(
            PROB1, _pr(exit_code=2, stdout="无法识别公式"), missing, None)[1],
            "prove_exit2_parse_or_unsupported")


class BenchHashTest(unittest.TestCase):
    def test_expected_matches_repo_bank(self):
        repo = Path(db.__file__).resolve().parent.parent
        actual = hashlib.sha256(
            (repo / "benchmarks" / "diophantine.json").read_bytes()).hexdigest()
        self.assertEqual(actual, db.EXPECTED_BENCH_SHA256)

    def test_statement_drift_refused_before_measurement(self):
        repo_src = Path(db.__file__).resolve().parent.parent
        bench = copy.deepcopy(json.loads(
            (repo_src / "benchmarks" / "diophantine.json").read_text(encoding="utf-8")))
        bench[0]["statement"] += "（漂移）"  # 题号不变，仅题面漂移
        with tempfile.TemporaryDirectory() as td:
            fake = Path(td) / "repo"
            (fake / "descent").mkdir(parents=True)
            (fake / "benchmarks").mkdir()
            (fake / "benchmarks" / "diophantine.json").write_text(
                json.dumps(bench, ensure_ascii=False), encoding="utf-8")
            out = Path(td) / "out"
            calls = []
            with mock.patch.object(db, "run_cmd",
                                   side_effect=lambda *a, **k: calls.append(a)):
                rc = db.main(["--repo", str(fake), "--out", str(out)])
            self.assertEqual(rc, 2)
            self.assertEqual(calls, [])  # 测量前报错，未调用任何搜索/核验子进程
            self.assertFalse(out.exists())  # 未创建输出


class QrepFalseTest(unittest.TestCase):
    def _qr(self, ok=True, timed_out=False, exit_code=0):
        return {"exit_code": exit_code, "timed_out": timed_out,
                "stdout": json.dumps({"ok": ok}), "stderr": "", "elapsed_s": 0.1}

    def test_quantified_shape_detection(self):
        good = {"goal": "x!=y", "given": "", "domain": "integer",
                "proof": {"kind": "proved", "tree": {}}}
        self.assertTrue(db.is_quantified_cert_data(good))
        old = {"goal": "x!=y", "given": [], "domain": "integer",
               "method": "RESIDUE", "schema": "elementary/1"}
        self.assertFalse(db.is_quantified_cert_data(old))
        extra = dict(good, method="X")
        self.assertFalse(db.is_quantified_cert_data(extra))

    def test_worker_is_qrep_false_and_ok_parsing(self):
        cmd = db.build_qrep_false_cmd()
        self.assertEqual(cmd[:3], ["python3", "-B", "-c"])
        self.assertIn("qrep=False", cmd[3])
        self.assertTrue(db.qrep_false_ok(self._qr(ok=True)))
        self.assertFalse(db.qrep_false_ok(self._qr(ok=False)))
        self.assertFalse(db.qrep_false_ok(self._qr(exit_code=1)))
        self.assertFalse(db.qrep_false_ok(None))

    def test_classify_qrep_false_gate(self):
        self.assertEqual(db.classify_result(
            PROB1, _pr(), _cinfo(), _vr(), self._qr(ok=True))[0], "PROVED")
        self.assertEqual(db.classify_result(
            PROB1, _pr(), _cinfo(), _vr(), self._qr(ok=False)),
            ("REJECTED", "qrep_false_rejected"))
        self.assertEqual(db.classify_result(
            PROB1, _pr(), _cinfo(), _vr(), self._qr(timed_out=True))[0], "TIMEOUT")


class OutRefusalTest(unittest.TestCase):
    def test_nonempty_out_refused_without_writes(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "out"
            out.mkdir()
            sentinel = out / "keep.txt"
            sentinel.write_text("keep", encoding="utf-8")
            repo = Path(db.__file__).resolve().parent.parent
            rc = db.main(["--repo", str(repo), "--out", str(out)])
            self.assertEqual(rc, 2)
            self.assertEqual(sentinel.read_text(encoding="utf-8"), "keep")
            self.assertFalse((out / "summary.json").exists())


if __name__ == "__main__":
    unittest.main()
