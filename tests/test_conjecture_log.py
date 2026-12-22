"""未证猜想隔离存档的回归测试：真实 discover 输出往返、去重、拒收与路径隔离。"""
import copy
import hashlib
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

from descent import lemmas as lemmas_cli
from descent.conjecture import (challenge, challenge_implicit, challenge_sequence,
                                discover, discover_implicit, discover_sequence)
from descent.conjecture_log import DEFAULT_DB_PATH, ConjectureLog


def _poly_samples():
    return [((F(x),), F(x * x - 2 * x + 5)) for x in range(-4, 16)]


def _run_formal_cli(argv):
    """真实 descent.lemmas CLI 入口（--local-db），返回 (退出码, stdout, stderr)。"""
    out, err = io.StringIO(), io.StringIO()
    code = 0
    with patch.object(sys, 'argv', ['descent.lemmas'] + argv), \
            redirect_stdout(out), redirect_stderr(err):
        try:
            lemmas_cli.main()
        except SystemExit as exc:
            code = exc.code if isinstance(exc.code, int) else 1
    return code, out.getvalue(), err.getvalue()


class ConjectureLogTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # 真实发现输出作为夹具；各用例深拷贝后使用，互不污染。
        cls.poly_candidates = discover(_poly_samples())["candidates"]
        assert cls.poly_candidates, "poly 样例应发现候选"

    def _log(self, directory):
        return ConjectureLog(Path(directory) / "conjectures.sqlite3")

    def test_discover_candidates_round_trip(self):
        self.assertEqual({c["kind"] for c in self.poly_candidates}
                         & {"poly", "rational", "piecewise"},
                         {"poly", "rational", "piecewise"})
        with tempfile.TemporaryDirectory() as directory:
            log = self._log(directory)
            originals = copy.deepcopy(self.poly_candidates)
            ids = log.record_many("inline:poly_quad", copy.deepcopy(originals))
            self.assertEqual(len(set(ids)), len(originals))
            # 记录只是持久化，不应改动调用方传入的候选。
            self.assertEqual(originals, self.poly_candidates)

            restored = ConjectureLog(log.path).candidates("inline:poly_quad")
            self.assertEqual(restored, self.poly_candidates)
            oracle = lambda x: x[0] ** 2 - 2 * x[0] + 5
            points = [(F(x),) for x in range(20, 30)]
            ok, _bad = challenge(restored[0], oracle, points)
            self.assertTrue(ok)

    def test_discover_sequence_round_trip(self):
        values = [1, 1]
        while len(values) < 24:
            values.append(values[-1] + values[-2])
        found = discover_sequence(values)
        self.assertTrue(found["candidates"])
        extended = list(values)
        while len(extended) < 40:
            extended.append(extended[-1] + extended[-2])
        with tempfile.TemporaryDirectory() as directory:
            log = self._log(directory)
            log.record_many("inline:fibonacci", found["candidates"])
            restored = ConjectureLog(log.path).candidates("inline:fibonacci")
            self.assertEqual(restored, found["candidates"])
            self.assertTrue(any(c["kind"] == "recurrence" for c in restored))
            ok, _bad = challenge_sequence(restored[0], extended)
            self.assertTrue(ok)

    def test_discover_implicit_round_trip(self):
        points = [(F(x), F(y), F(x + 2 * y - 5, 3))
                  for x in range(-3, 5) for y in range(-2, 5)]
        found = discover_implicit(points)
        self.assertTrue(found["candidates"])
        oracle_points = [(F(x), F(y), F(x + 2 * y - 5, 3))
                         for x in range(5, 8) for y in range(5, 8)]
        with tempfile.TemporaryDirectory() as directory:
            log = self._log(directory)
            log.record_many("inline:plane", found["candidates"])
            restored = ConjectureLog(log.path).candidates("inline:plane")
            self.assertEqual(restored, found["candidates"])
            ok, _bad = challenge_implicit(restored[0], oracle_points)
            self.assertTrue(ok)

    def test_featured_candidate_round_trip(self):
        samples = [((F(x),), F(abs(x) + 1)) for x in range(-6, 16)]
        found = discover(samples, use_features=True)
        featured = [c for c in found["candidates"] if c["kind"] == "featured"]
        self.assertTrue(featured)
        with tempfile.TemporaryDirectory() as directory:
            log = self._log(directory)
            log.record("inline:abs", featured[0])
            restored = ConjectureLog(log.path).candidates("inline:abs")[0]
            self.assertEqual(
                [(name, cost) for name, _func, cost in restored["features"]],
                [(name, cost) for name, _func, cost in featured[0]["features"]])
            ok, _bad = challenge(restored, lambda x: abs(x[0]) + 1,
                                 [(F(x),) for x in range(-20, 21)])
            self.assertTrue(ok)

    def test_dedupe_by_source_and_candidate(self):
        candidate = copy.deepcopy(self.poly_candidates[0])
        with tempfile.TemporaryDirectory() as directory:
            log = self._log(directory)
            first = log.record("source:a", candidate)
            again = log.record("source:a", copy.deepcopy(candidate))
            self.assertEqual(first, again)
            self.assertEqual(len(log.records("source:a")), 1)
            other_source = log.record("source:b", copy.deepcopy(candidate))
            self.assertNotEqual(first, other_source)
            self.assertEqual(len(log.records()), 2)
            self.assertEqual([r["source"] for r in log.records()],
                             ["source:a", "source:b"])

    def test_rejects_non_conjectured(self):
        with tempfile.TemporaryDirectory() as directory:
            log = self._log(directory)
            proved = copy.deepcopy(self.poly_candidates[0])
            proved["status"] = "PROVED"
            with self.assertRaises(ValueError):
                log.record("source:a", proved)
            missing = copy.deepcopy(self.poly_candidates[0])
            del missing["status"]
            with self.assertRaises(ValueError):
                log.record("source:a", missing)
            with self.assertRaises(TypeError):
                log.record("source:a", ["not-a-candidate"])
            self.assertEqual(log.records(), [])
            self.assertFalse(log.path.exists())

    def test_formal_cli_database_mutual_rejection(self):
        # 用真实 --local-db CLI 在临时路径建正式库，再验双向互拒：
        # 猜想存档拒写正式库（原文件不变），正式库 CLI 拒开猜想库（原文件不变）。
        with tempfile.TemporaryDirectory() as directory:
            formal_db = Path(directory) / "experiment.db"
            code, out, err = _run_formal_cli(
                ['x^2>=0', '--seconds', '1', '--local-db', str(formal_db)])
            self.assertEqual(code, 0, err)
            self.assertEqual(json.loads(out)['status'], 'proved')
            self.assertTrue(formal_db.is_file())
            before = hashlib.sha256(formal_db.read_bytes()).hexdigest()

            candidate = copy.deepcopy(self.poly_candidates[0])
            log = ConjectureLog(formal_db)
            with self.assertRaises(ValueError):
                log.record("source:a", candidate)
            with self.assertRaises(ValueError):
                log.record_many("source:a", [candidate])
            with self.assertRaises(ValueError):
                log.records()
            self.assertEqual(hashlib.sha256(formal_db.read_bytes()).hexdigest(),
                             before)

            code, out, err = _run_formal_cli(['--stats', '--local-db',
                                              str(formal_db)])
            self.assertEqual(code, 0, err)
            self.assertEqual(json.loads(out)['searches']['total'], 1)

            own_db = Path(directory) / "conjectures.sqlite3"
            own = ConjectureLog(own_db)
            own.record("source:a", candidate)
            own_before = hashlib.sha256(own_db.read_bytes()).hexdigest()
            code, _out, _err = _run_formal_cli(['--stats', '--local-db',
                                                str(own_db)])
            self.assertNotEqual(code, 0)
            self.assertEqual(hashlib.sha256(own_db.read_bytes()).hexdigest(),
                             own_before)
            self.assertEqual(own.candidates("source:a"), [candidate])

    def test_path_isolation(self):
        self.assertEqual(DEFAULT_DB_PATH.name, "conjectures.sqlite3")
        self.assertEqual(DEFAULT_DB_PATH.parts[-4:-1],
                         (".local", "share", "descent"))
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaises(ValueError):
                ConjectureLog(Path(directory) / "lemmas.sqlite3")
            log = self._log(directory)
            log.record("source:a", copy.deepcopy(self.poly_candidates[0]))
            self.assertTrue(log.path.is_file())
            self.assertFalse((Path(directory) / "lemmas.sqlite3").exists())


if __name__ == "__main__":
    unittest.main()
