"""阶段14: lemma_squares 冷发现/迁移候选的真实重放与负例测试。"""
import time
import unittest
from fractions import Fraction

from descent.lemma_squares import discover, transfer
from descent.proofcheck import replay, verify
from descent.statement import mul_unchecked, show


def _deadline(seconds=10):
    return time.monotonic() + seconds


def _square(body):
    return mul_unchecked(body, body)


class LemmaSquaresMixin:
    def assert_replays(self, results):
        for poly, node in results:
            self.assertTrue(all(isinstance(c, Fraction) and c
                                for c in poly.values()))
            self.assertEqual(node["rule"], "sos")
            self.assertIsNone(node["multiplier"])
            self.assertEqual(len(node["squares"]), 1)
            square = node["squares"][0]
            self.assertEqual(square["weight"], "1")
            self.assertNotIn("remainder_poly", node)
            body = {k: Fraction(v) for k, v in square["poly"].items()}
            self.assertEqual(len(body), 2)
            self.assertEqual(_square(body), poly)
            domains = {v: "real" for term in poly for v in term}
            replay(node, poly, domains, [], ">=")

    def assert_first_verifies(self, results):
        self.assertTrue(results)
        poly, node = results[0]
        goal = show(poly) + ">=0"
        cert = {"goal": goal, "given": [], "domain": "real", "proof": node}
        verify(goal, cert, "", "real")


class DiscoverTests(LemmaSquaresMixin, unittest.TestCase):
    def test_negative_cross_exact_square(self):
        target = {"xx": Fraction(1), "xy": Fraction(-4), "yy": Fraction(4)}
        results = list(discover(target, ["xx", "yy"], ["xy"],
                                deadline=_deadline()))
        self.assertEqual(results[0][0], target)
        self.assertIn(target, [p for p, _n in results])
        self.assert_replays(results)
        self.assert_first_verifies(results)

    def test_shared_diagonal(self):
        first = _square({"a": Fraction(1), "b": Fraction(2)})
        second = _square({"a": Fraction(1), "c": Fraction(-3)})
        target = {}
        for poly in (first, second):
            for key, value in poly.items():
                target[key] = target.get(key, Fraction(0)) + value
        target = {k: v for k, v in target.items() if v}
        # 'a' 的对角项 aa 被两个平方共享 (系数 2), 不能靠对角比.
        self.assertEqual(target["aa"], Fraction(2))
        results = list(discover(target, ["aa", "bb", "cc"], ["ab", "ac"],
                                deadline=_deadline()))
        polys = [p for p, _n in results]
        self.assertIn(first, polys)
        self.assertIn(second, polys)
        top = {tuple(sorted(polys[0].items())), tuple(sorted(polys[1].items()))}
        want = {tuple(sorted(first.items())), tuple(sorted(second.items()))}
        self.assertEqual(top, want)
        self.assert_replays(results)

    def test_hidden_diagonal_and_hidden_cross(self):
        square = _square({"": Fraction(1), "x": Fraction(-3)})
        # 常数根 '' 即 1; 这里对角 'xx' 被消去成隐藏项, 只剩交叉项可见.
        hidden_diag = {"": Fraction(9), "x": Fraction(-6)}
        results = list(discover(hidden_diag, ["", "xx"], ["x"],
                                deadline=_deadline()))
        self.assertIn(square, [p for p, _n in results])
        self.assert_replays(results)

        plus = _square({"a": Fraction(1), "b": Fraction(2)})
        minus = _square({"a": Fraction(1), "b": Fraction(-2)})
        both = {}
        for poly in (plus, minus):
            for key, value in poly.items():
                both[key] = both.get(key, Fraction(0)) + value
        both = {k: v for k, v in both.items() if v}
        self.assertNotIn("ab", both)  # 交叉项隐藏, 只能靠对角比定 |r|.
        results = list(discover(both, ["aa", "bb"], ["ab"],
                                deadline=_deadline()))
        polys = [p for p, _n in results]
        self.assertIn(plus, polys)
        self.assertIn(minus, polys)
        self.assert_replays(results)

    def test_only_even_outer_roots(self):
        target = _square({"x": Fraction(1), "y": Fraction(2)})
        results = list(discover(target, ["xxy", "xx", "yy"], ["xy"],
                                deadline=_deadline()))
        self.assertEqual(results[0][0], target)
        for _poly, node in results:
            self.assertLessEqual(set(node["squares"][0]["poly"]), {"x", "y"})
        self.assert_replays(results)


class TransferTests(LemmaSquaresMixin, unittest.TestCase):
    def _ratios_in(self, results):
        ratios = set()
        for _poly, node in results:
            body = [Fraction(v) for v in node["squares"][0]["poly"].values()]
            ratios.add(abs(body[1] / body[0]))
            ratios.add(abs(body[0] / body[1]))
        return ratios

    def test_cross_variable_changed_degrees(self):
        cases = [
            ({"pp": Fraction(1), "qqq": Fraction(-3, 2)},
             ["pppp", "qqqqqq"], ["ppqqq"], Fraction(-3, 2)),
            ({"m": Fraction(1), "nn": Fraction(2)},
             ["mm", "nnnn"], ["mnn"], Fraction(2)),
        ]
        for body, outer, inner, ratio in cases:
            with self.subTest(body=body):
                expected = _square(body)
                found = list(discover(expected, outer, inner,
                                      deadline=_deadline()))
                self.assertIn(expected, [p for p, _n in found])
                moved = list(transfer(expected, outer, inner, [ratio],
                                      deadline=_deadline()))
                self.assertIn(expected, [p for p, _n in moved])
                self.assert_replays(found + moved)

    def test_transfer_uses_only_given_ratio_and_reciprocal(self):
        expected = _square({"x": Fraction(1), "y": Fraction(2)})
        outer, inner = ["xx", "yy"], ["xy"]
        results = list(transfer(expected, outer, inner, [Fraction(2)],
                                deadline=_deadline()))
        self.assertIn(expected, [p for p, _n in results])
        self.assertLessEqual(self._ratios_in(results),
                             {Fraction(2), Fraction(1, 2)})
        self.assert_replays(results)

        # 倒数同样可用: 只给 1/2 也能重组出正向平方 (及其比例变换).
        results = list(transfer(expected, outer, inner, [Fraction(1, 2)],
                                deadline=_deadline()))
        self.assertIn(expected, [p for p, _n in results])
        self.assert_replays(results)

    def test_transfer_ratio_mismatch_never_rediscovers(self):
        expected = _square({"x": Fraction(1), "y": Fraction(2)})
        outer, inner = ["xx", "yy"], ["xy"]
        # 冷发现能找到 2, 但迁移只给 3 时不得自行改用 2 或 1/2.
        self.assertIn(expected, [p for p, _n in discover(
            expected, outer, inner, deadline=_deadline())])
        results = list(transfer(expected, outer, inner, [Fraction(3)],
                                deadline=_deadline()))
        self.assertNotIn(expected, [p for p, _n in results])
        self.assertLessEqual(self._ratios_in(results),
                             {Fraction(3), Fraction(1, 3)})
        self.assertEqual(list(transfer(expected, outer, inner, [],
                                       deadline=_deadline())), [])
        self.assert_replays(results)


class BudgetTests(LemmaSquaresMixin, unittest.TestCase):
    def test_deadline_limit_dedup_determinism(self):
        target = _square({"x": Fraction(1), "y": Fraction(-2)})
        outer, inner = ["xx", "yy"], ["xy"]
        expired = time.monotonic() - 1
        self.assertEqual(list(discover(target, outer, inner,
                                       deadline=expired)), [])
        self.assertEqual(list(transfer(target, outer, inner, [Fraction(2)],
                                       deadline=expired)), [])
        self.assertEqual(list(discover(target, outer, inner,
                                       deadline=_deadline(), limit=0)), [])
        limited = list(discover(target, outer, inner,
                                deadline=_deadline(), limit=2))
        self.assertEqual(len(limited), 2)
        full = list(discover(target, outer, inner, deadline=_deadline()))
        dup = list(discover(target, ["xx", "xx", "yy", "yy"],
                            ["xy", "yx", "xy"], deadline=_deadline()))
        self.assertEqual(full, dup)
        self.assertEqual(full, list(discover(target, outer, inner,
                                             deadline=_deadline())))
        keys = [tuple(sorted(p.items())) for p, _n in full]
        self.assertEqual(len(keys), len(set(keys)))
        self.assert_replays(full + limited)
