import random
import time
import unittest
from fractions import Fraction

from descent.lemma_cone import solve_cone


def _now(seconds=10):
    return time.monotonic() + seconds


class LemmaConeTests(unittest.TestCase):
    def assert_solution(self, target, generators, **kwargs):
        kwargs.setdefault('deadline', _now())
        result = solve_cone(target, generators, **kwargs)
        self.assertIsNotNone(result)
        self.assertEqual(len(result), len(generators))
        for weight in result:
            self.assertIsInstance(weight, Fraction)
            self.assertGreaterEqual(weight, 0)
        total = {}
        for weight, poly in zip(result, generators):
            for key, value in poly.items():
                total[key] = total.get(key, Fraction(0)) + weight * Fraction(value)
        self.assertEqual({k: v for k, v in total.items() if v},
                         {k: Fraction(v) for k, v in target.items() if v})
        return result

    def test_simple_positive_combination(self):
        target = {'x': 1, 'y': 1}
        generators = [{'x': 1}, {'y': 1}, {'x': 1, 'y': 1}]
        self.assert_solution(target, generators)

    def test_unique_fractional_solution(self):
        target = {'x': 1, 'y': 1}
        generators = [{'x': 2, 'y': 1}, {'x': 1, 'y': 2}]
        result = self.assert_solution(target, generators)
        self.assertEqual(result, [Fraction(1, 3), Fraction(1, 3)])

    def test_fraction_coefficients(self):
        target = {'x': Fraction(1, 2), 'y': Fraction(1, 3), '': Fraction(5, 6)}
        generators = [{'x': Fraction(1, 2)}, {'y': Fraction(1, 3)},
                      {'': Fraction(5, 6), 'x': 0, 'y': 0}]
        self.assertEqual(self.assert_solution(target, generators),
                         [Fraction(1), Fraction(1), Fraction(1)])

    def test_constant_term(self):
        target = {'': 3, 'x': 1}
        generators = [{'': 1}, {'x': 1, '': 1}]
        self.assertEqual(self.assert_solution(target, generators),
                         [Fraction(2), Fraction(1)])

    def test_negative_coefficients_and_target(self):
        target = {'x': -3, '': 2}
        generators = [{'x': -1, '': 1}, {'x': 1, '': -1}, {'x': -1}, {'': 1}]
        self.assert_solution(target, generators)
        self.assert_solution({'x': -1}, [{'x': -1}, {'x': 1}])

    def test_zero_target_and_empty_generators(self):
        self.assertEqual(solve_cone({}, [{'x': 1}, {}], deadline=_now()),
                         [Fraction(0), Fraction(0)])
        self.assertEqual(solve_cone({'x': 0, '': 0}, [], deadline=_now()), [])
        self.assertIsNone(solve_cone({'x': 1}, [], deadline=_now()))

    def test_zero_generators_are_never_used(self):
        generators = [{}, {'x': 0, 'y': 0}, {'x': 1}]
        self.assertEqual(self.assert_solution({'x': 2}, generators),
                         [Fraction(0), Fraction(0), Fraction(2)])

    def test_no_solution(self):
        self.assertIsNone(solve_cone({'x': 1}, [{'x': -1}], deadline=_now()))
        self.assertIsNone(solve_cone({'y': 1}, [{'x': 1}], deadline=_now()))
        self.assertIsNone(solve_cone({'x': -1, 'y': 1},
                                     [{'x': 1}, {'y': -1}], deadline=_now()))
        self.assertIsNone(solve_cone({'x': 1, 'y': 1},
                                     [{'x': 1, 'y': 2}], deadline=_now()))
        self.assert_solution({'x': 1, 'y': 1}, [{'x': 1, 'y': 1}, {'x': 2, 'y': 1}])

    def test_degenerate_and_redundant_rows(self):
        # w 只在生成元中出现、目标右端为 0，且两行成比例冗余。
        target = {'x': 1, 'y': 2, 'z': 1}
        generators = [{'x': 1, 'y': 2}, {'z': 1}, {'w': 1},
                      {'x': 1, 'y': 2, 'w': 1}, {'w': -1}]
        self.assert_solution(target, generators)
        # 重复列与成比例行。
        self.assert_solution({'x': 2, 'y': 2},
                             [{'x': 1, 'y': 1}, {'x': 2, 'y': 2}, {'x': 1, 'y': 1}])
        # 退化零右端行与正负同行生成元。
        self.assert_solution({'x': 1}, [{'x': 1, 'y': 1}, {'y': -1}, {'x': 2, 'y': 1}])

    def test_pivot_budget(self):
        target = {'x': 1}
        generators = [{'x': 1}]
        self.assertIsNone(solve_cone(target, generators, deadline=_now(),
                                     max_pivots=0))
        self.assertEqual(self.assert_solution(target, generators, max_pivots=1),
                         [Fraction(1)])

    def test_expired_deadline_returns_none(self):
        expired = time.monotonic() - 1
        self.assertIsNone(solve_cone({'x': 1}, [{'x': 1}], deadline=expired))
        self.assertIsNone(solve_cone({}, [], deadline=expired))

    def test_inputs_are_not_mutated(self):
        target = {'x': Fraction(1)}
        generators = [{'x': Fraction(2)}, {'x': Fraction(1), 'y': Fraction(0)}]
        snapshot_t = dict(target)
        snapshot_g = [dict(g) for g in generators]
        self.assert_solution(target, generators)
        self.assertEqual(target, snapshot_t)
        self.assertEqual(generators, snapshot_g)

    def test_large_sparse_30_terms_150_generators(self):
        rng = random.Random(20261222)
        terms = [f'm{i}' for i in range(30)]
        generators = [{term: 1} for term in terms]
        for _ in range(120):
            poly = {}
            for term in rng.sample(terms, 3):
                coef = rng.choice([-2, -1, 1, 2, 3])
                poly[term] = coef
            generators.append(poly)
        weights = [Fraction(0)] * 150
        for j in range(30, 60):
            weights[j] = Fraction(rng.randint(0, 3), rng.choice([1, 2, 3]))
        weights[0] = Fraction(1, 2)
        target = {}
        for weight, poly in zip(weights, generators):
            if weight:
                for key, value in poly.items():
                    target[key] = target.get(key, Fraction(0)) + weight * value
        target = {k: v for k, v in target.items() if v}
        self.assert_solution(target, generators, max_pivots=10000)


if __name__ == '__main__':
    unittest.main()
