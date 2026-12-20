import unittest
from fractions import Fraction

from descent.coefficients import solve


class CoefficientTests(unittest.TestCase):
    def assert_certificate(self, target, columns, *, strict=False, reverse=False):
        result = solve(target, columns, strict=strict, reverse=reverse)
        self.assertIsNotNone(result)
        total = {}
        for i, weight in result.items():
            self.assertIsInstance(weight, Fraction)
            self.assertNotEqual(weight, 0)
            self.assertIn(i, range(len(columns)))
            vector, op = columns[i]
            if op != '=':
                self.assertGreater(weight, 0)
            for key, value in vector.items():
                total[key] = total.get(key, 0) + weight * value
        self.assertEqual({k: v for k, v in total.items() if v},
                         {k: v for k, v in target.items() if v})
        if strict:
            self.assertTrue(any(columns[i][1] == '>' and w > 0 for i, w in result.items()))
        return result

    def test_free_columns_and_fractional_coefficients(self):
        target = {'x': -2, 'y': -1, '': Fraction(3, 2)}
        columns = [({'x': 2, 'y': 1}, '='), ({'': 3}, '>=')]
        expected = {0: Fraction(-1), 1: Fraction(1, 2)}
        for reverse in (False, True):
            self.assertEqual(self.assert_certificate(target, columns, reverse=reverse), expected)

    def test_coupled_nonnegative_columns(self):
        target = {'x': 1, 'y': 1}
        columns = [({'x': 3, 'y': 1}, '>='), ({'x': 1, 'y': 3}, '>')]
        self.assertEqual(self.assert_certificate(target, columns, strict=True),
                         {0: Fraction(1, 4), 1: Fraction(1, 4)})

    def test_strict_column_equivalent_to_weak_column(self):
        target = {'x': 1, 'y': 1}
        columns = [({'x': 1}, '>='), ({'y': 1}, '>='), ({'x': 1}, '>')]
        self.assertEqual(self.assert_certificate(target, columns), {0: Fraction(1), 1: Fraction(1)})
        self.assertEqual(self.assert_certificate(target, columns, strict=True),
                         {1: Fraction(1), 2: Fraction(1)})

    def test_strict_certificate_uses_zero_space(self):
        target = {'y': 1}
        columns = [({'y': 1}, '>='), ({'x': 1}, '>'), ({'x': -2}, '>=')]
        for reverse in (False, True):
            self.assert_certificate(target, columns, strict=True, reverse=reverse)
            self.assert_certificate({}, columns, strict=True, reverse=reverse)
        self.assert_certificate({}, [({'x': 1}, '>'), ({'x': 1}, '=')], strict=True)

    def test_zero_strict_column(self):
        self.assertEqual(solve({}, [({'x': 0}, '>')], strict=True), {0: Fraction(1)})
        self.assert_certificate({'x': 1}, [({'x': 1}, '='), ({}, '>')], strict=True)

    def test_redundant_rows_and_degenerate_basis(self):
        target = {'x': 1, 'y': 2, 'z': 1}
        columns = [({'x': 1, 'y': 2}, '>='), ({'z': 1}, '>'), ({'w': 1}, '>='),
                   ({'x': 1, 'y': 2, 'w': 1}, '>='), ({'w': -1}, '>=')]
        for reverse in (False, True):
            self.assert_certificate(target, columns, strict=True, reverse=reverse)

    def test_reverse_changes_candidate_order(self):
        target = {'x': 1, 'y': 1}
        columns = [({'x': 1}, '>='), ({'y': 1}, '>='), ({'x': 2}, '>=')]
        self.assertEqual(self.assert_certificate(target, columns), {0: Fraction(1), 1: Fraction(1)})
        self.assertEqual(self.assert_certificate(target, columns, reverse=True),
                         {1: Fraction(1), 2: Fraction(1, 2)})

    def test_no_solution(self):
        for reverse in (False, True):
            self.assertIsNone(solve({'x': -1}, [({'x': 1}, '>=')], reverse=reverse))
            self.assertIsNone(solve({'y': 1}, [({'x': 1}, '=')], reverse=reverse))
            self.assertIsNone(solve({'x': 1, 'y': 1}, [({'x': 1, 'y': 2}, '>=')], reverse=reverse))
            columns = [({'x': 1}, '>='), ({'y': 1}, '>')]
            self.assertIsNone(solve({'x': 1}, columns, strict=True, reverse=reverse))
            self.assertIsNone(solve({}, columns, strict=True, reverse=reverse))
            self.assertIsNone(solve({'x': 1}, [({'x': 1}, '=')], strict=True, reverse=reverse))

    def test_empty_inputs(self):
        self.assertEqual(solve({}, []), {})
        self.assertEqual(solve({'x': 0}, [({'y': 0}, '=')]), {})
        self.assertIsNone(solve({}, [], strict=True))
        self.assertIsNone(solve({'x': 1}, []))


if __name__ == '__main__':
    unittest.main()
