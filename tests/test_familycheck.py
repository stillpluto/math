import unittest
from fractions import Fraction

from descent import discocheck as dc
from descent.familycheck import verify_families


class FamilyCheckTests(unittest.TestCase):
    def test_parametric_identity_checks(self):
        results = verify_families()
        self.assertTrue(results)
        for name, ok in results.items():
            self.assertTrue(ok, name)

    def test_even_family_covering_radius_formula(self):
        # 有限实例精确核对（一般公式的证明在 reports/classification.md，见 familycheck 恒等式）。
        for n in range(1, 7):
            with self.subTest(n=n):
                self.assertEqual(dc.voronoi_upper_bound((1, 0, n))[0], Fraction(n + 1, 4))

    def test_odd_family_covering_radius_formula(self):
        for m in range(1, 7):
            with self.subTest(m=m):
                self.assertEqual(dc.voronoi_upper_bound((1, 1, m))[0],
                                 Fraction(m * m, 4 * m - 1))
                self.assertEqual(dc.voronoi_upper_bound((1, -1, m))[0],
                                 Fraction(m * m, 4 * m - 1))

    def test_boundary_case_m_equals_one(self):
        value, _point = dc.voronoi_upper_bound((1, 0, 3))
        self.assertEqual(value, 1)
        self.assertTrue(dc.verify_lower_bound(
            (1, 0, 3), (Fraction(1, 2), Fraction(1, 2)), Fraction(1)))


if __name__ == '__main__':
    unittest.main()
