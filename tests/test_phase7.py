import unittest

from descent.proofcheck import verify
from descent.unified import prove_unified


class Phase7Tests(unittest.TestCase):
    def test_swapped_and_scaled_equations(self):
        for goal in ('z^4!=x^4+y^4', '2*x^4+2*y^4!=2*z^4'):
            with self.subTest(goal=goal):
                result = prove_unified(goal, '', 'positive', time_budget=25, level='B')
                self.assertEqual(result['status'], 'proved')
                verify(goal, result['certificate'], '', 'positive')

    def test_measure_mode_all_still_proves_flt4(self):
        result = prove_unified('x^4+y^4!=z^4', '', 'positive',
                               time_budget=25, level='C')
        self.assertEqual(result['status'], 'proved')

    def test_flt3_unknown_within_budget(self):
        result = prove_unified('x^3+y^3!=z^3', '', 'positive',
                               time_budget=20, level='C')
        self.assertEqual(result['status'], 'unknown')

    def test_blind_scaling_case(self):
        result = prove_unified('x^2+y^2!=7*z^2', '', 'positive',
                               time_budget=15, level='B')
        self.assertEqual(result['status'], 'proved')
        self.assertEqual(result['stats'].get('tactic'), 'scaling')


if __name__ == '__main__':
    unittest.main()
