import unittest

from descent.proofcheck import verify
from descent.unified import prove_unified


class Phase6Tests(unittest.TestCase):
    def test_weighted_amgm_solves_motzkin(self):
        result = prove_unified('x^4*y^2+x^2*y^4+1>=3*x^2*y^2', '', 'real',
                               time_budget=25, level='B')
        self.assertEqual(result['status'], 'proved')
        self.assertEqual(result['stats'].get('tactic'), 'wamgm')
        verify('x^4*y^2+x^2*y^4+1>=3*x^2*y^2', result['certificate'], '', 'real')

    def test_scaling_solves_mod3(self):
        result = prove_unified('x^2+y^2!=3*z^2', '', 'positive',
                               time_budget=15, level='B')
        self.assertEqual(result['status'], 'proved')
        self.assertEqual(result['stats'].get('tactic'), 'scaling')
        verify('x^2+y^2!=3*z^2', result['certificate'], '', 'positive')

    def test_descent_solves_flt4_square(self):
        result = prove_unified('x^4+y^4!=z^2', '', 'positive',
                               time_budget=25, level='B')
        self.assertEqual(result['status'], 'proved')
        self.assertEqual(result['stats'].get('tactic'), 'descent')
        verify('x^4+y^4!=z^2', result['certificate'], '', 'positive')

    def test_lemma_combo_solves_product_constraint(self):
        result = prove_unified('x^2+y^2>=2', 'x*y=1,x>=0,y>=0', 'real',
                               time_budget=25, level='C')
        self.assertEqual(result['status'], 'proved')
        self.assertEqual(result['stats'].get('tactic'), 'lemma_combo')
        self.assertGreater(result['stats'].get('lemmas_proved', 0), 0)
        verify('x^2+y^2>=2', result['certificate'], 'x*y=1,x>=0,y>=0', 'real')

    def test_level_a_is_phase5_only(self):
        result = prove_unified('x^4*y^2+x^2*y^4+1>=3*x^2*y^2', '', 'real',
                               time_budget=15, level='A')
        self.assertEqual(result['status'], 'unknown')


if __name__ == '__main__':
    unittest.main()
