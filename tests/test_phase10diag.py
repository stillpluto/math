import time
import unittest
from fractions import Fraction

from descent import ntcheck
from descent.bidir import prove_bidir
from descent.ntkernel import _poly_power_root, prove_fact
from tests.flt3diagdata import CASES as DIAG_CASES
from tests.ntdata3 import BLIND_CASES


def _run_fact(case, budget=12):
    return prove_fact(case['target'], case['givens'], case['domains'],
                      time_budget=budget, mode='C')


def _run_bidir(case, budget=15):
    return prove_bidir(case['target'], case['givens'], case['domains'],
                       time_budget=budget, mode='C')


class Phase10DiagTests(unittest.TestCase):
    def test_diag_l1_l2_fact(self):
        # L1/L2 全部期望可证项（前向引擎）；L3 期望 UNKNOWN 见单独用例。
        for case in DIAG_CASES:
            if case['expect'] != 'proved':
                continue
            with self.subTest(case=case['name']):
                result = _run_fact(case)
                self.assertEqual(result['status'], 'proved', case['name'])
                ntcheck.verify(result['certificate'])

    def test_diag_bidir_subset(self):
        names = ('2-L2-minimal', '4-L2-branch', '5-L1-direct',
                 '5-L2-branch', '7-L2-gcdeq1-ppA')
        for case in DIAG_CASES:
            if case['name'] not in names:
                continue
            with self.subTest(case=case['name']):
                result = _run_bidir(case)
                self.assertEqual(result['status'], 'proved', case['name'])
                ntcheck.verify(result['certificate'])

    def test_diag_l3_unknown(self):
        for name in ('1-L3-eqonly', '3-L3-eqonly'):
            case = next(c for c in DIAG_CASES if c['name'] == name)
            with self.subTest(case=name):
                result = _run_fact(case)
                self.assertEqual(result['status'], 'unknown', name)


class Blind20Tests(unittest.TestCase):
    def test_blind_fact(self):
        for case in BLIND_CASES:
            if 'factC' not in case['engines']:
                continue
            with self.subTest(case=case['name']):
                result = _run_fact(case)
                self.assertEqual(result['status'], 'proved', case['name'])
                ntcheck.verify(result['certificate'])

    def test_blind_bidir(self):
        # ge_pow_product 仅前向期望（见 ntdata3 engines 标注）；
        # 其余盲测双向亦应证出。
        for case in BLIND_CASES:
            if 'bidirC' not in case['engines']:
                continue
            with self.subTest(case=case['name']):
                result = _run_bidir(case)
                self.assertEqual(result['status'], 'proved', case['name'])
                ntcheck.verify(result['certificate'])


class CheckerGuardTests(unittest.TestCase):
    def test_divides_of_multiple_rational_quotient_rejected(self):
        derived = ntcheck.derive(
            'divides_of_multiple', [],
            {'divisor': {'': '2'}, 'expr': {'x': '1'},
             'factor': {'x': '1/2'}}, {'x': 'int'})
        self.assertIsNone(derived)

    def test_poly_power_root_large_coeff(self):
        start = time.monotonic()
        root = _poly_power_root({'xx': Fraction(10 ** 12)}, 2)
        self.assertEqual(root, {'x': Fraction(10 ** 6)})
        self.assertIsNone(_poly_power_root({'xx': Fraction(10 ** 12 - 1)}, 2))
        self.assertLess(time.monotonic() - start, 2.0)


if __name__ == '__main__':
    unittest.main()
