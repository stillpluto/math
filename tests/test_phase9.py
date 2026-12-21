import unittest

from descent import ntcheck
from descent.ntkernel import prove_fact
from tests.ntdata2 import ALLOC_CASES


def _case(name):
    return next(c for c in ALLOC_CASES if c['name'] == name)


class Phase9Tests(unittest.TestCase):
    def test_alloc_square_val(self):
        case = _case('alloc_square_val')
        result = prove_fact(case['target'], case['givens'], case['domains'],
                            time_budget=20, mode='C')
        self.assertEqual(result['status'], 'proved')
        ntcheck.verify(result['certificate'])

    def test_alloc_unknown_without_valuation(self):
        case = _case('alloc_unknown_bound2')
        result = prove_fact(case['target'], case['givens'], case['domains'],
                            time_budget=20, mode='C')
        self.assertEqual(result['status'], 'unknown')

    def test_mode_a_cannot_allocate(self):
        case = _case('alloc_square_val')
        result = prove_fact(case['target'], case['givens'], case['domains'],
                            time_budget=20, mode='A')
        self.assertEqual(result['status'], 'unknown')

    def test_contradiction_from_coprime(self):
        case = _case('contradiction_coprime_case')
        result = prove_fact(case['target'], case['givens'], case['domains'],
                            time_budget=20, mode='C')
        self.assertEqual(result['status'], 'proved')
        ntcheck.verify(result['certificate'])


if __name__ == '__main__':
    unittest.main()
