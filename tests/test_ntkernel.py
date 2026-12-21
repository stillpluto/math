import unittest

from descent import ntcheck
from descent.ntkernel import prove_fact
from tests.ntdata import CASES


class NtKernelTests(unittest.TestCase):
    def test_cases(self):
        for case in CASES:
            with self.subTest(name=case['name']):
                result = prove_fact(case['target'], case['givens'], case['domains'],
                                    time_budget=20)
                self.assertEqual(result['status'],
                                 'proved' if case['expect'] == 'proved' else 'unknown',
                                 case['name'])
                if result['status'] == 'proved':
                    ntcheck.verify(result['certificate'])


if __name__ == '__main__':
    unittest.main()
