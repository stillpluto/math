import time
import unittest

from descent import ntcheck
from descent.bidir import prove_bidir
from descent.unified import prove_unified
from tests.ntdata2 import ALLOC_CASES


class BidirTests(unittest.TestCase):
    def test_alloc_via_backward(self):
        case = next(c for c in ALLOC_CASES if c['name'] == 'alloc_square_val')
        result = prove_bidir(case['target'], case['givens'], case['domains'],
                             time_budget=20, mode='C')
        self.assertEqual(result['status'], 'proved')
        ntcheck.verify(result['certificate'])

    def test_contradiction_via_backward(self):
        case = next(c for c in ALLOC_CASES if c['name'] == 'contradiction_coprime_case')
        result = prove_bidir(case['target'], case['givens'], case['domains'],
                             time_budget=20, mode='C')
        self.assertEqual(result['status'], 'proved')
        ntcheck.verify(result['certificate'])

    def test_flt3_unknown_with_open_goals(self):
        def P(d):
            return {k: str(v) for k, v in d.items()}

        givens = [{'kind': 'eq', 'poly': P({'xxx': 1, 'yyy': 1, 'zzz': -1})}]
        result = prove_bidir({'kind': 'false'}, givens,
                             {'x': 'posint', 'y': 'posint', 'z': 'posint'},
                             time_budget=15, mode='D')
        self.assertEqual(result['status'], 'unknown')
        self.assertTrue(result['stats']['open_goals'])

    def test_unified_level_d_reaches_bidir(self):
        # 反例优先于全局预算被检查；这里验证 D 模式入口不报错并保持结果语义
        result = prove_unified('x^2+y^2>=2', 'x*y=1,x>=0,y>=0', 'real',
                               time_budget=20, level='D')
        self.assertEqual(result['status'], 'proved')


if __name__ == '__main__':
    unittest.main()
