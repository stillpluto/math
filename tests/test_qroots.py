"""正整数幂见证接入显式存在命题：正例、篡改、域与缺条件。"""
import copy
import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

from descent import qroots

PYTH_GOAL = 'exists m: exists n: (a+n^2=m^2 ∧ 2*m*n=b ∧ m^2+n^2=c)'
PYTH_GIVEN = 'a^2+b^2=c^2;gcd(a,b)=1;2|b;2|a-1'
PROD2_GOAL = 'exists m: exists n: (m^2=a ∧ n^2=b ∧ m*n=c)'
PROD2_GIVEN = 'a*b=c^2;gcd(a,b)=1'
PROD3_GOAL = 'exists m: exists n: exists k: (m^3=a ∧ n^3=b ∧ k^3=c ∧ m*n*k=d)'
PROD3_GIVEN = 'a*b*c=d^3;gcd(a,b)=1;gcd(a,c)=1;gcd(b,c)=1'


class TestQRroots(unittest.TestCase):
    def assertProved(self, goal, given):
        proof = qroots.try_prove(goal, given, 'positive')
        self.assertIsNotNone(proof, f'{goal} given={given}')
        self.assertEqual(proof['kind'], 'roots')
        self.assertIs(qroots.verify(goal, proof, given, 'positive'), True)
        # JSON 可独立重放
        proof2 = json.loads(json.dumps(proof))
        self.assertIs(qroots.verify(goal, proof2, given, 'positive'), True)
        return proof

    def test_pythagorean_half_sum_difference(self):
        self.assertProved(PYTH_GOAL, PYTH_GIVEN)

    def test_pythagorean_newline_separated_given(self):
        self.assertProved(PYTH_GOAL, PYTH_GIVEN.replace(';', '\n'))

    def test_coprime_product_square(self):
        self.assertProved(PROD2_GOAL, PROD2_GIVEN)

    def test_coprime_product_cube(self):
        self.assertProved(PROD3_GOAL, PROD3_GIVEN)

    def test_domain_must_be_positive(self):
        for domain in ('integer', 'natural', 'real'):
            self.assertIsNone(qroots.try_prove(PROD2_GOAL, PROD2_GIVEN, domain))
        proof = self.assertProved(PROD2_GOAL, PROD2_GIVEN)
        with self.assertRaises(ValueError):
            qroots.verify(PROD2_GOAL, proof, PROD2_GIVEN, 'integer')

    def test_missing_coprime_rejected(self):
        self.assertIsNone(qroots.try_prove(PROD2_GOAL, 'a*b=c^2', 'positive'))
        self.assertIsNone(qroots.try_prove(PROD3_GOAL, 'a*b*c=d^3;gcd(a,b)=1', 'positive'))

    def test_missing_parity_still_needs_no_preset(self):
        # 删除全部奇偶条件后不得靠预置结论蒙混；若搜索仍能由方程闭包推出奇偶则允许，
        # 这里只断言：缺 gcd 的乘积情形不可证（见上），且删奇偶的勾股情形要么不可证、
        # 要么证书须通过独立重放。
        proof = qroots.try_prove(PYTH_GOAL, 'a^2+b^2=c^2;gcd(a,b)=1', 'positive')
        if proof is not None:
            self.assertIs(qroots.verify(PYTH_GOAL, proof, 'a^2+b^2=c^2;gcd(a,b)=1', 'positive'), True)

    def test_tampered_evidence_rejected(self):
        proof = self.assertProved(PROD2_GOAL, PROD2_GIVEN)

        def tamper(mutate):
            bad = copy.deepcopy(proof)
            mutate(bad)
            with self.assertRaises(ValueError):
                qroots.verify(PROD2_GOAL, bad, PROD2_GIVEN, 'positive')

        tamper(lambda b: b['evidence']['factors'][0]['coeffs'][0].__setitem__(
            2, b['evidence']['factors'][0]['coeffs'][0][2] + 1))
        tamper(lambda b: b['evidence']['identity'].__setitem__('value', [2, 1]))
        tamper(lambda b: b['evidence'].__setitem__('source', 99))
        tamper(lambda b: b.__setitem__('source', 2))
        tamper(lambda b: b.__setitem__('roots', list(reversed(b['roots']))))
        tamper(lambda b: b.__setitem__('witnesses', list(reversed(b['witnesses']))))

        def swap_bijection(b):
            items = list(b['bijection'].items())
            items[0], items[1] = (items[0][0], items[1][1]), (items[1][0], items[0][1])
            b['bijection'] = dict(items)

        tamper(swap_bijection)
        tamper(lambda b: b['bijection'].__setitem__('Z', 'm'))
        tamper(lambda b: b.__delitem__('bijection'))

    def test_tampered_goal_rejected(self):
        proof = self.assertProved(PYTH_GOAL, PYTH_GIVEN)
        with self.assertRaises(ValueError):
            qroots.verify('exists m: exists n: (a+n^2=m^2 ∧ 2*m*n=a ∧ m^2+n^2=c)',
                          proof, PYTH_GIVEN, 'positive')
        with self.assertRaises(ValueError):
            qroots.verify('exists m: exists n: (a+n^2=m^3 ∧ 2*m*n=b ∧ m^2+n^2=c)',
                          proof, PYTH_GIVEN, 'positive')

    def test_distinct_roots_cannot_collapse_to_one_witness(self):
        # a=4,b=9,c=6 满足前提，但不存在同时平方为 4 和 9 的根。
        proof = qroots.try_prove(PROD2_GOAL, PROD2_GIVEN, 'positive')
        proof.update(witnesses=['m'], bijection={r: 'm' for r in proof['roots']})
        with self.assertRaises(ValueError):
            qroots.verify('∃m. m^2=a ∧ m^2=b', proof, PROD2_GIVEN, 'positive')

    def test_ungiven_free_variable_rejected(self):
        self.assertIsNone(qroots.try_prove('exists m: m^2=d', PYTH_GIVEN, 'positive'))
        proof = self.assertProved(PROD2_GOAL, PROD2_GIVEN)
        with self.assertRaises(ValueError):
            qroots.verify('exists m: exists n: (m^2=a ∧ n^2=b ∧ m*n=z)',
                          proof, PROD2_GIVEN, 'positive')

    def test_conflicting_parity_is_rejected_in_either_order(self):
        proof = self.assertProved(PYTH_GOAL, PYTH_GIVEN)
        for given in ('2|a;' + PYTH_GIVEN, PYTH_GIVEN + ';2|a'):
            self.assertIsNone(qroots.try_prove(PYTH_GOAL, given, 'positive'))
            with self.assertRaisesRegex(ValueError, '奇偶条件冲突'):
                qroots.verify(PYTH_GOAL, proof, given, 'positive')

    def test_capture_witness_name_rejected(self):
        # 见证变量与给定变量同名会捕获给定变量，明确拒绝
        goal = 'exists a: exists n: (a+n^2=m^2 ∧ 2*a*n=b ∧ a^2+n^2=c)'
        self.assertIsNone(qroots.try_prove(goal, PYTH_GIVEN, 'positive'))

    def test_unsupported_shapes_rejected(self):
        # 无 ∃ 前缀、非等式合取、多于一个方程、未知条件
        self.assertIsNone(qroots.try_prove('a^2+b^2=c^2', PYTH_GIVEN, 'positive'))
        self.assertIsNone(qroots.try_prove('exists m: m>=a', PROD2_GIVEN, 'positive'))
        self.assertIsNone(qroots.try_prove(PROD2_GOAL, 'a*b=c^2;a*b=c^2;gcd(a,b)=1', 'positive'))
        self.assertIsNone(qroots.try_prove(PROD2_GOAL, 'a*b=c^2;gcd(a,b)=1;x>y', 'positive'))
        self.assertIsNone(qroots.try_prove(PROD2_GOAL, 'a*b=c^2;gcd(aa,b)=1', 'positive'))

    def test_reused_conjunct_is_allowed(self):
        # 同一等式在合取中重复出现合法，不需要回溯/互斥匹配
        self.assertProved('exists m: exists n: (m^2=a ∧ m^2=a ∧ n^2=b ∧ m*n=c)', PROD2_GIVEN)

    def test_source_shape_limited(self):
        # 线性等式与三项幂和都不是 powers/单项积形状，明确拒绝
        self.assertIsNone(qroots.try_prove('exists m: m=a+b', 'a+b=c;gcd(a,b)=1', 'positive'))
        self.assertIsNone(qroots.try_prove(
            'exists m: m^2=a', 'a^2+b^2+c^2=d^2;gcd(a,b)=1;gcd(a,c)=1;gcd(b,c)=1', 'positive'))

    def test_given_size_and_count_limited(self):
        many = 'a*b=c^2;' + ';'.join(f'gcd(a,b)=1' for _ in range(9))
        self.assertIsNone(qroots.try_prove(PROD2_GOAL, many, 'positive'))
        long_given = PROD2_GIVEN + ' ' * 3000
        self.assertIsNone(qroots.try_prove(PROD2_GOAL, long_given, 'positive'))
        proof = self.assertProved(PROD2_GOAL, PROD2_GIVEN)
        with self.assertRaises(ValueError):
            qroots.verify(PROD2_GOAL, proof, many, 'positive')
        with self.assertRaises(ValueError):
            qroots.verify(PROD2_GOAL, proof, long_given, 'positive')

    def test_verify_does_not_import_discoverer(self):
        code = ("import sys; import descent.qroots; "
                "assert 'descent.power_witness' not in sys.modules; print('ok')")
        out = subprocess.run([sys.executable, '-c', code], cwd=str(ROOT),
                             capture_output=True, text=True, timeout=60)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertIn('ok', out.stdout)
        text = (ROOT / 'descent' / 'qroots.py').read_text()
        # discover 只在函数内导入
        self.assertIn('from .power_witness import discover', text)
        for line in text.splitlines():
            if 'power_witness' in line:
                self.assertTrue(line.startswith('        from .power_witness'),
                                f'top-level import found: {line}')


if __name__ == '__main__':
    unittest.main()
