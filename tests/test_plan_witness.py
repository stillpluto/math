"""阶段 12：proofplan 原始命题反例见证的定向测试。

只使用原有测试数据与通用构造，不针对实现硬编码证明路径：
见证由 find_witness 自行发现，测试用原始多项式精确求值复核。
"""
import copy
import json
import time
import unittest
from fractions import Fraction

from descent.plan_witness import find_witness, verify_witness
from descent.proofcheck import InvalidProof, decode_poly
from descent.statement import evaluate
from tests.ntdata import P, coprime, eq
from tests.ntdata4 import CASES4


def _case(name):
    return next(case for case in CASES4 if case['name'] == name)


def _assert_witness_holds(test, givens, domains, certificate):
    """用原始 givens 多项式对证书赋值做独立精确求值。"""
    test.assertIsInstance(certificate, dict)
    json.dumps(certificate)  # 必须可 JSON 序列化
    values = certificate['proof']['values']
    env = {var: Fraction(raw) for var, raw in values.items()}
    for given in givens:
        test.assertEqual(evaluate(decode_poly(given['poly']), env), 0)
    for var, value in env.items():
        test.assertEqual(value.denominator, 1)
        if domains[var] == 'nnint':
            test.assertGreaterEqual(value, 0)
        elif domains[var] == 'posint':
            test.assertGreaterEqual(value, 1)


class Mixed4WitnessTests(unittest.TestCase):
    def test_cls_no_sol_mixed4_has_verified_witness(self):
        case = _case('cls_no_sol_mixed4')
        started = time.monotonic()
        certificate = find_witness(case['givens'], case['target'],
                                   case['domains'], time_budget=2.0)
        self.assertLess(time.monotonic() - started, 5.0)
        self.assertIsNotNone(certificate)
        self.assertEqual(certificate['proof']['rule'], 'counterexample')
        _assert_witness_holds(self, case['givens'], case['domains'], certificate)
        self.assertIs(verify_witness(case['givens'], case['target'],
                                     case['domains'], certificate), True)

    def test_variable_rename_preserves_witness(self):
        case = _case('cls_no_sol_mixed4')
        rename = {'x': 'a', 'y': 'b', 'z': 'c'}

        def renamed_poly(poly):
            out = {}
            for term, coeff in decode_poly(poly).items():
                new_term = ''.join(sorted(rename.get(ch, ch) for ch in term))
                out[new_term] = out.get(new_term, Fraction(0)) + coeff
            return {term: str(value) for term, value in out.items() if value}

        givens = [{'kind': 'eq', 'poly': renamed_poly(g['poly'])}
                  for g in case['givens']]
        domains = {rename[var]: kind for var, kind in case['domains'].items()}
        certificate = find_witness(givens, {'kind': 'false'}, domains,
                                   time_budget=2.0)
        self.assertIsNotNone(certificate)
        self.assertEqual(set(certificate['proof']['values']), {'a', 'b', 'c'})
        _assert_witness_holds(self, givens, domains, certificate)
        self.assertTrue(verify_witness(givens, {'kind': 'false'}, domains,
                                       certificate))
        # 原变量名证书与改名命题错配，必须拒绝。
        original = find_witness(case['givens'], case['target'], case['domains'],
                                time_budget=2.0)
        with self.assertRaises(InvalidProof):
            verify_witness(givens, {'kind': 'false'}, domains, original)


class DomainAndCoefficientTests(unittest.TestCase):
    def test_negative_coefficients_integer_domain(self):
        givens = [eq({'xx': 1, 'yy': -1, '': -3})]  # x^2 - y^2 - 3 = 0
        domains = {'x': 'int', 'y': 'int'}
        certificate = find_witness(givens, {'kind': 'false'}, domains,
                                   time_budget=2.0)
        self.assertIsNotNone(certificate)
        _assert_witness_holds(self, givens, domains, certificate)
        self.assertTrue(verify_witness(givens, {'kind': 'false'}, domains,
                                       certificate))

    def test_nnint_zero_is_allowed(self):
        givens = [eq({'x': 1, 'y': -1})]
        domains = {'x': 'nnint', 'y': 'nnint'}
        certificate = find_witness(givens, {'kind': 'false'}, domains,
                                   time_budget=1.0)
        self.assertIsNotNone(certificate)
        _assert_witness_holds(self, givens, domains, certificate)
        self.assertTrue(verify_witness(givens, {'kind': 'false'}, domains,
                                       certificate))

    def test_witness_beyond_small_engine_range(self):
        # 附加等式钉住较大坐标；须在剩余预算内有界枚举到该赋值。
        givens = [eq({'xx': 1, 'yy': 1, 'zz': -1}),
                  eq({'x': 1, '': -5}), eq({'y': 1, '': -12})]
        domains = {'x': 'posint', 'y': 'posint', 'z': 'posint'}
        certificate = find_witness(givens, {'kind': 'false'}, domains,
                                   time_budget=2.0)
        self.assertIsNotNone(certificate)
        _assert_witness_holds(self, givens, domains, certificate)
        self.assertTrue(verify_witness(givens, {'kind': 'false'}, domains,
                                       certificate))

    def test_posint_zero_forgery_rejected(self):
        # 双零同时满足原始等式，但违反正整数域；拒绝理由须是域本身。
        givens = [eq({'x': 1, 'y': -1})]
        domains = {'x': 'posint', 'y': 'posint'}
        certificate = find_witness(givens, {'kind': 'false'}, domains,
                                   time_budget=1.0)
        self.assertIsNotNone(certificate)
        forged = copy.deepcopy(certificate)
        forged['proof']['values'] = {'x': '0', 'y': '0'}
        with self.assertRaises(InvalidProof):
            verify_witness(givens, {'kind': 'false'}, domains, forged)

    def test_fractional_value_rejected(self):
        givens = [eq({'x': 1, 'y': -1})]
        domains = {'x': 'int', 'y': 'int'}
        certificate = find_witness(givens, {'kind': 'false'}, domains,
                                   time_budget=1.0)
        self.assertIsNotNone(certificate)
        forged = copy.deepcopy(certificate)
        forged['proof']['values'] = {'x': '1/2', 'y': '1/2'}
        with self.assertRaises(InvalidProof):
            verify_witness(givens, {'kind': 'false'}, domains, forged)


class ExtraConstraintTests(unittest.TestCase):
    def test_second_equality_is_retained(self):
        givens = [eq({'x': 1, 'y': -1}), eq({'y': 1, '': -2})]  # x=y 且 y=2
        domains = {'x': 'posint', 'y': 'posint'}
        certificate = find_witness(givens, {'kind': 'false'}, domains,
                                   time_budget=1.0)
        self.assertIsNotNone(certificate)
        _assert_witness_holds(self, givens, domains, certificate)
        self.assertTrue(verify_witness(givens, {'kind': 'false'}, domains,
                                       certificate))
        # 只满足第一条等式的赋值不得通过（额外约束不可丢失）。
        forged = copy.deepcopy(certificate)
        forged['proof']['values'] = {'x': '1', 'y': '1'}
        with self.assertRaises(InvalidProof):
            verify_witness(givens, {'kind': 'false'}, domains, forged)

    def test_extra_constraint_can_eliminate_witness(self):
        # 第一条等式单独有正整数解，但与第二条合起来无解（x=y 且 x+1=0）。
        givens = [eq({'x': 1, 'y': -1}), eq({'x': 1, '': 1})]
        domains = {'x': 'posint', 'y': 'posint'}
        started = time.monotonic()
        certificate = find_witness(givens, {'kind': 'false'}, domains,
                                   time_budget=1.0)
        self.assertLess(time.monotonic() - started, 3.0)
        self.assertIsNone(certificate)


class CertificateBindingTests(unittest.TestCase):
    def setUp(self):
        self.case = _case('cls_no_sol_mixed4')
        self.certificate = find_witness(self.case['givens'], self.case['target'],
                                        self.case['domains'], time_budget=2.0)
        self.assertIsNotNone(self.certificate)

    def _verify(self, certificate, givens=None, domains=None, target=None):
        return verify_witness(givens or self.case['givens'],
                              target or self.case['target'],
                              domains or self.case['domains'], certificate)

    def test_valid_certificate_verifies(self):
        self.assertIs(self._verify(self.certificate), True)
        self.assertEqual(json.loads(json.dumps(self.certificate)),
                         self.certificate)

    def test_domain_field_mismatch_rejected(self):
        forged = copy.deepcopy(self.certificate)
        forged['domain'] = 'integer'
        with self.assertRaises(InvalidProof):
            self._verify(forged)

    def test_goal_or_given_mismatch_rejected(self):
        forged = copy.deepcopy(self.certificate)
        forged['goal'] = 'x!=0'
        with self.assertRaises(InvalidProof):
            self._verify(forged)
        forged = copy.deepcopy(self.certificate)
        forged['given'] = ['x=0']
        with self.assertRaises(InvalidProof):
            self._verify(forged)
        with self.assertRaises(InvalidProof):
            self._verify(self.certificate, givens=[eq({'xx': 1, 'yy': 1,
                                                       'zz': -3})])

    def test_changed_value_or_missing_variable_rejected(self):
        forged = copy.deepcopy(self.certificate)
        forged['proof']['values']['x'] = '1'
        with self.assertRaises(InvalidProof):
            self._verify(forged)
        forged = copy.deepcopy(self.certificate)
        del forged['proof']['values']['z']
        with self.assertRaises(InvalidProof):
            self._verify(forged)
        forged = copy.deepcopy(self.certificate)
        forged['proof']['values']['w'] = '1'
        with self.assertRaises(InvalidProof):
            self._verify(forged)

    def test_extra_or_missing_certificate_fields_rejected(self):
        forged = copy.deepcopy(self.certificate)
        forged['extra'] = 1
        with self.assertRaises(InvalidProof):
            self._verify(forged)
        forged = copy.deepcopy(self.certificate)
        del forged['given']
        with self.assertRaises(InvalidProof):
            self._verify(forged)
        with self.assertRaises(InvalidProof):
            self._verify(None)
        with self.assertRaises(InvalidProof):
            self._verify({'proof': {'rule': 'counterexample', 'values': {}}})


class NoWitnessAndUnsupportedTests(unittest.TestCase):
    def test_no_solution_case_returns_none_quickly(self):
        case = _case('cls_no_sol_sq3')  # x^2+y^2=3z^2 在正整数下无解
        started = time.monotonic()
        certificate = find_witness(case['givens'], case['target'],
                                   case['domains'], time_budget=1.0)
        elapsed = time.monotonic() - started
        self.assertIsNone(certificate)  # 无反例绝不当作命题成立的证明
        self.assertLess(elapsed, 3.0)

    def test_unsupported_target_returns_none_and_verify_raises(self):
        givens = [eq({'x': 1, '': -1})]
        domains = {'x': 'int'}
        target = {'kind': 'ge', 'poly': P({'x': 1})}
        self.assertIsNone(find_witness(givens, target, domains, time_budget=0.5))
        with self.assertRaises(InvalidProof):
            verify_witness(givens, target, domains, {})

    def test_non_eq_given_returns_none(self):
        givens = [eq({'x': 1, 'y': -1}), coprime({'x': 1}, {'y': 1})]
        domains = {'x': 'int', 'y': 'int'}
        self.assertIsNone(find_witness(givens, {'kind': 'false'}, domains,
                                       time_budget=0.5))

    def test_mixed_domains_return_none(self):
        givens = [eq({'x': 1, 'y': -1})]
        domains = {'x': 'int', 'y': 'posint'}
        self.assertIsNone(find_witness(givens, {'kind': 'false'}, domains,
                                       time_budget=0.5))
        with self.assertRaises(InvalidProof):
            verify_witness(givens, {'kind': 'false'}, domains, {})

    def test_non_integer_coefficient_returns_none(self):
        givens = [{'kind': 'eq', 'poly': P({'x': Fraction(1, 2)})}]
        self.assertIsNone(find_witness(givens, {'kind': 'false'},
                                       {'x': 'int'}, time_budget=0.5))

    def test_missing_or_extra_domain_variable_returns_none(self):
        givens = [eq({'x': 1, 'y': -1})]
        self.assertIsNone(find_witness(givens, {'kind': 'false'},
                                       {'x': 'int'}, time_budget=0.5))
        self.assertIsNone(find_witness(givens, {'kind': 'false'},
                                       {'x': 'int', 'y': 'int', 'z': 'int'},
                                       time_budget=0.5))

    def test_empty_givens_and_bad_budget_return_none(self):
        self.assertIsNone(find_witness([], {'kind': 'false'}, {'x': 'int'},
                                       time_budget=0.5))
        givens = [eq({'x': 1})]
        self.assertIsNone(find_witness(givens, {'kind': 'false'}, {'x': 'int'},
                                       time_budget=0))
        self.assertIsNone(find_witness(givens, {'kind': 'false'}, {'x': 'int'},
                                       time_budget=-1.0))

    def test_zero_budget_never_claims_witness(self):
        case = _case('cls_no_sol_mixed4')
        self.assertIsNone(find_witness(case['givens'], case['target'],
                                       case['domains'], time_budget=0))


if __name__ == '__main__':
    unittest.main()
