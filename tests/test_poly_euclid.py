"""多项式同余与欧几里得约化：核验器规则健全性 + 通用发现测试。

迁移样例使用固定构造的多项式（已知商与余式），生产代码中没有任何
针对幂和形式或特定命题的公式/引理。
"""
import unittest
from fractions import Fraction

from descent import ntcheck
from descent.bidir import prove_bidir
from descent.ntkernel import prove_fact
from descent.proofcheck import decode_poly, encode_poly
from descent.statement import add, mul_unchecked, pseudo_divmod
from tests.ntdata import P, coprime, efactored, perfect_power
from tests.ntdata2 import alloc


def _gcd_dvd(a, b, bound):
    return {'kind': 'gcd_dvd', 'a': P(a), 'b': P(b), 'bound': P(bound)}


class PseudoDivmodSoundnessTests(unittest.TestCase):
    DOM = {'u': 'int', 'x': 'int', 'y': 'int'}

    def test_nonmonic_divisor_certificate(self):
        # 除式 2u+1 非首一：伪除法 4*(u^2+u+3) = (2u+1)(2u+1) + 11
        a = decode_poly(P({'u': 2, '': 1}))
        b = decode_poly(P({'uu': 1, 'u': 1, '': 3}))
        scale, q, r, s = pseudo_divmod(b, a, 'u')
        self.assertEqual(r, {'': Fraction(11)})
        aux = {'dividend': P({'uu': 1, 'u': 1, '': 3}),
               'divisor': P({'u': 2, '': 1}), 'quotient': encode_poly(q),
               'remainder': encode_poly(r), 'scale': encode_poly(scale),
               'exponent': s, 'var': 'u'}
        derived = ntcheck.derive('poly_pseudo_divmod', [], aux, self.DOM)
        self.assertEqual(derived['kind'], 'cong_poly')
        self.assertEqual(decode_poly(derived['modpoly']), a)
        # 同一恒等式即 gcd 界证书：11 = 4b - (2u+1)a
        neg_q = {t: -c for t, c in q.items()}
        bound = ntcheck.derive('gcd_bound', [], {
            'a': aux['divisor'], 'b': aux['dividend'], 'bound': aux['remainder'],
            'u': encode_poly(neg_q), 'v': encode_poly(scale)}, self.DOM)
        self.assertEqual(bound['bound'], {'': '11'})

    def test_forged_scale_remainder_and_zero_divisor_rejected(self):
        a = decode_poly(P({'u': 2, '': 1}))
        b = decode_poly(P({'uu': 1, 'u': 1, '': 3}))
        scale, q, r, s = pseudo_divmod(b, a, 'u')
        good = {'dividend': encode_poly(b), 'divisor': encode_poly(a),
                'quotient': encode_poly(q), 'remainder': encode_poly(r),
                'scale': encode_poly(scale), 'exponent': s, 'var': 'u'}
        bad_scale = dict(good, scale=P({'': 1}))
        self.assertIsNone(ntcheck.derive('poly_pseudo_divmod', [], bad_scale, self.DOM))
        bad_rem = dict(good, remainder=encode_poly(b), quotient=encode_poly({}),
                       scale=encode_poly({'': Fraction(1)}), exponent=0)
        self.assertIsNone(ntcheck.derive('poly_pseudo_divmod', [], bad_rem, self.DOM))
        zero_div = dict(good, divisor=encode_poly({}))
        self.assertIsNone(ntcheck.derive('poly_pseudo_divmod', [], zero_div, self.DOM))


class CongPolyPropagationTests(unittest.TestCase):
    DOM = {'x': 'int', 'y': 'int'}
    MOD = P({'x': 1, 'y': 1})
    C1 = {'kind': 'cong_poly', 'a': P({'xx': 1}), 'b': P({'': 1}), 'modpoly': MOD}
    C2 = {'kind': 'cong_poly', 'a': P({'y': 1}), 'b': P({'x': 1}), 'modpoly': MOD}

    def test_add_sub_mul_pow(self):
        added = ntcheck.derive('cong_poly_add', [self.C1, self.C2], {}, self.DOM)
        self.assertEqual(decode_poly(added['a']),
                         add(decode_poly(self.C1['a']), decode_poly(self.C2['a'])))
        subbed = ntcheck.derive('cong_poly_sub', [self.C1, self.C2], {}, self.DOM)
        self.assertEqual(subbed['kind'], 'cong_poly')
        mulled = ntcheck.derive('cong_poly_mul', [self.C1, self.C2], {}, self.DOM)
        self.assertEqual(mulled['kind'], 'cong_poly')
        squared = ntcheck.derive('cong_poly_pow', [self.C1], {'power': 2}, self.DOM)
        self.assertEqual(decode_poly(squared['a']),
                         mul_unchecked(decode_poly(self.C1['a']),
                                       decode_poly(self.C1['a'])))

    def test_zero_modulus_and_mismatched_modulus_rejected(self):
        zero = dict(self.C1, modpoly=encode_poly({}))
        self.assertIsNone(ntcheck.derive('cong_poly_add', [zero, self.C2], {}, self.DOM))
        other = dict(self.C2, modpoly=P({'x': 1}))
        self.assertIsNone(ntcheck.derive('cong_poly_add', [self.C1, other], {}, self.DOM))


class GcdEuclidRuleTests(unittest.TestCase):
    DOM = {'x': 'int', 'y': 'int', 's': 'int', 't': 'int'}

    def test_coprime_euclid(self):
        cp = coprime({'x': 1}, {'y': 1})
        derived = ntcheck.derive('coprime_euclid', [cp], {
            'a': P({'x': 1}), 'b': P({'x': 1, 'y': 1}), 'mult': P({'': 1})}, self.DOM)
        self.assertEqual(derived, coprime({'x': 1}, {'x': 1, 'y': 1}))
        forged = ntcheck.derive('coprime_euclid', [cp], {
            'a': P({'x': 1}), 'b': P({'y': 2}), 'mult': P({'': 1})}, self.DOM)
        self.assertIsNone(forged)

    def test_gcd_dvd_elim_coprime_power(self):
        a, b = {'x': 1, 'y': 1}, {'xxxx': 1, 'xxxy': -1, 'xxyy': 1,
                                  'xyyy': -1, 'yyyy': 1}
        bound_fact = _gcd_dvd(a, b, {'yyyy': 5})
        cp = {'kind': 'coprime', 'a': P(a), 'b': P({'y': 1})}
        aux = {'factor': P({'yyyy': 1}), 'rest': P({'': 5}),
               'base': P({'y': 1}), 'power': 4}
        derived = ntcheck.derive('gcd_dvd_elim_coprime_factor',
                                 [bound_fact, cp], aux, self.DOM)
        self.assertEqual(derived, _gcd_dvd(a, b, {'': 5}))
        # 缺互素前提、或因子不是基底的幂时必须拒绝
        self.assertIsNone(ntcheck.derive(
            'gcd_dvd_elim_coprime_factor', [bound_fact], aux, self.DOM))
        bad_aux = dict(aux, base=P({'x': 1}))
        self.assertIsNone(ntcheck.derive(
            'gcd_dvd_elim_coprime_factor', [bound_fact, cp], bad_aux, self.DOM))


class BlindDiscoveryTests(unittest.TestCase):
    """构造型盲测：被除式 = 商×除式 + 余式（常数×单项式），商由测试给定。"""

    def test_odd_degree_bounds_from_coprimality_alone(self):
        domains = {'x': 'int', 'y': 'int'}
        givens = [coprime({'x': 1}, {'y': 1})]
        for n in (3, 5, 7, 11, 13, 17, 19):
            b = {'x' * (n - 1 - j) + 'y' * j: (-1)**j for j in range(n)}
            target = _gcd_dvd({'x': 1, 'y': 1}, b, {'': n})
            for search in (prove_fact, prove_bidir):
                with self.subTest(n=n, search=search.__name__):
                    result = search(target, givens, domains, time_budget=1, mode='C')
                    self.assertEqual(result['status'], 'proved')
                    cert = result['certificate']
                    idx = ntcheck.verify(cert, domains)
                    self.assertEqual(cert['givens'], givens)
                    self.assertEqual((givens + [s['fact'] for s in cert['steps']])[idx], target)

    def test_gcd_bound_feeds_power_allocation(self):
        # gcd(x+y, x(x+y)+y²)=1，由乘积为立方推出 x+y 为立方。
        a = {'x': 1, 'y': 1}
        b = {'xx': 1, 'xy': 1, 'yy': 1}
        givens = [efactored([a, b], {'zzz': 1}), coprime({'x': 1}, {'y': 1}),
                  perfect_power({'zzz': 1}, 3)]
        domains = dict.fromkeys('xyz', 'int')
        target = alloc(a, 3, 1)
        result = prove_fact(target, givens, domains, mode='C', time_budget=2)
        self.assertEqual(result['status'], 'proved')
        cert = result['certificate']
        idx = ntcheck.verify(cert, domains)
        self.assertEqual(cert['givens'], givens)
        self.assertEqual((givens + [s['fact'] for s in cert['steps']])[idx], target)

    def test_univariate_nonmonic_constant_bound(self):
        dom = {'u': 'posint'}
        a = P({'u': 2, '': 1})
        b = P({'uu': 1, 'u': 1, '': 3})
        givens = [{'kind': 'eq_factored', 'expr': encode_poly(
            mul_unchecked(decode_poly(a), decode_poly(b))), 'factors': [a, b]}]
        result = prove_fact({'kind': 'gcd_dvd', 'a': a, 'b': b,
                             'bound': P({'': 11})}, givens, dom,
                            time_budget=20, mode='C')
        self.assertEqual(result['status'], 'proved')
        ntcheck.verify(result['certificate'])

    def test_bivariate_bound_and_equality(self):
        # A = s+t；B = Q*A + 6s^3，其中 Q 为任意给定的多项式
        dom = {'s': 'posint', 't': 'posint'}
        a_poly = {'s': Fraction(1), 't': Fraction(1)}
        q_poly = {'ss': Fraction(1), 'tt': Fraction(3), 'st': Fraction(2),
                  's': Fraction(5), 't': Fraction(-7)}
        r_poly = {'sss': Fraction(6)}
        b_poly = add(mul_unchecked(q_poly, a_poly), r_poly)
        givens = [
            {'kind': 'eq_factored',
             'expr': encode_poly(mul_unchecked(a_poly, b_poly)),
             'factors': [encode_poly(a_poly), encode_poly(b_poly)]},
            coprime({'s': 1}, {'t': 1}),
        ]
        bound_result = prove_fact(
            {'kind': 'gcd_dvd', 'a': encode_poly(a_poly),
             'b': encode_poly(b_poly), 'bound': P({'': 6})},
            givens, dom, time_budget=25, mode='C')
        self.assertEqual(bound_result['status'], 'proved')
        ntcheck.verify(bound_result['certificate'])
        eq_result = prove_fact(
            {'kind': 'gcd_eq_pair', 'a': encode_poly(a_poly),
             'b': encode_poly(b_poly), 'c': encode_poly(a_poly),
             'd': P({'': 6})},
            givens, dom, time_budget=25, mode='C')
        self.assertEqual(eq_result['status'], 'proved')
        ntcheck.verify(eq_result['certificate'])


if __name__ == '__main__':
    unittest.main()
