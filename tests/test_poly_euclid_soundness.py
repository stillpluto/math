"""多项式欧几里得规则的独立证书健全性回归。"""
from copy import deepcopy
from fractions import Fraction
import unittest

from descent import ntcheck
from tests.ntdata import P, coprime, divides, gcd_dvd, efactored, perfect_power


def gcd_pair(a, b, c, d):
    return {'kind': 'gcd_eq_pair', 'a': P(a), 'b': P(b), 'c': P(c), 'd': P(d)}


def congruence(a, b, modulus):
    return {'kind': 'cong_poly', 'a': P(a), 'b': P(b), 'modpoly': P(modulus)}


def step(rule, premises, fact, **aux):
    return {'rule': rule, 'premises': premises, 'fact': fact, 'aux': aux}


class PolyEuclidCertificateTests(unittest.TestCase):
    DOMAINS = {'x': 'int', 'y': 'nnint', 'z': 'posint'}
    X, Y, Z = {'x': 1}, {'y': 1}, {'z': 1}

    def test_invalid_gcd_bounds(self):
        # 1 = (1/2)·2 + 0·4 不能推出 gcd(2,4) | 1。
        aux = dict(a=P({'': 2}), b=P({'': 4}), bound=P({'': 1}),
                   u=P({'': Fraction(1, 2)}), v={})
        self.assertIsNone(ntcheck.derive('gcd_bound', [], aux, {}))
        # gcd(1,2) | 1 不可替换为 gcd(2,2) | 1。
        one, two = {'': 1}, {'': 2}
        givens = [gcd_dvd(one, two, one), coprime(one, one)]
        aux = dict(a=P(two), b=P(two), const=1, u=P(one), v=P(one))
        self.assertIsNone(ntcheck.derive('gcd_reduce_coprime', givens, aux, {}))

    def test_positive_real_multiplier_rejected(self):
        # x=1/2 时 gcd(2,2x)=1 但 gcd(2,4x)=2。
        aux = dict(a=P({'': 2}), b=P({'x': 4}), mult=P(self.X))
        cert = {'givens': [coprime({'': 2}, {'x': 2})], 'domains': {'x': 'pos'},
                'steps': [step('coprime_euclid', [0], coprime({'': 2}, {'x': 4}), **aux)],
                'target': 1}
        with self.assertRaises(ntcheck.InvalidProof):
            ntcheck.verify(cert)

    def test_allocation_needs_sufficient_valuation_modulus(self):
        # x=2, y=4, z=2 满足 xy=z³、gcd(x,y)|2，v₂(y)≡0 (mod 2)，但 y 不是立方。
        x, y = self.X, self.Y
        givens = [efactored([x, y], {'zzz': 1}), perfect_power({'zzz': 1}, 3),
                  gcd_dvd(x, y, {'': 2}),
                  dict(kind='valuation_mod', prime=2, expr=P(y), modulus=2, residue=0)]
        aux = dict(factor_index=1, constant=1)
        self.assertIsNone(ntcheck.derive('power_allocate', givens, aux, self.DOMAINS))
        givens[-1]['modulus'] = 6
        self.assertIsNotNone(ntcheck.derive('power_allocate', givens, aux, self.DOMAINS))

    def test_pseudo_division_domains_and_integer_exponent(self):
        # 4(x²+x+3)=(2x+1)²+11。
        aux = {'dividend': P({'xx': 1, 'x': 1, '': 3}),
               'divisor': P({'x': 2, '': 1}), 'quotient': P({'x': 2, '': 1}),
               'remainder': P({'': 11}), 'scale': P({'': 4}), 'exponent': 2,
               'var': 'x'}
        result = congruence({'xx': 4, 'x': 4, '': 12}, {'': 11}, {'x': 2, '': 1})
        for kind in ('int', 'nnint', 'posint'):
            with self.subTest(kind=kind):
                self.assertEqual(ntcheck.derive('poly_pseudo_divmod', [], aux, {'x': kind}), result)
        for kind in ('real', 'nn', 'pos'):
            with self.subTest(kind=kind):
                self.assertIsNone(ntcheck.derive('poly_pseudo_divmod', [], aux, {'x': kind}))
        for value in (2.5, '2', True, -1):
            with self.subTest(exponent=value):
                self.assertIsNone(ntcheck.derive('poly_pseudo_divmod', [],
                                                 dict(aux, exponent=value), {'x': 'int'}))
        # 该恒等式依旧成立，但商与余式系数为分数，不能作为整数同余证书。
        fractional = dict(aux, divisor=P({'x': 1, '': Fraction(1, 2)}),
                          quotient=P({'x': 1, '': Fraction(1, 2)}),
                          remainder=P({'': Fraction(11, 4)}), scale=P({'': 1}))
        self.assertIsNone(ntcheck.derive('poly_pseudo_divmod', [], fractional, {'x': 'int'}))

    def test_symbolic_congruence_certificate_requires_integer_values(self):
        x, y = self.X, self.Y
        given = divides(x, {'xy': 1})
        first = congruence({'xy': 1}, {}, x)
        second = congruence({'xxyy': 1}, {}, x)
        cert = {'givens': [given], 'domains': self.DOMAINS,
                'steps': [step('cong_poly_of_divides', [0], first, a=first['a'], b=first['b']),
                          step('cong_poly_pow', [1], second, power=2),
                          step('divides_of_cong_poly', [2], divides(x, {'xxyy': 1}))],
                'target': 3}
        self.assertEqual(ntcheck.verify(cert, self.DOMAINS), 3)
        for kind in ('real', 'nn', 'pos'):
            with self.subTest(kind=kind):
                forged = deepcopy(cert)
                forged['domains']['y'] = kind
                with self.assertRaises(ntcheck.InvalidProof):
                    ntcheck.verify(forged)
        steps = [('cong_poly_of_divides', [divides(x, {'y': Fraction(1, 2)})],
                  {'a': P({'y': Fraction(1, 2)}), 'b': P({})}),
                 ('cong_poly_pow', [congruence({'y': Fraction(1, 2)}, {}, x)], {'power': 2}),
                 ('divides_of_cong_poly', [congruence(y, {'': Fraction(1, 2)}, x)], {})]
        for rule, premises, aux in steps:
            with self.subTest(rule=rule):
                self.assertIsNone(ntcheck.derive(rule, premises, aux, self.DOMAINS))
        for value in (2.5, '2', True, -1, 65):
            with self.subTest(power=value):
                self.assertIsNone(ntcheck.derive('cong_poly_pow', [first], {'power': value}, self.DOMAINS))

    def test_gcd_pair_chain_and_coprime_transfer(self):
        x, y = self.X, self.Y
        b, middle = {'x': 2, 'y': 1}, {'x': 1, 'y': 1}
        first = gcd_pair(x, b, x, middle)
        second = gcd_pair(x, middle, x, y)
        chain = gcd_pair(x, b, x, y)
        reverse = gcd_pair(x, y, x, b)
        cert = {'givens': [coprime(x, y)], 'domains': self.DOMAINS,
                'steps': [step('gcd_eq_euclid', [], first, a=P(x), b=P(b), mult=P({'': -1}), sign=1),
                          step('gcd_eq_euclid', [], second, a=P(x), b=P(middle), mult=P({'': -1}), sign=1),
                          step('gcd_eq_pair_trans', [1, 2], chain),
                          step('gcd_eq_pair_symm', [3], reverse),
                          step('coprime_of_gcd_eq_pair', [3, 0], coprime(x, b))],
                'target': 5}
        self.assertEqual(ntcheck.verify(cert, self.DOMAINS), 5)
        for index, wrong_premises in ((2, [2, 1]), (4, [4, 0]), (4, [3])):
            with self.subTest(index=index, wrong_premises=wrong_premises):
                forged = deepcopy(cert)
                forged['steps'][index]['premises'] = wrong_premises
                with self.assertRaises(ntcheck.InvalidProof):
                    ntcheck.verify(forged)
        for invalid_sign in (0, 2, 1.5, True, '1'):
            with self.subTest(sign=invalid_sign):
                aux = dict(cert['steps'][0]['aux'], sign=invalid_sign)
                self.assertIsNone(ntcheck.derive('gcd_eq_euclid', [], aux, self.DOMAINS))

    def test_coprime_factor_elimination_and_gcd_bound_transfer(self):
        x, y, z = self.X, self.Y, self.Z
        b = {'yyz': 1, 'x': 1}
        pair = gcd_pair(x, b, x, {'yyz': 1})
        reduced = gcd_pair(x, b, x, z)
        bound = gcd_dvd(x, z, {'': 6})
        aux = {'factor': P({'yy': 1}), 'rest': P(z), 'base': P(y), 'power': 2}
        cert = {'givens': [coprime(x, y), bound], 'domains': self.DOMAINS,
                'steps': [step('gcd_eq_euclid', [], pair, a=P(x), b=P(b), mult=P({'': -1}), sign=1),
                          step('gcd_eq_pair_elim_coprime', [2, 0], reduced, **aux),
                          step('gcd_dvd_of_gcd_eq_pair', [3, 1], gcd_dvd(x, b, {'': 6}))],
                'target': 4}
        self.assertEqual(ntcheck.verify(cert, self.DOMAINS), 4)
        bound_with_factor = gcd_dvd(x, b, {'yyz': 1})
        self.assertEqual(ntcheck.derive('gcd_dvd_elim_coprime_factor',
                                       [bound_with_factor, coprime(x, y)], aux, self.DOMAINS),
                         gcd_dvd(x, b, z))
        for rule, fact in (('gcd_eq_pair_elim_coprime', pair),
                           ('gcd_dvd_elim_coprime_factor', bound_with_factor)):
            with self.subTest(rule=rule):
                self.assertIsNone(ntcheck.derive(rule, [fact], aux, self.DOMAINS))
                self.assertIsNone(ntcheck.derive(rule, [fact, coprime(x, z)], aux, self.DOMAINS))
                for bad in (dict(aux, base=P(z)), dict(aux, rest=P(y)), dict(aux, power=2.5),
                            dict(aux, power='2')):
                    self.assertIsNone(ntcheck.derive(rule, [fact, coprime(x, y)], bad, self.DOMAINS))
        for kind in ('real', 'nn', 'pos'):
            with self.subTest(kind=kind):
                domains = dict(self.DOMAINS, y=kind)
                self.assertIsNone(ntcheck.derive('gcd_eq_pair_elim_coprime', [pair, coprime(x, y)], aux, domains))
        for wrong_bound in (gcd_dvd(x, y, {'': 6}), gcd_dvd(x, z, {'': Fraction(1, 2)})):
            self.assertIsNone(ntcheck.derive('gcd_dvd_of_gcd_eq_pair', [reduced, wrong_bound], {}, self.DOMAINS))

    def test_gcd_pair_bridges_reject_non_integer_inputs(self):
        x, y, z = self.X, self.Y, self.Z
        first = gcd_pair(x, y, x, z)
        second = gcd_pair(x, z, x, y)
        for kind in ('real', 'nn', 'pos'):
            domains = dict(self.DOMAINS, y=kind)
            for rule, premises in (('gcd_eq_pair_symm', [first]),
                                   ('gcd_eq_pair_trans', [first, second]),
                                   ('coprime_of_gcd_eq_pair', [first, coprime(x, z)]),
                                   ('gcd_dvd_of_gcd_eq_pair', [first, gcd_dvd(x, z, {'': 6})]),
                                   ('gcd_dvd_trans', [gcd_dvd(x, y, z), gcd_dvd(x, z, {'': 6})])):
                with self.subTest(kind=kind, rule=rule):
                    self.assertIsNone(ntcheck.derive(rule, premises, {}, domains))


if __name__ == '__main__':
    unittest.main()
