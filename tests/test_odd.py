import json
import unittest
from copy import deepcopy
from itertools import product
from math import gcd

from descent.algebra import parse
from descent.check import verify
from descent.facts import RULES, Coprime, InvalidProof, State
from descent.forms import X, Y, PrimeTo, Representation, Value, factor, norm, signatures
from descent.rules import apply
from descent.search import search
from tests.test_descent import nodes

GOAL = 'x^3+y^3=z^3'


def find_action(certificate, action):
    return next(n for n in nodes(certificate['tree']) if n['action'][0] == action)


class OddSearchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = search(GOAL)
        cls.cert = json.loads(json.dumps(cls.result['certificate']))

    def test_no_extra_target_or_pythagorean_lemma(self):
        self.assertEqual(self.result['status'], 'proved')
        self.assertEqual(verify(GOAL, self.cert), self.result['depth'])
        rules = RULES - {'SQ', 'PY'}
        other = search(GOAL, reverse=True, generalize=False, rules=rules)
        self.assertNotEqual(other['certificate']['tree'], self.cert['tree'])
        self.assertEqual(verify(GOAL, other['certificate'], rules=rules), other['depth'])

    def test_names_and_exponents_are_not_fixed(self):
        source = 'A^3+B^3=C^6'
        cert = search(source)['certificate']
        self.assertEqual(list(cert['map'].values()), ['C^2'])
        verify(source, cert)

    def test_unsupported_does_not_mean_impossible(self):
        # 原方程有解 (1, 2, 3)，不能仅凭左侧有奇次幂而判矛盾。
        r = search('a^3+b^3=c^2', max_depth=100)
        self.assertEqual(r['status'], 'unknown')
        self.assertTrue(r['exhausted'])
        self.assertLess(r['attempts'][-1]['limit'], 100)

    def test_rule_removal_stops_search_and_replay(self):
        for rule in ('FACTOR', 'NORM', 'POWER', 'MOD'):
            with self.subTest(rule=rule):
                permitted = RULES - {rule}
                self.assertEqual(search(GOAL, rules=permitted)['status'], 'unknown')
                with self.assertRaises(InvalidProof):
                    verify(GOAL, self.cert, rules=permitted)

    def test_all_norm_coefficients_are_required(self):
        cert = deepcopy(self.cert)
        branches = find_action(cert, 'NORM')['branches']
        self.assertEqual(set(branches), {'(1,-1)', '(1,2)', '(2,1)'})
        del branches['(2,1)']
        with self.assertRaisesRegex(InvalidProof, '覆盖'):
            verify(GOAL, cert)

    def test_reject_invalid_modulus_or_loss_of_coprimality(self):
        cert = deepcopy(self.cert)
        find_action(cert, 'ORIENT')['action'][2] = 5
        with self.assertRaisesRegex(InvalidProof, '不能确定'):
            verify(GOAL, cert)
        cert = deepcopy(self.cert)
        fact = next(f for f in find_action(cert, 'NORM')['facts'] if f['by'] == 'MOD')
        fact['fact'] = 'gcd(F, 3) = 3'
        with self.assertRaisesRegex(InvalidProof, '前提'):
            verify(GOAL, cert)

    def test_reject_jump_from_signed_coordinates_to_positive_solution(self):
        cert = deepcopy(self.cert)
        node = find_action(cert, 'ABS')
        node['branches']['next']['facts'] = [row for row in node['branches']['next']['facts']
                                              if row['by'] != 'EQ']
        with self.assertRaisesRegex(InvalidProof, '前提'):
            verify(GOAL, cert)


class FormTests(unittest.TestCase):
    def test_factor_arbitrary_linear_forms_and_keep_nonlinear_part(self):
        h = (2*X - 3*Y)*(X**2 + Y**2)
        self.assertEqual(factor(7*h), (7, (2*X-3*Y,), X**2+Y**2))
        self.assertEqual(factor(X**5+Y**5)[1], (X+Y,))

    def test_signatures_do_not_assume_a_divisible_leg(self):
        self.assertEqual(signatures(3, 3), {(True, False, False), (False, True, False),
                                            (False, False, True)})
        self.assertIn((False, False, False), signatures(3, 5))

    def test_non_unimodular_linear_factors_are_not_automatically_coprime(self):
        state = State(parse(GOAL), RULES)
        pair = ('a', 'b')
        state.add(Coprime(*pair), 'COP')
        # 即使 a,b 互素，a+b 与 a-b 仍可同为偶数。
        i = state.add(Value(pair, (X+Y)*(X-Y), 1, 'z', 3), 'EQ')
        with self.assertRaisesRegex(InvalidProof, '行列式'):
            apply(state, ('ABS', i))

    def test_norm_images_cover_known_integer_pairs_for_even_and_odd_powers(self):
        # 直接枚举已知数值解，不用参数化生成测试输入。
        for t, p, k in [(-1, 3, 3), (0, 2, 2), (1, 3, 5)]:
            state = State(parse(GOAL), RULES)
            state.add(Coprime('a', 'b'), 'COP')
            state.add(PrimeTo('f', p), 'MOD')
            i = state.add(Value(('a', 'b'), norm(t, X, Y), p, 'f', k), 'EQ')
            cases = apply(state, ('NORM', i))
            images = [next(child.facts(Representation))[1].images for child in cases.values()]
            coords = list(product(range(-12, 13), repeat=2))
            def q(a, b):
                return a*a + t*a*b + b*b
            # f=1 也覆盖单位。其余小值用于核对非平凡参数。
            for f in range(1, 10):
                if gcd(p, f) != 1:
                    continue
                known = {(a, b) for a, b in coords if gcd(a, b) == 1 and q(a, b) == p*f**k}
                generated = {(left.value(u, v), right.value(u, v))
                             for left, right in images for u, v in coords if q(u, v) == f}
                self.assertLessEqual(known, generated)
                self.assertTrue(all(q(a, b) == p*f**k for a, b in generated))
