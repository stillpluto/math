"""通用同余晋升与序关系接入：正例、缺条件、篡改与预算。"""
import copy
import json
import unittest
from fractions import Fraction

from descent import qresidue, qroots
from descent.qformula import atom, formula_from_json, formula_to_json, parse_given, predicate
from descent.statement import ONE, mono

PYTH_GOAL = 'exists m: exists n: (a+n^2=m^2 ∧ 2*m*n=b ∧ m^2+n^2=c)'
PYTH_ORDER_GOAL = ('exists m: exists n: (a+n^2=m^2 ∧ 2*m*n=b ∧ m^2+n^2=c ∧ m>n ∧ n>0)')
PYTH_EXPLICIT = 'a^2+b^2=c^2;gcd(a,b)=1;2|b;2|a-1'
PYTH_ONE_EVEN = 'a^2+b^2=c^2;gcd(a,b)=1;2|b'


def _gcd_predicate(a, b):
    return predicate('gcd', mono(a), mono(b), dict(ONE))


def _find(promoted, modulus, poly):
    for goal, node in promoted:
        if goal.modulus == modulus and goal.p == {k: Fraction(v) for k, v in poly.items()}:
            return goal, node
    return None


class TestResiduePromote(unittest.TestCase):
    def setUp(self):
        self.gamma = tuple(parse_given('a^2+b^2=c^2;2|b')) + (_gcd_predicate('a', 'b'),)
        self.promoted = qresidue.promote(self.gamma, 'positive')

    def test_coprime_and_one_even_forces_other_odd(self):
        found = _find(self.promoted, 2, {'a': 1, '': -1})
        self.assertIsNotNone(found, self.promoted)
        goal, node = found
        self.assertEqual(node['rule'], 'residue_fact')
        self.assertIs(qresidue.verify(node, self.gamma, 'positive', goal), True)
        node2 = json.loads(json.dumps(node))
        self.assertIs(qresidue.verify(node2, self.gamma, 'positive', formula_from_json(formula_to_json(goal))), True)

    def test_projection_to_divisor(self):
        # 模 8 枚举下 b 模 4 唯一为 0（投影），模 4 直接枚举并不唯一。
        found = _find(self.promoted, 4, {'b': 1})
        self.assertIsNotNone(found)
        goal, node = found
        self.assertEqual(node['enum_modulus'], 8)
        self.assertIs(qresidue.verify(node, self.gamma, 'positive', goal), True)
        found8 = _find(self.promoted, 8, {'aa': 1, '': -1})
        self.assertIsNotNone(found8)
        self.assertIs(qresidue.verify(found8[1], self.gamma, 'positive', found8[0]), True)

    def test_missing_gcd_no_promotion(self):
        gamma = tuple(parse_given('a^2+b^2=c^2;2|b'))
        promoted = qresidue.promote(gamma, 'positive')
        self.assertIsNone(_find(promoted, 2, {'a': 1, '': -1}))
        self.assertIsNone(_find(promoted, 2, {'a': 1}))

    def test_from_polynomial_divisibility(self):
        gamma = tuple(parse_given('2|a;2|a+b'))
        promoted = qresidue.promote(gamma, 'integer')
        found = _find(promoted, 2, {'b': 1})
        self.assertIsNotNone(found)
        self.assertIs(qresidue.verify(found[1], gamma, 'integer', found[0]), True)
        found_sum = _find(promoted, 2, {'a': 1, 'b': 1})
        self.assertIsNotNone(found_sum)
        self.assertIs(qresidue.verify(found_sum[1], gamma, 'integer', found_sum[0]), True)

    def test_divides_predicate_goal(self):
        goal = predicate('divides', {'': Fraction(2)}, mono('b'))
        gamma = (goal,)
        promoted = qresidue.promote(gamma, 'positive')
        found = _find(promoted, 2, {'b': 1})
        self.assertIsNotNone(found)
        self.assertIs(qresidue.verify(found[1], gamma, 'positive', goal), True)

    def test_empty_legal_set_never_promotes(self):
        gamma = (tuple(parse_given('a^2+b^2=c^2;2|a;2|b'))
                 + (_gcd_predicate('a', 'b'),))
        self.assertEqual(qresidue.promote(gamma, 'positive'), [])
        # 借用别处节点的伪证在该前提下也必须被拒。
        _goal, node = _find(self.promoted, 2, {'a': 1, '': -1})
        with self.assertRaises(ValueError):
            qresidue.verify(node, gamma, 'positive', _goal)

    def test_tampered_node_rejected(self):
        goal, node = _find(self.promoted, 2, {'a': 1, '': -1})

        def expect(mutate):
            bad = copy.deepcopy(node)
            mutate(bad)
            with self.assertRaises(ValueError):
                qresidue.verify(bad, self.gamma, 'positive', goal)

        expect(lambda b: b.__setitem__('residue', 0))
        expect(lambda b: b.__setitem__('modulus', 4))
        expect(lambda b: b.__setitem__('poly', {'a': '1', 'b': '1'}))
        expect(lambda b: b.__setitem__('vars', ['a', 'b']))
        expect(lambda b: b.__setitem__('premises', [0]))
        expect(lambda b: b.__setitem__('enum_modulus', 3))
        expect(lambda b: b.__setitem__('enum_modulus', 0))
        expect(lambda b: b.__setitem__('extra', 1))
        expect(lambda b: b.__delitem__('vars'))
        expect(lambda b: b.__setitem__('rule', 'guess'))

    def test_wrong_goal_and_domain_rejected(self):
        goal, node = _find(self.promoted, 2, {'a': 1, '': -1})
        with self.assertRaises(ValueError):
            qresidue.verify(node, self.gamma, 'positive', atom(mono('a'), '|', 2))
        with self.assertRaises(ValueError):
            qresidue.verify(node, self.gamma, 'positive', atom({'a': Fraction(1), '': Fraction(-1)}, '=', 0))
        with self.assertRaises(ValueError):
            qresidue.verify(node, self.gamma, 'real', goal)
        with self.assertRaises(ValueError):
            qresidue.verify(node, self.gamma, 'positive', atom({'a': Fraction(1), 'b': Fraction(1)}, '|', 2))

    def test_enumeration_budget(self):
        poly = {ch: Fraction(1) for ch in 'abcdefghij'}
        gamma = (atom(poly, '|', 8),)
        self.assertEqual(qresidue.promote(gamma, 'positive', moduli=(8,)), [])
        fake = {'rule': 'residue_fact', 'poly': {'a': '1'}, 'modulus': 8, 'residue': 0,
                'enum_modulus': 8, 'vars': list('abcdefghij'), 'premises': [0]}
        with self.assertRaises(ValueError):
            qresidue.verify(fake, gamma, 'positive', atom(mono('a'), '|', 8))

    def test_real_domain_no_promotion(self):
        self.assertEqual(qresidue.promote(self.gamma, 'real'), [])


class TestQRrootsPromotionAndOrder(unittest.TestCase):
    def assertProved(self, goal, given):
        proof = qroots.try_prove(goal, given, 'positive')
        self.assertIsNotNone(proof, f'{goal} given={given}')
        self.assertIs(qroots.verify(goal, proof, given, 'positive'), True)
        proof2 = json.loads(json.dumps(proof))
        self.assertIs(qroots.verify(goal, proof2, given, 'positive'), True)
        return proof

    def test_promoted_parity_injected_with_evidence(self):
        proof = self.assertProved(PYTH_GOAL, PYTH_ONE_EVEN)
        self.assertIn('residue_facts', proof)
        atoms = [item['atom']['poly'] for item in proof['residue_facts']]
        self.assertIn({'': '-1', 'a': '1'}, atoms)

    def test_explicit_parity_old_certificate_shape_retained(self):
        proof = self.assertProved(PYTH_GOAL, PYTH_EXPLICIT)
        self.assertEqual(set(proof), {'kind', 'source', 'evidence', 'witnesses', 'roots', 'bijection'})

    def test_mod4_and_mod8_promote_parity(self):
        for given in ('a^2+b^2=c^2;gcd(a,b)=1;4|b', 'a^2+b^2=c^2;gcd(a,b)=1;8|b'):
            with self.subTest(given=given):
                proof = self.assertProved(PYTH_GOAL, given)
                self.assertIn('residue_facts', proof)

    def test_gcd_reversed_and_uppercase(self):
        proof = self.assertProved(PYTH_GOAL, 'a^2+b^2=c^2;1=GCD(b,a);2|b;2|a-1')
        self.assertEqual(set(proof), {'kind', 'source', 'evidence', 'witnesses', 'roots', 'bijection'})

    def test_long_names_compiled_jointly(self):
        goal = ('exists aa: exists bb: (a+bb^2=aa^2 ∧ 2*aa*bb=b ∧ aa^2+bb^2=c ∧ aa>bb)')
        given = 'a^2+b^2=c^2;gcd(a,b)=1;4|b'
        proof = self.assertProved(goal, given)
        self.assertIn('residue_facts', proof)
        self.assertIn('order', proof)
        goal2 = ('exists mm: exists nn: (alpha+nn^2=mm^2 ∧ 2*mm*nn=beta '
                 '∧ mm^2+nn^2=gamma ∧ mm>nn ∧ nn>0)')
        given2 = 'alpha^2+beta^2=gamma^2;GCD(alpha,beta)=1;4|beta'
        proof2 = self.assertProved(goal2, given2)
        self.assertIn('residue_facts', proof2)

    def test_no_parity_and_no_gcd_rejected(self):
        self.assertIsNone(qroots.try_prove(PYTH_GOAL, 'a^2+b^2=c^2;gcd(a,b)=1', 'positive'))
        self.assertIsNone(qroots.try_prove(PYTH_GOAL, 'a^2+b^2=c^2;2|b', 'positive'))

    def test_strict_order_proved(self):
        proof = self.assertProved(PYTH_ORDER_GOAL, PYTH_EXPLICIT)
        self.assertIn('order', proof)
        self.assertEqual(len(proof['order']), 2)

    def test_strict_order_with_promotion(self):
        proof = self.assertProved(PYTH_ORDER_GOAL, PYTH_ONE_EVEN)
        self.assertIn('residue_facts', proof)
        self.assertIn('order', proof)

    def test_nonstrict_order_proved(self):
        goal = ('exists m: exists n: (a+n^2=m^2 ∧ 2*m*n=b ∧ m^2+n^2=c ∧ m>=n ∧ n>0)')
        proof = self.assertProved(goal, PYTH_EXPLICIT)
        self.assertIn('order', proof)

    def test_reversed_order_rejected(self):
        goal = ('exists m: exists n: (a+n^2=m^2 ∧ 2*m*n=b ∧ m^2+n^2=c ∧ n>m)')
        self.assertIsNone(qroots.try_prove(goal, PYTH_EXPLICIT, 'positive'))

    def test_tampered_residue_and_order_rejected(self):
        proof = self.assertProved(PYTH_ORDER_GOAL, PYTH_ONE_EVEN)

        def expect(mutate):
            bad = copy.deepcopy(proof)
            mutate(bad)
            with self.assertRaises(ValueError):
                qroots.verify(PYTH_ORDER_GOAL, bad, PYTH_ONE_EVEN, 'positive')

        expect(lambda b: b['residue_facts'][0]['fact'].__setitem__('residue', 0))
        expect(lambda b: b['residue_facts'][0]['fact'].__setitem__('enum_modulus', 3))
        expect(lambda b: b.__delitem__('residue_facts'))
        expect(lambda b: b.__delitem__('order'))
        expect(lambda b: b['order'][0].__setitem__('difference', {'a': '-1'}))
        expect(lambda b: b['order'][0].__setitem__('exponent', 3))
        expect(lambda b: b['order'][0].__setitem__('strict', False))
        expect(lambda b: b['order'][0].__setitem__('left_expr', {'a': '1'}))
        expect(lambda b: b['order'][1].__setitem__('method', 'guess'))

    def test_arbitrary_same_power_order_entry(self):
        established = [
            {'mmmmm': Fraction(1), 'a': Fraction(-1), 'b': Fraction(-1)},
            {'nnnnn': Fraction(1), 'a': Fraction(-1)},
        ]
        left, right = {'m': Fraction(1)}, {'n': Fraction(1)}
        entry = qroots._order_entry(left, right, True, established, ['a', 'b', 'm', 'n'])
        self.assertIsNotNone(entry)
        self.assertEqual(entry['exponent'], 5)
        self.assertTrue(qroots._check_order_entry(entry, left, right, True, established, ['a', 'b', 'm', 'n']))
        bad = dict(entry, difference={'b': '-1'})
        self.assertFalse(qroots._check_order_entry(bad, left, right, True, established, ['a', 'b', 'm', 'n']))
        bad2 = dict(entry, exponent=2)
        self.assertFalse(qroots._check_order_entry(bad2, left, right, True, established, ['a', 'b', 'm', 'n']))


if __name__ == '__main__':
    unittest.main()
