import json
import unittest
from copy import deepcopy

from descent.algebra import Equation, Term, parse, var
from descent.check import verify
from descent.facts import RULES, Common, InvalidProof, State
from descent.report import markdown
from descent.rules import apply
from descent.search import search
from tests.test_descent import nodes


GOAL = 'x^4+y^2=z^4'


class MixedSearchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = search(GOAL)
        cls.cert = json.loads(json.dumps(cls.result['certificate']))

    def test_covers_both_parities_with_only_the_original_equation(self):
        self.assertEqual(self.result['status'], 'proved')
        self.assertEqual(verify(GOAL, self.cert), 11)
        self.assertEqual(list(self.cert['map'].values()), ['z'])
        self.assertIn('平方差', markdown(self.result))
        other = search(GOAL, generalize=False, reverse=True)
        self.assertEqual(verify(GOAL, other['certificate']), 11)
        self.assertNotEqual(other['certificate']['tree']['action'], self.cert['tree']['action'])

    def test_reordered_terms_and_a_different_exponent(self):
        source = 'A^2+P^4=Z^8'
        cert = search(source)['certificate']
        self.assertEqual(list(cert['map'].values()), ['Z^2'])
        verify(source, cert)

    def test_no_false_proof_for_solvable_relaxation(self):
        # 2⁴ + 3² = 5²。按两次幂底数的公因子约分会产生非整数。
        r = search('x^4+y^2=z^2')
        self.assertEqual(r['status'], 'unknown')
        self.assertIsNone(r['certificate'])

    def test_missing_rule_or_swapped_premises(self):
        rules = RULES - {'CONJ'}
        self.assertEqual(search(GOAL, rules=rules)['status'], 'unknown')
        with self.assertRaisesRegex(InvalidProof, 'CONJ'):
            verify(GOAL, self.cert, rules=rules)
        bad = deepcopy(self.cert)
        node = next(n for n in nodes(bad['tree']) if n['action'][0] == 'CONJ')
        node['action'][1:] = reversed(node['action'][1:])
        with self.assertRaisesRegex(InvalidProof, 'CONJ'):
            verify(GOAL, bad)

    def test_reject_missing_unequal_parity_case(self):
        bad = deepcopy(self.cert)
        parity = next(n for n in nodes(bad['tree']) if n['action'][0] == 'PARITY')
        del parity['branches']['01']
        with self.assertRaisesRegex(InvalidProof, '分支'):
            verify(GOAL, bad)


class MixedRuleTests(unittest.TestCase):
    def test_weights_derived_from_two_terms_across_the_equality(self):
        state = State(parse('a^2+b^6=c^6'), RULES)
        common = apply(state, ('GCD', 1))['>1']
        i, fact = next(common.facts(Common))
        self.assertEqual({fact.a, fact.b}, {'b', 'c'})
        smaller = apply(common, ('SCALE', 1, i))['next']
        weights = {eq.rhs.atom[0]: dict(eq.lhs[0].factors)[fact.d]
                   for _, eq in smaller.facts(Equation) if eq.definition}
        self.assertEqual(weights, {'a': 3, 'b': 1, 'c': 1})

    def test_insufficient_divisibility(self):
        # 若只知道 d² 整除 a⁴，不能对 a 约去 d。
        state = State(parse('a^4+b^2=c^2'), RULES)
        common = apply(state, ('GCD', 1))['>1']
        with self.assertRaisesRegex(InvalidProof, '约分条件'):
            apply(common, ('SCALE', 1, 2))

    def test_product_identity_on_arbitrary_monomials(self):
        u, v, s, t = var('u', 3), var('v'), var('s'), var('t')
        first = Equation((s, v), u)
        second = Equation((u, v), t)
        combined = first.conjugate_product(second)
        self.assertEqual(combined, Equation((s*t, v**2), var('u', 6)))
        self.assertIsNone(first.conjugate_product(Equation((u, var('w')), t)))

    def test_product_must_be_an_exact_positive_power(self):
        goal = parse(GOAL)
        product = var('u', 2)*var('v', 2)
        eq = Equation((product, var('w', 4)), var('r', 4))
        roots = eq.witnesses(goal)
        self.assertEqual(roots, {'x': var('w'), 'y': var('u')*var('v'), 'z': var('r')})
        self.assertEqual(goal.replace(roots), eq)
        for term in (product*var('v'), Term(product.factors, 2)):
            self.assertIsNone(Equation((term, var('w', 4)), var('r', 4)).witnesses(goal))
