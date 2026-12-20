import json
import unittest
from copy import deepcopy
from itertools import combinations
from math import gcd

from descent.algebra import Equation, Term, parse, var
from descent.check import verify
from descent.facts import RULES, Coprime, InvalidProof, Parity, State, saturate
from descent.rules import apply
from descent.search import search

GOAL = 'x^4 + y^4 = t^4'


def nodes(tree):
    yield tree
    for child in tree['branches'].values():
        if 'mirror' not in child:
            yield from nodes(child)


class SearchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = search(GOAL, max_depth=10)
        cls.proof = json.loads(json.dumps(cls.result['certificate']))

    def test_original_input_to_verified_descent(self):
        self.assertEqual(self.result['status'], 'proved')
        self.assertEqual(verify(GOAL, self.proof), 10)
        self.assertEqual(parse(self.proof['candidate']).rhs.atom[1], 2)
        self.assertTrue(any(a['backtracks'] for a in self.result['attempts']))
        self.assertEqual({a['limit'] for a in self.result['attempts']}, set(range(11)))
        self.assertEqual(search(GOAL, max_depth=0)['status'], 'unknown')

    def test_reversing_choices_changes_the_proof(self):
        other = search(GOAL, reverse=True)['certificate']
        self.assertEqual(verify(GOAL, other), 10)
        self.assertNotEqual(other['tree']['action'], self.proof['tree']['action'])

    def test_new_names_and_different_rhs_exponent(self):
        source = 'R^4 + A^4 = Z^6'
        result = search(source)
        self.assertEqual([parse(c).rhs.atom[1] for c in result['candidates']], [2, 3, 6])
        cert = result['certificate']
        self.assertEqual(list(cert['map'].values()), ['Z^3'])
        verify(source, cert)

    def test_no_generalization_has_no_proof_at_this_budget(self):
        restricted = search(GOAL, generalize=False)
        self.assertEqual(restricted['status'], 'unknown')
        self.assertEqual(len(restricted['candidates']), 1)

    def test_solvable_equations_are_not_refuted(self):
        # 分别有 (3,4,5)、(3,2,5) 两个小解。
        for goal in ('a^2+b^2=c^2', 'a^2+b^4=c^2'):
            with self.subTest(goal=goal):
                self.assertEqual(search(goal)['status'], 'unknown')

    def test_rule_dependency_in_both_directions(self):
        rules = RULES - {'SQ'}
        self.assertEqual(search(GOAL, rules=rules)['status'], 'unknown')
        with self.assertRaisesRegex(InvalidProof, 'PY.*SQ'):
            verify(GOAL, self.proof, rules=rules)

    def test_reject_unrelated_or_incorrectly_mapped_goal(self):
        with self.assertRaises(InvalidProof):
            verify('x^2+y^2=t^2', self.proof)
        cert = deepcopy(self.proof)
        cert['map'][next(iter(cert['map']))] = 't'
        with self.assertRaisesRegex(InvalidProof, '映射'):
            verify(GOAL, cert)

    def test_reject_missing_case_or_false_symmetry(self):
        cert = deepcopy(self.proof)
        gcd_node = next(n for n in nodes(cert['tree']) if n['action'][0] == 'GCD')
        del gcd_node['branches']['>1']
        with self.assertRaisesRegex(InvalidProof, '覆盖'):
            verify(GOAL, cert)
        gcd_node['branches']['>1'] = {'mirror': '=1'}
        with self.assertRaises(InvalidProof):
            verify(GOAL, cert)

    def test_reject_lost_coprimality_before_second_parameterization(self):
        cert = deepcopy(self.proof)
        py = [n for n in nodes(cert['tree']) if n['action'][0] == 'PY'][1]
        cp_id = py['branches']['next']['facts'][0]['from'][1]
        py['facts'] = [f for f in py['facts'] if f['id'] != cp_id]
        with self.assertRaisesRegex(InvalidProof, '前提'):
            verify(GOAL, cert)

    def test_reject_non_strict_chain_and_wrong_equation(self):
        cert = deepcopy(self.proof)
        close = next(n['action'] for n in nodes(cert['tree']) if n['action'][0] == 'MIN')
        original = deepcopy(close)
        for edge in close[2]:
            if edge[1] == '<':
                edge[1] = '<='
        with self.assertRaises(InvalidProof):
            verify(GOAL, cert)
        close[:] = original
        close[1] = 1  # 最初的方程本身无法与新解的下降链拼接。
        with self.assertRaises(InvalidProof):
            verify(GOAL, cert)


class RuleTests(unittest.TestCase):
    def test_two_primitive_triples_from_known_values(self):
        # x=3，(x²,b,c)=(9,40,41)。此处不假设 40 是平方。
        state = State(Equation((var('x', 4), var('b', 2)), var('c', 2)), RULES)
        state.add(Coprime('b', 'x'), 'GCD', 1)
        state.add(Parity('x', 1), 'CASE', 1)
        state = saturate(state)
        values = {'x': 3, 'b': 40, 'c': 41}
        idx = 1
        for pair in [(5, 4), (2, 1)]:
            state = apply(state, ('PY', idx))['next']
            new = state.records[state.start:]
            values.update(zip(sorted(state.names - values.keys()), pair))
            for record in new:
                eq = record.fact
                if isinstance(eq, Equation):
                    poly = eq.replace({x: Term((), n) for x, n in values.items()})
                    self.assertEqual(poly.polynomial(), {})
            idx = state.ref(new[0].fact)
        self.assertFalse(any(eq.rhs == var('b') and eq.lhs[0].atom for _, eq in state.facts(Equation)))

    def test_product_requires_pairwise_coprimality(self):
        for values, allowed in [((4, 9, 25), True), ((6, 10, 15), False)]:
            assignment = dict(zip('abc', values))
            state = State(Equation((var('a')*var('b')*var('c'),), var('h', 2)), RULES)
            for x, y in combinations(assignment, 2):
                if gcd(assignment[x], assignment[y]) == 1:
                    state.add(Coprime(x, y), 'GCD', 1)
            if allowed:
                child = apply(state, ('SQ', 1))['next']
                self.assertEqual({r.fact.rhs for r in child.records[child.start:] if r.rule == 'SQ'},
                                 {var(x) for x in assignment})
            else:
                with self.assertRaisesRegex(InvalidProof, '缺少前提'):
                    apply(state, ('SQ', 1))

    def test_constant_square_extracts_only_its_root(self):
        state = State(Equation((Term((('a', 1), ('b', 1)), 4),), var('t', 2)), RULES)
        child = apply(state, ('CANCEL', 1))['next']
        divided = child.records[child.start].fact
        self.assertEqual(divided.lhs[0].coeff, 2)
        self.assertEqual(divided.rhs, var('t'))

    def test_no_fractional_rescaling(self):
        state = State(parse('a^3+b^3=c^2'), RULES)
        common = apply(state, ('GCD', 1))['>1']
        with self.assertRaisesRegex(InvalidProof, '约分条件'):
            apply(common, ('SCALE', 1, 2))
