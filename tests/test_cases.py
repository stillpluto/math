import copy
import itertools
import json
import unittest
from unittest.mock import patch

from descent.compress import expand_certificate
from descent.facts import InvalidProof
from descent.logic import ALL_RULES, verify
from descent.prover import prove
from descent.report import totals

GIVEN = 'a>=0,b>=0,c>=0'
AM = '(a+b+c)^3>=27abc'
SCHUR = 'a(a-b)(a-c)+b(b-a)(b-c)+c(c-a)(c-b)>=0'


class CaseTests(unittest.TestCase):
    def test_unordered_inputs_and_symmetry(self):
        for goal in (AM, SCHUR):
            for reverse in (False, True):
                with self.subTest(goal=goal, reverse=reverse):
                    result = prove(goal, given=GIVEN, reverse=reverse)
                    self.assertEqual(result['status'], 'proved')
                    cert = json.loads(json.dumps(result['certificate']))
                    self.assertEqual(cert['given'], GIVEN.split(','))
                    branches = cert['cases']['branches']
                    self.assertEqual(set(branches), {''.join(k) for k in itertools.permutations('abc')})
                    direct, = [b for b in branches.values() if 'reuse' not in b]
                    self.assertTrue(direct['definitions'])
                    self.assertTrue(direct['pivot'])
                    with patch('descent.case_search.CaseSearch.search', side_effect=AssertionError), \
                         patch('descent.strategies.solve', side_effect=AssertionError):
                        self.assertEqual(verify(goal, cert, given=GIVEN), result['depth'])

    def test_no_symmetry_requires_six_independent_branches(self):
        for goal in (AM, SCHUR):
            rules = ALL_RULES - {'SYMMETRY'}
            result = prove(goal, given=GIVEN, rules=rules)
            cert = result['certificate']
            self.assertEqual(sum('proofs' in b for b in cert['cases']['branches'].values()), 6)
            verify(goal, cert, given=GIVEN, rules=rules)

    def test_symmetry_requires_premises_as_well_as_goal(self):
        given = GIVEN+',a>=1'
        cert = prove(AM, given=given)['certificate']
        b = cert['cases']['branches']
        self.assertEqual(sum('proofs' in branch for branch in b.values()), 3)
        b['bac'] = {'reuse':'abc'}
        with self.assertRaises(InvalidProof):
            verify(AM, cert, given=given)

    def test_missing_branches_circular_reuse_and_bad_lemmas(self):
        cert = expand_certificate(prove(SCHUR, given=GIVEN)['certificate'])
        for corrupt in (lambda b: b.pop('abc'), lambda b: b.pop('cab'),
                        lambda b: b.update(acb={'reuse':'cab'}),
                        lambda b: b['abc']['definitions'].__setitem__(0,'aab'),
                        lambda b: b['abc']['definitions'].__setitem__(0,'xba'),
                        lambda b: b['abc']['proofs'].pop(),
                        lambda b: b['abc']['proofs'][-1][-1].update(weights=[], refs=[])):
            bad = copy.deepcopy(cert)
            corrupt(bad['cases']['branches'])
            with self.assertRaises(InvalidProof):
                verify(SCHUR, bad, given=GIVEN)
        for rule in ('ORDER', 'SYMMETRY', 'AUX', 'LEMMA', 'PRODUCT', 'COMBINE'):
            with self.subTest(disabled=rule), self.assertRaises(InvalidProof):
                verify(SCHUR, cert, given=GIVEN, rules=ALL_RULES-{rule})

    def test_alternative_paths_and_limits(self):
        for off in ('AUX','LEMMA'):
            result = prove(AM, given=GIVEN, rules=ALL_RULES-{off})
            self.assertEqual(result['status'], 'proved')
            verify(AM, result['certificate'], given=GIVEN, rules=ALL_RULES-{off})
        self.assertEqual(prove(AM, given=GIVEN, rules=ALL_RULES-{'ORDER'})['status'], 'unknown')
        self.assertEqual(prove(SCHUR, given=GIVEN, max_depth=2)['status'], 'unknown')
        self.assertEqual(prove('(a+b+c)^3>=28abc', given=GIVEN)['status'], 'disproved')

    def test_no_unjustified_sign_or_order_assumption(self):
        for goal, given in [('x>=y',''), ('x+y>=0','y>=0'), ('(x-y)^2>0',''),
                            ('z*(x-y)^2>=0',''), ('x^2-x>=0',''), (AM,'a>=0,b>=0')]:
            with self.subTest(goal=goal):
                result = prove(goal, given=given, rules=ALL_RULES-{'WITNESS'})
                self.assertEqual(result['status'], 'unknown')

    def test_new_variables_and_event_links(self):
        events = []
        result = prove('(x+y+z)^4>=27*x*y*z*(x+y+z)', given='x>=0,y>=0,z>=0', on_event=events.append)
        self.assertEqual(result['status'], 'proved')
        nodes, facts = {}, set()
        for event in events:
            if event['type'] != 'visit':
                continue
            if event['parent'] is not None:
                self.assertEqual(nodes[event['parent']]['depth'] + 1, event['depth'])
            nodes[event['id']] = event
            for fact in event['facts']:
                self.assertNotIn(fact['id'], facts)
                self.assertTrue(set(fact['from']) <= facts)
                facts.add(fact['id'])
        self.assertEqual(len(nodes), totals(result)['visited'])
        self.assertTrue(set(events[-1]['kept']) <= set(nodes))
