import copy
import json
import unittest
from unittest.mock import patch

from descent.factorproof import derive, proposals
from descent.facts import InvalidProof
from descent.logic import premises
from descent.statement import Fact, parse_problem


class FactorProofTests(unittest.TestCase):
    def certificate(self, goal, given='', domain='real'):
        problem = parse_problem(goal, given, domain)
        lines = premises(problem)
        step = next(proposals(problem, lines), None)
        self.assertIsNotNone(step)
        step = json.loads(json.dumps(step))
        sources = [lines[i-1].fact for i in step['refs']]
        with patch('descent.factorproof._positive_product', side_effect=AssertionError('核验不应搜索因子')), \
                patch('descent.strategies.reductions', side_effect=AssertionError('核验不应搜索等式')):
            fact, detail = derive(problem, step, sources)
        self.assertEqual(fact, problem.goal.fact)
        return problem, step, sources, detail

    def test_factorization_after_elimination(self):
        problem, step, sources, detail = self.certificate(
            '(a^2+b^2+c^2)^3>=54*a^2*b^2*c^2', 'a+b+c=0')
        self.assertEqual(step['refs'], [1])
        self.assertEqual(step['coefficient'], '2')
        self.assertEqual([f['kind'] for f in step['factors']], ['square'] * 3)
        self.assertIn('解得 $a = -b - c$', detail)
        self.assertIn('(b - c)^2', detail)
        self.assertIn('(2*b + c)^2', detail)
        self.assertIn('(b + 2*c)^2', detail)
        self.assertLess(len(detail), 300)

    def test_factorization_is_not_specific_to_original_variables_and_coefficients(self):
        self.certificate('(2u^2+2v^2+2w^2)^3>=432*u^2*v^2*w^2', 'u+v+w=0')
        self.certificate('(x^2+5xy-y^2)^2>=0')
        self.certificate('(2x+3y)^2*(x^2+y^2)>=0')
        self.certificate('(3x-1)^2*(x^2+1)>=0')
        self.certificate('0<=(x-y)^2*(x^2+y^2)')
        self.certificate('x*(x-y)^2*(x^2+y^2)>=0', domain='natural')

    def test_successive_elimination(self):
        _, step, _, detail = self.certificate('(x-y)^2*(x^2+y^2)+(w-x)^2*z+(z-y)*x>=0',
                                             'w=x; z=y')
        self.assertEqual(step['refs'], [1, 2])
        self.assertIn('解得', detail)

    def test_rejects_changed_certificate(self):
        problem, step, sources, _ = self.certificate(
            '(a^2+b^2+c^2)^3>=54*a^2*b^2*c^2', 'a+b+c=0')
        for field, change in [('coefficient', '-2'), ('coefficient', '3'), ('refs', []),
                              ('multipliers', [{'': '1'}]),
                              ('factors', [{'kind': 'square', 'base': {'x': '1'}}]),
                              ('factors', [{'kind': 'monomials', 'base': {'b': '1'}}])]:
            with self.subTest(field=field, change=change):
                wrong = copy.deepcopy(step)
                wrong[field] = change
                with self.assertRaises(InvalidProof):
                    derive(problem, wrong, sources)
        with self.assertRaises(InvalidProof):
            derive(problem, step, [Fact(sources[0].p, '>=')])

    def test_does_not_propose_unproved_signs(self):
        for goal in ('-(x-y)^4>=0', '(x-y)^2*(x^2-y^2)>=0', 'x*(x-y)^2*(x^2+y^2)>=0'):
            with self.subTest(goal=goal):
                problem = parse_problem(goal)
                self.assertEqual(list(proposals(problem, premises(problem))), [])
