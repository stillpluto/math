import copy
import json
import unittest
from unittest.mock import patch

from descent.facts import InvalidProof
from descent.scaling import derive, proposals
from descent.statement import parse_problem


class ScalingTests(unittest.TestCase):
    def certificate(self, goal, given=''):
        problem = parse_problem(goal, given=given, domain='positive')
        step = next(proposals(problem, []))
        step = json.loads(json.dumps(step))
        with patch('descent.scaling.proposals', side_effect=AssertionError('核验不得调用搜索')):
            fact, detail = derive(problem, step)
        self.assertEqual(fact, problem.goal.fact)
        self.assertIn('最小矛盾', detail)
        return problem, step, detail

    def test_homogeneous_polynomial_scaling(self):
        for goal in ('x^2+y^2!=3*z^2', '3*p^4 != q^4+r^4', 'u^100!=23*v^100',
                     'x^2+xy+y^2!=2*z^2', 'a^2+b^2+c^2!=7*d^2', '2*m^2+2*n^2!=42*p^2'):
            with self.subTest(goal=goal):
                self.certificate(goal)

    def test_stages_preserve_previous_divisibility_and_zero_residue(self):
        problem, step, detail = self.certificate('u^2+v^2!=21*w^2', given='u>=2')
        self.assertEqual(step['factor'], 3)
        self.assertEqual(step['stages'], [{'modulus': 3, 'divisors': [3, 3, 1]},
                                          {'modulus': 9, 'divisors': [3, 3, 3]}])
        self.assertIn('81 种剩余类', detail)
        self.assertIn('其中 27 种', detail)
        # 模 3 的相容剩余类包括 (0,0,0)，且无法约束第三个坐标。
        wrong = copy.deepcopy(step)
        wrong['stages'][0]['divisors'][2] = 3
        with self.assertRaises(InvalidProof):
            derive(problem, wrong)

    def test_replay_rejects_invalid_claims(self):
        problem, step, _ = self.certificate('x^2+y^2!=3*z^2')
        for field, value in [('factor', 4), ('factor', True), ('refs', [1]),
                             ('stages', [{'modulus': 3, 'divisors': [3, 3, 3]}]),
                             ('stages', [{'modulus': 4, 'divisors': [4, 4, 4]}]),
                             ('stages', [{'modulus': 1000000, 'divisors': [2, 2, 2]}]),
                             ('stages', []), ('op', 'OTHER')]:
            with self.subTest(field=field, value=value), self.assertRaises(InvalidProof):
                derive(problem, {**step, field: value})
        satisfiable = parse_problem('x^2+y^2!=13*z^2', domain='positive')
        with self.assertRaises(InvalidProof):
            derive(satisfiable, step)

    def test_no_certificate_for_unsupported_or_satisfiable_problems(self):
        _, cert, _ = self.certificate('x^2+y^2!=3*z^2')
        for goal, domain in [('x^2+y^2!=3*z^2', 'integer'), ('x^2+y^2!=3*z^2', 'natural'),
                             ('x^2+y^2!=3*z^2', 'real'), ('x^2+y^2!=3*z^2+1', 'positive'),
                             ('x^2+y^2 != z^2', 'positive'), ('x^2+y^2!=13*z^2', 'positive'),
                             ('x^2!=4*y^2', 'positive'), ('x^2+y^2=3*z^2', 'positive'),
                             ('sum(k,1,n,k)!=x^2', 'positive'), ('x^2/2!=3*y^2', 'positive')]:
            with self.subTest(goal=goal, domain=domain):
                problem = parse_problem(goal, domain=domain)
                self.assertEqual(list(proposals(problem, [])), [])
                with self.assertRaises(InvalidProof):
                    derive(problem, cert)
