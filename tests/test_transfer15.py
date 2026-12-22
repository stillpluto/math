"""阶段15: 多项平方迁移、因子根、签名拆分与脱库重放回归。

训练只用 tests.phase15_training.TRAINING (与阶段14盲题分离);
盲题文件只作诊断回归, 绝不入训。
"""
import json
import time
import unittest
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

from descent import lemma_squares
from descent.lemma_bank import LemmaBank, signature, signatures
from descent.lemma_search import search
from descent.proofcheck import InvalidProof, replay, verify
from descent.statement import add, mono, mul_unchecked, parse_problem, show
from tests.phase15_training import TRAINING

ROOT = Path(__file__).resolve().parent.parent
DEADLINE = 3.0


def _square(body):
    body = {k: Fraction(v) for k, v in body.items()}
    return mul_unchecked(body, body)


def _goal(poly, given='', domain='real'):
    return show(poly) + '>=0', given, domain


def _train(cases):
    bank = LemmaBank()
    for case in cases:
        q = dict(goal=case['goal'], given=case.get('given', ''),
                 domain=case.get('domain', 'real'))
        problem = parse_problem(**q)
        found = search(problem, bank, mode='discover',
                       deadline=time.monotonic() + 2)
        if not found:
            raise AssertionError(f"训练题冷发现失败: {q['goal']}")
        cert = dict(goal=problem.goal.source,
                    given=problem.header()['given'], domain=problem.domain,
                    proof=found[0])
        bank.learn(**q, certificate=cert)
    return bank


def _node(body):
    return {'rule': 'sos', 'multiplier': None,
            'squares': [{'weight': '1',
                         'poly': {k: str(Fraction(v)) for k, v in body.items()}}]}


class TrainingDataTests(unittest.TestCase):
    def test_training_disjoint_from_phase14_blind(self):
        blind = {c['goal'] for c in json.loads(
            (ROOT / 'tests' / 'phase14_holdout.json').read_text())}
        self.assertFalse({c['goal'] for c in TRAINING} & blind)
        for case in TRAINING:
            self.assertEqual(set(case), {'goal', 'given', 'domain'})

    def test_training_learns_multi_square_patterns(self):
        bank = _train(TRAINING)
        keys = bank.lookup({})
        self.assertIn(('sos3', (Fraction(-1), Fraction(-1), Fraction(1))), keys)
        self.assertIn(('sos3', (Fraction(-1, 2), Fraction(-1, 2), Fraction(1))), keys)
        self.assertIn(('sos4', (Fraction(-1), Fraction(-1), Fraction(1), Fraction(1))), keys)
        self.assertIn(('sos', Fraction(-1)), keys)


class MultiSquareTransferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bank = _train(TRAINING)

    def _check(self, poly, body, extra=None):
        goal, given, domain = _goal(poly)
        problem = parse_problem(goal, given, domain)
        found = search(problem, self.bank, mode='transfer',
                       deadline=time.monotonic() + DEADLINE)
        self.assertIsNotNone(found, goal)
        node, evidence = found
        self.assertEqual(evidence['phase'], 'transfer')
        self.assertTrue(evidence['lemma_sources'])
        self.assertTrue(all(s is not None for s in evidence['lemma_sources']))
        bodies = []
        cur = node
        while cur['rule'] == 'lemma':
            bodies.append(cur['lemma_proof'])
            cur = cur['child']
        self.assertTrue(any(
            signature(b) == signature(_node(body))
            for b in bodies if b['rule'] == 'sos' and b['squares']), bodies)
        # 脱库重放: 删除库后原 verify 仍通过, 篡改系数必被拒。
        cert = dict(goal=problem.goal.source,
                    given=problem.header()['given'], domain=domain,
                    proof=json.loads(json.dumps(node)))
        verify(goal, cert, given, domain)
        cert['proof']['lemma_proof']['squares'][0]['poly'][
            sorted(cert['proof']['lemma_proof']['squares'][0]['poly'])[0]] = '7'
        with self.assertRaises(InvalidProof):
            verify(goal, cert, given, domain)
        return evidence

    def test_trinomial_new_roots_degrees(self):
        body = {'uuu': 1, 'vvv': 1, 'www': -1}
        poly = add(_square(body), mono('tttttt'))
        self._check(poly, {k: Fraction(v) for k, v in body.items()})

    def test_trinomial_coeffs_1_minus2_1_new_roots(self):
        body = {'ppp': 1, 'qqq': -2, 'rrr': 1}
        poly = add(_square(body), mono('ssssss'))
        self._check(poly, {k: Fraction(v) for k, v in body.items()})

    def test_quadrinomial_new_roots(self):
        body = {'aa': 1, 'bb': 1, 'cc': -1, 'dd': -1}
        poly = add(_square(body), mono('eeeeee'))
        self._check(poly, {k: Fraction(v) for k, v in body.items()})

    def test_transfer_uses_no_discovery_and_fewer_candidates(self):
        poly = add(_square({'uuu': 1, 'vvv': 1, 'www': -1}), mono('tttttt'))
        goal, given, domain = _goal(poly)
        problem = parse_problem(goal, given, domain)
        with patch('descent.lemma_squares.discover', side_effect=AssertionError), \
             patch('descent.lemma_squares.discover_factors', side_effect=AssertionError), \
             patch('descent.lemma_weights.discover', side_effect=AssertionError):
            warm = search(problem, self.bank, mode='transfer',
                          deadline=time.monotonic() + DEADLINE)
        self.assertIsNotNone(warm)
        cold = search(problem, LemmaBank(), mode='discover',
                      deadline=time.monotonic() + DEADLINE)
        self.assertIsNotNone(cold)
        self.assertLess(warm[1]['lemma_candidates_tried'],
                        cold[1]['lemma_candidates_tried'])
        self.assertEqual(len(self.bank.records()), len(TRAINING))

    def test_empty_bank_transfer_fails(self):
        poly = add(_square({'uuu': 1, 'vvv': 1, 'www': -1}), mono('tttttt'))
        problem = parse_problem(*_goal(poly)[0:1], '', 'real') \
            if False else parse_problem(_goal(poly)[0], '', 'real')
        self.assertIsNone(search(problem, LemmaBank(), mode='transfer',
                                 deadline=time.monotonic() + DEADLINE))


class MultiSquareUnitTests(unittest.TestCase):
    def test_discover_and_transfer_trinomial_direct(self):
        body = {'x': Fraction(1), 'y': Fraction(1), 'z': Fraction(-1)}
        target = _square(body)
        outer, inner = ['xx', 'yy', 'zz'], ['xy', 'xz', 'yz']
        deadline = time.monotonic() + 5
        found = list(lemma_squares.discover(target, outer, inner, deadline=deadline))
        self.assertIn(target, [p for p, _n in found])
        for poly, node in found:
            replay(node, poly, {'x': 'real', 'y': 'real', 'z': 'real'}, [], '>=')
        key = signature(_node(body))
        self.assertEqual(key[0], 'sos3')
        moved = list(lemma_squares.transfer(target, outer, inner, [],
                                            deadline=deadline, patterns=[key[1]]))
        self.assertIn(target, [p for p, _n in moved])
        # 无模式时迁移不得自行猜系数 (纯多项目标也不行)。
        self.assertEqual(list(lemma_squares.transfer(
            target, outer, inner, [], deadline=deadline)), [])
        self.assertEqual(list(lemma_squares.discover(
            target, outer, inner, deadline=time.monotonic() - 1)), [])

    def test_factor_root_binomial_direct(self):
        body = {'xy': Fraction(1), 'x': Fraction(-1)}
        target = _square(body)  # x^2*y^2 + x^2 - 2*x^2*y
        deadline = time.monotonic() + 5
        found = list(lemma_squares.discover_factors(
            target, ['xxyy'], ['xxy'], deadline=deadline))
        self.assertIn(target, [p for p, _n in found])
        moved = list(lemma_squares.transfer_factors(
            target, ['xxyy'], ['xxy'], [Fraction(-1)], deadline=deadline))
        self.assertIn(target, [p for p, _n in moved])
        wrong = list(lemma_squares.transfer_factors(
            target, ['xxyy'], ['xxy'], [Fraction(2)], deadline=deadline))
        self.assertNotIn(target, [p for p, _n in wrong])
        for poly, node in found + moved:
            replay(node, poly, {'x': 'real', 'y': 'real'}, [], '>=')
        self.assertEqual(list(lemma_squares.discover_factors(
            target, ['xxyy'], ['xxy'], deadline=deadline, limit=0)), [])


class SignatureCompatTests(unittest.TestCase):
    def test_old_bank_keys_unchanged(self):
        bank = LemmaBank(json.loads(
            (ROOT / 'results' / 'phase14-bank.json').read_text()))
        keys = bank.lookup({})
        self.assertIn(('sos', Fraction(-1)), keys)
        self.assertIn(('wamgm', (Fraction(1, 2), Fraction(1, 2))), keys)
        self.assertIn(('wamgm', (Fraction(1, 4), Fraction(3, 4))), keys)
        self.assertFalse(any(k[0].startswith('sos') and k[0] != 'sos'
                             for k in keys))

    def test_old_signatures_exact(self):
        sos = {'rule': 'sos', 'multiplier': None,
               'squares': [{'weight': '1', 'poly': {'x': '1', 'y': '-2'}}]}
        self.assertEqual(signature(sos), ('sos', Fraction(-2)))
        wamgm = {'rule': 'wamgm', 'multiplier': None, 'remainder_poly': {},
                 'groups': [{'monos': ['xx', 'yy'], 'weights': ['1/4', '3/4'],
                             'target': 'xy', 'amount': '1'}]}
        self.assertEqual(signature(wamgm),
                         ('wamgm', (Fraction(1, 4), Fraction(3, 4))))

    def test_circuit_folds_to_amgm_pair(self):
        node = {'rule': 'circuit', 'multiplier': None,
                'circuits': [{'a': 'x', 'b': 'y', 'm': 'z', 'amount': '2'}]}
        self.assertEqual(signatures(node),
                         (('wamgm', (Fraction(1, 2), Fraction(1, 2))),))
        self.assertEqual(signature(node),
                         ('wamgm', (Fraction(1, 2), Fraction(1, 2))))


class CircuitExtractionTransferTests(unittest.TestCase):
    def test_circuit_lemma_learned_as_amgm_and_transfers(self):
        goal = 'x^2*z+y^2*z+w^4>=2*x*y*z'
        proof = dict(
            rule='lemma', lemma_op='>=',
            lemma_poly={'xxz': '1', 'yyz': '1', 'xyz': '-2'},
            lemma_proof={'rule': 'circuit', 'multiplier': None,
                         'circuits': [{'a': 'x', 'b': 'y', 'm': 'z',
                                       'amount': '1'}]},
            child=dict(rule='lemma_combo', ge_coeffs=['1'], eq_coeffs=[],
                       remainder_poly={'wwww': '1'},
                       remainder_cert={'rule': 'sos', 'multiplier': None,
                                       'squares': [{'weight': '1',
                                                    'poly': {'ww': '1'}}]}))
        problem0 = parse_problem(goal, 'z>=0', 'real')
        cert = dict(goal=problem0.goal.source,
                    given=problem0.header()['given'], domain='real',
                    proof=proof)
        verify(goal, cert, 'z>=0', 'real')
        bank = LemmaBank()
        self.assertEqual(bank.learn(goal=goal, given='z>=0', domain='real',
                                    certificate=cert), 1)
        self.assertEqual(bank.lookup({}).get(
            ('wamgm', (Fraction(1, 2), Fraction(1, 2)))), 0)
        # 新单项式因子与新根上迁移同一权重模式。
        target_goal = 'p^2*r+q^2*r+s^4>=2*p*q*r'
        problem = parse_problem(target_goal, 'r>=0', 'real')
        found = search(problem, bank, mode='transfer',
                       deadline=time.monotonic() + DEADLINE)
        self.assertIsNotNone(found)
        self.assertEqual(found[1]['lemma_sources'], [0])
        verify(target_goal,
               dict(goal=problem.goal.source,
                    given=problem.header()['given'], domain='real',
                    proof=json.loads(json.dumps(found[0]))),
               'r>=0', 'real')


class HoldoutRegressionTests(unittest.TestCase):
    """公开盲题只作回归: 旧已解题不退化, 新模式解公开诊断题 7/16/24。"""

    @classmethod
    def setUpClass(cls):
        cls.bank = _train(TRAINING)

    def _transfer(self, case_id):
        case = next(c for c in json.loads(
            (ROOT / 'tests' / 'phase14_holdout.json').read_text())
            if c['id'] == case_id)
        problem = parse_problem(case['goal'], case['given'], case['domain'])
        return search(problem, self.bank, mode='transfer',
                      deadline=time.monotonic() + DEADLINE)

    def test_phase14_solved_still_transfer_with_old_bank(self):
        old = LemmaBank(json.loads(
            (ROOT / 'results' / 'phase14-bank.json').read_text()))
        for case_id in (1, 2, 19, 20):
            case = next(c for c in json.loads(
                (ROOT / 'tests' / 'phase14_holdout.json').read_text())
                if c['id'] == case_id)
            problem = parse_problem(case['goal'], case['given'], case['domain'])
            self.assertIsNotNone(
                search(problem, old, mode='transfer',
                       deadline=time.monotonic() + DEADLINE), case_id)

    def test_trinomial_patterns_solve_diagnostic_cases(self):
        for case_id in (7, 16, 24):
            self.assertIsNotNone(self._transfer(case_id), case_id)


if __name__ == '__main__':
    unittest.main()
