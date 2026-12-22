"""引理发现、迁移、隔离及证书的端到端回归。"""
import json
import time
import unittest
from unittest.mock import patch

from descent.lemma_bank import LemmaBank
from descent.lemma_search import search
from descent.proofcheck import InvalidProof, verify
from descent.statement import parse_problem
from descent.unified import prove_unified


def train(goal, given=''):
    query = dict(goal=goal, given=given, domain='real')
    bank = LemmaBank()
    result = prove_unified(**query, time_budget=1, lemma_bank=bank, lemma_mode='discover')
    assert result['stats']['tactic'] == 'auxiliary'
    bank.learn(**query, certificate=result['certificate'])
    return bank


class TransferTests(unittest.TestCase):
    def test_constraint_supplies_hidden_term(self):
        goal = 'a^3+b^3>=2'
        given = 'a*b=1,a>=0,b>=0'
        bank = train(goal, given)
        cert = bank.records()[0]['certificate']
        verify(goal, cert, given)
        self.assertEqual(cert['proof']['lemma_proof']['groups'][0]['target'], 'ab')
        self.assertEqual(bank.lookup(parse_problem('2*a^3+2*b^3>=4').goal.fact.p), {})

    def test_changed_support_uses_no_new_discovery_and_replays_without_bank(self):
        bank = train('x^4+y^4>=x^3*y+x*y^3', 'x>=0,y>=0')
        records = json.loads(json.dumps(bank.records()))
        bank = LemmaBank(records)
        goal = 'u^8+v^8+w^8>=u^6*v^2+v^6*w^2+w^6*u^2'
        # 训练是有条件的，测试是无前提实数域。各外项必须独立证明非负。
        with patch('descent.lemma_weights.discover', side_effect=AssertionError), \
             patch('descent.lemma_squares.discover', side_effect=AssertionError):
            result = prove_unified(goal, time_budget=1, lemma_bank=bank, lemma_mode='transfer')
        self.assertEqual(result['stats']['lemma_sources'], [0, 0, 0])
        self.assertEqual(bank.records(), records)
        del bank
        cert = json.loads(json.dumps(result['certificate']))
        verify(goal, cert)
        cert['proof']['child']['lemma_proof']['groups'][0]['weights'][0] = '1'
        with self.assertRaises(InvalidProof):
            verify(goal, cert)

    def test_does_not_carry_nonnegative_hypotheses(self):
        bank = train('a^3+b^3>=a^2*b+a*b^2', 'a>=0,b>=0')
        problem = parse_problem('u^3+v^3+w^3>=u^2*v+v^2*w+w^2*u')
        self.assertIsNone(search(problem, bank, mode='transfer', deadline=time.monotonic()+1))
        result = prove_unified(problem.goal.source, time_budget=1, lemma_bank=bank)
        self.assertEqual(result['status'], 'disproved')
        verify(problem.goal.source, result['certificate'])

    def test_storage_mutation_and_unverified_conjecture(self):
        bank = train('a^2+b^2+c^2>=a*b+b*c+c*a')
        bad = bank.records()
        bad[0]['certificate']['proof']['lemma_poly'] = {'': '-1'}
        with self.assertRaises(InvalidProof):
            LemmaBank(bad)
        self.assertNotEqual(bank.records(), bad)
        with self.assertRaises(InvalidProof):
            bank.learn('x^2>=1', '', 'real', prove_unified('x^2>=1')['certificate'])

    def test_original_strategy_cannot_read_warm_cache(self):
        goal = 'u^2+2*v^2+w^2>=2*u*v+2*v*w'
        bank = train('a^2+b^2+c^2>=a*b+b*c+c*a')
        warm = prove_unified(goal, lemma_bank=bank, lemma_mode='transfer')
        self.assertEqual(warm['stats']['reused'], 2)
        plain = prove_unified(goal, time_budget=1)
        self.assertNotIn('lemma_sources', plain['stats'])
        self.assertEqual(plain['status'], 'proved')
        self.assertIsNone(search(parse_problem(goal), LemmaBank(), mode='transfer',
                                 deadline=time.monotonic()+1))

    def test_derived_equalities_are_replayed(self):
        goal = 'x^2+y^2>=2*x*z'
        given = 'y=z'
        result = prove_unified(goal, given, lemma_bank=LemmaBank())
        self.assertEqual(result['stats']['tactic'], 'auxiliary')
        cert = result['certificate']
        verify(goal, cert, given)
        self.assertEqual(cert['proof']['lemma_proof']['rule'], 'eq_multiply')
        cert['proof']['lemma_proof']['factor'] = {'': '1'}
        with self.assertRaises(InvalidProof):
            verify(goal, cert, given)
