"""branches 适配层独立测试：真证书重放、篡改/反例拒绝、禁用项与旧回放不变。

全部走生产 ntresidue/qcheck 公共接口（无桩）：clash/promotion 节点
须经 qcheck 独立重放；递降侧经 saturate 的 NTRES 记录进入证书并由
check/gdcheck 按 declared rules 重放，旧证书不声明 NTRES 时不变。
"""
import copy
import json
import unittest
from fractions import Fraction
from unittest import mock

from descent import branches, gdescent
from descent.algebra import Term, parse, var
from descent.facts import RULES, Conflict, Coprime, Parity, State, saturate
from descent.gdcheck import verify as gd_verify
from descent.logic import ALL_RULES, InvalidProof, nt_guidance, verify
from descent.prover import prove
from descent.qformula import parse_given, predicate
from descent.statement import ONE, mono, parse_problem


def _gcd(a, b):
    return predicate('gcd', mono(a), mono(b), dict(ONE))


class AnalyzeGammaTests(unittest.TestCase):
    def setUp(self):
        self.gamma = tuple(parse_given('a^2+b^2=c^2;2|b')) + (_gcd('a', 'b'),)

    def test_promotions_verified_independently(self):
        clash, promotions = branches.analyze_gamma(self.gamma, 'positive')
        self.assertIsNone(clash)
        found = [a for a, _n in promotions
                 if a.op == '|' and a.modulus % 2 == 0
                 and a.p == {'a': Fraction(1), '': Fraction(-1)}]
        self.assertTrue(found, promotions)
        for goal, node in promotions:
            self.assertTrue(branches._verified(node, self.gamma, 'positive', goal))

    def test_real_ntresidue_clash_verified(self):
        gamma = tuple(parse_given('a^2+b^2=c^2;2|a;2|b')) + (_gcd('a', 'b'),)
        clash, promotions = branches.analyze_gamma(gamma, 'positive')
        self.assertIsNotNone(clash)
        self.assertEqual(promotions, [])
        self.assertTrue(branches._verified(clash, gamma, 'positive', branches.FalseF()))
        bad = copy.deepcopy(clash)
        bad['enum_modulus'] = 3
        self.assertFalse(branches._verified(bad, gamma, 'positive', branches.FalseF()))

    def test_local_analysis_clash_and_parity(self):
        clash_gamma = tuple(parse_given('a^2+b^2=c^2;2|a;2|b')) + (_gcd('a', 'b'),)
        clash, promotions = branches.local_analysis(clash_gamma, 'positive')
        self.assertIsNotNone(clash)
        self.assertEqual(promotions, ())
        self.assertTrue(
            branches._verified(clash, clash_gamma, 'positive', branches.FalseF()))
        self.assertIsNotNone(
            branches.clash_node_at(clash_gamma, 'positive', clash['enum_modulus']))
        self.assertIsNone(branches.clash_node_at(clash_gamma, 'positive', 3))
        ok_clash, ok_promotions = branches.local_analysis(self.gamma, 'positive')
        self.assertIsNone(ok_clash)
        self.assertTrue(any(a.p == {'a': Fraction(1), '': Fraction(-1)}
                            for a, _n in ok_promotions), ok_promotions)

    def test_local_analysis_cached_by_gamma(self):
        first = branches.local_analysis(self.gamma, 'positive')
        second = branches.local_analysis(self.gamma, 'positive')
        self.assertIs(first, second)

    def test_real_domain_and_empty_gamma_give_nothing(self):
        self.assertEqual(branches.analyze_gamma(self.gamma, 'real'), (None, []))
        self.assertEqual(branches.analyze_gamma((), 'positive'), (None, []))
        self.assertEqual(branches.local_analysis(self.gamma, 'real'), (None, ()))

    def test_tampered_node_not_verified(self):
        _clash, promotions = branches.analyze_gamma(self.gamma, 'positive')
        goal, node = promotions[0]
        self.assertTrue(branches._verified(node, self.gamma, 'positive', goal))
        bad = copy.deepcopy(node)
        bad['residue'] = (bad['residue'] + 1) % bad['modulus']
        self.assertFalse(branches._verified(bad, self.gamma, 'positive', goal))


class SaturateRefluxTests(unittest.TestCase):
    def _state(self, rules):
        state = State(parse('a^2+b^2=c^2'), rules)
        state.add(Coprime('a', 'b'), 'GCD', 1)
        state.add(Parity('b', 0), 'CASE', 1)
        return saturate(state)

    def test_unique_parity_reflux_only_with_ntres(self):
        with_nt = self._state(RULES)
        self.assertEqual(with_nt.parity('a'), 1)
        self.assertEqual(with_nt.parity('c'), 1)
        nt_rows = [r for r in with_nt.records if r.rule == 'NTRES']
        self.assertTrue(all(isinstance(r.fact, Parity) for r in nt_rows))

    def test_disabled_rules_keep_old_trace(self):
        baseline = self._state(RULES - {'NTRES'})
        self.assertIsNone(baseline.parity('a'))
        no_mod = self._state(RULES - {'MOD'})
        self.assertIsNone(no_mod.parity('a'))
        self.assertEqual(baseline.trace(), no_mod.trace())
        self.assertEqual([str(r.fact) for r in baseline.records],
                         [str(r.fact) for r in no_mod.records])

    def test_skip_unrepresentable_or_over_budget_context(self):
        state = State(parse('a^2+b^2=c^2'), RULES)
        extended = state.child()
        extended.add(Coprime('ab', 'c'), 'COP', 1)
        self.assertFalse(branches.nt_applicable(extended))
        for name in 'defghij':
            state.add(Coprime('a', name), 'COP', 1)
        self.assertFalse(branches.nt_applicable(state))

    def test_nt_clash_becomes_conflict_record(self):
        import descent.facts as facts_module
        from descent.algebra import Equation
        state = State(parse('a^2+b^2=c^2'), RULES)
        state.add(Equation((var('x'),), Term((), 0)), 'EQ', 1)
        state.add(Equation((var('x'),), Term((), 1)), 'EQ', 1)
        # 隔离旧 MOD 单式推理，确保 Conflict 只可能来自 NT 步。
        with mock.patch.object(facts_module, '_congruences', lambda *a: None):
            state = saturate(state)
        conflicts = [r for r in state.records if isinstance(r.fact, Conflict)]
        self.assertTrue(conflicts)
        self.assertEqual(conflicts[0].rule, 'NTRES')


class ProverBranchTests(unittest.TestCase):
    GOAL = '2|b'
    GIVEN = '2|a,2|a+b'

    def test_guidance_matches_goal(self):
        problem = parse_problem(self.GOAL, self.GIVEN, 'positive')
        guidance = nt_guidance(problem)
        self.assertTrue(any(a.op == '|' and a.modulus == 2
                            and a.p == {'b': Fraction(1)} for a in guidance))

    def test_true_certificate_replays(self):
        result = prove(self.GOAL, given=self.GIVEN, domain='positive')
        self.assertEqual(result['status'], 'proved')
        cert = json.loads(json.dumps(result['certificate']))
        self.assertEqual(cert['method'], 'RESIDUE')
        depth = verify(self.GOAL, cert, given=self.GIVEN, domain='positive')
        self.assertEqual(depth, result['depth'])

    def test_tampered_certificate_rejected(self):
        result = prove(self.GOAL, given=self.GIVEN, domain='positive')
        bad = copy.deepcopy(result['certificate'])
        bad['steps'][0]['refs'] = [1]
        with self.assertRaises(InvalidProof):
            verify(self.GOAL, bad, given=self.GIVEN, domain='positive')

    def test_bogus_counterexample_rejected(self):
        cert = {**parse_problem(self.GOAL, self.GIVEN, 'positive').header(),
                'method': 'WITNESS', 'counterexample': {'a': '2', 'b': '1'}}
        with self.assertRaises(InvalidProof):
            verify(self.GOAL, cert, given=self.GIVEN, domain='positive')

    def test_disabled_residue_and_ntres(self):
        no_residue = prove(self.GOAL, given=self.GIVEN, domain='positive',
                           rules=ALL_RULES - {'RESIDUE'})
        self.assertEqual(no_residue['status'], 'unknown')
        no_nt = prove(self.GOAL, given=self.GIVEN, domain='positive',
                      rules=ALL_RULES - {'NTRES'})
        self.assertEqual(no_nt['status'], 'proved')
        self.assertEqual(
            verify(self.GOAL, no_nt['certificate'], given=self.GIVEN,
                   domain='positive', rules=ALL_RULES - {'NTRES'}), 1)

    def test_ntres_step_proves_arbitrary_goal_from_contradiction(self):
        given = '2|a,2|a+b,2|b-1'
        result = prove('a>=b', given=given, domain='positive')
        self.assertEqual(result['status'], 'proved', result['blockers'])
        cert = json.loads(json.dumps(result['certificate']))
        self.assertEqual(cert['method'], 'NTRES')
        self.assertEqual(
            verify('a>=b', cert, given=given, domain='positive'), result['depth'])
        bad = copy.deepcopy(cert)
        bad['steps'][0]['refs'] = bad['steps'][0]['refs'][:2]
        with self.assertRaises(InvalidProof):
            verify('a>=b', bad, given=given, domain='positive')
        disabled = prove('a>=b', given=given, domain='positive',
                         rules=ALL_RULES - {'NTRES'})
        self.assertEqual(disabled['status'], 'unknown')


class GdescentNtresTests(unittest.TestCase):
    def test_gdescent_certificate_replays_with_ntres_records(self):
        result = gdescent.search('x^4+y^4=z^2', max_depth=11, time_limit=60)
        self.assertEqual(result['status'], 'proved', result['blockers'])
        cert = json.loads(json.dumps(result['certificate']))
        self.assertIn('NTRES', cert['rules'])
        self.assertEqual(gd_verify('x^4+y^4=z^2', cert), result['depth'])
        bad = copy.deepcopy(cert)
        bad['rules'] = [r for r in bad['rules'] if r != 'NTRES']
        with self.assertRaises(InvalidProof):
            gd_verify('x^4+y^4=z^2', bad)


if __name__ == '__main__':
    unittest.main()
