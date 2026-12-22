"""三核桥接：qshift 偏移/整除障碍接入 prover/logic 与 ntkernel/ntcheck。

真证书重放（prover 的 logic.replay、NT 的 ntcheck.verify、qshift.verify）、
篡改拒绝、禁用规则拒绝与无障碍反例拒绝。数学依据见
descent/qshift_bridge.py 与 descent/qshift.py 模块文档。
"""
import copy
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

from descent import geometry, logic, ntcheck, ntkernel, prover, qshift, qshift_bridge as bridge
from descent.proofcheck import encode_poly as P
from descent.qformula import FalseF, atom
from descent.statement import mono

ROOT = Path(__file__).resolve().parents[1]
ONE = {'': Fraction(1)}


def dvd(k, poly):
    return atom(poly, '|', k)


class TestBridgeGates(unittest.TestCase):
    def test_applicable_gates(self):
        gamma = (dvd(4, {'x': Fraction(1), '': Fraction(-1)}),)
        goal = atom({'xxx': Fraction(1), 'yy': Fraction(-1), '': Fraction(7)}, '!=')
        self.assertTrue(bridge.applicable(gamma, goal, 'positive'))
        self.assertFalse(bridge.applicable(gamma, goal, 'real'))
        self.assertFalse(bridge.applicable(gamma, atom(mono('x'), '='), 'positive'))
        self.assertFalse(bridge.applicable(
            (atom({'x': Fraction(1, 2)}, '='),), FalseF(), 'integer'))
        self.assertIsNone(bridge.propose(gamma, goal, 'real'))

    def test_noncanonical_duplicate_monomials_are_not_translated(self):
        fact = {'kind': 'eq', 'poly': {'yx': '1', 'xy': '-1'}}
        self.assertIsNone(bridge.gamma_from_nt_facts([fact], strict=True))

    def test_nt_domain_weakest(self):
        self.assertEqual(bridge.nt_domain({'x': 'posint'}, ['x']), 'positive')
        self.assertEqual(bridge.nt_domain({'x': 'nnint', 'y': 'posint'}, ['x', 'y']),
                         'natural')
        self.assertEqual(bridge.nt_domain({'x': 'int', 'y': 'posint'}, ['x', 'y']),
                         'integer')
        self.assertIsNone(bridge.nt_domain({'x': 'real'}, ['x']))
        self.assertIsNone(bridge.nt_domain({}, ['x']))

    def test_verifier_imports_no_search(self):
        code = ("import sys; import descent.logic, descent.ntcheck, descent.qshift_bridge; "
                "assert 'descent.qshift_search' not in sys.modules, '核验端导入了搜索'; "
                "assert 'descent.qsearch' not in sys.modules; print('ok')")
        out = subprocess.run([sys.executable, '-c', code], cwd=str(ROOT),
                             capture_output=True, text=True, timeout=60)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertIn('ok', out.stdout)


class TestProverBridge(unittest.TestCase):
    def assertQshiftProved(self, goal, given, domain):
        result = prover.prove(goal, given=given, domain=domain)
        self.assertEqual(result['status'], 'proved', f'{goal}: {result}')
        cert = result['certificate']
        self.assertEqual(cert['method'], 'NTRES')
        step = cert['steps'][-1]
        self.assertEqual(step['op'], 'NTRES')
        self.assertEqual(step['mode'], 'qshift')
        self.assertEqual(step['node']['rule'], 'residue_obstruction')
        self.assertEqual(logic.verify(goal, cert, given=given, domain=domain), 1)
        return cert

    def test_cube_shift_and_renamed_fifth(self):
        self.assertQshiftProved('x^3!=y^2-7', '4|x-1', 'positive')
        self.assertQshiftProved('p^5!=q^2-31', '4|p-1', 'positive')

    def test_empty_premises_goal_inequality(self):
        # 空前提：模信息来自目标不等式假定等式自身的常数项（x^3-y^2+7=0 模 4）
        self.assertQshiftProved('x^3!=y^2-7', '', 'positive')
        self.assertQshiftProved('x^3!=y^2-7', '', 'integer')

    def test_homogeneous_goal_skips_qshift(self):
        # 无常数项的齐次目标（如既有递降的 x^2+y^2!=z^2）不触发障碍搜索
        problem = geometry.parse_math('x^2+y^2!=z^2', '', 'positive')
        self.assertIsNone(prover._qshift_step(problem))

    def test_node_replays_against_original_givens(self):
        cert = self.assertQshiftProved('x^3!=y^2-7', '4|x-1', 'positive')
        node = cert['steps'][-1]['node']
        gamma = (dvd(4, {'x': Fraction(1), '': Fraction(-1)}),)
        goal = atom({'xxx': Fraction(1), 'yy': Fraction(-1), '': Fraction(7)}, '!=')
        self.assertIs(qshift.verify(json.loads(json.dumps(node)), gamma, 'positive', goal), True)

    def test_disabled_ntres_cannot_be_bypassed(self):
        result = prover.prove('x^3!=y^2-7', given='4|x-1', domain='positive',
                              rules=logic.ALL_RULES - {'NTRES'})
        self.assertEqual(result['status'], 'unknown')

    def test_independent_of_residue_rule(self):
        result = prover.prove('x^3!=y^2-7', given='4|x-1', domain='positive',
                              rules=logic.ALL_RULES - {'RESIDUE'})
        self.assertEqual(result['status'], 'proved', f'{result}')
        self.assertEqual(result['certificate']['method'], 'NTRES')

    def test_no_obstruction_unknown(self):
        # x^3 = y^2+1 在该同余下没有非剩余障碍因子，桥接不得假证明
        result = prover.prove('x^3!=y^2+1', given='4|x-1', domain='positive')
        self.assertEqual(result['status'], 'unknown')

    def test_tampered_node_rejected_on_replay(self):
        cert = self.assertQshiftProved('x^3!=y^2-7', '4|x-1', 'positive')
        for mutate in (
                lambda n: n.update(shift='99'),
                lambda n: n.update(source=0),
                lambda n: n.update(factor_a={'x': '1', '': '3'}),
                lambda n: n.update(basis=n['basis'] + ' (tampered)')):
            bad = copy.deepcopy(cert)
            mutate(bad['steps'][-1]['node'])
            with self.assertRaises(logic.InvalidProof):
                logic.verify('x^3!=y^2-7', bad, given='4|x-1', domain='positive')


class TestNtKernelBridge(unittest.TestCase):
    def assertNtProved(self, givens, domains):
        result = ntkernel.prove_fact({'kind': 'false'}, givens, domains,
                                     time_budget=5.0, mode='C')
        self.assertEqual(result['status'], 'proved', f'{result.get("stats")}')
        cert = result['certificate']
        steps = [s for s in cert['steps'] if s['rule'] == 'residue_obstruction']
        self.assertEqual(len(steps), 1)
        self.assertEqual(steps[0]['fact'], {'kind': 'false'})
        ntcheck.verify(cert, expected_domains=dict(domains))
        return result

    def test_shift_eq_and_divides_renamed(self):
        givens = [{'kind': 'eq', 'poly': P({'ppp': Fraction(1), 'qq': Fraction(-1),
                                            '': Fraction(7)})},
                  {'kind': 'divides', 'divisor': P({'': Fraction(4)}),
                   'expr': P({'p': Fraction(1), '': Fraction(-1)})}]
        self.assertNtProved(givens, {'p': 'posint', 'q': 'posint'})

    def test_dvd_const_form2(self):
        givens = [{'kind': 'divides', 'divisor': P({'': Fraction(35)}),
                   'expr': P({'yy': Fraction(1), 'zz': Fraction(2)})},
                  {'kind': 'coprime', 'a': P({'y': Fraction(1)}), 'b': P({'z': Fraction(1)})}]
        self.assertNtProved(givens, {'y': 'int', 'z': 'int'})

    def test_variable_divides_form2(self):
        givens = [{'kind': 'congruent', 'expr': P({'a': Fraction(1)}),
                   'modulus': 8, 'residue': 5},
                  {'kind': 'coprime', 'a': P({'y': Fraction(1)}), 'b': P({'z': Fraction(1)})},
                  {'kind': 'divides', 'divisor': P({'a': Fraction(1)}),
                   'expr': P({'yy': Fraction(1), 'zz': Fraction(2)})}]
        self.assertNtProved(givens, {'a': 'posint', 'y': 'posint', 'z': 'posint'})

    def test_mode_a_does_not_use_bridge(self):
        givens = [{'kind': 'eq', 'poly': P({'ppp': Fraction(1), 'qq': Fraction(-1),
                                            '': Fraction(7)})},
                  {'kind': 'divides', 'divisor': P({'': Fraction(4)}),
                   'expr': P({'p': Fraction(1), '': Fraction(-1)})}]
        result = ntkernel.prove_fact({'kind': 'false'}, givens,
                                     {'p': 'posint', 'q': 'posint'},
                                     time_budget=2.0, mode='A', max_facts=250)
        self.assertEqual(result['status'], 'unknown')

    def test_no_obstruction_unknown(self):
        # p=1, q=0 满足两条前提（整数域），不存在矛盾
        givens = [{'kind': 'eq', 'poly': P({'ppp': Fraction(1), 'qq': Fraction(-1),
                                            '': Fraction(-1)})},
                  {'kind': 'divides', 'divisor': P({'': Fraction(4)}),
                   'expr': P({'p': Fraction(1), '': Fraction(-1)})}]
        result = ntkernel.prove_fact({'kind': 'false'}, givens,
                                     {'p': 'int', 'q': 'int'},
                                     time_budget=2.0, mode='C', max_facts=250)
        self.assertEqual(result['status'], 'unknown')

    def test_strict_untranslatable_premise_is_invalidproof(self):
        # strict 翻译返回 None 时须抛 InvalidProof（而非解包 TypeError）
        premise = {'kind': 'valuation_eq', 'prime': 3,
                   'expr': P({'x': Fraction(1)}), 'bound': 0}
        with self.assertRaises(ntcheck.InvalidProof):
            ntcheck._derive_residue_obstruction([premise], {'node': {}}, {'x': 'int'})
        self.assertIsNone(ntcheck.derive(
            'residue_obstruction', [premise], {'node': {}}, {'x': 'int'}))

    def test_tampered_node_rejected_on_replay(self):
        givens = [{'kind': 'eq', 'poly': P({'ppp': Fraction(1), 'qq': Fraction(-1),
                                            '': Fraction(7)})},
                  {'kind': 'divides', 'divisor': P({'': Fraction(4)}),
                   'expr': P({'p': Fraction(1), '': Fraction(-1)})}]
        domains = {'p': 'posint', 'q': 'posint'}
        cert = self.assertNtProved(givens, domains)['certificate']
        for mutate in (
                lambda n: n.update(source=1),
                lambda n: n.update(shift='2'),
                lambda n: n.update(square_v={'': '2'})):
            bad = copy.deepcopy(cert)
            step = next(s for s in bad['steps'] if s['rule'] == 'residue_obstruction')
            mutate(step['aux']['node'])
            with self.assertRaises(ntcheck.InvalidProof):
                ntcheck.verify(bad, expected_domains=dict(domains))


if __name__ == '__main__':
    unittest.main()
