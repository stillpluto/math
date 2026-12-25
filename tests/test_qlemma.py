"""一层引理搜索的开发回归。这里不放诊断题或封存题。"""
import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
import time
import unittest
from unittest.mock import patch

from descent import qcheck, qlemma, qsearch
from descent.qformula import And, parse_formula, parse_given


def search(goal, **opts):
    return qsearch.prove(goal, domain='integer', discovery=True,
                         lemma_discovery=True, **opts)


class ProposalTests(unittest.TestCase):
    def test_joint_bounds_from_known_polynomial(self):
        gamma = tuple(parse_given('p^2+q^2=9'))
        goal = parse_formula('p^3+q^3<=27')
        candidates = qlemma.generate(gamma, ('p', 'q'), goal, 'real')
        self.assertIn(('joint', parse_formula('p<=3 and q<=3')), candidates)
        self.assertTrue(all(qlemma._cost(f) < qlemma._cost(goal) for _, f in candidates))

    def test_no_target_rescaling_or_equality_rewrite(self):
        target = parse_formula('a^2+b^2>=c').p
        self.assertTrue(qlemma._rewrite(parse_formula('2*c<=2*b^2+2*a^2').p, target, []))
        eqs = [parse_formula('b^2=c').p]
        self.assertTrue(qlemma._rewrite(parse_formula('a^2>=0').p, target, eqs))
        self.assertFalse(qlemma._rewrite(parse_formula('b^2>=0').p, target, eqs))

    def test_reject_equal_cost_and_larger(self):
        # y²−x² 的两个线性根界合取比原目标大，不能包装在一起。
        goal = parse_formula('y^2>=x^2')
        got = qlemma.generate((), ('x', 'y'), goal, 'real')
        self.assertTrue(got)
        self.assertFalse(any(isinstance(f, And) for _, f in got))
        self.assertNotIn(('joint', parse_formula('x>=0 and y>=0')), got)
        equal = parse_formula('x^2>=1')
        alt = tuple(parse_given('x^4+y^4=1'))
        self.assertNotIn(('power', parse_formula('1>=y^2')),
                         qlemma.generate(alt, ('x', 'y'), equal, 'real'))

    def test_samples_respect_hypotheses_and_domains(self):
        f = parse_formula('x^2>=x')
        def test(domain, given):
            pts, vals = qlemma._points(domain, parse_given(given), ('x',), time.monotonic()+2)
            return qlemma.counterexample(f, pts, vals)
        self.assertIsNone(test('integer', ''))
        self.assertIsNone(test('real', 'x>=1'))
        self.assertEqual(test('real', 'x>=0'), {'x': Fraction(1, 2)})
        pts, vals = qlemma._points('positive', (), ('a',), time.monotonic()+2)
        self.assertIsNone(qlemma.counterexample(parse_formula('forall t. t>0'), pts, vals))

    def test_missed_counterexample_still_needs_independent_proof(self):
        # 整数 4 使引理为假，不在小枚举中。试用可闭合而自证应失败。
        f = parse_formula('s^2-8*s+15>=0')
        g = parse_formula('s^2-8*s+15+y^2>=0')
        p = qsearch._Prover('integer', time.monotonic()+4, discovery=True)
        info = {}
        with patch.object(qlemma, 'generate', return_value=[('projection', f)]):
            self.assertIsNone(qlemma.search(p, (), ('s', 'y'), g, info))
        self.assertEqual(info['records'][0]['result'], 'lemma_open')

    def test_unneeded_assumption_never_counted(self):
        p = qsearch._Prover('real', time.monotonic()+2, discovery=True)
        info = {}
        with patch.object(qlemma, 'generate',
                          return_value=[('projection', parse_formula('x^2>=0'))]):
            g = parse_formula('x^4+y^2>=0')
            self.assertIsNone(qlemma.search(p, (), ('x', 'y'), g, info))
        self.assertEqual(info['records'][0]['result'], 'unused')


class SearchTests(unittest.TestCase):
    def test_counterexample_before_trial_and_cut_replay(self):
        goal = 's^2-7*s+12+y^6>=0'
        r = search(goal)
        self.assertEqual(r['status'], 'proved')
        st = r['stats']['lemma_discovery']
        self.assertTrue(st['used'])
        records = st['records']
        bad = next(x for x in records if x['result'] == 'counterexample')
        self.assertNotIn('trial_nodes', bad)
        self.assertLessEqual(records[-1]['proof_nodes'], 48)
        self.assertTrue(qcheck.verify(goal, r['certificate'], '', 'integer', qrep=False))

    def test_generalisation_is_not_trusted(self):
        goal = 'forall u,v. u^4-u^2+v^4-v^2>=0'
        off = qsearch.prove(goal, domain='integer', discovery=True)
        self.assertEqual(off['status'], 'unknown')
        r = search(goal)
        self.assertEqual(r['status'], 'proved')
        cert = copy.deepcopy(r['certificate'])
        self.assertTrue(qcheck.verify(goal, cert, '', 'integer', qrep=False))
        cut = cert['proof']['tree']['proof']['proof']
        self.assertEqual(cut['rule'], 'cut')
        self.assertEqual(cut['formula']['kind'], 'forall')
        cut['proof'] = {'rule': 'assumption', 'index': 0}
        with self.assertRaises(ValueError):
            qcheck.verify(goal, cert, '', 'integer', qrep=False)

    def test_switch_and_budget(self):
        goal = 'u^4-u^2+v^4-v^2>=0'
        for kwargs in ({'lemma_discovery': True},
                       {'discovery': True, 'lemma_discovery': 1}):
            self.assertIn('拒绝', qsearch.prove(goal, **kwargs)['stats']['reason'])
        for opts in ({'node_budget': 5}, {'quantifier_budget': 3}):
            r = search(goal, **opts)
            self.assertEqual(r['status'], 'unknown')
            self.assertIsNone(r['certificate'])
            self.assertLessEqual(r['stats']['nodes'], opts.get('node_budget', 8))

    def test_existing_results_have_priority(self):
        for goal in ('p^2>=0', 'p^2>=5'):
            prior = qsearch.prove(goal, domain='integer', discovery=True)
            self.assertNotEqual(prior['status'], 'unknown')
            with patch.object(qlemma, 'search', side_effect=AssertionError):
                self.assertEqual(search(goal)['certificate'], prior['certificate'])


class CliTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
    def test_lemma_and_original_goal_replayed_in_new_process(self):
        goal = 'forall u,v. u^4-u^2+v^4-v^2>=0'
        cmd = [sys.executable, '-B', '-m', 'descent']
        with tempfile.TemporaryDirectory() as folder:
            proof = Path(folder) / 'proof.json'
            for args in (['prove', goal, '--experimental-lemmas', '--proof', proof],
                         ['verify', goal, proof]):
                r = subprocess.run(cmd + args + ['--domain', 'integer', '--discover'],
                                   cwd=Path(__file__).resolve().parents[1], text=True,
                                   capture_output=True, timeout=60)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                self.assertIn('PROVED', r.stdout)
            saved = json.loads(proof.read_text())
            self.assertEqual(saved['goal'], goal)
            self.assertEqual(saved['given'], '')
            self.assertEqual(saved['proof']['tree']['proof']['proof']['rule'], 'cut')


if __name__ == '__main__':
    unittest.main()
