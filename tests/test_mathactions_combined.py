"""代数 F/O 与有限计数三开关合入后的最小联用回归。

覆盖三开关默认关闭、单开、同开、同题同时使用两种动作、以及非量化
目标上 --finite-count 保持原路径。另含真实 Lean 翻译与实编译联用回归；
正式证明仍须由 CLI prove、独立 verify 与 Lean 编译给出。
"""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

from descent import qcheck, qpolyorder_search
from descent.qformula import (compile_context, parse_formula, parse_given,
                              prepare)
import descent.qsearch as qsearch
from descent.qsearch import _Prover, _SubtreeBudget

JOINT_GOAL = (
    "forall k. forall n. forall a. forall b. "
    "(k>0 and k*k<=n and a>=b and b>=0) => "
    "((exists x. exists y. x<=n and y<=n and x!=y and k*k|(y-x)) "
    "and a^2>=b^2)")
LINEAR_GOAL = ("exists a. exists b. a<=n and b<=n and a!=b and k|(b-a)",
               "k>0\nk<=n")


def _rules(node, out):
    if isinstance(node, dict):
        if 'rule' in node:
            out.append(node['rule'])
        for value in node.values():
            _rules(value, out)
    elif isinstance(node, list):
        for value in node:
            _rules(value, out)
    return out


def _candidate(*argv):
    root = Path(__file__).resolve().parents[1]
    with tempfile.TemporaryDirectory() as td:
        proof = Path(td) / 'candidate.json'
        proc = subprocess.run(
            [sys.executable, '-m', 'descent', 'candidate', *argv,
             '--proof', str(proof)],
            cwd=str(root), capture_output=True, text=True, timeout=120)
        raw = proof.read_bytes() if proof.exists() else None
        return proc, raw


class MathActionsCombinedTests(unittest.TestCase):
    def test_all_off_no_attempt_or_certificate_traversal(self):
        with mock.patch.object(qsearch, '_count_rule',
                               wraps=qsearch._count_rule) as counted:
            r = qsearch.prove('x^2>=0', '', 'real', time_budget=3)
        self.assertEqual(r['status'], 'proved')
        self.assertEqual(counted.call_count, 0)
        po, fc = r['stats']['polyorder'], r['stats']['finite_count']
        self.assertFalse(po['attempted'])
        self.assertEqual(po['reason'], 'disabled')
        self.assertFalse(fc['attempted'])
        self.assertEqual(fc['reason'], 'disabled')

        off = qsearch.prove(JOINT_GOAL, '', 'natural', time_budget=1.5)
        self.assertEqual(off['status'], 'unknown')
        self.assertFalse(off['stats']['polyorder']['attempted'])
        self.assertFalse(off['stats']['finite_count']['attempted'])

    def test_single_switches_remain_independent(self):
        f_only = qsearch.prove('a^2>=b^2', 'a>=b\nb>=0', 'integer',
                               time_budget=5, poly_factor=True)
        self.assertEqual(f_only['status'], 'proved')
        self.assertTrue(f_only['stats']['polyorder']['used_in_final'])
        self.assertFalse(f_only['stats']['finite_count']['attempted'])
        self.assertEqual(f_only['stats']['finite_count']['reason'],
                         'disabled')

        o_only = qsearch.prove('a^2>b^2', 'a>b\nb>0', 'integer',
                               time_budget=5, poly_order=True)
        self.assertEqual(o_only['status'], 'proved')
        self.assertTrue(o_only['stats']['polyorder']['used_in_final'])
        self.assertFalse(o_only['stats']['finite_count']['attempted'])

        finite_only = qsearch.prove(*LINEAR_GOAL, 'natural', time_budget=5,
                                    finite_count=True)
        self.assertEqual(finite_only['status'], 'proved')
        self.assertTrue(finite_only['stats']['finite_count']['used'])
        self.assertEqual(finite_only['stats']['finite_count']['reason'],
                         'used_in_final')
        self.assertFalse(finite_only['stats']['polyorder']['attempted'])
        self.assertEqual(finite_only['stats']['polyorder']['reason'],
                         'disabled')

    def test_three_switches_combined_use_both_actions(self):
        r = qsearch.prove(JOINT_GOAL, '', 'natural', time_budget=3,
                          poly_factor=True, poly_order=True,
                          finite_count=True)
        self.assertEqual(r['status'], 'proved', r['stats'].get('reason'))
        po, fc = r['stats']['polyorder'], r['stats']['finite_count']
        self.assertTrue(po['enabled_factor'])
        self.assertTrue(po['enabled_order'])
        self.assertGreaterEqual(po['final_leaves'], 1)
        self.assertTrue(po['used_in_final'])
        self.assertEqual(po['reason'], 'used_in_final')
        self.assertTrue(fc['attempted'])
        self.assertTrue(fc['used'])
        self.assertEqual(fc['reason'], 'used_in_final')
        self.assertIsNotNone(fc['family'])
        rules = _rules(r['certificate']['proof']['tree'], [])
        self.assertIn('poly_factor_order', rules)
        self.assertIn('finite_collision', rules)
        self.assertIs(qcheck.verify(JOINT_GOAL, r['certificate'], '',
                                    'natural', qrep=False), True)

    def test_polyorder_attempted_reflects_actual_calls(self):
        r = qsearch.prove('exists y: y=x+1', '', 'integer', time_budget=3,
                          poly_factor=True, poly_order=True)
        self.assertEqual(r['status'], 'proved')
        po = r['stats']['polyorder']
        self.assertFalse(po['attempted'])
        self.assertEqual(po['reason'], 'not_triggered')
        self.assertEqual(po['proposals'], 0)

    def test_polyorder_cache_hit_keeps_proposal_and_source(self):
        gamma = tuple(parse_given('a>=b\nb>=0'))
        goal = parse_formula('a^2>=b^2')
        try:
            qpolyorder_search._CACHE.clear()
            first = qpolyorder_search.propose(
                gamma, goal, 'integer', deadline=time.monotonic() + 5,
                factor=True, order=False, records=None)
            self.assertIsNotNone(first)
            records = []
            second = qpolyorder_search.propose(
                gamma, goal, 'integer', deadline=time.monotonic() + 5,
                factor=True, order=False, records=records)
            self.assertEqual(second, first)
            proposals = [x for x in records
                         if x.get('status') == 'proposed']
            self.assertEqual(len(proposals), 1)
            self.assertEqual(proposals[0]['action'], 'F')
            self.assertEqual(proposals[0]['factors'], ['a - b', 'a + b'])

            r = qsearch.prove('a^2>=b^2', 'a>=b\nb>=0', 'integer',
                              time_budget=5, poly_factor=True)
            po = r['stats']['polyorder']
            self.assertEqual(po['proposals'], 1)
            self.assertTrue(po['used_in_final'])
            actions = [x['action'] for x in po['records']
                       if x['status'] == 'proposed']
            self.assertEqual(actions, ['F'])
        finally:
            qpolyorder_search._CACHE.clear()

    def test_finite_subtree_budget_propagates_without_failure_cache(self):
        enc, prem, _ = compile_context(*LINEAR_GOAL)
        gamma, wrapped, params, _ = prepare(parse_formula(enc),
                                            parse_given(prem))
        prover = _Prover('natural', time.monotonic() + 5, finite_count=True)
        key = (gamma, params, wrapped)
        token = prover._push_qt()
        prover.quantifier_budget = 0
        with self.assertRaises(_SubtreeBudget):
            prover._finite_try(gamma, params, wrapped)
        self.assertNotIn(key, prover._finite_cache)
        self.assertFalse(prover._finite_stats['attempted'])
        prover._pop_qt(token)
        prover.quantifier_budget = 100000
        node = prover._finite_try(gamma, params, wrapped)
        self.assertIsNotNone(node)
        self.assertTrue(prover._finite_stats['attempted'])
        self.assertIn(key, prover._finite_cache)

    def test_combined_lean_translation_has_no_sorry(self):
        from lean_replay.check import translate
        r = qsearch.prove(JOINT_GOAL, '', 'natural', time_budget=3,
                          poly_factor=True, poly_order=True,
                          finite_count=True)
        self.assertEqual(r['status'], 'proved')
        src = translate({'goal': JOINT_GOAL, 'given': [], 'domain': 'natural',
                         'certificate': r['certificate']})
        self.assertNotIn('sorry', src)

    @unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
    def test_combined_lean_verified_when_available(self):
        from lean_replay.check import check
        r = qsearch.prove(JOINT_GOAL, '', 'natural', time_budget=3,
                          poly_factor=True, poly_order=True,
                          finite_count=True)
        self.assertEqual(r['status'], 'proved')
        outcome = check({'goal': JOINT_GOAL, 'given': [], 'domain': 'natural',
                         'certificate': r['certificate']}, timeout=120)
        self.assertEqual(outcome['status'], 'verified', outcome)
        self.assertLessEqual(set(outcome['axioms']),
                             {'propext', 'Classical.choice', 'Quot.sound'})

    def test_all_three_flags_nonquantified_no_conflict(self):
        r = qsearch.prove('a^2>=b^2', 'a>=b\nb>=0', 'integer',
                          time_budget=5, poly_factor=True, poly_order=True,
                          finite_count=True)
        self.assertEqual(r['status'], 'proved')
        self.assertTrue(r['stats']['polyorder']['used_in_final'])
        self.assertFalse(r['stats']['finite_count']['attempted'])
        self.assertFalse(r['stats']['finite_count']['used'])
        rules = _rules(r['certificate']['proof']['tree'], [])
        self.assertNotIn('finite_collision', rules)

    def test_cli_nonquantified_finite_count_keeps_original_path(self):
        base, raw_base = _candidate('6|n^3-n', '--domain', 'integer')
        with_flag, raw_flag = _candidate(
            '6|n^3-n', '--domain', 'integer', '--finite-count')
        self.assertEqual(base.returncode, 0, base.stdout + base.stderr)
        self.assertEqual(with_flag.returncode, 0,
                         with_flag.stdout + with_flag.stderr)
        self.assertIsNotNone(raw_base)
        self.assertEqual(raw_flag, raw_base)
        self.assertNotIn('finite_collision', json.dumps(json.loads(raw_flag)))

    def test_cli_three_switches_joint_and_single_wiring(self):
        proc, raw = _candidate(
            JOINT_GOAL, '--domain', 'natural',
            '--experimental-poly-factor', '--experimental-poly-order',
            '--finite-count')
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        cert = json.loads(raw)
        text = json.dumps(cert)
        self.assertIn('poly_factor_order', text)
        self.assertIn('finite_collision', text)

        proc, raw = _candidate(
            'a^2>=b^2', '--given', 'a>=b', '--given', 'b>=0',
            '--domain', 'integer', '--experimental-poly-factor',
            '--experimental-poly-order', '--finite-count')
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        text = json.dumps(json.loads(raw))
        self.assertIn('poly_factor_order', text)
        self.assertNotIn('finite_collision', text)


if __name__ == '__main__':
    unittest.main()
