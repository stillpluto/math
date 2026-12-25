"""局部引理证据与整题重放。例子只供开发，不取自评测题单。"""
import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from descent import qcheck, qlemma_proof, qsearch
from descent.qformula import free_vars, parse_formula, parse_given


class ProofTests(unittest.TestCase):
    def check(self, given, text, expected, domain='real', *, factor=True, order=True):
        gamma, goal = tuple(parse_given(given)), parse_formula(text)
        params = tuple(sorted({v for f in (*gamma, goal) for v in free_vars(f)}))
        prover = qsearch._Prover(domain, time.monotonic()+2, poly_factor=factor, poly_order=order)
        proof, method = qlemma_proof.propose(prover, gamma, goal)
        self.assertEqual(method, expected)
        if expected is None:
            self.assertIsNone(proof)
        else:
            qcheck._Verifier(domain, qrep=False).verify_node(proof, gamma, params, goal)
        return proof

    def test_affine_quadratic_with_cross_term_and_strict_margin(self):
        for op, bound, method in [('>=', 8, 'complete'), ('>', 7, 'complete'), ('>', 8, None)]:
            self.check('x+y=4', f'x^2+y^2+(x-y)^2{op}{bound}', method)
        self.check('x+y=3', 'x^4+y^2>=5', 'complete')
        self.check('', 'x^2+y^2+4*x*y>=0', None)

    def test_equality_multiplier_must_match_the_polynomial(self):
        node = self.check('x^2+y^2=2', 'x^8+y^8<=16', 'power_equality')
        node['proof']['terms'][0]['multiplier'] = {'': '1'}
        with self.assertRaises(ValueError):
            qcheck._Verifier('real').verify_node(
                node, tuple(parse_given('x^2+y^2=2')), ('x', 'y'), parse_formula('x^8+y^8<=16'))
        self.check('x^2+y^2=2', 'x^8+y^8<=15', None)

    def test_aggregate_bounds_need_signs_and_replay_the_right_refs(self):
        gamma = 'x>=0\ny>=0\n2*x<=4\ny<=3'
        node = self.check(gamma, 'x^3*y^2<=72', 'product_bound')
        self.check('x<=2\ny<=3', 'x^3*y^2<=72', None)
        self.check(gamma, 'x^3*y^2<72', None)
        self.check(gamma, 'x^3*y^2<73', 'product_bound')
        self.check(gamma, 'x^3*y^2<=72', None, order=False)
        bad = copy.deepcopy(node)
        bad['proof']['remainder_terms'][0]['ref'] = 0
        with self.assertRaises(ValueError):
            qcheck._Verifier('real').verify_node(
                bad, tuple(parse_given(gamma)), ('x', 'y'), parse_formula('x^3*y^2<=72'))

    def test_strong_factor_and_positive_lower_bound(self):
        self.check('u>3\nv>=2', 'u^2*v^3>72', 'product_bound')
        self.check('u>=3\nv>=2', 'u^2*v^3>72', None)
        self.check('u>=3\nv>=0', 'u^2*v^3>72', None)

    def test_paired_product_requires_both_sign_proofs(self):
        givens = 'p>=q\np+q>=0'
        self.check(givens, 'p^8>=q^8', 'paired_factors')
        self.check(givens, 'p^8>=q^8', None, factor=False)
        self.check('p>=q', 'p^8>=q^8', None)
        self.check(givens, 'p^8>q^8', None)

    def test_degree_reduction_requires_nonnegative_factor_and_proven_quotient(self):
        self.check('', 'z^12-z^6>=0', 'reduce_degree', 'integer')
        self.check('', 'z^12-z^6>=0', None)
        self.check('', 'z^12-2*z^6>=0', None, 'integer')

    def test_mixed_monomial_cannot_be_stripped_in_signed_domain(self):
        text = '(a-2*b)^2+6*a^3*b>=0'
        self.check('', text, 'natural_product', 'natural')
        self.check('', text, None, 'integer')

    def test_no_entry_during_trial_and_no_extra_node_budget(self):
        p = qsearch._Prover('real', time.monotonic()+5, node_budget=1, poly_order=True)
        with patch.object(qlemma_proof, 'propose', side_effect=AssertionError):
            node = p.lemma_step((), ('x',), parse_formula('x^2>=0'), proving=False)
            self.assertIsNotNone(node)
        with self.assertRaises(qsearch._Budget):
            p.lemma_step((), ('x',), parse_formula('x^2>=0'), proving=True)
        self.assertEqual(p.nodes, 1)


@unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
class ReplayTests(unittest.TestCase):
    def test_full_proof_after_affine_completion(self):
        goal = 'p^2+2*q^2+(4*r^2-7*p)^2>=27'
        with tempfile.TemporaryDirectory() as d:
            proof = Path(d)/'result.json'
            for args in (['prove', goal, '--experimental-lemmas', '--proof', proof],
                         ['verify', goal, proof]):
                res = subprocess.run([sys.executable, '-B', '-m', 'descent', *args, '--discover',
                                      '--given', 'p+2*q=9', '--domain', 'real'],
                                     cwd=Path(__file__).resolve().parents[1], text=True,
                                     capture_output=True, timeout=50)
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn('PROVED', res.stdout)
            tree = json.loads(proof.read_text())['proof']['tree']
            while tree['rule'] == 'forall_intro':
                tree = tree['proof']
            self.assertEqual(tree['rule'], 'cut')
            self.assertEqual(tree['proof']['rule'], 'atom')
            self.assertEqual(len(tree['proof']['evidence']['squares']), 2)
