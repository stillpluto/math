"""开发用的小例子。验证缺口诊断、候选依赖、精确取点和重放。"""
import copy
from fractions import Fraction
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

from descent import qcheck, qdirection, qlemma, qsearch
from descent.qformula import atom, formula_to_json, free_vars, parse_formula, parse_given
from descent.qlemma_gap import integral_squares


EXAMPLE = 'forall m,n. m^4-2*m^3+2*m^2-3*m+2+(3*m-5*n^2)^2>=0'


class GapTests(unittest.TestCase):
    def test_speculative_residual_does_not_displace_known_sources(self):
        target = parse_formula('x^4+y^4+(p-2*q)^2>u^4+v^4')
        pool = qlemma.generate((), free_vars(target), target, 'real')
        self.assertIn(('residual', parse_formula('x^4+y^4>u^4+v^4')), pool)
        self.assertEqual(len(pool[:6]), 6)
        self.assertTrue(all(source == 'joint' for source, _ in pool[:6]))

    def test_explicit_products_in_lemma_proof_keep_original_scope(self):
        gamma = tuple(parse_given('p>=0\nq>=0\nr>=0'))
        factors = [(g.p, False, [{'ref': i, 'coeff': '1'}]) for i, g in enumerate(gamma)]
        leaf, poly, op = qdirection._product_node(factors)

        def extend(fact, proof):
            evidence = dict(method='combination', terms=[{'ref': 3, 'coeff': '1'}],
                            squares=[], offset='1')
            return dict(rule='cut', formula=formula_to_json(fact), proof=proof,
                        then=dict(rule='atom', evidence=evidence))

        inner = extend(atom(poly, op), leaf)
        tree = extend(parse_formula('p*q*r+1>=0'), inner)
        changed = qlemma._explicit_products(tree, gamma, 'real')
        self.assertEqual(tree['proof']['proof']['rule'], 'product_order')
        self.assertEqual(changed['proof']['proof']['rule'], 'poly_factor_order')
        checker = qcheck._Verifier('real', None, qrep=False)
        self.assertTrue(checker.verify_node(changed, gamma, ('p','q','r'),
                                            parse_formula('p*q*r+2>=0')))

    def test_recover_missing_bound_and_verify_both_halves(self):
        result = qsearch.prove(EXAMPLE, domain='integer', discovery=True, lemma_discovery=True)
        info = result['stats']['lemma_discovery']
        self.assertTrue(info['analysis']['atom_failed'])
        self.assertTrue(info['used'])
        self.assertEqual(info['analysis']['bindings'], {'a': 'm', 'b': 'n'})
        self.assertEqual(info['analysis']['unresolved_terms']['abb'], '-30')
        record = info['records'][-1]
        self.assertEqual(record['source'], 'residual')
        self.assertEqual(record['formula']['poly'], {'aaaa': '1', 'aaa': '-2', 'aa': '2',
                                                   'a': '-3', '': '2'})
        cert = result['certificate']
        self.assertTrue(qcheck.verify(EXAMPLE, cert, '', 'integer', qrep=False))
        for side in ('proof', 'then'):
            tampered = copy.deepcopy(cert)
            cut = tampered['proof']['tree']['proof']['proof']
            if side == 'proof':
                cut[side] = {'rule': 'assumption', 'index': 0}
            else:
                cut[side]['evidence']['squares'][0]['coeff'] = '2'
            with self.assertRaises(ValueError):
                qcheck.verify(EXAMPLE, tampered, '', 'integer', qrep=False)

    def test_strict_goal_requires_strict_part(self):
        for op, want in [('>', '>='), ('>=', '>')]:
            gamma = tuple(parse_given('y' + op + 'z'))
            goal = parse_formula('x^4-3*x+2+3*(y-z)>0')
            plans = {}
            qlemma.generate(gamma, ('x','y','z'), goal, 'integer', plans=plans)
            lemma = parse_formula('x^4-3*x+2' + want + '0')
            node = plans[lemma]
            checker = qcheck._Verifier('integer', None, qrep=False)
            self.assertTrue(checker.verify_node(node, gamma + (lemma,), ('x','y','z'), goal))
            if op == '>=':
                with self.assertRaises(ValueError):
                    checker.verify_node(node, gamma + (parse_formula('x^4-3*x+2>=0'),),
                                        ('x','y','z'), goal)

    def test_zero_square_is_still_the_original_goal(self):
        gamma = tuple(parse_given('y=z and z>=0'))
        goal = parse_formula('x^3-2*x+2+(y-z)^2>=0')
        found = qlemma.generate(gamma, ('x','y','z'), goal, 'real')
        self.assertNotIn(parse_formula('x^3-2*x+2>=0'), [f for _, f in found])

    def test_failed_stage_visible_with_no_lemma(self):
        p = qsearch._Prover('natural', time.monotonic()+2, discovery=True)
        for text, stage in [('exists x. x^2=y', 'unsupported_shape'), ('y>0', 'no_candidates')]:
            info = {}
            self.assertIsNone(qlemma.search(p, (), ('y',), parse_formula(text), info))
            self.assertEqual(info['reason'], stage)

    def test_clearing_denominators_preserves_the_weight_and_cached_node(self):
        raw = {'rule': 'atom', 'evidence': {'method': 'combination', 'terms': [],
               'squares': [{'poly': {'x': '1/2', 'y': '-1/3'}, 'coeff': '36'}], 'offset': '0'}}
        saved = copy.deepcopy(raw)
        tree = integral_squares({'rule': 'cut', 'then': raw})
        self.assertEqual(raw, saved)
        new = tree['then']
        self.assertEqual(new['evidence']['squares'],
                         [{'poly': {'x': '3', 'y': '-2'}, 'coeff': '1'}])
        goal = parse_formula('(3*x-2*y)^2>=0')
        checker = qcheck._Verifier('integer', None, qrep=False)
        for proof in (raw, new):
            self.assertTrue(checker.verify_node(proof, (), ('x', 'y'), goal))


class SampleTests(unittest.TestCase):
    def test_affine_assignment_finds_a_rational_counterexample(self):
        gamma = parse_given('(x>=0 and y>=0) and 2*x+3*y=13')
        pts, vals = qlemma._points('real', gamma, ('x','y'), time.monotonic()+2)
        bad = qlemma.counterexample(parse_formula('x<=6'), pts, vals)
        self.assertEqual(bad, {'x': Fraction(13,2), 'y': Fraction(0)})

    def test_no_relaxation_of_integer_domain_or_additional_constraints(self):
        for domain, given in [('integer','2*x+4*y=3'), ('positive','x+y=1'),
                              ('real','x+y=1 and x*y>1'), ('natural','2*x+2*y=5')]:
            pts, _ = qlemma._points(domain, parse_given(given), ('x','y'), time.monotonic()+2)
            self.assertEqual(pts, [])

    def test_simultaneous_equations(self):
        gamma = parse_given('x+2*y=14 and 2*x-y=3')
        pts, _ = qlemma._points('natural', gamma, ('x','y'), time.monotonic()+2)
        self.assertEqual(pts, [{'x': 4, 'y': 5}])


@unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
class ReplayTests(unittest.TestCase):
    def test_lean_replays_backward_cut_from_the_original_input(self):
        with tempfile.TemporaryDirectory() as path:
            cert = Path(path)/'proof.json'
            for args in (['prove', EXAMPLE, '--experimental-lemmas', '--proof', cert],
                         ['verify', EXAMPLE, cert]):
                result = subprocess.run([sys.executable, '-B', '-m', 'descent', *args,
                                         '--discover', '--domain', 'integer'],
                                        cwd=Path(__file__).resolve().parents[1],
                                        timeout=60, capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn('PROVED', result.stdout)
            cut = json.loads(cert.read_text())['proof']['tree']['proof']['proof']
            self.assertEqual(cut['rule'], 'cut')
            self.assertEqual(cut['then']['evidence']['squares'][0]['poly'], {'a': '3', 'bb': '-5'})
