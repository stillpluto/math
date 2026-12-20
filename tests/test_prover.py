import copy
import json
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

from descent.facts import InvalidProof
from descent.logic import ALL_RULES, verify
from descent.prover import prove
from descent.report import totals
from descent.statement import parse_problem


class ProverTests(unittest.TestCase):
    def solved(self, goal, given='', domain='real', **options):
        result = prove(goal, given=given, domain=domain, **options)
        self.assertEqual(result['status'], 'proved', result['blockers'])
        cert = json.loads(json.dumps(result['certificate']))
        with patch('descent.strategies.solve', side_effect=AssertionError('核验不应重新找系数')):
            self.assertEqual(verify(goal, cert, given=given, domain=domain), result['depth'])
        self.assertLessEqual(result['depth'], options.get('max_depth', 11))
        self.assertIn(cert['goal'], result['markdown'])
        return cert

    def test_syntax_and_exact_coefficients(self):
        self.solved('（a＋b）² ＝ a**2 + 2ab + b²')
        self.solved('0.1x + 0.2x = 3x/10')
        self.solved('m > p', 'm ≥ n > p')
        self.solved('2u + 3v = 7', ['u+v=3', 'u-v=1'])
        self.solved('p = q', 'p <= q，q <= p')
        for goal in ['x/y=0', '0^0=1', '1e-3=-2', '1/2x=1', 'x^(-2)>0', 'x^101>1',
                     'x=1=2', 'x^2', 'sin(x)=x', '1/0=1', '6 | n^3-n', 'sum(k,1,n,k)=0']:
            with self.subTest(goal=goal), self.assertRaises(ValueError):
                parse_problem(goal)
        with self.assertRaises(ValueError):
            parse_problem('x=1', 'x>0\nbroken')
        with self.assertRaises(ValueError):
            parse_problem('x=1', 'x>=0', domain='complex')

    def test_discover_auxiliaries_with_changed_coefficients_and_order(self):
        for a, b in [(2, 5), (3, 7), (11, 2)]:
            self.solved(f'{a*a}u^2 + {b*b}v^2 >= {2*a*b}uv', reverse=b > a)
        self.solved('u^2+v^2+w^2>=1/3', 'u+v+w=1')
        self.solved('x^2+y^2=58', 'x+y=10; xy=21')
        self.solved('2*x^2+2*y^2>=4', 'xy=1')
        self.solved('(a^2+b^2+c^2)*(p^2+q^2+r^2)>=(ap+bq+cr)^2')
        self.solved('x^2+y^2>0', 'x!=0')
        self.solved('a^4>=b^4', 'a>=b>=0')
        self.solved('m>=n', 'm^2>=n^2,m>=0')

    def test_backward_square_conditions_are_verified(self):
        cert = self.solved('u+v>=6', 'u*v=9, u>=0, v>=0')
        self.assertIn('compare', [s.get('mode') for s in cert['steps']])
        self.solved('x=0', 'x^2+y^2=0')
        self.assertEqual(prove('u+v>=6', given='u*v=9')['status'], 'disproved')
        forged = copy.deepcopy(cert)
        forged['steps'][-1]['refs'][0] = 1
        with self.assertRaises(InvalidProof):
            verify('u+v>=6', forged, given='u*v=9, u>=0, v>=0')

    def test_domain_changes_outcome(self):
        self.solved('n^2>=n', domain='integer')
        self.solved('n^2>=1', 'n!=0', 'integer')
        self.solved('m>=1', domain='positive')
        self.assertEqual(prove('m>=1', domain='natural')['counterexample'], {'m': '0'})
        r = prove('n^2>=n')
        self.assertEqual(r['status'], 'disproved')
        x = Fraction(r['counterexample']['n'])
        self.assertLess(x*x, x)
        with self.assertRaises(InvalidProof):
            verify('n^2>=n', {**r['certificate'], 'domain': 'integer'}, domain='integer')

    def test_same_conclusion_different_hypotheses(self):
        goal = 'a^2>=b^2'
        self.solved(goal, 'a>=b,b>=0')
        result = prove(goal, given='a>=b')
        self.assertEqual(result['status'], 'disproved')
        cert = result['certificate']
        verify(goal, cert, given='a>=b')
        a, b = (Fraction(cert['counterexample'][v]) for v in ('a', 'b'))
        self.assertTrue(a >= b and a*a < b*b)
        for wrong in ({'a': '-2', 'b': '0'}, {'a': '2', 'b': '1'}):
            with self.assertRaises(InvalidProof):
                verify(goal, {**cert, 'counterexample': wrong}, given='a>=b')
        self.assertEqual(prove('x>0', given='x>=0')['status'], 'disproved')

    def test_not_proved_is_not_disproved(self):
        for options in [{'rules': ALL_RULES - {'SQUARE'}}, {'max_depth': 0}, {'rules': frozenset()}]:
            result = prove('x^2>=0', **options)
            self.assertEqual(result['status'], 'unknown')
            for key in ('certificate', 'markdown', 'counterexample'):
                self.assertIsNone(result[key])
        self.assertEqual(prove('a^2>=b^2', given='a>=b>=0', max_depth=1)['status'], 'unknown')
        self.assertEqual(prove('x^2!=2', domain='real')['status'], 'unknown')
        self.solved('x^2!=2', domain='integer')

    def test_complete_residue_coverage(self):
        self.solved('6 | n^3-n', domain='integer')
        self.solved('4 | p*q', '2|p, 2|q', 'integer')
        self.solved('2 | a', '2|a^2', 'integer')
        self.solved('3 | y^2-1', '3|y-1', 'integer')
        cert = self.solved('2|n*(n+1)', domain='integer')
        cert['goal'] = '2|n*(n+1)+1'
        with self.assertRaises(InvalidProof):
            verify(cert['goal'], cert, domain='integer')
        self.assertEqual(prove('2|x', given='3|x', domain='integer')['status'], 'disproved')

    def test_summation_synthesizes_and_rechecks_base_and_difference(self):
        goal = 'sum(j,1,m,2*j-1)=m^2'
        cert = self.solved(goal, domain='natural')
        self.solved('sum(i,0,n,i*n)=n^2*(n+1)/2', domain='natural')
        self.solved('sum(i,1,n,i^3)=sum(k,1,n,k)^2', domain='positive')
        self.solved('sum(j,0,t,1)=t+1', domain='natural')
        self.assertEqual(prove('sum(i,1,n,i)>0', domain='natural')['counterexample'], {'n': '0'})
        for monomial in ('', 'j'):
            forged = copy.deepcopy(cert)
            forged['steps'][0]['primitive'][monomial] = '1'
            with self.assertRaises(InvalidProof):
                verify(goal, forged, domain='natural')
        self.assertEqual(prove(goal, domain='natural', rules=ALL_RULES - {'INDUCTION'})['status'], 'unknown')

    def test_certificate_binds_problem_weights_and_rules(self):
        g, c = 'a>=c', 'a>=b; b>=c'
        cert = self.solved(g, c)
        verify('a ≥ c', cert, given='a >= b >= c')
        for goal, given, domain in [('a>c', c, 'real'), (g, 'a>=b', 'real'), (g, c, 'integer')]:
            with self.assertRaises(InvalidProof):
                verify(goal, cert, given=given, domain=domain)
        with self.assertRaises(InvalidProof):
            verify(g, cert, given=c, rules=ALL_RULES - {'COMBINE'})
        for key, value in [('refs', [1, 3]), ('weights', ['-1', '1']), ('weights', ['1', '2'])]:
            wrong = copy.deepcopy(cert)
            wrong['steps'][0][key] = value
            with self.assertRaises(InvalidProof):
                verify(g, wrong, given=c)

    def test_plain_equalities_are_not_legacy_negations(self):
        self.assertEqual(prove('x^4+y^4=z^4', domain='positive')['status'], 'disproved')
        self.assertEqual(prove('x^4+y^4!=z^4', domain='natural')['status'], 'disproved')
        g = 'x^3+y^3!=z^3'
        cert = self.solved(g, domain='positive')
        self.assertEqual(cert['method'], 'DESCENT')
        with self.assertRaises(InvalidProof):
            verify(g, {**cert, 'domain': 'natural'}, domain='natural')
        self.assertEqual(prove(g, domain='positive', rules=ALL_RULES - {'DESCENT'})['status'], 'unknown')

    def test_trace_dependencies_and_pruned_evidence(self):
        events = []
        result = prove('r^2>=s^2', given='r>=s>=0', on_event=events.append)
        seen = {}
        for event in events:
            if event['type'] == 'visit':
                for row in event['facts']:
                    self.assertTrue(set(row['from']) <= set(seen))
                    seen[row['id']] = event['id']
        self.assertEqual(events[-1]['type'], 'round_end')
        kept = events[-1]['kept']
        self.assertGreater(totals(result)['visited'], len(kept))
        self.assertEqual(len(kept), len(result['certificate']['steps']) + 1)
        self.assertEqual(events[-2]['closure'], 'GOAL')

    def test_cli_export_and_replay(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'evidence.json'
            args = [sys.executable, '-B', '-m', 'descent']
            goal, given = 'x^2>=1', 'x!=0'
            opts = ['--domain', 'integer', '--given', given]
            subprocess.run([*args, 'prove', goal, *opts, '--proof', path], check=True, capture_output=True)
            checked = subprocess.run([*args, 'verify', goal, path, *opts], check=True,
                                     text=True, capture_output=True)
            self.assertIn('核验通过', checked.stdout)
            wrong = subprocess.run([*args, 'verify', goal, path], capture_output=True)
            self.assertEqual(wrong.returncode, 2)
