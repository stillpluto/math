import copy
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from descent import library
from descent.facts import InvalidProof
from descent.logic import ALL_RULES, verify
from descent.prover import prove

TARGET = 'x^4*y^2+x^2*y^4+1>=3*x^2*y^2'


class ReuseTests(unittest.TestCase):
    def test_newly_proved_theorem_and_portable_certificate(self):
        with tempfile.TemporaryDirectory() as directory:
            source = prove('27uvw<=(u+v+w)^3', given='u>=0,v>=0,w>=0', library_dir=directory)
            self.assertEqual(source['status'], 'proved')
            Path(directory, 'arbitrary.json').write_text(json.dumps(source['certificate']))
            for goal in [TARGET, 'r^2+s^2+r^4*s^4>=3*r^2*s^2']:
                result = prove(goal, library_dir=directory)
                self.assertEqual(result['certificate']['method'], 'REUSE')
                self.assertEqual(result['certificate']['steps'][0]['exponent'], 3)
        with patch('descent.library.catalog', side_effect=AssertionError('核验不可访问定理目录')), \
             patch('descent.library.proposals', side_effect=AssertionError('核验不可重新匹配')):
            verify(goal, result['certificate'])

    def test_proof_cannot_be_trusted_by_name_or_tampered(self):
        cert = prove(TARGET)['certificate']
        for mutate in (lambda s: s.update(exponent=2), lambda s: s['binding'].update(a='x'),
                       lambda s: s['theorem']['cases']['branches'].pop('abc'),
                       lambda s: s['theorem'].update(method='WITNESS')):
            forged = copy.deepcopy(cert)
            mutate(forged['steps'][0])
            with self.assertRaises(InvalidProof):
                verify(TARGET, forged)
        for off in ['SQUARE', 'REUSE', 'ORDER', 'PRODUCT']:
            with self.assertRaises(InvalidProof):
                verify(TARGET, cert, rules=ALL_RULES-{off})

    def test_even_power_needs_sign_and_preconditions(self):
        with tempfile.TemporaryDirectory() as folder:
            lemma = prove('(a+b)^2>=4ab', library_dir=folder)['certificate']
            Path(folder, 'square.json').write_text(json.dumps(lemma))
            result = prove('x^2+y^2>=2xy', library_dir=folder)
            self.assertEqual(result['certificate']['method'], 'REUSE')
            forged = copy.deepcopy(result['certificate'])
            forged['goal'] = '-x^2-y^2>=2xy'
            with self.assertRaises(InvalidProof):
                verify(forged['goal'], forged)
            self.assertEqual(prove(forged['goal'], library_dir=folder)['status'], 'disproved')
        cert = prove(TARGET)['certificate']
        bad = copy.deepcopy(cert)
        bad['goal'] = 'x^3+y^3+1>=3xy'
        bad['steps'][0]['binding'] = {'a':'xxx','b':'yyy','c':''}
        with self.assertRaises(InvalidProof):
            verify(bad['goal'], bad)

    def test_rejected_auxiliary_is_not_a_counterexample_to_parent(self):
        result = prove(TARGET, rules=ALL_RULES-{'REUSE'})
        self.assertEqual(result['status'], 'unknown')
        self.assertIsNone(result['counterexample'])
        self.assertGreater(result['attempts'][0]['pruned'], 0)
        self.assertTrue(any('y=-1' in b for b in result['blockers']))

    def test_dynamic_capacity_and_method_dependencies(self):
        result = prove('(a+b+c+d)^4>=256abcd', given='a>=0,b>=0,c>=0,d>=0')
        self.assertEqual(result['status'], 'proved')
        self.assertGreater(result['attempts'][0]['expansions'], 0)
        for g, c, d, method, dependency in [
                ('(a^2+b^2+c^2)^3>=54*a^2*b^2*c^2', 'a+b+c=0', 'real', 'FACTORIZE', 'SQUARE'),
                ('x^2+y^2!=3*z^2', '', 'positive', 'SCALE_DOWN', 'RESIDUE')]:
            cert = prove(g, given=c, domain=d)['certificate']
            self.assertEqual(cert['method'], method)
            for code in (method, dependency):
                with self.assertRaises(InvalidProof):
                    verify(g, cert, given=c, domain=d, rules=ALL_RULES-{code})
