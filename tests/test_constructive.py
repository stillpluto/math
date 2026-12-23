"""从外部题面搜索，禁用预置路径，独立重放并篡改关键步骤。"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from descent import gdcheck, gdescent, proofcheck, rules
from descent.facts import InvalidProof
from descent.statement import parse_problem
from descent.unified import prove_unified


def nodes(node):
    if 'action' in node:
        yield node
        for branch in node['branches'].values():
            yield from nodes(branch)


def forbidden(*args):
    raise AssertionError('构造模式调用了预置规则')


class ConstructiveTests(unittest.TestCase):
    def test_fourth_powers_without_presets(self):
        goal = 'x^4+y^4=z^4'
        allowed = gdcheck.CONSTRUCTIVE_RULES
        legacy = {k: forbidden for k in ('PY', 'SQ', 'POWER', 'CONJ')}
        with patch.dict(rules.SINGLE, legacy), patch.object(gdcheck, '_check_pythagorean', forbidden):
            control = gdescent.search(goal, rules=allowed - {'ROOTS'})
            self.assertEqual(control['status'], 'unknown')
            result = gdescent.search(goal, rules=allowed)
            self.assertEqual(result['status'], 'proved')
            cert = json.loads(json.dumps(result['certificate']))
            self.assertEqual(gdcheck.verify(goal, cert, allowed), result['depth'])
        self.assertFalse(set(cert['rules']) & set(legacy))
        actions = [n['action'] for n in nodes(cert['tree'])]
        self.assertFalse({a[0] for a in actions} & set(legacy))
        self.assertIn('MIN', [a[0] for a in actions])
        self.assertIn('ROOTS', [a[0] for a in actions])
        with self.assertRaises(InvalidProof):
            gdcheck.verify(goal, cert, allowed - {'ROOTS'})
        for key in ('valuations', 'coprime_pairs', 'positivity'):
            bad = copy.deepcopy(cert)
            action = next(n['action'] for n in nodes(bad['tree']) if n['action'][0] == 'ROOTS')
            action[2][key].clear()
            with self.assertRaises(InvalidProof):
                gdcheck.verify(goal, bad, allowed)

    def test_unified_descent_cache_and_replay_policy(self):
        goal = 'x^4+y^4!=z^4'
        preset = prove_unified(goal, domain='positive')['certificate']
        allowed = gdcheck.CONSTRUCTIVE_RULES
        result = prove_unified(goal, domain='positive', descent_rules=allowed)
        cert = result['certificate']
        self.assertIn('ROOTS', cert['proof']['cert']['rules'])
        proofcheck.verify(goal, cert, domain='positive', descent_rules=allowed)
        with self.assertRaises(proofcheck.InvalidProof):
            proofcheck.verify(goal, preset, domain='positive', descent_rules=allowed)
        with self.assertRaises(proofcheck.InvalidProof):
            proofcheck.verify(goal, cert, domain='positive')

    def test_quantified_givens_and_conjunction(self):
        given = ['a^2+b^2=c^2', 'gcd(a,b)=1', '2|b', '2|a-1']
        goal = '∃m. ∃n. a+n^2=m^2 ∧ 2*m*n=b ∧ m^2+n^2=c'
        result = prove_unified(goal, given, 'positive')
        self.assertEqual(result['status'], 'proved')
        cert = result['certificate']
        self.assertEqual(cert['proof']['kind'], 'roots')
        proofcheck.verify(goal, cert, given, 'positive')
        with self.assertRaises(proofcheck.InvalidProof):
            proofcheck.verify(goal, cert, given, 'integer')
        cert['given'] = '\n'.join(given[0:1] + given[2:])
        with self.assertRaises(proofcheck.InvalidProof):
            proofcheck.verify(goal, cert, cert['given'], 'positive')

    def test_do_not_parse_quantifiers_as_products(self):
        with self.assertRaises(ValueError):
            parse_problem('exists y=x+1')
        result = prove_unified('y^2>=0', given=['∃x. x^2=y'], domain='integer')
        self.assertEqual(result['status'], 'proved')
        proofcheck.verify('y^2>=0', result['certificate'], ['∃x. x^2=y'], 'integer')

    def test_cli_and_separate_replay(self):
        goal = '∀x. ∃y. (x+1)^2=y ∧ y>=0'
        cmd = [sys.executable, '-m', 'descent']
        with tempfile.TemporaryDirectory() as tmp:
            path = str(Path(tmp) / 'proof.json')
            for args in (['candidate', goal, '--proof', path], ['inspect', goal, path]):
                proc = subprocess.run(cmd + args + ['--domain', 'integer'],
                                      capture_output=True, text=True, timeout=15)
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            cert = json.loads(Path(path).read_text())
            with self.assertRaises(proofcheck.InvalidProof):
                proofcheck.verify('∃y. ∀x. (x+1)^2=y ∧ y>=0', cert, domain='integer')
