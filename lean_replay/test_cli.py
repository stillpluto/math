"""正式入口必须由 Lean 判定，Python 预检无法代替。"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class FormalCliTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.proof = Path(folder.name) / 'proof.json'
        self.source = self.proof.with_suffix('.lean')

    def cli(self, *args, expected=0, env=None):
        run = subprocess.run([sys.executable, '-m', 'descent', *args],
                             env=env, capture_output=True, text=True, timeout=60)
        self.assertEqual(run.returncode, expected, run.stdout + run.stderr)
        return run.stdout + run.stderr

    def test_no_fallback_or_export_without_lean(self):
        output = self.cli('prove', 'x^2>=0', '--proof', self.proof, '--lean', self.source,
                          expected=2, env=dict(os.environ, PATH=''))
        self.assertIn('environment_error', output)
        self.assertNotIn('PROVED', output)
        self.assertFalse(self.source.exists())
        self.assertFalse(self.proof.exists())

    def test_quantified_candidate_needs_lean(self):
        goal = 'forall x. x=x'
        self.assertIn('未经 Lean 核验', self.cli('candidate', goal, '--proof', self.proof))
        output = self.cli('verify', goal, self.proof, '--lean', self.source, expected=2,
                          env=dict(os.environ, PATH=''))
        self.assertIn('environment_error', output)
        self.assertFalse(self.source.exists())

    @unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
    def test_discovery_witness_and_refutation(self):
        for goal, verdict in [('exists w. w>=0 and w*w=u*u', 'PROVED'),
                              ('forall x. x>0', 'DISPROVED')]:
            out = self.cli('prove', goal, '--proof', self.proof, '--discover')
            self.assertTrue(out.startswith(verdict + '，'), out)
            replay = self.cli('verify', goal, self.proof, '--discover')
            self.assertEqual(out, replay)
            self.cli('verify', goal, self.proof, '--discover', '--given', 'u>0', expected=2)

    @unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
    def test_positive_roundtrip_and_tampering(self):
        goal = 'x^2>=0'
        output = self.cli('prove', goal, '--proof', self.proof, '--lean', self.source)
        self.assertTrue(output.startswith('PROVED，'), output)
        self.assertIn('#print axioms checked_candidate', self.source.read_text())
        self.assertIn('PROVED，', self.cli('verify', goal, self.proof))
        self.cli('verify', 'x^2>=1', self.proof, expected=2)
        cert = json.loads(self.proof.read_text())
        cert['proof']['squares'][0]['weight'] = '2'
        self.proof.write_text(json.dumps(cert))
        self.source.unlink()
        output = self.cli('verify', goal, self.proof, '--lean', self.source, expected=2)
        self.assertIn('unsolved goals', output)
        self.assertFalse(self.source.exists())

    @unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
    def test_same_input_different_domain(self):
        goal = 'x^2>=x'
        self.assertIn('DISPROVED，', self.cli('prove', goal, '--proof', self.proof))
        self.assertIn('DISPROVED，', self.cli('verify', goal, self.proof))
        self.cli('verify', goal, self.proof, '--domain', 'integer', expected=2)
        cert = json.loads(self.proof.read_text())
        cert['proof']['values']['x'] = '1'
        self.proof.write_text(json.dumps(cert))
        self.cli('verify', goal, self.proof, expected=2)
        output = self.cli('prove', goal, '--domain', 'integer', '--proof', self.proof)
        self.assertTrue(output.startswith('PROVED，'), output)
