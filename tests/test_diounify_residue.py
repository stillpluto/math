"""发现模式与普通算术入口复用 residue_clash 证明 != 原子目标。

根因：Atom(p,'!=') 无 not_intro 形状，搜索永不到达 gamma+(p=0)
的模矛盾分支。桥接只用既有规则：order_cover 三分 + 等式支
residue_clash/false_elim + 严格支单前提 atom 组合，证书仍由
qcheck.verify(qrep=False) 独立重放；不新增核验器规则。
"""
import copy
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from descent import qcheck, qsearch

ROOT = Path(__file__).resolve().parent.parent


def _rules(node, out):
    if isinstance(node, dict):
        if isinstance(node.get('rule'), str):
            out.append(node['rule'])
        for v in node.values():
            _rules(v, out)
    elif isinstance(node, list):
        for v in node:
            _rules(v, out)
    return out


class TestResidueNeBridge(unittest.TestCase):
    def assertProved(self, goal, given, domain='integer', discovery=False):
        result = qsearch.prove(goal, given=given, domain=domain,
                               discovery=discovery, time_budget=10.0)
        self.assertEqual(result['status'], 'proved', (goal, given, result['stats']))
        cert = json.loads(json.dumps(result['certificate']))
        self.assertIs(qcheck.verify(goal, cert, given, domain, qrep=False), True)
        rules = _rules(cert['proof'], [])
        self.assertIn('residue_clash', rules)
        self.assertIn('order_cover', rules)
        return cert

    def test_target_discover_and_default_contrast(self):
        # 量化搜索仍按 discovery 开关分流。普通 CLI 独立调用 try_arithmetic。
        self.assertProved('x^2+y^2!=n', '4|n-3', discovery=True)
        result = qsearch.prove('x^2+y^2!=n', given='4|n-3', domain='integer',
                               discovery=False, time_budget=10.0)
        self.assertEqual(result['status'], 'unknown')

    def test_plain_arithmetic_clash_and_solvable_neighbor(self):
        for goal, given in [('x^2+y^2!=n', '4|n-3'), ('x^2!=n', '3|n-2')]:
            with self.subTest(goal=goal):
                result = qsearch.try_arithmetic(goal, given)
                self.assertIsNotNone(result)
                cert = result['certificate']
                self.assertIn('residue_clash', _rules(cert['proof'], []))
                self.assertTrue(qcheck.verify(goal, cert, given, 'integer', qrep=False))
        # n=x=1 是解，不能把非空同余类误判为矛盾。
        self.assertIsNone(qsearch.try_arithmetic('x^2!=n', '3|n-1'))

    def test_other_moduli_migrate(self):
        self.assertProved('x^2+y^2!=n', '8|n-3', discovery=True)
        self.assertProved('x^2!=n', '3|n-2', discovery=True)
        self.assertProved('forall x: x^2!=n', '3|n-2', discovery=True)

    def test_nonconstant_rhs(self):
        self.assertProved('x^2+y^2!=n*m', '4|n-3\n4|m-1', discovery=True)

    def test_tampered_clash_rejected(self):
        cert = self.assertProved('x^2+y^2!=n', '4|n-3', discovery=True)
        bad = copy.deepcopy(cert)

        def find(node):
            if isinstance(node, dict):
                if node.get('rule') == 'residue_clash':
                    return node
                for v in node.values():
                    got = find(v)
                    if got is not None:
                        return got
            elif isinstance(node, list):
                for v in node:
                    got = find(v)
                    if got is not None:
                        return got
            return None

        clash = find(bad['proof'])
        self.assertIsNotNone(clash)
        clash['enum_modulus'] = 3
        with self.assertRaises(ValueError):
            qcheck.verify('x^2+y^2!=n', bad, '4|n-3', 'integer', qrep=False)

    def test_satisfiable_not_proved(self):
        # n≡1 (mod 4) 时 x=1,y=2,n=5 满足等式：不得证明 !=，
        # 只允许 UNKNOWN 或经核验的反例。
        result = qsearch.prove('x^2+y^2!=n', given='4|n-1', domain='integer',
                               discovery=True, time_budget=10.0)
        self.assertIn(result['status'], ('unknown', 'disproved'))
        if result['status'] == 'disproved':
            cert = json.loads(json.dumps(result['certificate']))
            self.assertIs(qcheck.verify('x^2+y^2!=n', cert, '4|n-1',
                                        'integer', qrep=False), True)

    def test_nonconstant_satisfiable_not_proved(self):
        result = qsearch.prove('x^2+y^2!=n*m', given='4|n-1\n4|m-1',
                               domain='integer', discovery=True, time_budget=10.0)
        self.assertNotEqual(result['status'], 'proved')

    def test_real_domain_not_proved(self):
        # 同余只在整数类域成立：实数域不得借模穷尽冒充证明。
        result = qsearch.prove('x^2+y^2!=n', given='4|n-3', domain='real',
                               discovery=True, time_budget=6.0)
        self.assertEqual(result['status'], 'unknown')

    def test_strict_sign_ne_regression(self):
        result = qsearch.prove('x!=0', given='x>0', domain='integer',
                               discovery=True, time_budget=6.0)
        self.assertEqual(result['status'], 'proved')
        cert = json.loads(json.dumps(result['certificate']))
        self.assertIs(qcheck.verify('x!=0', cert, 'x>0', 'integer', qrep=False), True)


class TestDiscoverCli(unittest.TestCase):
    def test_discover_prove_and_verify_roundtrip(self):
        with tempfile.TemporaryDirectory() as tmp:
            proof = Path(tmp) / 'cert.json'
            shown = subprocess.run(
                [sys.executable, '-m', 'descent', 'candidate', 'x^2+y^2!=n',
                 '--given', '4|n-3', '--domain', 'integer',
                 '--discover', '--proof', str(proof)],
                cwd=ROOT, capture_output=True, text=True, timeout=120)
            self.assertEqual(shown.returncode, 0, shown.stdout + shown.stderr)
            self.assertIn('证明候选，未经 Lean 核验', shown.stdout)
            self.assertTrue(proof.exists())
            checked = subprocess.run(
                [sys.executable, '-m', 'descent', 'inspect', 'x^2+y^2!=n',
                 str(proof), '--given', '4|n-3', '--domain', 'integer',
                 '--discover'],
                cwd=ROOT, capture_output=True, text=True, timeout=60)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertIn('预检通过', checked.stdout)


if __name__ == '__main__':
    unittest.main()
