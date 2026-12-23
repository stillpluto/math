"""多层存在量词树反例：搜索生成、qcheck 独立重放、篡改拒绝与预算门禁。

题目均为自拟对照：模穷尽（两平方和/立方和）、符号（四平方和=-1）、
带前提/蕴含/合取体、真题不误判、legacy env 兼容与显式小预算保留。
"""
import copy
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

from descent import qcheck, qsearch  # noqa: E402


def _rules(node, out=None):
    out = set() if out is None else out
    if isinstance(node, dict):
        if isinstance(node.get('rule'), str):
            out.add(node['rule'])
        for v in node.values():
            _rules(v, out)
    elif isinstance(node, list):
        for v in node:
            _rules(v, out)
    return out


def _find(node, rule):
    if isinstance(node, dict):
        if node.get('rule') == rule:
            return node
        for v in node.values():
            got = _find(v, rule)
            if got is not None:
                return got
    elif isinstance(node, list):
        for v in node:
            got = _find(v, rule)
            if got is not None:
                return got
    return None


def _disproved(tc, goal, given='', domain='integer', budget=10.0, **kw):
    r = qsearch.prove(goal, given=given, domain=domain,
                      time_budget=budget, **kw)
    tc.assertEqual(r['status'], 'disproved', r['stats'])
    cert = json.loads(json.dumps(r['certificate']))
    tc.assertIs(qcheck.verify(goal, cert, given=given, domain=domain), True)
    return r, cert


class TestTreeRefutationProve(unittest.TestCase):
    def test_modulus_explicit_forall(self):
        r, cert = _disproved(
            self, 'forall n: exists x y: x^2+y^2=n', domain='natural')
        self.assertEqual(r['stats']['refute']['cert_kind'], 'modulus')
        self.assertEqual(cert['proof']['env'], {'n': '3'})
        clash = _find(cert['proof']['tree'], 'residue_clash')
        self.assertIsNotNone(clash)
        self.assertEqual(clash['enum_modulus'], 4)
        self.assertEqual(clash['vars'], ['a', 'b'])

    def test_modulus_implicit_and_cubes(self):
        r, cert = _disproved(
            self, 'forall x: exists y z: y^3+z^3=x', domain='integer')
        self.assertEqual(cert['proof']['env'], {'x': '3'})
        clash = _find(cert['proof']['tree'], 'residue_clash')
        self.assertIsNotNone(clash)
        self.assertIn(clash['enum_modulus'], (7, 9))

    def test_three_squares_natural_first_counterexample_at_seven(self):
        r, cert = _disproved(
            self, 'forall n: exists x y z: x^2+y^2+z^2=n', domain='natural')
        self.assertEqual(cert['proof']['env'], {'n': '7'})
        self.assertEqual(r['stats']['refute']['cert_kind'], 'modulus')

    def test_sign_no_param_four_squares(self):
        r, cert = _disproved(
            self, 'exists x y z w: x^2+y^2+z^2+w^2=-1', domain='integer')
        self.assertEqual(r['stats']['refute']['cert_kind'], 'sign')
        self.assertEqual(cert['proof']['env'], {})
        rules = _rules(cert['proof']['tree'])
        self.assertNotIn('residue_clash', rules)
        atom = _find(cert['proof']['tree'], 'atom')
        self.assertIsNotNone(atom)
        self.assertEqual(len(atom['evidence']['squares']), 4)
        self.assertEqual(atom['evidence']['offset'], '1')

    def test_sign_after_default_witness_exhaustion(self):
        # 主搜索默认 witness 额度耗尽后不得跳过反例路径（显式小预算
        # 语义另见 test_explicit_small_budget_preserved）。
        r, cert = _disproved(
            self, 'forall n: exists x y z w: x^2+y^2+z^2+w^2=-1',
            domain='integer')
        self.assertEqual(r['stats']['refute']['cert_kind'], 'sign')
        self.assertGreaterEqual(r['stats']['reasons']['witness_budget'], 1)

    def test_given_premise_and_imp_and_and_body(self):
        _disproved(self, 'exists x y: x^2+y^2=n', given='n>=0',
                   domain='integer')
        _disproved(self, '(n=3) => exists x y: x^2+y^2=n', domain='integer')
        _disproved(self,
                   'forall n: exists x y: (x^2+y^2=n and x>=0)',
                   domain='natural')
        # 谓词体：gcd(x,y)=-2 无整数见证（描述符 never 经模穷尽导出）
        _disproved(self, 'forall n: exists x y: gcd(x,y)=n',
                   domain='integer')
        # 合取体的符号分量须经 and_elim cut 单独取出（模穷尽不适用时）
        _disproved(
            self,
            'forall n: exists x y z w: (x^2+y^2+z^2+w^2=-1 and x>=0)',
            domain='integer')

    def test_given_restricting_away_counterexample_stays_unknown(self):
        r = qsearch.prove('exists x y: x^2+y^2=n', given='0<=n\nn<=2',
                          domain='integer', time_budget=8.0)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertIsNone(r['certificate'])

    def test_true_statement_not_disproved(self):
        r = qsearch.prove(
            'forall n: exists a b c d: a^2+b^2+c^2+d^2=n^2',
            domain='natural', time_budget=10.0)
        self.assertEqual(r['status'], 'proved', r['stats'])
        self.assertIs(qcheck.verify(
            'forall n: exists a b c d: a^2+b^2+c^2+d^2=n^2',
            r['certificate'], domain='natural'), True)

    def test_single_layer_scope_remains_unknown(self):
        # 搜索侧树生成范围为多层 ∃（本次断开点）；单层旧口径不变。
        for goal, given, dom in (
                ('exists y: 2*y=x', '', 'integer'),
                ('forall n: exists k: k^2=n', 'n>=0', 'natural')):
            r = qsearch.prove(goal, given=given, domain=dom,
                              time_budget=8.0)
            self.assertEqual(r['status'], 'unknown', (goal, r['stats']))
            self.assertEqual(r['stats']['refute']['reason'],
                             'inapplicable:shape')

    def test_explicit_small_budget_preserved(self):
        r = qsearch.prove('forall x. exists y,z. y^3+z^3=x',
                          witness_budget=5, time_budget=8.0)
        self.assertEqual((r['status'], r['stats']['candidates'],
                          r['stats']['reason']),
                         ('unknown', 5, 'witness_budget'))
        self.assertEqual(r['stats']['refute']['reason'],
                         'explicit_budget_small')
        r2 = qsearch.prove('forall x: exists y z: y^3+z^3=x',
                           domain='integer', time_budget=0.001)
        self.assertEqual(r2['status'], 'unknown', r2['stats'])
        self.assertIsNone(r2['certificate'])

    def test_legacy_env_compat(self):
        # 旧 env-only 证书（无 tree 字段）继续可用且形状不变。
        cert = {'goal': 'exists y: y^2=-1', 'given': '', 'domain': 'integer',
                'proof': {'kind': 'counterexample', 'env': {}}}
        self.assertIs(qcheck.verify('exists y: y^2=-1', cert,
                                    domain='integer'), True)
        cert2 = {'goal': 'forall x: x>=1', 'given': '', 'domain': 'integer',
                 'proof': {'kind': 'counterexample', 'env': {'x': '0'}}}
        self.assertIs(qcheck.verify('forall x: x>=1', cert2,
                                    domain='integer'), True)
        r, cert3 = _disproved(self, 'exists y: y^2=-1', domain='integer')
        self.assertNotIn('tree', cert3['proof'])
        self.assertEqual(cert3['proof']['env'], {})


class TestTreeRefutationTamper(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tc = cls(getattr(cls, '_testMethodName', 'run'))
        _, cls.mod = _disproved(
            tc, 'forall n: exists x y: x^2+y^2=n', domain='natural')
        cls.mod_goal = 'forall n: exists x y: x^2+y^2=n'
        _, cls.sign = _disproved(
            tc, 'exists x y z w: x^2+y^2+z^2+w^2=-1', domain='integer')
        cls.sign_goal = 'exists x y z w: x^2+y^2+z^2+w^2=-1'

    def _reject(self, cert, goal, given='', domain='natural', **kw):
        with self.assertRaises(ValueError):
            qcheck.verify(goal, cert, given=given, domain=domain, **kw)

    def test_env_tamper_missing_extra_and_bound_var(self):
        for mutate in (
                lambda c: c['proof']['env'].update({'n': '2'}),
                lambda c: c['proof'].update({'env': {}}),
                lambda c: c['proof']['env'].update({'z': '1'}),
                lambda c: c['proof']['env'].update({'x': '0'}),
                lambda c: c['proof']['env'].update({'n': '3.0'}),
                lambda c: c['proof']['env'].update({'n': True}),
        ):
            bad = copy.deepcopy(self.mod)
            mutate(bad)
            self._reject(bad, self.mod_goal)

    def test_modulus_node_tamper(self):
        for mutate in (
                lambda nd: nd.update({'enum_modulus': 2}),
                lambda nd: nd.update({'enum_modulus': True}),
                lambda nd: nd.update({'vars': ['a']}),
                lambda nd: nd.update({'vars': ['b', 'a']}),
                lambda nd: nd.update({'premises': [1]}),
                lambda nd: nd.update({'premises': []}),
        ):
            bad = copy.deepcopy(self.mod)
            mutate(_find(bad['proof']['tree'], 'residue_clash'))
            self._reject(bad, self.mod_goal)

    def test_sign_evidence_tamper(self):
        for mutate in (
                lambda ev: ev.update({'offset': '2'}),
                lambda ev: ev.update({'offset': '0'}),
                lambda ev: ev['squares'].pop(),
                lambda ev: ev['squares'][0].update({'coeff': '2'}),
                lambda ev: ev['squares'][0].update({'poly': {'a': '1', 'b': '1'}}),
        ):
            bad = copy.deepcopy(self.sign)
            mutate(_find(bad['proof']['tree'], 'atom')['evidence'])
            self._reject(bad, self.sign_goal, domain='integer')

    def test_cross_problem_domain_and_given(self):
        self._reject(copy.deepcopy(self.mod),
                     'forall n: exists x y: x^2+y^2=n+1')
        # 证书自报域与指定域不一致（顶层域绑定先行拒绝）
        self._reject(copy.deepcopy(self.mod), self.mod_goal,
                     domain='integer')
        # given 与 env 不一致：把 given 同步改到 n>=4 后 env n=3 不满足
        bad = copy.deepcopy(self.mod)
        bad['given'] = 'n>=4'
        self._reject(bad, self.mod_goal, given='n>=4')
        # 正数域拒绝 0（域检查先于树核验）
        bad = copy.deepcopy(self.mod)
        bad['domain'] = 'positive'
        bad['proof']['env'] = {'n': '0'}
        self._reject(bad, self.mod_goal, domain='positive')
        legacy_zero = {'goal': 'forall x: x>=1', 'given': '',
                       'domain': 'positive',
                       'proof': {'kind': 'counterexample', 'env': {'x': '0'}}}
        self._reject(legacy_zero, 'forall x: x>=1', domain='positive')

    def test_forged_tree_shapes_rejected_and_ablation(self):
        bad = copy.deepcopy(self.mod)
        bad['proof']['tree'] = {'rule': 'qrep_goal', 'cert': {}}
        self._reject(bad, self.mod_goal)
        bad = copy.deepcopy(self.mod)
        bad['proof']['tree'] = {'rule': 'assumption', 'index': 0}
        self._reject(bad, self.mod_goal)
        bad = copy.deepcopy(self.mod)
        bad['proof']['extra'] = {}
        self._reject(bad, self.mod_goal)
        # 合法树不依赖 qrep/descent 容器规则：消融开关下仍成立
        self.assertIs(qcheck.verify(self.mod_goal, copy.deepcopy(self.mod),
                                    domain='natural', qrep=False), True)
        self.assertIs(qcheck.verify(self.mod_goal, copy.deepcopy(self.mod),
                                    domain='natural',
                                    descent_rules=frozenset()), True)
        # 单值 env 不能冒充多层 ∃ 的不存在见证（无 tree 的 legacy 口径）
        self._reject({'goal': 'exists x y: x^2+y^2=3', 'given': '',
                      'domain': 'integer',
                      'proof': {'kind': 'counterexample', 'env': {'x': '0'}}},
                     'exists x y: x^2+y^2=3', domain='integer')


class TestRefuteCliAndProcess(unittest.TestCase):
    def test_cli_prove_verify_tamper_independent_process(self):
        goal = 'forall n: exists x y: x^2+y^2=n'
        with tempfile.TemporaryDirectory() as td:
            cert_path = Path(td) / 'cert.json'
            out = subprocess.run(
                [sys.executable, '-m', 'descent', 'candidate', goal,
                 '--domain', 'natural', '--proof', str(cert_path)],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            self.assertIn('反例候选', out.stdout)
            cert = json.loads(cert_path.read_text(encoding='utf-8'))
            self.assertIn('tree', cert['proof'])
            out = subprocess.run(
                [sys.executable, '-m', 'descent', 'inspect', goal,
                 str(cert_path), '--domain', 'natural'],
                cwd=str(ROOT), capture_output=True, text=True, timeout=60)
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            self.assertIn('反例候选', out.stdout)
            cert['proof']['env']['n'] = '2'
            bad_path = Path(td) / 'bad.json'
            bad_path.write_text(json.dumps(cert), encoding='utf-8')
            out = subprocess.run(
                [sys.executable, '-m', 'descent', 'inspect', goal,
                 str(bad_path), '--domain', 'natural'],
                cwd=str(ROOT), capture_output=True, text=True, timeout=60)
            self.assertNotEqual(out.returncode, 0, out.stdout + out.stderr)


if __name__ == '__main__':
    unittest.main()
