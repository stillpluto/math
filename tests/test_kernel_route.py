"""qsearch -> gdescent 路由：真证书重放、篡改拒绝与零解/有解反例拒绝。

被路由的方程均为通用递降可证的正整数无解方程 (x^4+y^4=z^4 型)；
自然数域下该方程有零解 (0,0,0)，路由不得在缺少严格正性出处时
给出证明。所有结论都经 qcheck.verify 独立重放。
"""
import copy
import json
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from descent import kernel_route, proofcheck, qcheck, qsearch
from descent.gdcheck import GENERIC_RULES
from descent.proofcheck import InvalidProof
from descent.qformula import FalseF, parse_formula, parse_given, prepare
from descent.qsearch import prove
from descent.unified import prove_unified

FLT4_NEQ = 'x^4+y^4!=z^4'
SIGNS = 'gcd(x,y)=1\nx>0\ny>0\nz>0'


def find_kernel(node):
    if isinstance(node, dict):
        if node.get('rule') == 'kernel_descent':
            return node
        for v in node.values():
            found = find_kernel(v)
            if found is not None:
                return found
    elif isinstance(node, list):
        for v in node:
            found = find_kernel(v)
            if found is not None:
                return found
    return None


def proved_cert(goal, given='', domain='positive', budget=8.0):
    result = prove(goal, given, domain, time_budget=budget)
    assert result['status'] == 'proved', result
    assert qcheck.verify(goal, result['certificate'], given, domain) is True
    kernel = find_kernel(result['certificate']['proof'])
    assert kernel is not None, result['certificate']
    return result['certificate'], kernel


class TestKernelRouteReplay(unittest.TestCase):
    def test_unified_list_premises_with_default_rules(self):
        goal, given = 'a=b', ['a=c', 'b=c']
        result = prove_unified(goal, given, descent_rules=None)
        self.assertEqual(result['status'], 'proved')
        proofcheck.verify(goal, result['certificate'], given)

    def test_neq_positive_replay(self):
        _cert, node = proved_cert(FLT4_NEQ)
        self.assertEqual(node['domain'], 'positive')
        self.assertEqual([b for b, _e in node['eigen']], ['x', 'y', 'z'])
        self.assertEqual(node['positive'], sorted(node['scope']))
        self.assertEqual(node['coprime'], [])
        self.assertEqual(node['rules'], node['certificate']['rules'])
        self.assertLessEqual(set(node['rules']), GENERIC_RULES)
        # 子证书原题是重建的特征变量方程 (a,b,c 为新鲜特征变量)
        self.assertTrue(node['certificate']['goal'].endswith('= c^4'),
                        node['certificate']['goal'])

    def test_forall_not_and_not_exists_replay(self):
        for goal in ('forall x,y,z: not (x^4+y^4=z^4)',
                     'not exists x,y,z: x^4+y^4=z^4',
                     'forall x,y,z: x^4+y^4!=z^4'):
            with self.subTest(goal=goal):
                _cert, node = proved_cert(goal)
                self.assertEqual([b for b, _e in node['eigen']], ['x', 'y', 'z'])

    def test_natural_with_signs_and_coprime_replay(self):
        _cert, node = proved_cert(FLT4_NEQ, SIGNS, 'natural')
        self.assertEqual(node['domain'], 'natural')
        self.assertEqual(node['eigen'], [])
        self.assertEqual(node['scope'], ['x', 'y', 'z'])
        self.assertEqual(node['coprime'], [['x', 'y']])
        self.assertEqual(node['positive'], ['x', 'y', 'z'])
        self.assertEqual(node['source'], {'kind': 'gamma', 'ref': 4, 'path': []})
        self.assertFalse(node['flip'])

    def test_false_branch_replay(self):
        given = 'x^4+y^4=z^4\n' + SIGNS
        _cert, node = proved_cert('false', given, 'natural')
        self.assertEqual(node['source']['ref'], 0)
        self.assertEqual(node['coprime'], [['x', 'y']])
        self.assertEqual(node['eigen'], [])

    def test_irrelevant_composite_premises_ignored(self):
        # ∃/∨ 前提与目标无关：路由只取根据合取叶，不得因复合前提整分支拒绝
        given = 'x^4+y^4=z^4\nx>0\ny>0\nz>0\nexists w: w>=0\nx>=0 or y>=0'
        _cert, node = proved_cert('false', given, 'natural')
        self.assertEqual(node['source']['ref'], 0)
        _cert2, _node2 = proved_cert('not exists x,y,z: x^4+y^4=z^4',
                                      'x>=0 or y>=0', 'positive')

    def test_flipped_scaled_and_square_replay(self):
        cases = [('z^4!=x^4+y^4', True), ('2*x^4+2*y^4!=2*z^4', False),
                 ('x^4+y^4!=z^2', False)]
        for goal, flip in cases:
            with self.subTest(goal=goal):
                _cert, node = proved_cert(goal)
                self.assertIs(node['flip'], flip)


class TestKernelRouteRejection(unittest.TestCase):
    def base_cert(self):
        cert, _node = proved_cert(FLT4_NEQ, SIGNS, 'natural')
        # json 往返确保篡改的是纯 JSON 证书形状
        import json
        return json.loads(json.dumps(cert))

    def assert_rejected(self, cert, goal=FLT4_NEQ, given=SIGNS, domain='natural'):
        with self.assertRaises(ValueError):
            qcheck.verify(goal, cert, given, domain)

    def test_tampered_bindings_rejected(self):
        mutations = {
            'coprime': lambda n: n.update(coprime=[['x', 'z']]),
            'positive': lambda n: n.update(positive=['x', 'y']),
            'scope': lambda n: n.update(scope=['x', 'y']),
            'source': lambda n: n['source'].update(ref=0),
            'equation': lambda n: n['equation'].update(zzzz='1'),
            'flip': lambda n: n.update(flip=True),
            'domain': lambda n: n.update(domain='positive'),
            'map': lambda n: n['certificate'].update(map={'A': 'z^3'}),
            'tree_action': lambda n: n['certificate']['tree'].update(
                action=['NORM', 1]),
            'extra_rule': lambda n: (n['rules'].append('NORM'),
                                     n['certificate']['rules'].append('NORM')),
            'candidate': lambda n: n['certificate'].update(
                candidate='x^4 + y^4 = A^3'),
        }
        base = self.base_cert()
        for name, mutate in mutations.items():
            with self.subTest(tamper=name):
                bad = copy.deepcopy(base)
                mutate(find_kernel(bad['proof']))
                self.assert_rejected(bad)

    def test_removed_signs_rejected(self):
        # 去掉 z>0：正性出处缺失，同一递降节点不得在自然数域重放
        bad = self.base_cert()
        given = 'gcd(x,y)=1\nx>0\ny>0'
        bad['given'] = given
        self.assert_rejected(bad, given=given)
        # 去掉全部符号条件亦拒绝
        bad = self.base_cert()
        bad['given'] = ''
        self.assert_rejected(bad, given='')

    def test_eigen_tamper_rejected(self):
        cert, _node = proved_cert(FLT4_NEQ)
        bad = copy.deepcopy(cert)
        find_kernel(bad['proof'])['eigen'][0][1] = 'x'
        with self.assertRaises(ValueError):
            qcheck.verify(FLT4_NEQ, bad, '', 'positive')
        bad = copy.deepcopy(cert)
        find_kernel(bad['proof'])['scope'] = find_kernel(bad['proof'])['scope'][:-1]
        with self.assertRaises(ValueError):
            qcheck.verify(FLT4_NEQ, bad, '', 'positive')

    def test_zero_solution_rejected(self):
        # ¬∃x,y,z. x^4+y^4=z^4 在自然数域为假：(0,0,0) 是解。
        goal_f = parse_formula('not exists x,y,z: x^4+y^4=z^4')
        gamma, wrapped, params, _ = prepare(goal_f, [])
        self.assertIsNone(kernel_route.plan(gamma, params, wrapped, 'natural'))
        self.assertIsNotNone(kernel_route.plan(gamma, params, wrapped, 'positive'))
        self.assertIsNone(kernel_route.plan(gamma, params, wrapped, 'real'))
        goal = 'forall x,y,z: not (x^4+y^4=z^4)'

        def assert_zero_counterexample(result):
            cert = result['certificate']
            self.assertIsNotNone(cert)
            self.assertEqual(cert['goal'], goal)
            self.assertEqual(cert['domain'], 'natural')
            self.assertEqual(cert['proof']['kind'], 'counterexample')
            self.assertEqual(cert['proof']['env'],
                             {'x': '0', 'y': '0', 'z': '0'})
            self.assertIs(qcheck.verify(goal, cert, given='', domain='natural',
                                        qrep=False), True)

        # 原默认 3 秒配置的安全检查：绝不得 proved。找到合法零解反例
        # 时须经原题自然数域完整重放；未找到时只能是时间/预算中止，
        # 且不得带有任何证书。
        result = prove(goal, '', 'natural', time_budget=3.0)
        self.assertNotEqual(result['status'], 'proved',
                            result['stats'].get('reason'))
        if result['status'] == 'disproved':
            assert_zero_counterexample(result)
        else:
            self.assertEqual(result['status'], 'unknown')
            self.assertIsNone(result['certificate'])
            self.assertIn(result['stats'].get('reason'),
                          ('超时', 'witness_budget', 'node_budget'))

        # 单独的确定性验证：固定小搜索条件（quantifier_budget=1）使主
        # 搜索按节点数终止，与墙钟时间无关；其后的反例枚举随即命中
        # 首个组合零解。总时间预算仍为 3 秒，不绕开上行默认约束。
        result_qb = prove(goal, '', 'natural', time_budget=3.0,
                          quantifier_budget=1)
        self.assertEqual(result_qb['status'], 'disproved',
                         result_qb['stats'].get('reason'))
        assert_zero_counterexample(result_qb)

    def test_positive_solution_not_routed(self):
        # x^2+y^2=z^2 在正整数域有解 (3,4,5)：递降不得给出证明
        gamma = tuple(parse_given('x^2+y^2=z^2'))
        self.assertIsNone(kernel_route.propose(
            gamma, ('x', 'y', 'z'), FalseF(), 'positive',
            deadline=time.monotonic() + 5.0))
        # 自然数域下 != 命题有具体反例，整体搜索仍可否证 (不冒充证明)
        result = prove('x^2+y^2!=z^2', '', 'natural', time_budget=10.0)
        self.assertEqual(result['status'], 'disproved')

    def test_malformed_and_budget_guards(self):
        gamma = tuple(parse_given('x^4+y^4=z^4'))
        # 已过期 deadline：直接返回 None，不启动搜索
        self.assertIsNone(kernel_route.propose(
            gamma, ('x', 'y', 'z'), FalseF(), 'positive',
            deadline=time.monotonic() - 1.0))
        # 畸形输入不抛异常 (搜索层不得因路由崩溃)
        self.assertIsNone(kernel_route.propose(None, None, None, 'positive'))
        self.assertIsNone(kernel_route.plan(gamma, ('x', 'y'), FalseF(), 'positive'))
        with self.assertRaises(ValueError):
            kernel_route.verify({'rule': 'kernel_descent'}, gamma,
                                ('x', 'y', 'z'), FalseF(), 'positive')

    def test_composite_leaves_not_grounded(self):
        # 消去后形态：gamma 仍保留 Exists 原式，实例化等式是另条根据条目
        gamma = (tuple(parse_given('exists w: w>=0'))
                 + tuple(parse_given('x^4+y^4=z^4\nx>0\ny>0\nz>0')))
        self.assertIsNotNone(kernel_route.plan(
            gamma, ('x', 'y', 'z'), FalseF(), 'natural'))
        # 正性只藏在 ∨ 子树中不得充当根据：z 无严格正性出处
        gamma = tuple(parse_given('x^4+y^4=z^4\nx>0\ny>0\nz>0 or x>0'))
        self.assertIsNone(kernel_route.plan(
            gamma, ('x', 'y', 'z'), FalseF(), 'natural'))
        # 正性只藏在 ∃ 正文中同样不得充当根据
        gamma = (tuple(parse_given('exists z: z>0'))
                 + tuple(parse_given('x^4+y^4=z^4\nx>0\ny>0')))
        self.assertIsNone(kernel_route.plan(
            gamma, ('x', 'y', 'z'), FalseF(), 'natural'))

    def test_descent_rules_threaded_through_unified_and_proofcheck(self):
        # 算术分支：禁用 PY 后含 PY 的递降子证书须被 proofcheck 拒绝
        cert, _node = proved_cert(FLT4_NEQ)
        self.assertEqual(proofcheck.verify(FLT4_NEQ, cert, '', 'positive'), 1)
        with self.assertRaises(InvalidProof):
            proofcheck.verify(FLT4_NEQ, cert, '', 'positive',
                              descent_rules=GENERIC_RULES - {'PY'})
        # 量化分支同理
        goal = 'forall x,y,z: x^4+y^4!=z^4'
        qcert, _qnode = proved_cert(goal)
        self.assertEqual(proofcheck.verify(goal, qcert, '', 'positive'), 1)
        with self.assertRaises(InvalidProof):
            proofcheck.verify(goal, qcert, '', 'positive',
                              descent_rules=GENERIC_RULES - {'PY'})
        # 搜索侧：unified 量词入口透传 descent_rules，不得绕开禁用项
        result = prove_unified(goal, '', 'positive', time_budget=8.0,
                               descent_rules=GENERIC_RULES - {'PY'})
        self.assertNotEqual(result['status'], 'proved')
        self.assertEqual(result['status'], 'unknown')

    def test_try_arithmetic_not_routed(self):
        # try_arithmetic 走 _special 旧路径、受调用方门控，路由不得介入
        with mock.patch.object(kernel_route, 'build', wraps=kernel_route.build) as spy:
            qsearch.try_arithmetic(FLT4_NEQ, '', 'positive', time_budget=0.3)
        spy.assert_not_called()


class TestKernelRouteCli(unittest.TestCase):
    """CLI 独立进程重放：授权通过、--disable PY/SQ 禁止透传不得旁路。"""

    def run_cli(self, *argv):
        return subprocess.run([sys.executable, '-m', 'descent', *argv],
                              capture_output=True, text=True, timeout=120)

    def test_cli_verify_authorized_and_forbidden(self):
        for goal in ('forall x,y,z: x^4+y^4!=z^4', FLT4_NEQ):
            with self.subTest(goal=goal), tempfile.TemporaryDirectory() as td:
                cert, _node = proved_cert(goal)
                path = Path(td) / 'proof.json'
                path.write_text(json.dumps(cert, ensure_ascii=False), encoding='utf-8')
                ok = self.run_cli('inspect', goal, str(path), '--domain', 'positive')
                self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
                self.assertIn('预检通过', ok.stdout)
                for rule in ('PY', 'SQ'):
                    bad = self.run_cli('inspect', goal, str(path), '--domain', 'positive',
                                       '--disable', rule)
                    self.assertEqual(bad.returncode, 2, bad.stdout + bad.stderr)
                    self.assertIn('错误', bad.stdout + bad.stderr)

    def test_cli_quantified_prove_authorized_and_forbidden(self):
        goal = 'forall x,y,z: x^4+y^4!=z^4'
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'proof.json'
            ok = self.run_cli('candidate', goal, '--domain', 'positive',
                              '--proof', str(path))
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            self.assertTrue(path.exists())
            replay = self.run_cli('inspect', goal, str(path), '--domain', 'positive')
            self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
            path2 = Path(td) / 'forbidden.json'
            bad = self.run_cli('candidate', goal, '--domain', 'positive',
                               '--proof', str(path2), '--disable', 'PY')
            self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
            self.assertIn('UNKNOWN', bad.stdout + bad.stderr)
            self.assertFalse(path2.exists())

    def test_cli_arithmetic_prove_disable_py_preserved(self):
        # 旧行为保持：算术入口 (well_order) 不经递降内核，禁 PY 不误伤
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'proof.json'
            ok = self.run_cli('candidate', 'x^2+y^2+1!=4*x*y', '--domain', 'positive',
                              '--proof', str(path), '--disable', 'PY')
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            self.assertTrue(path.exists())


if __name__ == '__main__':
    unittest.main()
