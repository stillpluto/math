"""qrep 容器适配：绑定、门禁、消融、老证书兼容与真实集成。

分两层：
- stub 层只测适配契约（传入的 AST/given 列表/domain、禁用开关），
  不冒充数学核验；
- 真实层走 qrep_check.verify_goal 快照的整题入口（API、CLI 与独立
  进程），篡改/降格/跨形式/缺叶/禁用一律拒绝。
"""
import copy
import json
import subprocess
import sys
import tempfile
import types
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

import descent as _pkg
from descent import qcheck, qformula, qsearch, whitelist
from descent.qformula import compile_context, parse_formula, parse_given, prepare
from descent.qrep_check import parse_universal_goal_ast as _REAL_PARSE
from descent.qrep_check import validate_weights as _REAL_VALIDATE_WEIGHTS

GOAL = 'forall n: exists a: a=n'
HARD = 'forall n: exists a: a^2=n'
Q10 = 'forall n: exists a,b,c,d: a^2+b^2+c^2+d^2=n'
Q10_IMPLICIT = 'exists a,b,c,d: a^2+b^2+c^2+d^2=n'
# 第10题原串：直接取 MAIN_PROBLEMS 冻结条目，不手写、不加 forall、不改语法
from benchmarks.witness_benchmark import MAIN_PROBLEMS as _MAIN
ORIG = next(p for p in _MAIN if p['id'] == 10)
ORIG_GOAL = ORIG['goal']
ORIG_GIVEN = '\n'.join(ORIG['given'])
ORIG_DOMAIN = ORIG['domain']


def _cert(tree, goal=GOAL, domain='natural', given=''):
    return {'goal': goal, 'given': given, 'domain': domain,
            'proof': {'kind': 'proved', 'tree': tree}}


def _wrapped(goal, given=''):
    encoded, premises, _ = compile_context(goal, given)
    gf = parse_formula(encoded)
    gfs = parse_given(premises) if premises.strip() else []
    gamma, wrapped, _, _ = prepare(gf, gfs)
    return wrapped, list(gamma)


class _StubCheck(types.ModuleType):
    """仅记录适配层传入的 AST/given 列表/domain 并按 marker 放行。"""

    def __init__(self):
        super().__init__('descent.qrep_check')
        self.calls = []
        # 搜索侧适配从 qrep_check 抽权重；stub 透传真实抽取（不冒充核验）
        self.parse_universal_goal_ast = _REAL_PARSE
        self.validate_weights = _REAL_VALIDATE_WEIGHTS

    def verify_goal(self, goal, gamma, domain, cert):
        self.calls.append((goal, gamma, domain, cert))
        head = goal
        while isinstance(head, qformula.Imp):
            head = head.right
        return (cert == {'marker': 'ok'} and domain == 'natural'
                and gamma == [] and isinstance(head, qformula.ForAll))


class _StubSearch(types.ModuleType):
    def __init__(self, result):
        super().__init__('descent.qrep_search')
        self.result = result
        self.calls = []

    def discover(self, weights, goal=None, *, given_ast=None, goal_ast=None,
                 domain='natural', request=None, time_budget_s=None,
                 stats=None):
        self.calls.append((list(weights), goal_ast, given_ast, domain))
        return self.result


class _Installed:
    def __init__(self, **mods):
        self.mods = mods

    def __enter__(self):
        self.saved = {}
        for name, mod in self.mods.items():
            key = f'descent.{name}'
            self.saved[name] = (sys.modules.get(key), getattr(_pkg, name, None))
            sys.modules[key] = mod
            setattr(_pkg, name, mod)
        return self

    def __exit__(self, *exc):
        for name, (old_mod, old_attr) in self.saved.items():
            key = f'descent.{name}'
            if old_mod is None:
                sys.modules.pop(key, None)
            else:
                sys.modules[key] = old_mod
            if old_attr is None:
                if hasattr(_pkg, name):
                    delattr(_pkg, name)
            else:
                setattr(_pkg, name, old_attr)
        return False


class TestQrepAdapterStub(unittest.TestCase):
    def test_dispatch_passes_caller_ast_not_cert_self_report(self):
        stub = _StubCheck()
        good = {'rule': 'qrep_goal', 'cert': {'marker': 'ok'}}
        with _Installed(qrep_check=stub):
            self.assertIs(qcheck.verify(GOAL, _cert(good), domain='natural'), True)
        wrapped, gamma = _wrapped(GOAL)
        self.assertEqual(stub.calls[0][0], wrapped)
        self.assertEqual(stub.calls[0][1], gamma)
        self.assertIs(type(stub.calls[0][1]), list)
        self.assertEqual(stub.calls[0][2], 'natural')
        # cert 内嵌自报字段不得改变放行结果：多出自报字段的 cert 被 stub 拒绝，
        # 且记录在案的仍是调用方原 AST（从未取 cert['goal']）。
        tree = {'rule': 'qrep_goal',
                'cert': {'marker': 'ok', 'goal': 'forall n: exists a: a=n+99',
                         'domain': 'integer'}}
        stub2 = _StubCheck()
        with _Installed(qrep_check=stub2):
            with self.assertRaises(ValueError):
                qcheck.verify(GOAL, _cert(tree), domain='natural')
        self.assertEqual(stub2.calls[0][0], wrapped)

    def test_disabled_switch_and_bad_switch_type(self):
        stub = _StubCheck()
        tree = {'rule': 'qrep_goal', 'cert': {'marker': 'ok'}}
        with _Installed(qrep_check=stub):
            with self.assertRaises(ValueError):
                qcheck.verify(GOAL, _cert(tree), domain='natural', qrep=False)
            with self.assertRaises(ValueError):
                qcheck.verify(GOAL, _cert(tree), domain='natural', qrep='yes')
            # descent_rules 不得代开/代关 qrep：传空集仍走 qrep 分派
            self.assertIs(qcheck.verify(GOAL, _cert(tree), domain='natural',
                                        descent_rules=set()), True)
            self.assertEqual(stub.calls[-1][2], 'natural')

    def test_nested_and_non_universal_rejected(self):
        stub = _StubCheck()
        nested = {'rule': 'forall_intro', 'eigen': 'b',
                  'proof': {'rule': 'qrep_goal', 'cert': {'marker': 'ok'}}}
        with _Installed(qrep_check=stub):
            with self.assertRaises(ValueError):
                qcheck.verify(GOAL, _cert(nested), domain='natural')
            self.assertEqual(stub.calls, [])
            with self.assertRaises(ValueError):
                qcheck.verify('exists a: a>=0',
                              _cert({'rule': 'qrep_goal', 'cert': {'marker': 'ok'}},
                                    goal='exists a: a>=0'),
                              domain='natural')
            self.assertEqual(stub.calls, [])

    def test_bad_fields_and_marker_tamper_rejected(self):
        stub = _StubCheck()
        with _Installed(qrep_check=stub):
            for bad in ({'rule': 'qrep_goal'},
                        {'rule': 'qrep_goal', 'cert': {'marker': 'ok'}, 'x': 1},
                        {'rule': 'qrep_goal', 'cert': []},
                        {'rule': 'qrep_goal', 'cert': {'marker': 'bad'}}):
                with self.assertRaises(ValueError):
                    qcheck.verify(GOAL, _cert(bad), domain='natural')

    def test_old_certificates_unaffected(self):
        r = qsearch.prove(GOAL, domain='natural', time_budget=5.0,
                          recurrence=False, invariants=False, qrep=False)
        self.assertEqual(r['status'], 'proved', r)
        self.assertEqual(r['stats']['qrep']['reason'], 'not_started')
        self.assertIs(qcheck.verify(GOAL, r['certificate'], domain='natural'), True)
        self.assertIs(qcheck.verify(GOAL, r['certificate'], domain='natural',
                                    qrep=False), True)

    def test_search_disabled_and_invalid_args(self):
        r = qsearch.prove(HARD, domain='natural', time_budget=3.0,
                          recurrence=False, invariants=False, qrep=False)
        self.assertEqual(r['status'], 'unknown', r)
        self.assertIsNone(r['certificate'])
        self.assertEqual(r['stats']['qrep']['reason'], 'disabled')
        for kw in ({'qrep': 'yes'}, {'qrep_budget': 0}, {'qrep_budget': True}):
            r = qsearch.prove(GOAL, domain='natural', time_budget=2.0, **kw)
            self.assertEqual(r['status'], 'unknown', r)
            self.assertIsNone(r['certificate'])

    def test_search_unprovable_by_qrep_unknown(self):
        r = qsearch.prove(HARD, domain='natural', time_budget=6.0,
                          recurrence=False, invariants=False, qrep=True)
        self.assertEqual(r['status'], 'unknown', r)
        self.assertIsNone(r['certificate'])
        reason = r['stats']['qrep']['reason']
        self.assertTrue(reason.startswith('unavailable') or reason == 'not_found',
                        r['stats']['qrep'])

    def test_search_stub_positive_only_through_verify(self):
        stub_check = _StubCheck()
        stub_search = _StubSearch({'marker': 'ok'})
        with _Installed(qrep_check=stub_check, qrep_search=stub_search):
            r = qsearch.prove(HARD, domain='natural', time_budget=6.0,
                              recurrence=False, invariants=False, qrep=True)
            self.assertEqual(r['status'], 'proved', r)
            tree = r['certificate']['proof']['tree']
            self.assertEqual(tree['rule'], 'qrep_goal')
            self.assertIs(qcheck.verify(HARD, r['certificate'],
                                        domain='natural'), True)
            weights, goal_ast, given_ast, domain = stub_search.calls[0]
            self.assertEqual(weights, [1])
            self.assertEqual(goal_ast, _wrapped(HARD)[0])
            self.assertEqual(given_ast, [])
            self.assertEqual(domain, 'natural')

    def test_search_inapplicable_domains(self):
        for domain in ('integer', 'positive', 'real'):
            r = qsearch.prove(Q10, domain=domain, time_budget=6.0,
                              recurrence=False, invariants=False, qrep=True)
            self.assertNotEqual(r['status'], 'proved', (domain, r['stats']))
            self.assertEqual(r['stats']['qrep']['reason'],
                             'inapplicable:domain', (domain, r['stats']['qrep']))

    def test_whitelist_registration_and_rules_used(self):
        self.assertEqual(whitelist.class_of('qrep_goal'), 'E2')
        for rule in ('compose_fact', 'collision_fact', 'balance_fact',
                     'mul_closed', 'div_quotient', 'k_not_dvd_prime',
                     'strict_descent', 'prime_rep', 'all_rep_int',
                     'const_rep', 'zero_rep', 'sign_return',
                     'embed_nat', 'embed_int', 'embed_prime'):
            self.assertNotEqual(whitelist.class_of(rule), 'UNKNOWN', rule)
        tree = {'rule': 'qrep_goal',
                'cert': {'nodes': [{'rule': 'compose_fact'},
                                   {'rule': 'sign_return'}]}}
        used = whitelist.rules_used(tree)
        self.assertEqual(used, {'qrep_goal', 'compose_fact', 'sign_return'})

    def test_verifier_process_does_not_import_search(self):
        code = ("import sys; import descent.qcheck;"
                "assert 'descent.qsearch' not in sys.modules;"
                "assert 'descent.qrep_search' not in sys.modules; print('ok')")
        out = subprocess.run([sys.executable, '-c', code], cwd=str(ROOT),
                             capture_output=True, text=True, timeout=60)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertIn('ok', out.stdout)

    def test_leaf_snapshots_functional_copies(self):
        from descent import (qbalance_check, qcollision_check, qcollision_search,
                             qcompose_check, qcompose_search)
        bound = qbalance_check.bound_certificate([1, 1, 1, 1])
        self.assertTrue(qbalance_check.verify([1, 1, 1, 1], bound))
        bad = dict(bound, sum_weights=99)
        self.assertFalse(qbalance_check.verify([1, 1, 1, 1], bad))
        comp = qcompose_search.discover([1, 1, 1, 1])
        self.assertIsNotNone(comp)
        self.assertTrue(qcompose_check.verify([1, 1, 1, 1], comp))
        coll = qcollision_search.discover([1, 1, 1, 1])
        self.assertIsNotNone(coll)
        self.assertTrue(qcollision_check.verify([1, 1, 1, 1], coll))


class TestQrepRealIntegration(unittest.TestCase):
    """真实快照集成：整题 API 入口 verify_goal（非仅 weights 级 verify）。

    主夹具用 MAIN_PROBLEMS 第10题原串（隐含全称），禁止手写 forall 改写；
    显式 forall/逗号列表形式仅在改写版测试中另列验证。"""

    @classmethod
    def setUpClass(cls):
        cls.result = qsearch.prove(ORIG_GOAL, given=ORIG_GIVEN,
                                   domain=ORIG_DOMAIN, time_budget=20.0,
                                   recurrence=False, invariants=False, qrep=True)
        assert cls.result['status'] == 'proved', cls.result['stats']

    def test_real_proved_via_api_and_verify_goal(self):
        cert = self.result['certificate']
        # 主证书 goal/given/domain 必须就是冻结原串（逐字）
        self.assertEqual(cert['goal'], ORIG_GOAL)
        self.assertEqual(cert['given'], ORIG_GIVEN)
        self.assertEqual(cert['domain'], ORIG_DOMAIN)
        self.assertEqual(self.result['stats']['qrep']['reason'], 'found')
        self.assertEqual(self.result['stats']['proof_source'], 'experimental_qrep')
        tree = cert['proof']['tree']
        self.assertEqual(tree['rule'], 'qrep_goal')
        payload = tree['cert']
        self.assertEqual(payload['request'], ['all_rep_nat', [1, 1, 1, 1]])
        rules = [n['rule'] for n in payload['nodes']]
        self.assertEqual(rules, ['zero_rep', 'const_rep', 'collision_fact',
                                 'balance_fact', 'compose_fact', 'div_quotient',
                                 'k_not_dvd_prime', 'strict_descent',
                                 'prime_rep', 'mul_closed', 'all_rep_int',
                                 'sign_return'])
        self.assertIs(qcheck.verify(ORIG_GOAL, cert, given=ORIG_GIVEN,
                                    domain=ORIG_DOMAIN), True)
        cert2 = json.loads(json.dumps(cert))
        self.assertIs(qcheck.verify(ORIG_GOAL, cert2, given=ORIG_GIVEN,
                                    domain=ORIG_DOMAIN), True)
        # 主入口直调：外部 wrapped AST + given 列表 + domain（非仅 verify(weights)）
        from descent import qrep_check
        wrapped, gamma = _wrapped(ORIG_GOAL, ORIG_GIVEN)
        self.assertIs(qrep_check.verify_goal(wrapped, gamma, 'natural', payload), True)
        self.assertIs(qrep_check.verify_goal(wrapped, tuple(gamma), 'natural',
                                             payload), False)

    def test_real_rewritten_variants_separately(self):
        # 改写版（显式 forall / 逗号绑定列表 / given 下界）另列验证，不得顶替原串
        for goal, given in ((Q10, ''), (Q10_IMPLICIT, ''), (Q10, 'n>=0')):
            r = qsearch.prove(goal, given=given, domain='natural',
                              time_budget=20.0, recurrence=False,
                              invariants=False, qrep=True)
            self.assertEqual(r['status'], 'proved', (goal, given, r['stats']))
            self.assertIs(qcheck.verify(goal, r['certificate'], given=given,
                                        domain='natural'), True)

    def test_real_disabled_ablation(self):
        # 原串消融：核验端与搜索端 qrep=False 均不得放行/证明
        cert = self.result['certificate']
        with self.assertRaises(ValueError):
            qcheck.verify(ORIG_GOAL, cert, given=ORIG_GIVEN,
                          domain=ORIG_DOMAIN, qrep=False)
        r = qsearch.prove(ORIG_GOAL, given=ORIG_GIVEN, domain=ORIG_DOMAIN,
                          time_budget=10.0, recurrence=False,
                          invariants=False, qrep=False)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertIsNone(r['certificate'])
        self.assertEqual(r['stats']['qrep']['reason'], 'disabled')

    def test_rules_used_all_classified_on_actual_certificates(self):
        self.assertEqual(whitelist.class_of('prime_multiple_collision'), 'E2')
        certs = [self.result['certificate']]
        saved = ROOT / 'results' / 'four' / 'kernel-api.json'
        if saved.is_file():
            certs.append(json.loads(saved.read_text(encoding='utf-8')))
        for cert in certs:
            used = whitelist.rules_used(cert)
            self.assertIn('prime_multiple_collision', used)
            unknown = {r for r in used if whitelist.class_of(r) == 'UNKNOWN'}
            self.assertEqual(unknown, set(), used)

    def test_dimension_gate_seven_witnesses_unknown_no_crash(self):
        from descent.qrep_check import validate_weights
        self.assertEqual(validate_weights([1] * 6), [1] * 6)
        with self.assertRaises(ValueError):
            validate_weights([1] * 7)
        goal7 = ('exists a: exists b: exists c: exists d: exists e: '
                 'exists f: exists g: '
                 'a^2+b^2+c^2+d^2+e^2+f^2+g^2=n')
        r = qsearch.prove(goal7, domain='natural', time_budget=15.0,
                          recurrence=False, invariants=False, qrep=True)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertIsNone(r['certificate'])
        self.assertFalse(r['stats']['qrep']['attempted'])
        self.assertTrue(
            r['stats']['qrep']['reason'].startswith(
                'inapplicable:weights_not_supported'), r['stats']['qrep'])
        self.assertIn('dim=7', r['stats']['qrep']['reason'])

    def test_supported_boundary_six_witnesses_proved(self):
        goal6 = ('exists a: exists b: exists c: exists d: exists e: '
                 'exists f: a^2+b^2+c^2+d^2+e^2+f^2=n')
        r = qsearch.prove(goal6, domain='natural', time_budget=30.0,
                          recurrence=False, invariants=False, qrep=True)
        self.assertEqual(r['status'], 'proved', r['stats'])
        self.assertTrue(r['stats']['qrep']['attempted'])
        self.assertIs(qcheck.verify(goal6, r['certificate'], domain='natural'),
                      True)

    def test_real_tamper_rejections(self):
        from descent.qbalance_check import instance_certificate
        base = self.result['certificate']

        def nodes(c):
            return c['proof']['tree']['cert']['nodes']

        def by_rule(c, rule):
            return next(n for n in nodes(c) if n['rule'] == rule)

        cases = {}

        c = copy.deepcopy(base)
        c['proof']['tree']['cert']['nodes'] = [
            n for n in nodes(c) if n['rule'] != 'balance_fact']
        cases['missing balance leaf'] = c

        c = copy.deepcopy(base)
        by_rule(c, 'compose_fact')['cert']['B'][0][0][0] += 1
        cases['tamper compose B'] = c

        c = copy.deepcopy(base)
        by_rule(c, 'collision_fact')['cert']['threshold'] += 1
        cases['tamper collision threshold'] = c

        c = copy.deepcopy(base)
        by_rule(c, 'balance_fact')['cert']['sum_weights'] = 99
        cases['tamper balance sum_weights'] = c

        c = copy.deepcopy(base)
        by_rule(c, 'balance_fact')['cert'] = instance_certificate(
            [1, 1, 1, 1], [1, 1, 1, 0], 3)
        cases['balance instance as generic bound'] = c

        c = copy.deepcopy(base)
        c['proof']['tree']['cert']['request'] = ['prime_rep_int', [1, 1, 1, 1]]
        cases['downgrade request to sub-conclusion'] = c

        c = copy.deepcopy(base)
        c['proof']['tree']['cert']['weights'] = [1, 1, 1, 2]
        cases['cross-form weights'] = c

        c = copy.deepcopy(base)
        c['proof']['tree'] = {'rule': 'forall_intro', 'eigen': 'z',
                              'proof': c['proof']['tree']}
        cases['nested qrep_goal'] = c

        c = copy.deepcopy(base)
        c['goal'] = 'forall n: exists a,b,c,d: a^2+b^2+c^2+d^2=n+1'
        cases['tamper cert goal text'] = c

        for label, bad in cases.items():
            with self.subTest(label=label):
                with self.assertRaises(ValueError):
                    qcheck.verify(ORIG_GOAL, bad, given=ORIG_GIVEN,
                                  domain=ORIG_DOMAIN)
        with self.assertRaises(ValueError):
            qcheck.verify(ORIG_GOAL, base, given='n>=1', domain='natural')
        with self.assertRaises(ValueError):
            qcheck.verify(ORIG_GOAL, base, domain='integer')
        with self.assertRaises(ValueError):
            qcheck.verify('forall n: exists a,b,c,d: a^2+b^2+c^2+d^2=n+1',
                          base, domain='natural')

    def test_real_inapplicable_shapes_unknown(self):
        # 交叉项：适配层形状抽取拒绝，搜索失败只是 UNKNOWN
        r = qsearch.prove('forall n: exists a,b,c,d: a^2+b^2+c^2+d^2+a*b=n',
                          domain='natural', time_budget=10.0,
                          recurrence=False, invariants=False, qrep=True)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertTrue(r['stats']['qrep']['reason'].startswith('inapplicable:'),
                        r['stats']['qrep'])
        # 绑定变量捕获：见证变量与参数同名不得越权
        r = qsearch.prove('forall a: exists a,b,c,d: a^2+b^2+c^2+d^2=a',
                          domain='natural', time_budget=10.0,
                          recurrence=False, invariants=False, qrep=True)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertIsNone(r['certificate'])
        # 跨权重形式无通用路线：诚实 UNKNOWN，不冒充证明
        r = qsearch.prove('forall n: exists a,b,c,d: 2*a^2+b^2+c^2+d^2=n',
                          domain='natural', time_budget=15.0,
                          recurrence=False, invariants=False, qrep=True)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertIsNone(r['certificate'])

    def test_cli_prove_verify_and_tamper(self):
        # CLI 走原串（无 --given，原 given 为空）
        with tempfile.TemporaryDirectory() as td:
            cert_path = Path(td) / 'cert.json'
            out = subprocess.run(
                [sys.executable, '-m', 'descent', 'prove', ORIG_GOAL,
                 '--experimental-qrep',
                 '--domain', ORIG_DOMAIN, '--proof', str(cert_path)],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            self.assertIn('预设表示法实验，不计入自主发现', out.stdout)
            out = subprocess.run(
                [sys.executable, '-m', 'descent', 'verify', ORIG_GOAL,
                 str(cert_path), '--domain', ORIG_DOMAIN],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            bad = json.loads(cert_path.read_text(encoding='utf-8'))
            node = next(n for n in bad['proof']['tree']['cert']['nodes']
                        if n['rule'] == 'compose_fact')
            node['cert']['B'][0][0][0] += 1
            bad_path = Path(td) / 'bad.json'
            bad_path.write_text(json.dumps(bad), encoding='utf-8')
            out = subprocess.run(
                [sys.executable, '-m', 'descent', 'verify', ORIG_GOAL,
                 str(bad_path), '--domain', ORIG_DOMAIN],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            self.assertNotEqual(out.returncode, 0, out.stdout + out.stderr)

    def test_independent_process_verify(self):
        with tempfile.TemporaryDirectory() as td:
            cert_path = Path(td) / 'cert.json'
            cert_path.write_text(json.dumps(self.result['certificate']),
                                 encoding='utf-8')
            code = (
                "import json, sys;"
                "from descent import qcheck;"
                "cert = json.load(open(sys.argv[1], encoding='utf-8'));"
                "assert qcheck.verify(sys.argv[2], cert, domain='natural') is True;"
                "assert 'descent.qsearch' not in sys.modules;"
                "assert 'descent.qrep_search' not in sys.modules;"
                "print('ok')"
            )
            out = subprocess.run(
                [sys.executable, '-c', code, str(cert_path), ORIG_GOAL],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            self.assertEqual(out.returncode, 0, out.stderr)
            self.assertIn('ok', out.stdout)


if __name__ == '__main__':
    unittest.main()
