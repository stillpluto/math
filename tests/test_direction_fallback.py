"""方向探索后的反例回退：reason=='' 时恢复原小预算/截止语义，
耗尽后扩展回退后置于全部下游路线之后，多层显式外层 ∀ 前缀
紧枚举上限，legacy 独立 stats 计量（初始化/耗时/组合数/退出
原因），预筛不吞实现错误。题目均为自拟泛化对照；断言不依赖
墙钟耗时(仅组合数/计数/原因等确定性计量)。"""
import copy
import json
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]

from descent import qcheck, qformula, qsearch  # noqa: E402

# 单层显式 ∀ 的假命题：可证蕴含前提使主搜索对同一 Exists 反复
# 枚举见证，在默认 witness 额度内耗尽（candidates=96）。
EXHAUST_GOAL = 'forall a: exists y: y^2=-1'
EXHAUST_GIVEN = 'u>=0\np>=p\nq>=q\nu>=0 => v>=0\np>=p => q>=0'


def _disproved(tc, goal, given='', domain='integer', budget=8.0, **kw):
    r = qsearch.prove(goal, given=given, domain=domain,
                      time_budget=budget, **kw)
    tc.assertEqual(r['status'], 'disproved', r['stats'])
    cert = json.loads(json.dumps(r['certificate']))
    # 独立内核按原题、qrep=False 重放（含 JSON 往返）。
    tc.assertIs(qcheck.verify(goal, cert, given=given, domain=domain,
                              qrep=False), True)
    return r, cert


def _fresh_legacy_info():
    return {'attempted': False, 'reason': 'not_started',
            'combos': 0, 'calls': 0, 'time': 0.0}


def _direct_counterexample(goal, given, domain, **kw):
    info = _fresh_legacy_info()
    encoded, premises, _ = qformula.compile_context(goal, given)
    goal_f = qformula.parse_formula(encoded)
    given_fs = qformula.parse_given(premises)
    result = qsearch._counterexample(
        goal, given, domain, goal_f, given_fs, time.monotonic() + 5.0,
        info=info, **kw)
    return result, info


class TestLegacyAfterDefaultBudgetExhaustion(unittest.TestCase):
    def test_single_prefix_legacy_after_witness_exhaustion(self):
        r, cert = _disproved(
            self, EXHAUST_GOAL, given=EXHAUST_GIVEN, domain='real')
        self.assertGreaterEqual(r['stats']['reasons']['witness_budget'], 1)
        self.assertEqual(r['stats']['candidates'], 96)
        self.assertEqual(r['stats']['refute']['reason'], 'found_legacy')
        self.assertEqual(r['stats']['refute']['cert_kind'], 'legacy_env')
        self.assertNotIn('tree', cert['proof'])
        info = r['stats']['legacy']
        self.assertTrue(info['attempted'])
        self.assertEqual(info['reason'], 'found')
        self.assertEqual(info['calls'], 1)
        self.assertGreaterEqual(info['combos'], 1)
        self.assertIsInstance(info['time'], float)
        self.assertGreaterEqual(info['time'], 0.0)

    def test_multi_prefix_legacy_after_witness_exhaustion(self):
        r, cert = _disproved(
            self, 'forall a b: exists y: y^2=-1',
            given='u>=0\np>=p\nu>=0 => v>=0', domain='real')
        self.assertGreaterEqual(r['stats']['reasons']['witness_budget'], 1)
        self.assertEqual(r['stats']['refute']['cert_kind'], 'legacy_env')
        self.assertEqual(set(cert['proof']['env']), {'u', 'v', 'a', 'b'})
        info = r['stats']['legacy']
        self.assertTrue(info['attempted'])
        self.assertEqual((info['reason'], info['calls']), ('found', 1))
        self.assertGreaterEqual(info['combos'], 1)

    def test_original_position_restores_small_budget_semantics(self):
        # reason=='' 时旧版 legacy 不受显式小预算门禁限制：
        # 原子假题不同预算档位仍由原位置通道证伪。
        for kw in ({'witness_budget': 5}, {'node_budget': 100},
                   {'exists_budget': 1}, {'quantifier_budget': 1}):
            r, cert = _disproved(
                self, 'forall x: x>=1', domain='integer', **kw)
            self.assertEqual(r['stats']['legacy']['reason'], 'found', kw)
            self.assertEqual(r['stats']['legacy']['calls'], 1, kw)
            self.assertEqual(cert['proof']['env'], {'x': '-2'}, kw)

    def test_expanded_fallback_blocked_by_explicit_small(self):
        # 预算在主搜索中真实耗尽(reason=witness/node_budget)且为
        # 显式小预算时，扩展回退不启动(与树反例/补救路线的显式
        # 小预算语义一致)，计量如实保持未尝试、0 组合。
        for goal, given, dom, kw in (
                (EXHAUST_GOAL, EXHAUST_GIVEN, 'real', {'witness_budget': 5}),
                ('forall x: forall y: x+y>=1', '', 'integer',
                 {'node_budget': 1})):
            r = qsearch.prove(goal, given=given, domain=dom,
                              time_budget=8.0, **kw)
            self.assertEqual(r['status'], 'unknown', (kw, r['stats']))
            self.assertIsNone(r['certificate'])
            info = r['stats']['legacy']
            self.assertFalse(info['attempted'], kw)
            self.assertEqual(info['reason'], 'explicit_budget_small', kw)
            self.assertEqual((info['combos'], info['calls']), (0, 0), kw)
        r = qsearch.prove(EXHAUST_GOAL, given=EXHAUST_GIVEN, domain='real',
                          time_budget=8.0, witness_budget=5)
        self.assertEqual(r['stats']['candidates'], 5)
        self.assertEqual(r['stats']['reason'], 'witness_budget')

    def test_timeout_blocks_legacy(self):
        r = qsearch.prove(EXHAUST_GOAL, given=EXHAUST_GIVEN, domain='real',
                          time_budget=0.001)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertIsNone(r['certificate'])
        info = r['stats']['legacy']
        self.assertFalse(info['attempted'])
        self.assertEqual(info['reason'], 'blocked:prior_reason')
        self.assertEqual((info['combos'], info['calls']), (0, 0))

    def test_downstream_tree_route_not_preempted(self):
        # 预算耗尽后既有下游树反例先行：扩展 legacy 回退不得抢占，
        # 命中树证书时 legacy 计量保持未尝试。
        r = qsearch.prove(
            'forall n: exists x y z w: x^2+y^2+z^2+w^2=-1',
            domain='integer', time_budget=8.0)
        self.assertEqual(r['status'], 'disproved', r['stats'])
        self.assertEqual(r['stats']['refute']['cert_kind'], 'sign')
        self.assertGreaterEqual(r['stats']['reasons']['witness_budget'], 1)
        info = r['stats']['legacy']
        self.assertFalse(info['attempted'])
        self.assertEqual((info['combos'], info['calls']), (0, 0))


class TestMultiOuterForallPrefix(unittest.TestCase):
    def test_explicit_prefix_writings_and_domains(self):
        for goal, dom, prefixes in (
                ('forall x: forall y: x+y>=1', 'integer', {'x', 'y'}),
                ('forall x y: x+y>=1', 'integer', {'x', 'y'}),
                ('forall x y: x+y>=1', 'real', {'x', 'y'}),
                ('forall x: forall y: forall z: x+y+z>=1', 'integer',
                 {'x', 'y', 'z'}),
                ('forall x y: x=0 => y>=1', 'integer', {'x', 'y'}),
                ('forall x y: x+y>=3', 'natural', {'x', 'y'}),
                ('forall x: forall y: x>=2', 'positive', {'x', 'y'})):
            r, cert = _disproved(self, goal, domain=dom)
            self.assertEqual(set(cert['proof']['env']), prefixes, goal)
            self.assertEqual(r['stats']['refute']['cert_kind'], 'legacy_env')
            self.assertEqual(r['stats']['legacy']['reason'], 'found', goal)

    def test_implicit_and_mixed_prefix_controls(self):
        # 旧口径：隐式自由变量与「显式一层 + 隐式一层」本已可枚举。
        for goal in ('x+y>=1', 'forall x: x+y>=1'):
            r, cert = _disproved(self, goal, domain='integer')
            self.assertEqual(set(cert['proof']['env']), {'x', 'y'}, goal)

    def test_true_multi_prefix_not_disproved(self):
        for goal, dom in (
                ('forall x: forall y: exists z: z=x+y', 'integer'),
                ('forall x y: x*x+y*y>=0', 'integer')):
            r = qsearch.prove(goal, domain=dom, time_budget=8.0)
            self.assertEqual(r['status'], 'proved', (goal, r['stats']))
            self.assertIs(qcheck.verify(
                goal, r['certificate'], domain=dom, qrep=False), True)

    def test_given_restricting_away_stays_unknown(self):
        r = qsearch.prove('forall x: forall y: x+y>=1',
                          given='x>=1\ny>=1', domain='integer',
                          time_budget=8.0)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertIsNone(r['certificate'])

    def test_non_prefix_binders_not_enumerated(self):
        # ∃ 外层与其内层 ∀ 不是显式外层全称前缀：不得据有限枚举
        # 把内层绑定变量当见证域扩张（结论仍 UNKNOWN）。
        r = qsearch.prove('exists y: forall x: forall z: x+z>=1',
                          domain='integer', time_budget=8.0)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertIsNone(r['certificate'])
        # ¬(∀∀…) 为真命题，不得误判反例。
        r = qsearch.prove('not (forall x: forall y: x+y>=1)',
                          domain='integer', time_budget=8.0)
        self.assertNotEqual(r['status'], 'disproved', r['stats'])

    def test_duplicate_binder_and_illegal_domain_rejected(self):
        r = qsearch.prove('forall x: forall x: x>=1', time_budget=2.0)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        r = qsearch.prove('forall x y: 2|x+y', domain='real',
                          time_budget=2.0)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertIsNone(r['certificate'])


class TestLegacyMetering(unittest.TestCase):
    def test_first_combo_hit_metering_exact(self):
        result, info = _direct_counterexample(
            'forall x: forall y: x+y>=1', '', 'integer')
        self.assertIsNotNone(result)
        self.assertEqual(info, {
            'attempted': True, 'reason': 'found', 'combos': 1, 'calls': 1,
            'time': info['time']})
        self.assertGreaterEqual(info['time'], 0.0)

    def test_extended_prefix_tight_pool_cap(self):
        # 多前缀扩展且变量数>=4 时只取原池前三个小值：该例的
        # 地面见证需要 u>=1，池内恒不满足 given，81(3^4) 组合
        # 枚举毕以 not_found 退出(不依赖墙钟)。
        result, info = _direct_counterexample(
            'forall a: forall b: a+b>=2',
            'u>=1\np>=p\nu>=1 => v>=1', 'integer')
        self.assertIsNone(result)
        self.assertEqual(info['reason'], 'not_found')
        self.assertEqual(info['combos'], 81)
        self.assertEqual(info['calls'], 1)

    def test_inapplicable_metering(self):
        result, info = _direct_counterexample(
            'forall x: x>=1', 'forall u: u>=0', 'integer')
        self.assertIsNone(result)
        self.assertEqual(info['reason'], 'inapplicable:given_quantified')
        self.assertEqual((info['combos'], info['calls']), (0, 1))
        self.assertTrue(info['attempted'])

    def test_prescreen_does_not_swallow_errors(self):
        info = _fresh_legacy_info()
        encoded, premises, _ = qformula.compile_context(
            'forall x: x>=1', '')
        goal_f = qformula.parse_formula(encoded)
        given_fs = qformula.parse_given(premises)
        with mock.patch.object(qcheck, '_falsity',
                               side_effect=RuntimeError('boom')):
            with self.assertRaises(RuntimeError):
                qsearch._counterexample(
                    'forall x: x>=1', '', 'integer', goal_f, given_fs,
                    time.monotonic() + 5.0, info=info)
        self.assertEqual(info['reason'], 'error:RuntimeError')
        self.assertEqual(info['combos'], 1)
        self.assertTrue(info['attempted'])


class TestTamperScopeAndProcess(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.goal = 'forall x: forall y: x+y>=1'
        r = qsearch.prove(cls.goal, domain='integer', time_budget=8.0)
        assert r['status'] == 'disproved', r['stats']
        cls.cert = json.loads(json.dumps(r['certificate']))

    def _reject(self, cert, goal=None, domain='integer'):
        with self.assertRaises(ValueError):
            qcheck.verify(goal or self.goal, cert, domain=domain,
                          qrep=False)

    def test_env_tamper_rejected(self):
        bad = copy.deepcopy(self.cert)
        bad['proof']['env']['y'] = '3'   # x=-2,y=3 时结论为真
        self._reject(bad)
        bad = copy.deepcopy(self.cert)
        del bad['proof']['env']['y']    # 缺失内层 ∀ 变量
        self._reject(bad)
        bad = copy.deepcopy(self.cert)
        bad['goal'] = 'forall x: forall y: x+y>=2'
        self._reject(bad)

    def test_inner_binder_escape_cannot_forge_counterexample(self):
        # 真命题的伪造证书把内层 ∃ 变量塞进 env 仍须被拒。
        forged = {
            'goal': 'forall x: forall y: exists z: z=x+y',
            'given': '', 'domain': 'integer',
            'proof': {'kind': 'counterexample',
                      'env': {'x': '0', 'y': '0', 'z': '0'}}}
        self._reject(forged, goal='forall x: forall y: exists z: z=x+y')

    def test_cross_domain_rejected(self):
        bad = copy.deepcopy(self.cert)
        bad['domain'] = 'natural'
        bad['proof']['env'] = {'x': '-2', 'y': '-2'}
        self._reject(bad, domain='natural')

    def test_independent_process_cli_replay_and_tamper(self):
        with tempfile.TemporaryDirectory() as td:
            cert_path = Path(td) / 'cert.json'
            out = subprocess.run(
                [sys.executable, '-B', '-m', 'descent', 'candidate', self.goal,
                 '--domain', 'integer', '--proof', str(cert_path)],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            self.assertIn('反例候选', out.stdout)
            out = subprocess.run(
                [sys.executable, '-B', '-m', 'descent', 'inspect', self.goal,
                 str(cert_path), '--domain', 'integer'],
                cwd=str(ROOT), capture_output=True, text=True, timeout=60)
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            cert = json.loads(cert_path.read_text(encoding='utf-8'))
            cert['proof']['env']['y'] = '3'
            bad_path = Path(td) / 'bad.json'
            bad_path.write_text(json.dumps(cert), encoding='utf-8')
            out = subprocess.run(
                [sys.executable, '-B', '-m', 'descent', 'inspect', self.goal,
                 str(bad_path), '--domain', 'integer'],
                cwd=str(ROOT), capture_output=True, text=True, timeout=60)
            self.assertNotEqual(out.returncode, 0, out.stdout + out.stderr)


if __name__ == '__main__':
    unittest.main()
