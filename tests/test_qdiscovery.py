"""qsearch discovery 集成测试（自拟小题，不依赖外部路径）。

覆盖：默认关与严格 bool/冲突拒绝、Exists 局部见证追加与轻量
分类真实组合（终局使用归因）、discovery_compose=False 消融保留
局部见证/基础与直接证据但禁止联合与分类、qcombine 直接与联合
原子发现、见证挂起/分类深度下未试原子不被缓存为确定失败（#57）、
分类局部截止贯穿回调/拒付不计费与缓存保护（#85）、
预算（witness/exists/node）不越界、失败分支不冒充、
确定性、篡改拒绝与独立内核 qcheck.verify(..., qrep=False) 复验。
"""
import copy
import json
import time
import unittest

from fractions import Fraction

from descent import qbranch, qcheck, qcombine, qsearch
from descent.qformula import parse_formula, parse_given, prepare, ForAll
from descent.statement import mono


def prove(goal, given='', domain='real', **kw):
    return qsearch.prove(goal, given, domain, 5.0, **kw)


def disc(r):
    return r['stats']['discovery']


class _FakeTime:
    """受控时钟：冻结于真实单调起点，只在显式 advance 时前进。"""

    def __init__(self):
        self.now = time.monotonic()

    def monotonic(self):
        return self.now

    def advance(self, delta):
        self.now += delta


def _swap_fake_clock(case):
    fake = _FakeTime()
    orig = qsearch.time
    qsearch.time = fake
    case.addCleanup(setattr, qsearch, 'time', orig)
    return fake


def assert_verified(case, goal, given, domain, r):
    case.assertEqual(r['status'], 'proved', r['stats'].get('reason'))
    case.assertIs(qcheck.verify(goal, r['certificate'], given=given,
                                 domain=domain, qrep=False), True)
    json.dumps(r['stats']['discovery'])


class DefaultAndValidationTests(unittest.TestCase):
    def test_default_off(self):
        r = prove('exists y. y>=0 and y*y=x*x')
        self.assertEqual(r['status'], 'unknown')
        d = disc(r)
        self.assertFalse(d['enabled'])
        self.assertEqual(d['status'], 'disabled')
        self.assertFalse(d['triggered'])
        self.assertEqual(d['final_used'], [])
        self.assertEqual(d['records'], [])

    def test_default_proved_unchanged(self):
        r = prove('a*a+b*b>=a*b')
        self.assertEqual(r['status'], 'proved')
        self.assertIs(qcheck.verify('a*a+b*b>=a*b', r['certificate'],
                                     domain='real', qrep=False), True)
        self.assertEqual(disc(r)['status'], 'disabled')

    def test_prover_none_deadline_means_unlimited_disc_cap(self):
        # 旧无时限构造（deadline=None）须可构造，discovery 时间帽为
        # 无穷，不得在剩余时间计算处抛 TypeError；有限截止按比例收帽。
        prov = qsearch._Prover('integer', None)
        self.assertEqual(prov._disc_time_cap, float('inf'))
        prov_inf = qsearch._Prover('integer', float('inf'))
        self.assertEqual(prov_inf._disc_time_cap, float('inf'))
        prov_fin = qsearch._Prover('integer', time.monotonic() + 10.0)
        self.assertGreater(prov_fin._disc_time_cap, 0.0)
        self.assertLessEqual(prov_fin._disc_time_cap, 3.5)

    def test_strict_bool_and_conflict_rejected(self):
        for kw, fragment in (
                (dict(discovery='yes'), 'discovery 应为 bool'),
                (dict(discovery_compose=1), 'discovery_compose 应为 bool'),
                (dict(discovery=True, qrep=True), '不能同时启用')):
            with self.subTest(kw=kw):
                r = prove('x>=0', **kw)
                self.assertEqual(r['status'], 'unknown')
                self.assertTrue(r['stats']['reason'].startswith('拒绝：'))
                self.assertIn(fragment, r['stats']['reason'])
                self.assertIn('discovery', r['stats'])
        r = prove('x>=0', discovery=True, qrep=True)
        self.assertEqual(disc(r)['status'], 'rejected_conflict')


class ExistsDiscoveryTests(unittest.TestCase):
    GOAL = 'exists y. y>=0 and y*y=x*x'

    def test_branch_composition_used_in_final(self):
        off = prove(self.GOAL)
        self.assertEqual(off['status'], 'unknown')
        r = prove(self.GOAL, discovery=True)
        assert_verified(self, self.GOAL, '', 'real', r)
        d = disc(r)
        self.assertEqual(d['status'], 'used_in_final')
        self.assertTrue(d['triggered'])
        self.assertEqual(d['branch_actions'], 1)
        self.assertGreaterEqual(d['branch_callbacks'], 2)
        kinds = [e['kind'] for e in d['final_used']]
        self.assertEqual(kinds, ['branch'])
        self.assertGreaterEqual(d['final_compose'], 1)
        self.assertEqual(d['explored_unused'], [])
        self.assertLessEqual(r['stats']['candidates'], 96)

    def test_branch_rename_scale_and_trichotomy(self):
        for goal, given in (
                ('exists z. z>=0 and z*z=u*u', ''),
                ('exists y. y>=0 and 2*y*y=2*x*x', ''),
                ('exists y. y>0 and y*y=a*a', 'a!=0')):
            with self.subTest(goal=goal):
                r = prove(goal, given, discovery=True)
                assert_verified(self, goal, given, 'real', r)
                self.assertEqual(disc(r)['status'], 'used_in_final')
                self.assertIn('branch',
                              [e['kind'] for e in disc(r)['final_used']])

    def test_compose_false_ablation_blocks_classification(self):
        r = prove(self.GOAL, discovery=True, discovery_compose=False)
        self.assertEqual(r['status'], 'unknown')
        d = disc(r)
        self.assertFalse(d['compose'])
        self.assertEqual(d['branch_actions'], 0)
        self.assertEqual(d['final_used'], [])
        self.assertNotEqual(d['status'], 'used_in_final')

    def test_local_witness_appended_and_used_directly(self):
        # 中点见证不在旧简单项池中：compose 开/关同池追加，常规搜索
        # 直接闭合；分类终局未使用，局部使用单独计数（不冒充分类）。
        goal, given = 'exists y. y>a and y<b', 'a<b'
        for comp in (True, False):
            with self.subTest(compose=comp):
                r = prove(goal, given, discovery=True,
                          discovery_compose=comp)
                assert_verified(self, goal, given, 'real', r)
                d = disc(r)
                self.assertGreaterEqual(d['local_witnesses_added'], 1)
                self.assertGreaterEqual(d['local_used_in_final'], 1)
                self.assertEqual(d['branch_actions'], 0)
                self.assertEqual(d['final_used'], [])
                # 局部实际进入终局时 status 与之对应，不冒充分类行动。
                self.assertEqual(d['status'], 'used_in_final')

    def test_failed_branch_not_counted_as_final(self):
        r = prove('exists y. y>a and y<b', 'b<=a', discovery=True)
        self.assertNotEqual(r['status'], 'proved')
        d = disc(r)
        self.assertEqual(d['final_used'], [])
        self.assertIn(d['status'], ('failed', 'not_triggered',
                                     'explored_unused'))

    def test_counterexample_channel_preserved(self):
        goal = 'exists y. y*y=-1'
        off = prove(goal)
        on = prove(goal, discovery=True)
        self.assertEqual(on['status'], 'disproved')
        self.assertIs(qcheck.verify(goal, on['certificate'], domain='real',
                                     qrep=False), True)
        if off['status'] == 'disproved':
            self.assertEqual(disc(on)['final_used'], [])


class AtomDiscoveryTests(unittest.TestCase):
    def test_joint_combination_used_in_final(self):
        goal, given = 'a*a>=b*b', 'a>=b\nb>=0'
        off = prove(goal, given)
        self.assertNotEqual(off['status'], 'proved')
        r = prove(goal, given, discovery=True)
        assert_verified(self, goal, given, 'real', r)
        d = disc(r)
        self.assertEqual(d['status'], 'used_in_final')
        atom = [e for e in d['final_used'] if e['kind'] == 'atom']
        self.assertEqual(len(atom), 1)
        self.assertFalse(atom[0]['direct'])
        self.assertEqual(atom[0]['reason'], 'joint_combination')
        self.assertGreaterEqual(d['final_compose'], 1)

    def test_joint_blocked_in_ablation(self):
        r = prove('a*a>=b*b', 'a>=b\nb>=0', discovery=True,
                  discovery_compose=False)
        self.assertNotEqual(r['status'], 'proved')
        d = disc(r)
        self.assertEqual(d['final_used'], [])
        self.assertEqual(d['explored_unused'][0]['kind'], 'atom')
        self.assertFalse(d['explored_unused'][0]['direct'])

    def test_direct_product_preserved_in_ablation(self):
        # 直接证据在 compose=False 下保留（公平对照），且如实记 direct。
        goal, given = 'a*c>=b*c', 'a>=b\nc>=0'
        for comp in (True, False):
            with self.subTest(compose=comp):
                r = prove(goal, given, 'integer', discovery=True,
                          discovery_compose=comp)
                assert_verified(self, goal, given, 'integer', r)
                d = disc(r)
                atom = [e for e in d['final_used'] if e['kind'] == 'atom']
                self.assertEqual(len(atom), 1)
                self.assertTrue(atom[0]['direct'])
                self.assertGreaterEqual(d['final_direct'], 1)

    def test_helper_direct_base_and_verify(self):
        # 经缓存层调用行动层：基础组合直证须经独立 _Verifier 重放。
        from descent.qcheck import _Verifier
        goal_f = parse_formula('a*c>=b*c')
        gamma, wrapped, params, _ = prepare(
            goal_f, parse_given('a>=b\nc>=0'))
        goal = wrapped
        while isinstance(goal, ForAll):
            goal = goal.body
        prov = qsearch._Prover('integer', time.monotonic() + 5,
                               discovery=True, discovery_compose=False)
        node = prov.atom_proof(gamma, params, goal)
        self.assertIsNotNone(node)
        _Verifier('integer', None, qrep=False).verify_node(
            node, gamma, params, goal)
        summary = prov.discovery_summary()
        self.assertEqual(summary['atom_actions'], 1)
        self.assertEqual(summary['records'][0]['kind'], 'atom')


class AtomCacheRecoveryTests(unittest.TestCase):
    """#57：挂起/深度下尚未真正尝试的发现不得被原子缓存记为确定失败。

    端到端两例的左析取支须经见证尝试（_disc_suspend 抑制发现层）才
    会触及与右支相同的原子；修复前该原子已被永久缓存为 None。
    """

    def _setup(self, goal, given, domain='real', **kw):
        kw.setdefault('discovery', True)
        goal_f = parse_formula(goal)
        gamma, wrapped, params, _ = prepare(goal_f, parse_given(given))
        while isinstance(wrapped, ForAll):
            wrapped = wrapped.body
        prov = qsearch._Prover(domain, time.monotonic() + 5, **kw)
        return prov, gamma, params, wrapped

    def test_deferred_atom_e2e_complete_ablation_and_default_off(self):
        real_goal, real_given = ('(exists y. y=1 and s*s>=t*t) '
                                 'or s*s>=t*t'), 's>=t\nt>=0'
        int_goal, int_given = ('(exists y. y=1 and p*r>=q*r) '
                               'or p*r>=q*r'), 'p>=q\nr>=0'
        # 完整开关：联合（real）与直接乘积（integer）均在外层补试后闭合。
        r = prove(real_goal, real_given, discovery=True)
        assert_verified(self, real_goal, real_given, 'real', r)
        atom = [e for e in disc(r)['final_used'] if e['kind'] == 'atom']
        self.assertEqual(len(atom), 1)
        self.assertFalse(atom[0]['direct'])
        self.assertEqual(atom[0]['reason'], 'joint_combination')
        self.assertEqual(disc(r)['atom_actions'], 1)
        for comp in (True, False):
            with self.subTest(domain='integer', compose=comp):
                r = prove(int_goal, int_given, 'integer', discovery=True,
                          discovery_compose=comp)
                assert_verified(self, int_goal, int_given, 'integer', r)
                atom = [e for e in disc(r)['final_used']
                        if e['kind'] == 'atom']
                self.assertEqual(len(atom), 1)
                self.assertTrue(atom[0]['direct'])
                self.assertEqual(disc(r)['atom_actions'], 1)
        # 消融真实分支：联合被禁时同例仍须真实失败（只入 explored_unused）。
        r = prove(real_goal, real_given, discovery=True,
                  discovery_compose=False)
        self.assertEqual(r['status'], 'unknown')
        self.assertEqual(disc(r)['final_used'], [])
        self.assertEqual(disc(r)['explored_unused'][0]['kind'], 'atom')
        self.assertFalse(disc(r)['explored_unused'][0]['direct'])
        self.assertEqual(disc(r)['atom_actions'], 1)
        # 默认关闭：两例均不触发现层。
        for goal, given, domain in ((real_goal, real_given, 'real'),
                                    (int_goal, int_given, 'integer')):
            with self.subTest(domain=domain, discovery='off'):
                r = prove(goal, given, domain)
                self.assertEqual(r['status'], 'unknown')
                self.assertEqual(disc(r)['status'], 'disabled')
                self.assertEqual(disc(r)['atom_actions'], 0)

    def test_recovered_atom_certificate_tamper_rejected(self):
        for goal, given, domain in (
                ('(exists y. y=1 and s*s>=t*t) or s*s>=t*t',
                 's>=t\nt>=0', 'real'),
                ('(exists y. y=1 and p*r>=q*r) or p*r>=q*r',
                 'p>=q\nr>=0', 'integer')):
            with self.subTest(domain=domain):
                r = prove(goal, given, domain, discovery=True)
                assert_verified(self, goal, given, domain, r)
                bad = copy.deepcopy(r['certificate'])

                def tamper(node):
                    if isinstance(node, dict):
                        terms = node.get('terms')
                        if isinstance(terms, list) and terms \
                                and isinstance(terms[0], dict) \
                                and 'coeff' in terms[0]:
                            terms[0]['coeff'] = '-999'
                            return True
                        return any(tamper(v) for v in node.values())
                    if isinstance(node, list):
                        return any(tamper(v) for v in node)
                    return False

                self.assertTrue(tamper(bad['proof']['tree']))
                with self.assertRaises(ValueError):
                    qcheck.verify(goal, bad, given=given, domain=domain,
                                  qrep=False)

    def test_suspend_and_branch_depth_recover_without_repeat(self):
        from descent.qcheck import _Verifier
        for attr in ('_disc_suspend', '_disc_branch_depth'):
            with self.subTest(attr=attr):
                prov, gamma, params, goal = self._setup(
                    'a*a>=b*b', 'a>=b\nb>=0')
                setattr(prov, attr, 1)
                self.assertIsNone(prov.atom_proof(gamma, params, goal))
                self.assertEqual(prov._disc_atom_actions, 0)
                setattr(prov, attr, 0)
                node = prov.atom_proof(gamma, params, goal)
                self.assertIsNotNone(node)
                _Verifier('real', None, qrep=False).verify_node(
                    node, gamma, params, goal)
                self.assertEqual(prov._disc_atom_actions, 1)
                # 同一可用目标安全复用：不重复消耗行动预算。
                self.assertIs(prov.atom_proof(gamma, params, goal), node)
                self.assertEqual(prov._disc_atom_actions, 1)

    def test_genuine_failure_cached_no_repeat_burn(self):
        prov, gamma, params, goal = self._setup(
            'a*a>=b*b', 'a>=b\nb>=0', discovery_compose=False)
        key = (gamma, params, goal)
        prov._disc_suspend = 1
        self.assertIsNone(prov.atom_proof(gamma, params, goal))
        prov._disc_suspend = 0
        self.assertIsNone(prov.atom_proof(gamma, params, goal))
        self.assertEqual(prov._disc_atom_actions, 1)
        self.assertIsNone(prov._atom_cache[key])
        self.assertEqual(len(prov._disc_records), 1)
        # 已真正失败：再调用不重复尝试、不重复记账。
        self.assertIsNone(prov.atom_proof(gamma, params, goal))
        self.assertEqual(prov._disc_atom_actions, 1)
        self.assertEqual(len(prov._disc_records), 1)

    def test_subtree_interrupt_retries_after_frame_exit(self):
        prov, gamma, params, goal = self._setup('a*a>=b*b', 'a>=b\nb>=0')
        fake = _swap_fake_clock(self)
        orig = qcombine.prove_atom
        calls = [0]

        def flaky(*a, **k):
            calls[0] += 1
            if calls[0] == 1:
                fake.advance(0.2)
                raise qsearch._SubtreeBudget(999)
            return orig(*a, **k)

        self.addCleanup(setattr, qcombine, 'prove_atom', orig)
        setattr(qcombine, 'prove_atom', flaky)
        with self.assertRaises(qsearch._SubtreeBudget):
            prov.atom_proof(gamma, params, goal)
        # 中断不算完整失败：外层可补试，且中断跨度已计入 _disc_time。
        self.assertEqual(prov._disc_atom_actions, 1)
        self.assertAlmostEqual(prov._disc_time, 0.2, places=6)
        node = prov.atom_proof(gamma, params, goal)
        self.assertIsNotNone(node)
        self.assertEqual(calls[0], 2)
        self.assertEqual(prov._disc_atom_actions, 2)
        self.assertAlmostEqual(prov._disc_time, 0.2, places=6)
        self.assertIs(prov.atom_proof(gamma, params, goal), node)
        self.assertEqual(calls[0], 2)

    def test_global_budget_interrupt_is_definitive(self):
        prov, gamma, params, goal = self._setup('a*a>=b*b', 'a>=b\nb>=0')
        key = (gamma, params, goal)
        fake = _swap_fake_clock(self)
        orig = qcombine.prove_atom
        calls = [0]

        def boom(*a, **k):
            calls[0] += 1
            fake.advance(0.15)
            raise qsearch._Budget('node_budget')

        self.addCleanup(setattr, qcombine, 'prove_atom', orig)
        setattr(qcombine, 'prove_atom', boom)
        with self.assertRaises(qsearch._Budget):
            prov.atom_proof(gamma, params, goal)
        self.assertIsNone(prov._atom_cache[key])
        self.assertAlmostEqual(prov._disc_time, 0.15, places=6)
        # 全局预算耗尽单调不可逆：后续命中确定失败，不再进 discover 层。
        self.assertIsNone(prov.atom_proof(gamma, params, goal))
        self.assertEqual(calls[0], 1)
        self.assertEqual(prov._disc_atom_actions, 1)

    def test_gamma_or_params_change_not_misused(self):
        # gamma 改变：待补试的强前提不得被弱前提键误用（行为见计数）。
        prov, gamma, params, goal = self._setup('a*a>=b*b', 'a>=b\nb>=0')
        prov._disc_suspend = 1
        self.assertIsNone(prov.atom_proof(gamma, params, goal))
        prov._disc_suspend = 0
        weak = tuple(parse_given('a>=b'))
        self.assertIsNone(prov.atom_proof(weak, params, goal))
        self.assertEqual(prov._disc_atom_actions, 1)
        self.assertIsNotNone(prov.atom_proof(gamma, params, goal))
        self.assertEqual(prov._disc_atom_actions, 2)
        # params 改变：缺变量的键先按作用域确定不可用，原键仍可补试。
        prov, gamma, params, goal = self._setup(
            'p*r>=q*r', 'p>=q\nr>=0', domain='integer')
        prov._disc_suspend = 1
        self.assertIsNone(prov.atom_proof(gamma, params, goal))
        prov._disc_suspend = 0
        self.assertIsNone(prov.atom_proof(gamma, ('p', 'q'), goal))
        self.assertEqual(prov._disc_atom_actions, 0)
        self.assertIsNotNone(prov.atom_proof(gamma, params, goal))
        self.assertEqual(prov._disc_atom_actions, 1)

    def test_discovery_disabled_caches_base_result(self):
        # 开关在单个 _Prover 内不切换：关闭时基础结果（含 None）直接
        # 确定缓存，第二次调用既不重算基础也不进入发现层。
        prov, gamma, params, goal = self._setup(
            'a*a>=b*b', 'a>=b\nb>=0', discovery=False)
        inner_calls, disc_calls = [], []

        def fake_inner(*a):
            inner_calls.append(1)
            return None

        def fake_disc(*a):
            disc_calls.append(1)
            return None

        prov._atom_proof_inner = fake_inner
        prov._discovery_atom = fake_disc
        self.assertIsNone(prov.atom_proof(gamma, params, goal))
        self.assertIsNone(prov.atom_proof(gamma, params, goal))
        self.assertEqual(len(inner_calls), 1)
        self.assertEqual(disc_calls, [])
        self.assertEqual(prov._disc_atom_actions, 0)


class TimingSliceAndAccountingTests(unittest.TestCase):
    """#62：统一计时收尾、共享剩余子截止、回调预算记账与深度异常透传。

    全部以受控时钟（显式 advance）断言，不依赖墙钟耗时。
    """

    def _setup(self, goal, given, domain='real', **kw):
        kw.setdefault('discovery', True)
        goal_f = parse_formula(goal)
        gamma, wrapped, params, _ = prepare(goal_f, parse_given(given))
        while isinstance(wrapped, ForAll):
            wrapped = wrapped.body
        prov = qsearch._Prover(domain, time.monotonic() + 5, **kw)
        return prov, gamma, params, wrapped

    def test_atom_slice_uses_shared_remaining_and_counts_once(self):
        prov, gamma, params, goal = self._setup('a*a>=b*b', 'a>=b\nb>=0')
        fake = _swap_fake_clock(self)
        start = fake.now
        prov.deadline = start + 100
        prov._disc_time_cap = 10.0
        prov._disc_time = 9.5
        captured = {}

        def fake_prove(*a, **k):
            captured['deadline'] = k.get('deadline')
            fake.advance(0.2)
            return None, {}

        orig = qcombine.prove_atom
        self.addCleanup(setattr, qcombine, 'prove_atom', orig)
        setattr(qcombine, 'prove_atom', fake_prove)
        self.assertIsNone(prov.atom_proof(gamma, params, goal))
        # 子截止 = min(总截止, 局部 1s, 共享剩余 0.5s)。
        self.assertAlmostEqual(captured['deadline'], start + 0.5, places=6)
        self.assertAlmostEqual(prov._disc_time, 9.7, places=6)
        self.assertEqual(prov._disc_atom_actions, 1)
        # 确定失败已缓存：第二次不再进入 prove_atom、不重复计时。
        self.assertIsNone(prov.atom_proof(gamma, params, goal))
        self.assertAlmostEqual(prov._disc_time, 9.7, places=6)

    def test_branch_slice_uses_shared_remaining(self):
        prov, gamma, params, goal = self._setup(
            'exists y. y>=0 and y*y=x*x', '')
        fake = _swap_fake_clock(self)
        start = fake.now
        prov.deadline = start + 100
        prov._disc_time_cap = 10.0
        prov._disc_time = 9.6
        captured = {}

        def fake_cases(*a, **k):
            captured['deadline'] = k.get('deadline')
            fake.advance(0.3)
            return None, {}

        orig = qbranch.prove_cases
        self.addCleanup(setattr, qbranch, 'prove_cases', orig)
        setattr(qbranch, 'prove_cases', fake_cases)
        self.assertIsNone(prov._discovery_branch(
            gamma, params, goal, 0, frozenset(), [], 2))
        self.assertAlmostEqual(captured['deadline'], start + 0.4, places=6)
        self.assertAlmostEqual(prov._disc_time, 9.9, places=6)
        self.assertEqual(prov._disc_branch_actions, 1)

    def test_branch_callback_witness_budget_recorded_and_timed(self):
        prov, gamma, params, goal = self._setup(
            'exists y. y>=0 and y*y=x*x', '')
        fake = _swap_fake_clock(self)
        # 入口门控要求至少剩 2；假分类先把全局见证花到上限再回调。
        prov.candidates = prov.witness_budget - 2

        def fake_cases(egamma, eparams, egoal, domain, tried,
                       deadline=None, tick=None, try_witness=None):
            fake.advance(0.3)
            prov.candidates += 2
            return try_witness(egamma, {'y': Fraction(0)})

        orig = qbranch.prove_cases
        self.addCleanup(setattr, qbranch, 'prove_cases', orig)
        setattr(qbranch, 'prove_cases', fake_cases)
        with self.assertRaises(qsearch._Budget):
            prov._discovery_branch(gamma, params, goal, 0, frozenset(), [], 2)
        self.assertEqual(prov.budget_reasons['witness_budget'], 1)
        self.assertAlmostEqual(prov._disc_time, 0.3, places=6)
        self.assertEqual(prov._disc_branch_actions, 1)
        # 全局拒付的请求不计为已付费回调。
        self.assertEqual(prov._disc_callbacks, 0)

    def test_recursion_error_propagates_and_is_timed(self):
        # 原子层：不假装动作失败（不记 error/记录），原样透传给搜索
        # 深度处理；统一计时收尾仍计入，且未缓存为确定失败。
        prov, gamma, params, goal = self._setup('a*a>=b*b', 'a>=b\nb>=0')
        fake = _swap_fake_clock(self)
        calls = [0]

        def boom(*a, **k):
            calls[0] += 1
            fake.advance(0.2)
            raise RecursionError('depth')

        orig = qcombine.prove_atom
        self.addCleanup(setattr, qcombine, 'prove_atom', orig)
        setattr(qcombine, 'prove_atom', boom)
        with self.assertRaises(RecursionError):
            prov.atom_proof(gamma, params, goal)
        self.assertEqual(prov._disc_errors, 0)
        self.assertEqual(prov._disc_records, [])
        self.assertAlmostEqual(prov._disc_time, 0.2, places=6)
        with self.assertRaises(RecursionError):
            prov.atom_proof(gamma, params, goal)
        self.assertEqual(calls[0], 2)
        self.assertAlmostEqual(prov._disc_time, 0.4, places=6)
        # 分类层同口径。
        prov, gamma, params, goal = self._setup(
            'exists y. y>=0 and y*y=x*x', '')

        def boom_cases(*a, **k):
            fake.advance(0.3)
            raise RecursionError('depth')

        orig_cases = qbranch.prove_cases
        self.addCleanup(setattr, qbranch, 'prove_cases', orig_cases)
        setattr(qbranch, 'prove_cases', boom_cases)
        with self.assertRaises(RecursionError):
            prov._discovery_branch(gamma, params, goal, 0, frozenset(), [], 2)
        self.assertEqual(prov._disc_errors, 0)
        self.assertEqual(prov._disc_records, [])
        self.assertAlmostEqual(prov._disc_time, 0.3, places=6)

    def test_local_witnesses_not_materialized_at_time_cap(self):
        prov, gamma, params, goal = self._setup(
            'exists y. y>a and y<b', 'a<b')
        prov._disc_time = prov._disc_time_cap
        calls = [0]
        orig = qbranch.local_witnesses

        def counting(*a, **k):
            calls[0] += 1
            return orig(*a, **k)

        self.addCleanup(setattr, qbranch, 'local_witnesses', orig)
        setattr(qbranch, 'local_witnesses', counting)
        list(prov.search(gamma, params, goal))
        self.assertEqual(calls[0], 0)
        self.assertEqual(prov._disc_local_added, 0)


class BranchDeadlineAccountingTests(unittest.TestCase):
    """#85：分类局部截止贯穿回调搜索与最终核验，拒付请求不计费。

    输入沿用 test_qbranch 的分类例（同形自拟）；全部以受控时钟断言，
    不依赖墙钟。假 prove_cases 只模拟 qbranch 契约的回调循环与
    NotImplemented 停止语义，真实 prove_cases 路径另有专例覆盖。
    """

    def _setup(self, goal, given, domain='real', **kw):
        kw.setdefault('discovery', True)
        goal_f = parse_formula(goal)
        gamma, wrapped, params, _ = prepare(goal_f, parse_given(given))
        while isinstance(wrapped, ForAll):
            wrapped = wrapped.body
        prov = qsearch._Prover(domain, time.monotonic() + 5, **kw)
        return prov, gamma, params, wrapped

    def _branch_example(self):
        goal = parse_formula(
            'exists y. y>=a and y>=b and (y-a)*(y-a)+1>0')
        prov = qsearch._Prover('real', time.monotonic() + 10,
                               discovery=True)
        prov._disc_time_cap = 0.1
        return prov, goal

    def test_slice_blocks_later_callbacks_and_restores(self):
        prov, goal = self._branch_example()
        saved_deadline = prov.deadline
        fake = _swap_fake_clock(self)
        orig_try = prov._try_witness
        calls = [0]

        def wrapped(*a, **k):
            result = orig_try(*a, **k)
            calls[0] += 1
            fake.advance(0.2)
            return result

        prov._try_witness = wrapped
        node = prov._discovery_branch(
            (), ('a', 'b'), goal, 0, frozenset(), [mono('a'), mono('b')], 2)
        self.assertIsNone(node)
        self.assertEqual(calls[0], 1)
        self.assertEqual(prov._disc_callbacks, 1)
        self.assertEqual(prov.candidates, 1)
        self.assertAlmostEqual(prov._disc_time, 0.2, places=6)
        summary = prov._disc_records[-1][0]
        self.assertEqual(summary['reason'], 'callback_limit')
        self.assertEqual(summary['paid_callbacks'], 1)
        # 调用者原截止、预算帧与挂起计数在局部退出后恢复。
        self.assertEqual(prov.deadline, saved_deadline)
        self.assertEqual(prov._qt_frames, [])
        self.assertEqual((prov._disc_suspend, prov._disc_branch_depth), (0, 0))

    def test_last_callback_timeout_node_cannot_enter_proof(self):
        prov, goal = self._branch_example()
        fake = _swap_fake_clock(self)
        orig_try = prov._try_witness
        calls = [0]

        def wrapped(*a, **k):
            result = orig_try(*a, **k)
            calls[0] += 1
            if calls[0] == 1:
                # 搜索已返回节点，但返回时已跨过局部片：必须丢弃。
                fake.advance(0.2)
            return result

        prov._try_witness = wrapped
        node = prov._discovery_branch(
            (), ('a', 'b'), goal, 0, frozenset(), [mono('a'), mono('b')], 2)
        self.assertIsNone(node)
        self.assertEqual(prov._disc_callbacks, 1)

    def test_search_crossing_slice_inside_callback_exits_action(self):
        prov, goal = self._branch_example()
        fake = _swap_fake_clock(self)
        orig_try = prov._try_witness
        calls = [0]

        def wrapped(*a, **k):
            calls[0] += 1
            if calls[0] == 1:
                fake.advance(0.2)
            return orig_try(*a, **k)

        prov._try_witness = wrapped
        node = prov._discovery_branch(
            (), ('a', 'b'), goal, 0, frozenset(), [mono('a'), mono('b')], 2)
        self.assertIsNone(node)
        self.assertEqual(prov._disc_callbacks, 1)
        self.assertAlmostEqual(prov._disc_time, 0.2, places=6)
        self.assertEqual((prov._disc_suspend, prov._disc_branch_depth), (0, 0))
        self.assertEqual(prov._qt_frames, [])

    def test_local_capacity_rejection_not_paid_and_stops(self):
        prov, gamma, params, goal = self._setup(
            'exists y. y>=0 and y*y=x*x', '')
        real_calls = [0]

        def never(*a, **k):
            real_calls[0] += 1
            return None

        prov._try_witness = never

        def fake_cases(egamma, eparams, egoal, domain, tried,
                       deadline=None, tick=None, try_witness=None):
            made = 0
            for _ in range(3):
                made += 1
                if try_witness(egamma, {'y': Fraction(made)}) is NotImplemented:
                    return None, {'reason': 'callback_limit',
                                  'checked': made}
            return None, {'reason': 'exhausted', 'checked': made}

        orig = qbranch.prove_cases
        self.addCleanup(setattr, qbranch, 'prove_cases', orig)
        setattr(qbranch, 'prove_cases', fake_cases)
        self.assertIsNone(prov._discovery_branch(
            gamma, params, goal, 0, frozenset(), [], 2))
        summary = prov._disc_records[-1][0]
        # checked 是请求数（含拒付的第三次）；计费回调只两次。
        self.assertEqual(summary['checked'], 3)
        self.assertEqual(summary['paid_callbacks'], 2)
        self.assertEqual(prov._disc_callbacks, 2)
        self.assertEqual(prov.candidates, 2)
        self.assertEqual(real_calls[0], 2)

    def test_global_timeout_inside_callback_propagates(self):
        prov, gamma, params, goal = self._setup(
            'exists y. y>=0 and y*y=x*x', '')
        fake = _swap_fake_clock(self)
        saved_deadline = fake.now + 0.05
        prov.deadline = saved_deadline

        def timed_out(*a, **k):
            fake.advance(0.2)
            raise qsearch._Timeout()

        prov._try_witness = timed_out

        def fake_cases(egamma, eparams, egoal, domain, tried,
                       deadline=None, tick=None, try_witness=None):
            return try_witness(egamma, {'y': Fraction(0)})

        orig = qbranch.prove_cases
        self.addCleanup(setattr, qbranch, 'prove_cases', orig)
        setattr(qbranch, 'prove_cases', fake_cases)
        with self.assertRaises(qsearch._Timeout):
            prov._discovery_branch(gamma, params, goal, 0, frozenset(), [], 2)
        self.assertEqual(prov.deadline, saved_deadline)
        self.assertAlmostEqual(prov._disc_time, 0.2, places=6)
        self.assertEqual(prov._disc_callbacks, 1)
        self.assertEqual((prov._disc_suspend, prov._disc_branch_depth), (0, 0))
        self.assertEqual(prov._qt_frames, [])

    def test_atom_pending_not_cached_under_branch_depth(self):
        prov, gamma, params, goal = self._setup('a*a>=b*b', 'a>=b\nb>=0')
        key = (gamma, params, goal)
        orig_inner = prov._atom_proof_inner
        inner_calls = [0]

        def counting_inner(*a):
            inner_calls[0] += 1
            return orig_inner(*a)

        prov._atom_proof_inner = counting_inner
        prov._disc_suspend = 1
        prov._disc_branch_depth = 1
        self.assertIsNone(prov.atom_proof(gamma, params, goal))
        # 临时局部上下文不记待补试：后续路径将以原截止重新计算基础。
        self.assertNotIn(key, prov._atom_cache)
        prov._disc_suspend = 0
        prov._disc_branch_depth = 0
        self.assertIsNotNone(prov.atom_proof(gamma, params, goal))
        self.assertEqual(inner_calls[0], 2)
        self.assertEqual(prov._disc_atom_actions, 1)

    def test_local_witnesses_skipped_when_old_pool_exhausts_budget(self):
        prov, gamma, params, goal = self._setup(
            'exists y. y>a and y<b', 'a<b', exists_budget=1)
        calls = [0]
        orig = qbranch.local_witnesses

        def counting(*a, **k):
            calls[0] += 1
            return orig(*a, **k)

        self.addCleanup(setattr, qbranch, 'local_witnesses', orig)
        setattr(qbranch, 'local_witnesses', counting)
        list(prov.search(gamma, params, goal))
        self.assertEqual(calls[0], 0)
        self.assertEqual(prov._disc_local_added, 0)


class PostVerifyDiscardTests(unittest.TestCase):
    """#94：局部核验后丢弃节点时记录须如实标记且不遗留 used。"""

    def _seed_node(self):
        goal = parse_formula(
            'exists y. y>=a and y>=b and (y-a)*(y-a)+1>0')
        prov = qsearch._Prover('real', time.monotonic() + 5,
                               discovery=True)
        node = prov._discovery_branch(
            (), ('a', 'b'), goal, 0, frozenset(),
            [mono('a'), mono('b')], 12)
        self.assertIsNotNone(node)
        return goal, copy.deepcopy(node)

    def _patch_cases(self, node, fake, advance=0.2):
        def fake_cases(*a, **k):
            fake.advance(advance)
            return copy.deepcopy(node), {
                'reason': 'ok', 'checked': 2,
                'attempted': [{'a': '1', 'b': '-1'}],
                'used': {'condition': {'a': '1', 'b': '-1'},
                         'mode': 'dichotomy'},
                'proposed': [{'a': '1', 'b': '-1'}]}

        orig = qbranch.prove_cases
        self.addCleanup(setattr, qbranch, 'prove_cases', orig)
        setattr(qbranch, 'prove_cases', fake_cases)

    def test_local_slice_after_verify_marks_deadline_and_clears_used(self):
        goal, seed = self._seed_node()
        fake = _swap_fake_clock(self)
        self._patch_cases(seed, fake)
        prov = qsearch._Prover('real', time.monotonic() + 10,
                               discovery=True)
        prov._disc_time_cap = 0.1
        saved = prov.deadline
        self.assertIsNone(prov._discovery_branch(
            (), ('a', 'b'), goal, 0, frozenset(),
            [mono('a'), mono('b')], 12))
        summary = prov._disc_records[-1][0]
        self.assertEqual(summary['reason'], 'deadline')
        self.assertIsNone(summary['used'])
        self.assertEqual(prov.discovery_summary(None)['final_used'], [])
        self.assertAlmostEqual(prov._disc_time, 0.2, places=6)
        self.assertEqual(prov.deadline, saved)

    def test_verify_failed_clears_used(self):
        goal, seed = self._seed_node()
        fake = _swap_fake_clock(self)
        self._patch_cases(seed, fake, advance=0.0)
        orig_verify = qcheck._Verifier.verify_node

        def reject(self_, node, *a, **k):
            raise ValueError('reject')

        self.addCleanup(setattr, qcheck._Verifier, 'verify_node',
                        orig_verify)
        setattr(qcheck._Verifier, 'verify_node', reject)
        prov = qsearch._Prover('real', time.monotonic() + 5,
                               discovery=True)
        self.assertIsNone(prov._discovery_branch(
            (), ('a', 'b'), goal, 0, frozenset(),
            [mono('a'), mono('b')], 12))
        summary = prov._disc_records[-1][0]
        self.assertTrue(summary['reason'].startswith('verify_failed'))
        self.assertIsNone(summary['used'])
        self.assertEqual(prov._disc_errors, 1)

    def test_global_exhaustion_after_verify_preserves_timeout(self):
        goal, seed = self._seed_node()
        fake = _swap_fake_clock(self)
        self._patch_cases(seed, fake)
        prov = qsearch._Prover('real', time.monotonic() + 5,
                               discovery=True)
        saved = fake.now + 0.05
        prov.deadline = saved
        with self.assertRaises(qsearch._Timeout):
            prov._discovery_branch(
                (), ('a', 'b'), goal, 0, frozenset(),
                [mono('a'), mono('b')], 12)
        self.assertEqual(prov._disc_records, [])
        self.assertEqual(prov.deadline, saved)
        self.assertAlmostEqual(prov._disc_time, 0.2, places=6)


class BudgetDeterminismForgeryTests(unittest.TestCase):
    GOAL = 'exists y. y>=0 and y*y=x*x'

    def test_witness_budget_not_exceeded(self):
        r = prove(self.GOAL, discovery=True, witness_budget=1)
        self.assertNotEqual(r['status'], 'proved')
        self.assertLessEqual(r['stats']['candidates'], 1)
        self.assertEqual(disc(r)['final_used'], [])

    def test_exists_budget_not_exceeded(self):
        r = prove(self.GOAL, discovery=True, exists_budget=1)
        self.assertNotEqual(r['status'], 'proved')
        self.assertLessEqual(r['stats']['candidates'], 1)
        self.assertEqual(disc(r)['branch_actions'], 0)

    def test_node_budget_shared(self):
        r = prove('a*a>=b*b', 'a>=b\nb>=0', discovery=True, node_budget=3)
        self.assertNotEqual(r['status'], 'proved')
        self.assertLessEqual(r['stats']['nodes'], 3)

    def test_determinism(self):
        goal, given = 'a*a>=b*b', 'a>=b\nb>=0'
        r1 = prove(goal, given, discovery=True)
        r2 = prove(goal, given, discovery=True)
        self.assertEqual(r1['certificate'], r2['certificate'])
        self.assertEqual(disc(r1)['records'], disc(r2)['records'])
        self.assertEqual(disc(r1)['status'], disc(r2)['status'])

    def test_tampered_branch_certificate_rejected(self):
        r = prove(self.GOAL, discovery=True)
        assert_verified(self, self.GOAL, '', 'real', r)
        bad = copy.deepcopy(r['certificate'])

        def find_cover(node):
            if isinstance(node, dict):
                if node.get('rule') == 'or_elim' \
                        and node.get('premise') == {'rule': 'order_cover'}:
                    return node
                for v in node.values():
                    hit = find_cover(v)
                    if hit is not None:
                        return hit
            elif isinstance(node, list):
                for v in node:
                    hit = find_cover(v)
                    if hit is not None:
                        return hit
            return None

        node = find_cover(bad['proof']['tree'])
        self.assertIsNotNone(node)
        node['premise'] = {'rule': 'order_cover', 'poly': {}}
        with self.assertRaises(ValueError):
            qcheck.verify(self.GOAL, bad, domain='real', qrep=False)

    def test_tampered_atom_certificate_rejected(self):
        goal, given = 'a*a>=b*b', 'a>=b\nb>=0'
        r = prove(goal, given, discovery=True)
        assert_verified(self, goal, given, 'real', r)
        bad = copy.deepcopy(r['certificate'])

        def tamper(node):
            if isinstance(node, dict):
                if node.get('rule') == 'atom':
                    ev = node.get('evidence') or {}
                    if ev.get('terms'):
                        ev['terms'][0]['coeff'] = '-999'
                        return True
                return any(tamper(v) for v in node.values())
            if isinstance(node, list):
                return any(tamper(v) for v in node)
            return False

        self.assertTrue(tamper(bad['proof']['tree']))
        with self.assertRaises(ValueError):
            qcheck.verify(goal, bad, given=given, domain='real', qrep=False)


class InjectionAndIdentityTests(unittest.TestCase):
    """实现错误不得被降为 UNKNOWN；局部使用按节点身份绑定。"""

    def _patch(self, obj, name, replacement):
        orig = getattr(obj, name)
        setattr(obj, name, replacement)
        self.addCleanup(setattr, obj, name, orig)
        return orig

    def test_atom_runtime_error_propagates_value_error_recorded(self):
        def boom(*a, **k):
            raise RuntimeError('inject-atom')

        self._patch(qcombine, 'prove_atom', boom)
        with self.assertRaisesRegex(RuntimeError, 'inject-atom'):
            prove('a*c>=b*c', 'a>=b\nc>=0', 'integer', discovery=True)

        def reject(*a, **k):
            raise ValueError('inject-reject')

        self._patch(qcombine, 'prove_atom', reject)
        r = prove('a*c>=b*c', 'a>=b\nc>=0', 'integer', discovery=True)
        self.assertEqual(r['status'], 'unknown')
        d = disc(r)
        self.assertEqual(d['status'], 'failed')
        self.assertGreaterEqual(d['errors'], 1)
        self.assertEqual(d['records'][0]['reason'], 'error:ValueError')
        self.assertEqual(d['final_used'], [])

    def test_branch_runtime_error_propagates_value_error_recorded(self):
        def boom(*a, **k):
            raise RuntimeError('inject-branch')

        self._patch(qbranch, 'prove_cases', boom)
        with self.assertRaisesRegex(RuntimeError, 'inject-branch'):
            prove('exists y. y>=0 and y*y=x*x', discovery=True)

        def reject(*a, **k):
            raise ValueError('inject-reject')

        self._patch(qbranch, 'prove_cases', reject)
        r = prove('exists y. y>=0 and y*y=x*x', discovery=True)
        self.assertEqual(r['status'], 'unknown')
        d = disc(r)
        self.assertEqual(d['records'][-1]['kind'], 'branch')
        self.assertEqual(d['records'][-1]['reason'], 'error:ValueError')
        self.assertEqual(d['final_used'], [])

    def test_branch_verify_rejection_narrow(self):
        orig = qcheck._Verifier.verify_node

        def make(exc):
            def patched(self_, node, *a, **k):
                if isinstance(node, dict) and node.get('rule') == 'or_elim':
                    raise exc
                return orig(self_, node, *a, **k)
            return patched

        self._patch(qcheck._Verifier, 'verify_node',
                    make(RuntimeError('inject-verify')))
        with self.assertRaisesRegex(RuntimeError, 'inject-verify'):
            prove('exists y. y>=0 and y*y=x*x', discovery=True)

        self._patch(qcheck._Verifier, 'verify_node',
                    make(ValueError('inject-verify-reject')))
        r = prove('exists y. y>=0 and y*y=x*x', discovery=True)
        self.assertEqual(r['status'], 'unknown')
        d = disc(r)
        self.assertTrue(d['records'][-1]['reason'].startswith(
            'verify_failed:ValueError'))
        self.assertEqual(d['final_used'], [])

    def test_local_used_binds_node_identity_not_witness_string(self):
        gamma = tuple(parse_given('a<b'))
        goal = parse_formula('exists y. y>a and y<b')
        w = {'a': Fraction(1, 2), 'b': Fraction(1, 2)}
        prov = qsearch._Prover('real', time.monotonic() + 5, discovery=True)
        node_local = prov._try_witness(gamma, ('a', 'b'), goal, dict(w), 0,
                                       frozenset(), local_new=True)
        self.assertIsNotNone(node_local)
        node_other = prov._try_witness(gamma, ('a', 'b'), goal, dict(w), 0,
                                       frozenset(), local_new=False)
        self.assertIsNotNone(node_other)
        cert = lambda nd: {'proof': {'kind': 'proved', 'tree': nd}}
        # 同形 witness：旧节点（非本节点新增）不入账；放弃的局部节点
        # 不在另一证书内也不入账；只有身份命中才计 1 且状态对应。
        self.assertEqual(
            prov.discovery_summary(cert(node_other))['local_used_in_final'],
            0)
        self.assertEqual(prov.discovery_summary(None)['local_used_in_final'],
                         0)
        s = prov.discovery_summary(cert(node_local))
        self.assertEqual(s['local_used_in_final'], 1)
        self.assertEqual(s['status'], 'used_in_final')

    def test_budget_exhaustion_gates_branch_with_evidence(self):
        r = prove('exists y. y>=0 and y*y=x*x', discovery=True,
                  exists_budget=1)
        self.assertNotEqual(r['status'], 'proved')
        d = disc(r)
        self.assertEqual(d['branch_actions'], 0)
        self.assertGreaterEqual(d['gated'], 1)
        self.assertLessEqual(r['stats']['candidates'], 1)


if __name__ == '__main__':
    unittest.main()
