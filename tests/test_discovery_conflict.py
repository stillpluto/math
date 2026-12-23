"""discovery 第二版集成回归：联合矛盾反证与 discovery_omit 消融。

自拟通用小例；正式结论均由 qcheck.verify(..., qrep=False) 按原题
独立重放（含 JSON 往返）。覆盖：多条件联合 vs 单条件/平方消融、
严格/弱序与分数、域事实、多参数与蕴含前件、子集选择、改名/附加
条件、假前提保持旧证、显式小预算、旧树反例/legacy 优先、归因
（实际 cut 与证据引用）、伪 env 与篡改拒绝、omit 校验与
project 消融。参考冲突原型测试精简改写，不复制其脚手架。
"""
import copy
import json
import time
import unittest
from unittest import mock

from descent import qcheck, qconflict, qsearch
from descent.qformula import (atom, compile_context, parse_formula,
                              parse_given, poly_to_json, poly_vars)
from descent.statement import TooLarge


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


def _collect(node, rule, acc):
    if isinstance(node, dict):
        if node.get('rule') == rule:
            acc.append(node)
        for v in node.values():
            _collect(v, rule, acc)
    elif isinstance(node, list):
        for v in node:
            _collect(v, rule, acc)
    return acc


def _prove(tc, goal, given='', domain='integer', **kw):
    kw.setdefault('discovery', True)
    r = qsearch.prove(goal, given=given, domain=domain,
                      time_budget=10.0, **kw)
    if r['certificate'] is not None:
        cert = json.loads(json.dumps(r['certificate']))
        tc.assertIs(qcheck.verify(goal, cert, given=given, domain=domain,
                                   qrep=False), True)
        return r, cert
    return r, None


def _disproved(tc, goal, given='', domain='integer', **kw):
    r, cert = _prove(tc, goal, given=given, domain=domain, **kw)
    tc.assertEqual(r['status'], 'disproved', r['stats'])
    tc.assertEqual(cert['proof']['kind'], 'counterexample')
    tc.assertIn('tree', cert['proof'])
    return r, cert


def _cf(r):
    return r['stats']['conflict']


JOINT = 'exists x: x>=2 and x<=1'
SQUARES = 'exists x: x^2+x+1<=0'
CHAIN = 'exists x. exists y. x*y=a*b and x-y=a-b and x*x=a*a'


class JointGainTests(unittest.TestCase):
    def test_joint_vs_single_vs_off(self):
        r0, _ = _prove(self, JOINT, discovery=False)
        self.assertEqual(r0['status'], 'unknown', r0['stats'])
        self.assertEqual(_cf(r0)['reason'], 'disabled')
        self.assertFalse(_cf(r0)['attempted'])
        for kw, expect in ((dict(discovery_omit='conflict_joint'), 'unknown'),
                           (dict(discovery_compose=False), 'unknown')):
            r, _ = _prove(self, JOINT, **kw)
            self.assertEqual(r['status'], expect, r['stats'])
            self.assertTrue(_cf(r)['attempted'])
            self.assertFalse(_cf(r)['joint'])
            self.assertEqual(_cf(r)['used_conditions'], [])
        r_off, _ = _prove(self, JOINT, discovery_omit='conflict')
        self.assertEqual(r_off['status'], 'unknown')
        self.assertEqual(_cf(r_off)['reason'], 'omit:conflict')
        self.assertFalse(_cf(r_off)['attempted'])
        for kw in (dict(discovery_omit='conflict_squares'), dict()):
            r, cert = _disproved(self, JOINT, **kw)
            cf = _cf(r)
            self.assertEqual(cf['reason'], 'found')
            self.assertEqual(cf['used_conditions'], [0, 1])
            self.assertEqual(cf['condition_count'], 2)
            self.assertTrue(cf['joint_used'])
            self.assertEqual(cf['stage'], 'linear')
            self.assertEqual(cf['squares_used'], [])
            self.assertEqual(cert['proof']['env'], {})

    def test_squares_needed_single(self):
        r_no, _ = _prove(self, SQUARES, discovery_omit='conflict_squares')
        self.assertEqual(r_no['status'], 'unknown', r_no['stats'])
        self.assertEqual(_cf(r_no)['squares_used'], [])
        for kw in (dict(), dict(discovery_omit='conflict_joint'),
                   dict(discovery_compose=False)):
            r, _ = _disproved(self, SQUARES, **kw)
            cf = _cf(r)
            self.assertEqual(cf['used_conditions'], [0])
            self.assertFalse(cf['joint_used'])
            self.assertEqual(cf['stage'], 'squares')
            self.assertGreaterEqual(cf['square_count'], 1)

    def test_fraction_strict_and_subset(self):
        r, _ = _disproved(self, 'exists x: x>=0.5 and x<=0.25')
        self.assertEqual(_cf(r)['used_conditions'], [0, 1])
        r2, _ = _disproved(self, 'exists x: x>1 and x<=1')
        self.assertEqual(_cf(r2)['used_conditions'], [0, 1])
        self.assertEqual(_cf(r2)['offset'], '0')
        r3, _ = _disproved(self, 'exists x: x>=3 and x>=2 and x<=1',
                           discovery_omit='conflict_squares')
        self.assertEqual(_cf(r3)['used_conditions'], [0, 2])

    def test_positive_domain_fact(self):
        r, _ = _disproved(self, 'exists x: x<=0', domain='positive')
        cf = _cf(r)
        self.assertEqual(cf['domain'], 'positive')
        self.assertEqual(cf['used_conditions'], [0])
        self.assertEqual(cf['domain_terms_used'][0]['kind'], 'domain')
        self.assertEqual(cf['offset'], '0')
        r2, _ = _disproved(self, 'exists x: x<=0', domain='positive',
                           discovery_omit='conflict_squares')
        self.assertEqual(_cf(r2)['used_conditions'], [0])

    def test_multiparam_forall_imp(self):
        goal = 'exists x: x>=a+b+2 and x<=a+b+1'
        r0, _ = _prove(self, goal, given='a>=0\nb>=0', domain='natural',
                       discovery=False)
        self.assertEqual(r0['status'], 'unknown')
        r, cert = _disproved(self, goal, given='a>=0\nb>=0',
                             domain='natural',
                             discovery_omit='conflict_squares')
        self.assertEqual(_cf(r)['used_conditions'], [0, 1])
        self.assertEqual(set(cert['proof']['env']), {'a', 'b'})
        r2, cert2 = _disproved(
            self, 'forall n: exists x: x>=n+2 and x<=n+1')
        self.assertEqual(cert2['proof']['env'], {'n': '0'})
        r3, cert3 = _disproved(
            self, '(a=2) => exists x: x>=a+1 and x<=a-1')
        self.assertEqual(cert3['proof']['env'], {'a': '2'})
        # 假前件 env 只计 combos_seen，真尝试只计 1 次。
        self.assertEqual(_cf(r3)['env_attempts'], 1)
        self.assertEqual(_cf(r3)['combos_seen'], 4)

    def test_rename_extra_and_equality(self):
        for goal in ('exists z: z>=2 and z<=1',
                     'exists x: x>=2 and x<=1 and x>=-5',
                     'exists x: x=a and x<=a-1'):
            r, _ = _disproved(self, goal)
            self.assertEqual(_cf(r)['used_conditions'], [0, 1], goal)


class OmitValidationTests(unittest.TestCase):
    def test_wrong_values_types_and_gates(self):
        bad = (dict(discovery_omit='bogus'), dict(discovery_omit=1),
               dict(discovery_omit=True), dict(discovery_omit=['project']),
               dict(discovery=False, discovery_omit='project'),
               dict(discovery_compose=False, discovery_omit='project'),
               dict(discovery_omit='project', qrep=True))
        for kw in bad:
            with self.subTest(kw=kw):
                r, _ = _prove(self, JOINT, **kw)
                self.assertEqual(r['status'], 'unknown', r['stats'])
                self.assertTrue(r['stats']['reason'].startswith('拒绝：'))
                self.assertEqual(_cf(r)['reason'], 'rejected')
                self.assertEqual(_cf(r)['used_conditions'], [])

    def test_rejection_precedes_time_budget(self):
        r = qsearch.prove(JOINT, domain='integer', time_budget=0,
                          discovery=True, discovery_omit='bogus',
                          qrep=False)
        self.assertEqual(r['status'], 'unknown')
        self.assertIn('discovery_omit', r['stats']['reason'])
        self.assertEqual(_cf(r)['reason'], 'rejected')

    def test_old_discovery_qrep_rejection_kept(self):
        r, _ = _prove(self, JOINT, qrep=True)
        self.assertEqual(r['status'], 'unknown')
        self.assertIn('不能同时启用', r['stats']['reason'])
        self.assertEqual(r['stats']['discovery']['status'],
                         'rejected_conflict')

    def test_project_omit_only_disables_scheduling(self):
        on = prove_chain = qsearch.prove(CHAIN, domain='integer',
                                         time_budget=10.0, discovery=True,
                                         qrep=False)
        self.assertEqual(on['status'], 'proved')
        self.assertEqual(on['stats']['discovery']['project']['rejected'], 6)
        off, _ = _prove(self, CHAIN, discovery_omit='project')
        self.assertEqual(off['status'], 'unknown', off['stats'])
        self.assertEqual(off['stats']['discovery']['omit'], 'project')
        self.assertEqual(
            off['stats']['discovery']['project']['started'], 0)
        # omit conflict 时调度仍生效（关闭对象互不串扰）。
        r2, _ = _prove(self, CHAIN, discovery_omit='conflict')
        self.assertEqual(r2['status'], 'proved')
        self.assertEqual(_cf(r2)['reason'], 'not_started')
        self.assertEqual(
            r2['stats']['discovery']['project']['rejected'], 6)


class PreservationTests(unittest.TestCase):
    def test_compatible_true_not_disproved(self):
        for goal in ('exists x: x>=1 and x<=2', 'exists x: x^2+x+1>=0'):
            r, _ = _prove(self, goal)
            self.assertEqual(r['status'], 'proved', r['stats'])
            self.assertFalse(_cf(r)['attempted'])

    def test_non_atom_body_inapplicable(self):
        r, _ = _prove(self, 'exists x: is_prime(x) and x<=1')
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertEqual(_cf(r)['reason'], 'inapplicable:body_shape')
        self.assertFalse(_cf(r)['attempted'])

    def test_explicit_small_budget_preserved(self):
        r, _ = _prove(self, JOINT, witness_budget=5)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertEqual(_cf(r)['reason'], 'explicit_budget_small')
        self.assertFalse(_cf(r)['attempted'])

    def test_old_counterexample_priority(self):
        r, _cert = _disproved(self, 'forall n: exists x y: x^2+y^2=n',
                              domain='natural')
        self.assertEqual(r['stats']['refute']['cert_kind'], 'modulus')
        self.assertFalse(_cf(r)['attempted'])
        r2, cert2 = _prove(self, 'exists y: y^2=-1', domain='real')
        self.assertEqual(r2['status'], 'disproved')
        self.assertNotIn('tree', cert2['proof'])
        self.assertFalse(_cf(r2)['attempted'])

    def test_default_no_discovery_no_conflict_work(self):
        r = qsearch.prove(JOINT, domain='integer', time_budget=10.0,
                          qrep=False)
        self.assertEqual(r['status'], 'unknown')
        self.assertEqual(_cf(r)['reason'], 'disabled')
        self.assertFalse(_cf(r)['attempted'])
        self.assertFalse(_cf(r)['joint'])
        self.assertIsNone(r['stats']['discovery']['omit'])


class AttributionTests(unittest.TestCase):
    def test_joint_certificate_actual_cuts_and_refs(self):
        r, cert = _disproved(self, JOINT)
        tree = cert['proof']['tree']
        cuts = _collect(tree, 'cut', [])
        self.assertEqual(len(cuts), 2)
        refs = {t['ref'] for a in _collect(tree, 'atom', [])
                for t in a['evidence']['terms'] if 'ref' in t}
        self.assertEqual(len(refs), 2)
        self.assertEqual(_cf(r)['used_conditions'], [0, 1])
        self.assertEqual(_cf(r)['condition_count'], len(cuts))

    def test_single_certificate_one_cut_one_ref(self):
        # 合取正文的单条件证书恰 1 个 cut；单原子正文则无 cut、引用
        # 直接指向正文（见 qconflict._tree_for_instance 分支）。
        goal = 'exists x y: x^2+x+1<=0 and y>=0'
        r, cert = _disproved(self, goal, discovery_omit='conflict_joint')
        tree = cert['proof']['tree']
        cuts = _collect(tree, 'cut', [])
        self.assertEqual(len(cuts), 1)
        refs = {t['ref'] for a in _collect(tree, 'atom', [])
                for t in a['evidence']['terms'] if 'ref' in t}
        self.assertEqual(len(refs), 1)
        self.assertEqual(_cf(r)['used_conditions'], [0])

    def test_tamper_and_pseudo_env_rejected(self):
        _r, cert = _disproved(self, JOINT)
        bad = copy.deepcopy(cert)
        bad['proof']['env']['x'] = '0'
        with self.assertRaises(ValueError):
            qcheck.verify(JOINT, bad, domain='integer', qrep=False)
        bad2 = copy.deepcopy(cert)
        cut = _find(bad2['proof']['tree'], 'cut')
        self.assertIsNotNone(cut)
        cut['formula']['poly'] = {'a': '1'}
        with self.assertRaises(ValueError):
            qcheck.verify(JOINT, bad2, domain='integer', qrep=False)
        bad3 = copy.deepcopy(cert)
        atom_node = _find(bad3['proof']['tree'], 'atom')
        atom_node['evidence']['terms'][0]['ref'] = 999
        with self.assertRaises(ValueError):
            qcheck.verify(JOINT, bad3, domain='integer', qrep=False)


class _FakeClock:
    """受控时钟：起点取真实单调时间，只在显式 advance 时前进。"""

    def __init__(self):
        self.now = time.monotonic()

    def monotonic(self):
        return self.now

    def advance(self, delta):
        self.now += delta


class DeadlineTests(unittest.TestCase):
    def test_generation_return_after_deadline_rejected(self):
        # 锥求解返回后越时：解码/构树前复查须丢弃迟到候选并记 deadline
        # （已付 cone_calls 保留，不记 found）。
        encoded, premises, _ = compile_context(JOINT, '')
        fake = _FakeClock()
        real_solve = qconflict.solve_cone

        def late_solve(target, gens, *, deadline, max_pivots, diag):
            sol = real_solve(target, gens, deadline=deadline,
                             max_pivots=max_pivots, diag=diag)
            fake.advance(100.0)
            return sol

        stats = {}
        with mock.patch.object(qconflict, 'time', fake), \
                mock.patch.object(qconflict, 'solve_cone', late_solve):
            got = qconflict.search_counterexample_tree(
                parse_formula(encoded), parse_given(premises), 'integer',
                deadline=fake.monotonic() + 5.0, joint=True, squares=True,
                stats=stats)
        self.assertIsNone(got)
        self.assertEqual(stats['reason'], 'deadline')
        self.assertIn('deadline', stats['limit_reasons'])
        self.assertGreaterEqual(stats['cone_calls'], 1)

    def test_final_verify_overrun_rejected(self):
        # 终局原题核验返回后越过子截止：不接纳、不归因 found/used，
        # 主搜索原失败状态不被覆盖（仍为 UNKNOWN 侧）。
        fake = _FakeClock()
        real_verify = qcheck.verify

        def late_verify(goal_, cert, *args, **kw):
            verified = real_verify(goal_, cert, *args, **kw)
            proof = cert.get('proof') or {}
            if proof.get('kind') == 'counterexample' and 'tree' in proof:
                fake.advance(100.0)
            return verified

        with mock.patch.object(qsearch, 'time', fake), \
                mock.patch.object(qconflict, 'time', fake), \
                mock.patch.object(qcheck, 'verify', late_verify):
            r = qsearch.prove(JOINT, domain='integer', time_budget=10.0,
                              discovery=True, qrep=False)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        cf = _cf(r)
        self.assertEqual(cf['reason'], 'deadline')
        self.assertTrue(cf['attempted'])
        self.assertGreaterEqual(cf['cone_calls'], 1)
        self.assertEqual(cf['used_conditions'], [])
        self.assertEqual(cf['condition_count'], 0)
        self.assertFalse(cf['joint_used'])
        self.assertNotEqual(r['stats']['reason'], 'disproved')

    def test_verify_return_boundary_global_and_sub_deadline(self):
        # 受控时钟端到端边界（真实求解与核验，仅时钟在终局核验返回时
        # 被拨到指定时刻）：全局截止（budget=1，子截止即全局）与冲突
        # 子截止（budget=10，子截止=start+2）两种情形下，验证返回
        # 略早于截止应接纳，略迟必须丢弃且不归因、已付计数不清空。
        # 不用真实极小预算（快机器上按时成功合法，不强制 UNKNOWN）。
        def run_case(budget, verify_at):
            fake = _FakeClock()
            base = fake.monotonic()
            real_verify = qcheck.verify

            def timed_verify(goal_, cert, *args, **kw):
                verified = real_verify(goal_, cert, *args, **kw)
                proof = cert.get('proof') or {}
                if proof.get('kind') == 'counterexample' \
                        and 'tree' in proof:
                    fake.advance(base + verify_at - fake.monotonic())
                return verified

            with mock.patch.object(qsearch, 'time', fake), \
                    mock.patch.object(qconflict, 'time', fake), \
                    mock.patch.object(qcheck, 'verify', timed_verify):
                return qsearch.prove(JOINT, domain='integer',
                                     time_budget=budget, discovery=True,
                                     qrep=False)

        cases = (('global-early', 1.0, 0.9, True),
                 ('global-late', 1.0, 1.1, False),
                 ('sub-early', 10.0, 1.9, True),
                 ('sub-late', 10.0, 2.1, False))
        for label, budget, verify_at, accepted in cases:
            with self.subTest(label=label):
                r = run_case(budget, verify_at)
                cf = _cf(r)
                self.assertTrue(cf['attempted'], r['stats'])
                self.assertGreaterEqual(cf['cone_calls'], 1, cf)
                if accepted:
                    self.assertEqual(r['status'], 'disproved', r['stats'])
                    self.assertEqual(cf['reason'], 'found')
                    self.assertEqual(cf['used_conditions'], [0, 1])
                    # 按时接纳的证书在时钟外独立重放仍须通过。
                    self.assertIs(
                        qcheck.verify(JOINT, r['certificate'],
                                      domain='integer', qrep=False), True)
                else:
                    self.assertEqual(r['status'], 'unknown', r['stats'])
                    self.assertEqual(cf['reason'], 'deadline')
                    self.assertEqual(cf['used_conditions'], [])
                    self.assertEqual(cf['condition_count'], 0)
                    self.assertFalse(cf['joint_used'])
                    self.assertIsNone(r['certificate'])


class QconflictUnitTests(unittest.TestCase):
    def test_tool_pool_order_and_scope(self):
        leaf_a = atom({'aa': 1, 'a': 1, '': 1}, '>=')
        leaf_b = atom({'b': 1}, '>=')
        bases = qconflict._square_bases([leaf_a], ('a', 'b'))
        self.assertTrue(bases)
        self.assertTrue(all(set(poly_vars(b)) <= {'a'} for b in bases))
        self.assertIn({'': '1', 'a': '1'},
                      [poly_to_json(b) for b in bases])
        pools = qconflict._tool_pools([leaf_a, leaf_b], ('a', 'b'), True)
        self.assertEqual([p['label'] for p in pools],
                         ['local:0', 'local:1', 'global'])
        self.assertEqual(pools[0]['eigens'], ('a',))
        self.assertEqual(pools[1]['eigens'], ('b',))
        self.assertEqual(qconflict._tool_pools([leaf_a, leaf_b],
                                                ('a', 'b'), False),
                         [{'label': 'linear', 'eigens': ('a', 'b'),
                           'bases': []}])

    def test_pivot_limit_reason_not_masked(self):
        encoded, premises, _ = compile_context(JOINT, '')

        def fake_pivot(target, gens, *, deadline, max_pivots, diag):
            diag.update({'reason': 'pivot_limit', 'pivots': 10})
            return None

        stats = {}
        with mock.patch.object(qconflict, 'solve_cone', fake_pivot):
            got = qconflict.search_counterexample_tree(
                parse_formula(encoded), parse_given(premises), 'integer',
                deadline=time.monotonic() + 5.0, joint=True, squares=True,
                stats=stats)
        self.assertIsNone(got)
        self.assertEqual(stats['reason'], 'pivot_limit')
        self.assertEqual(stats['limit_reasons'], ['pivot_limit'])
        self.assertGreater(stats['pivots'], 0)

    def test_too_large_propagates_to_resource_limit(self):
        with mock.patch.object(qcheck, '_tree_instance',
                                side_effect=TooLarge('probe')):
            r = qsearch.prove(JOINT, domain='integer', time_budget=10.0,
                              discovery=True, qrep=False)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertTrue(
            _cf(r)['reason'].startswith('resource_limit:TooLarge'),
            _cf(r))


if __name__ == '__main__':
    unittest.main()
