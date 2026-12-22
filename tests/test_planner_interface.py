"""第十一阶段补充：开放 Planner 接口与严格预算测试。

覆盖：状态序列化、合法动作枚举、外部排序、单步执行、快照/恢复、
分支回溯、树导出与独立核验、成本统计、外部篡改隔离；
叶子严格预算（短预算下实际耗时与 timed_out 标记）；
探测预算份额上限（探测不得挤占正式搜索预算）。
"""
import copy
import json
import time
import unittest

from descent import ntcheck
from descent.ntkernel import prove_fact
from descent.planner_interface import PlannerSession, verify_exported_tree
from descent.proofplan import prove_tree, verify_tree
from tests.ntdata import CASES, eq

POS3 = {'x': 'posint', 'y': 'posint', 'z': 'posint'}
SQ3 = [eq({'xx': 1, 'yy': 1, 'zz': -3})]
FLT3 = [eq({'xxx': 1, 'yyy': 1, 'zzz': -1})]


class PlannerSessionTests(unittest.TestCase):
    def test_sq3_session_fully_proved(self):
        session = PlannerSession(SQ3, {'kind': 'false'}, POS3, time_budget=25)
        initial = [a['id'] for a in session.candidates()]
        self.assertIn('finish_primitive', initial)
        self.assertTrue(any(a.startswith('primitive_try:') for a in initial))
        tree = session.solve(max_steps=60)
        self.assertEqual(tree['status'], 'proved')
        self.assertTrue(tree['fully_proved'])
        self.assertTrue(tree['verified_structure'])
        self.assertEqual(tree['verify_errors'], [])
        self.assertTrue(session.done)
        self.assertEqual(session.candidates(), [])
        stats = session.stats()
        for key in ('leaf_calls', 'leaf_timeouts', 'timeout_ratio',
                    'probe_spent_s', 'formal_spent_s', 'steps'):
            self.assertIn(key, stats)

    def test_state_serialization_and_isolation(self):
        session = PlannerSession(SQ3, {'kind': 'false'}, POS3, time_budget=20)
        session.step()
        state = session.state()
        json.dumps(state)  # 必须可 JSON 序列化
        state['nodes'].clear()
        state['givens'].clear()
        fresh = session.state()
        self.assertGreater(len(fresh['nodes']), 0)
        self.assertGreater(len(fresh['givens']), 0)

    def test_snapshot_restore_and_tamper_rejected(self):
        session = PlannerSession(SQ3, {'kind': 'false'}, POS3, time_budget=20)
        session.step()
        session.step()
        snap = session.snapshot()
        json.dumps(snap, default=str)
        nodes_at_snap = len(session.state()['nodes'])
        session.step()
        session.restore(snap)
        self.assertEqual(len(session.state()['nodes']), nodes_at_snap)
        bad = copy.deepcopy(snap)
        bad['payload']['nodes'][0]['status'] = 'proved'
        with self.assertRaises(ValueError):
            session.restore(bad)

    def test_illegal_action_and_preferences(self):
        session = PlannerSession(SQ3, {'kind': 'false'}, POS3, time_budget=20)
        with self.assertRaises(ValueError):
            session.step('prove_leaf; drop table')
        with self.assertRaises(ValueError):
            session.step('split:99:valuation_mod_split')
        session.set_preferences(['finish_primitive'])
        self.assertEqual(session.candidates()[0]['id'], 'finish_primitive')
        with self.assertRaises(ValueError):
            session.set_preferences([123])

    def test_backtrack(self):
        session = PlannerSession(SQ3, {'kind': 'false'}, POS3, time_budget=20)
        session.step()
        session.step()
        steps_before = session.stats()['steps']
        session.backtrack()
        self.assertEqual(session.stats()['steps'], steps_before - 1)
        # 回溯后仍可继续执行并导出通过核验的树
        tree = session.solve(max_steps=60)
        self.assertTrue(tree['fully_proved'])
        ok, fully, _errors = verify_exported_tree(tree)
        self.assertTrue(ok and fully)

    def test_invalid_leaf_mode_rejected(self):
        with self.assertRaises(ValueError):
            PlannerSession(SQ3, {'kind': 'false'}, POS3, leaf_mode='X')


class StrictBudgetTests(unittest.TestCase):
    def test_prove_fact_short_budget_honored(self):
        case = next(c for c in CASES if c['name'] == 'gcd_bound_const3')
        started = time.monotonic()
        result = prove_fact(case['target'], case['givens'], case['domains'],
                            time_budget=0.5, mode='C')
        elapsed = time.monotonic() - started
        self.assertLess(elapsed, 1.5)
        # 多项式欧几里得约化加入后此例可在预算内证得：已证明时证书须可核验，
        # 未证明时须如实报告超时。两种情形下预算约束都必须被遵守。
        if result['status'] == 'proved':
            ntcheck.verify(result['certificate'])
        else:
            self.assertEqual(result['status'], 'unknown')
            self.assertTrue(result['stats']['timed_out'])
        self.assertLessEqual(result['stats']['overrun_s'], 0.5)

    def test_exhausted_budget_does_not_start_euclid(self):
        case = next(c for c in CASES if c['name'] == 'gcd_bound_const3')
        result = prove_fact(case['target'], case['givens'], case['domains'],
                            time_budget=0, mode='C')
        self.assertEqual(result['status'], 'unknown')
        self.assertTrue(result['stats']['timed_out'])
        self.assertEqual(result['stats']['rounds'], 0)

    def test_prove_fact_normal_case_still_proved(self):
        case = next(c for c in CASES if c['name'] == 'gcd_bound_const3')
        result = prove_fact(case['target'], case['givens'], case['domains'],
                            time_budget=20, mode='C')
        self.assertEqual(result['status'], 'proved')
        ntcheck.verify(result['certificate'])

    def test_probe_budget_share_respected(self):
        budget = 8.0
        tree = prove_tree(FLT3, {'kind': 'false'}, POS3, time_budget=budget,
                          leaf_mode='C')
        stats = tree['search_stats']
        self.assertLessEqual(stats['probe_spent_s'],
                             stats['probe_budget_s'] + 0.3)
        self.assertEqual(tree['status'], 'partial')
        ok, fully, _errors = verify_tree(tree)
        self.assertTrue(ok)
        self.assertFalse(fully)


if __name__ == '__main__':
    unittest.main()
