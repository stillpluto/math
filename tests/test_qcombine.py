"""descent.qcombine.prove_atom 局部组合器独立测试。"""
from __future__ import annotations

import copy
import json
import unittest

# ---- descent.qcombine.prove_atom（局部组合器）独立测试 ----（局部组合器）独立测试 ----
import time as _time

from descent.qcheck import _Verifier
from descent.qcombine import prove_atom as _prove_atom
from descent.qformula import Atom, ForAll, atom as _qf_atom, mono as _mono
from descent.qformula import parse_formula as _pf
from descent.qformula import parse_given as _pg
from descent.qformula import prepare as _prepare


class _TickBudget(Exception):
    pass


def _atom_ctx(goal_text, given_texts, domain='integer'):
    goal_f = _pf(goal_text)
    given_fs = _pg('\n'.join(given_texts))
    gamma, wrapped, params, _ = _prepare(goal_f, given_fs)
    goal = wrapped
    while isinstance(goal, ForAll):
        goal = goal.body
    assert isinstance(goal, Atom)
    return gamma, params, goal


def _call(goal_text, given_texts, domain='integer', compose=True, tick=None):
    gamma, params, goal = _atom_ctx(goal_text, given_texts, domain)
    node, info = _prove_atom(
        gamma, params, goal, domain,
        deadline=_time.monotonic() + 5, descent_rules=None,
        tick=tick if tick is not None else (lambda: None), compose=compose)
    return node, info, gamma, params, goal


def _count_cuts(node):
    if isinstance(node, dict):
        return (1 if node.get('rule') == 'cut' else 0) + \
            sum(_count_cuts(v) for v in node.values())
    if isinstance(node, list):
        return sum(_count_cuts(v) for v in node)
    return 0


class TestQCombineProveAtom(unittest.TestCase):
    def _ok(self, goal_text, given_texts, domain='integer', compose=True):
        node, info, gamma, params, goal = _call(
            goal_text, given_texts, domain, compose=compose)
        self.assertIsNotNone(node, info)
        _Verifier(domain, None, qrep=False).verify_node(
            node, gamma, params, goal)  # 失败抛 ValueError
        json.dumps(info)  # info 须为可序列化对象
        for key in ('reason', 'proposed', 'checked', 'used', 'direct', 'cost'):
            self.assertIn(key, info)
        return node, info

    def test_direct_base_chain_and_shadowing_of_control(self):
        node, info = self._ok('a>=d', ['a>=b', 'b>=c', 'c>=d'])
        self.assertTrue(info['direct'])
        node2, info2, *_ = _call('a>=d', ['a>=b', 'b>=c', 'c>=d'],
                                 compose=False)
        self.assertIsNotNone(node2)
        self.assertEqual(info2['reason'], 'direct_base_combination')

    def test_product_direct_and_fair_control(self):
        node, info = self._ok('a*c>=b*c', ['a>=b', 'c>=0'])
        self.assertEqual(info['reason'], 'direct_product_sign')
        self.assertTrue(info['direct'])
        self.assertEqual(_count_cuts(node), 0)  # 直证不冒充 cut 发现
        node2, info2, *_ = _call('a*c>=b*c', ['a>=b', 'c>=0'],
                                 compose=False)
        self.assertIsNotNone(node2)
        self.assertEqual(info2['reason'], info['reason'])
        self.assertTrue(info2['direct'])
        #False 臂生成数相同，但 proposed 只计直证/平方（未用 cut 不计入）。
        self.assertEqual(info2['cost']['candidates_generated'],
                         info['cost']['candidates_generated'])
        self.assertEqual(info2['cost']['candidates'], 0)
        self.assertEqual(info2['proposed'],
                         info2['cost']['direct_candidates']
                         + info2['cost']['squares'])

    def test_joint_eq_multiple(self):
        node, info = self._ok('x*x+y*y=26', ['x+y=6', 'x*y=5'], domain='real')
        self.assertFalse(info['direct'])
        sources = [u['source'] for u in info['used']]
        self.assertIn('eq_multiple', sources)
        self.assertEqual(_count_cuts(node),
                         sum(1 for u in info['used']
                             if u['source'] in ('product_sign', 'eq_multiple',
                                                'forall_instance')))

    def test_joint_eq_multiple_reversed_premises(self):
        node, info = self._ok('x*x+y*y=26', ['6=x+y', '5=x*y'], domain='real')
        self.assertIsNotNone(node)

    def test_joint_product_and_triple(self):
        node, info = self._ok('a*a>=b*b', ['a>=b', 'b>=0'])
        self.assertFalse(info['direct'])
        node2, info2 = self._ok('a*b*c>=4', ['a>=2', 'b>=a', 'c>=1'])
        self.assertFalse(info2['direct'])

    def test_positive_scale_rename_and_irrelevant(self):
        node, info = self._ok('(2)*(p*q)>=(2)*(r*q)',
                              ['p>=r', 'q>=0', 'w>=0'])
        self.assertIsNotNone(node)
        node2, info2, *_ = _call('(2)*(p*q)>=(2)*(r*q)',
                                 ['p>=r', 'q>=0', 'w>=0'], compose=False)
        self.assertIsNotNone(node2)  # 正比例直证两臂同解
        self.assertEqual(info2['reason'], info['reason'])
        self.assertTrue(info2['direct'])

    def test_strict_product_and_non_strict_rejection(self):
        node, info = self._ok('a*c>b*c', ['a>b', 'c>0'])
        self.assertIsNotNone(node)
        node2, info2, *_ = _call('a>1', ['a>=1'])
        self.assertIsNone(node2)
        self.assertIn(info2['reason'],
                      ('strictness_unmet', 'joint_no_solution',
                       'no_direct_or_square_combination', 'no_candidates'))

    def test_sign_error_and_unsupported(self):
        node, info, *_ = _call('a>=b', ['a<=b'])
        self.assertIsNone(node)
        gamma, params, _goal = _atom_ctx('a>=b', ['a>=b'])
        bad_goal = _qf_atom(_mono('a'), '!=')
        node2, info2 = _prove_atom(gamma, params, bad_goal, 'integer',
                                   deadline=_time.monotonic() + 5,
                                   descent_rules=None, tick=lambda: None)
        self.assertIsNone(node2)
        self.assertEqual(info2['reason'], 'unsupported_goal')

    def test_scope_tamper_and_domain(self):
        gamma, params, goal = _atom_ctx('a>=b', ['a>=b'])
        node, info = _prove_atom(gamma, ('a',), goal, 'integer',
                                 deadline=_time.monotonic() + 5,
                                 descent_rules=None, tick=lambda: None)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'goal_out_of_scope_or_too_large')
        good, _info, g2, p2, goal2 = _call('a*c>=b*c', ['a>=b', 'c>=0'])
        tampered = copy.deepcopy(good)
        # 篡改内层 atom 组合系数（直证 cut 的 then 或最终证据）须被 _Verifier 拒绝。
        def _tamper(n):
            if isinstance(n, dict):
                if n.get('rule') == 'product_order':
                    n['y_sign']['evidence']['offset'] = '-1'
                    return True
                if n.get('rule') == 'atom' and \
                        n.get('evidence', {}).get('method') == 'combination':
                    terms = n['evidence']['terms']
                    if terms:
                        terms[0]['coeff'] = '-999'
                        return True
                return any(_tamper(v) for v in n.values())
            if isinstance(n, list):
                return any(_tamper(v) for v in n)
            return False
        self.assertTrue(_tamper(tampered))
        with self.assertRaises(ValueError):
            _Verifier('integer', None, qrep=False).verify_node(
                tampered, g2, p2, goal2)

    def test_forall_instance_direct(self):
        node, info = self._ok('x>=0', ['forall y: y>=0', 'x=y'],
                              domain='real')
        self.assertEqual(info['reason'], 'direct_forall_instance')

    def test_tick_budget_propagates_and_counts(self):
        calls = [0]

        def tick():
            calls[0] += 1
            if calls[0] >= 2:
                raise _TickBudget('shared budget')

        gamma, params, goal = _atom_ctx('x*x+y*y=26', ['x+y=6', 'x*y=5'],
                                        domain='real')
        with self.assertRaises(_TickBudget):
            _prove_atom(gamma, params, goal, 'real',
                        deadline=_time.monotonic() + 5, descent_rules=None,
                        tick=tick)
        self.assertGreaterEqual(calls[0], 2)
        # 正常计数 tick：联合路径至少数次调用。
        calls2 = [0]
        node, info = _prove_atom(
            gamma, params, goal, 'real', deadline=_time.monotonic() + 5,
            descent_rules=None, tick=lambda: calls2.__setitem__(0, calls2[0] + 1))
        self.assertIsNotNone(node)
        self.assertGreaterEqual(calls2[0], 3)
        self.assertGreaterEqual(info['checked'], 1)

    def test_expired_deadline_returns_none(self):
        gamma, params, goal = _atom_ctx('a*c>=b*c', ['a>=b', 'c>=0'])
        node, info = _prove_atom(gamma, params, goal, 'integer',
                                 deadline=_time.monotonic() - 1,
                                 descent_rules=None, tick=lambda: None)
        self.assertIsNone(node)

    def test_direct_arms_eq_and_forall_same_solution(self):
        # 等式倍式直证两臂同解（compose=False 不得关掉直证）。
        node, info = self._ok('a*c-b*c=0', ['a=b', 'c>=0'])
        self.assertEqual(info['reason'], 'direct_eq_multiple')
        self.assertTrue(info['direct'])
        self.assertEqual(node['rule'], 'eq_combination')
        node2, info2, *_ = _call('a*c-b*c=0', ['a=b', 'c>=0'],
                                 compose=False)
        self.assertIsNotNone(node2)
        self.assertEqual(info2['reason'], info['reason'])
        self.assertTrue(info2['direct'])
        # 全称实例直证两臂同解，且实例全等时无 cut。
        node3, info3 = self._ok('x>=0', ['forall y: y>=0', 'x=y'],
                                domain='real')
        node4, info4, *_ = _call('x>=0', ['forall y: y>=0', 'x=y'],
                                 domain='real', compose=False)
        self.assertIsNotNone(node4)
        self.assertEqual(info4['reason'], info3['reason'])
        self.assertEqual(_count_cuts(node3), 0)

    def test_joint_necessary_fact_ablation_fails(self):
        # 必需中间事实被消融时两臂之一（False）必须失败，True 经 cut 成功。
        for goal_text, givens, domain in (
                ('x*x+y*y=26', ['x+y=6', 'x*y=5'], 'real'),
                ('a*a>=b*b', ['a>=b', 'b>=0'], 'integer')):
            with self.subTest(goal=goal_text):
                node, info, *_ = _call(goal_text, givens, domain,
                                       compose=False)
                self.assertIsNone(node)
                self.assertEqual(info['reason'],
                                 'no_direct_or_square_combination')
                node2, info2 = self._ok(goal_text, givens, domain=domain)
                self.assertFalse(info2['direct'])
                self.assertGreater(_count_cuts(node2), 0)

    def test_square_direct_both_arms(self):
        goal = _qf_atom(_pf('(x+2*y)^2>=8*x*y').p, '>=')
        for compose in (True, False):
            with self.subTest(compose=compose):
                node, info = _prove_atom(
                    (), ('x', 'y'), goal, 'real',
                    deadline=_time.monotonic() + 5, descent_rules=None,
                    tick=lambda: None, compose=compose)
                self.assertIsNotNone(node, info)
                self.assertEqual(info['reason'], 'direct_square_combination')
                self.assertTrue(info['direct'])
                self.assertEqual([u['source'] for u in info['used']],
                                 ['square'])
                _Verifier('real', None, qrep=False).verify_node(
                    node, (), ('x', 'y'), goal)

    def test_square_and_product_joint_same_select_and_cost(self):
        goal_text = 'x*x-2*x*y+y*y+x*c-y*c>=0'
        givens = ['x>=y', 'c>=0']
        node, info = self._ok(goal_text, givens, domain='real')
        self.assertFalse(info['direct'])
        sources = [u['source'] for u in info['used']]
        self.assertIn('square', sources)
        self.assertIn('product_sign', sources)
        # 多次 solve 的 pivot 统计须累计而非只剩最后一轮。
        self.assertEqual(info['cost']['solves'], 3)
        self.assertEqual(len(info['cost']['solve_reasons']), 3)
        self.assertGreaterEqual(info['cost']['pivots_total'], 0)
        node2, info2, *_ = _call(goal_text, givens, domain='real',
                                 compose=False)
        self.assertIsNone(node2)

    def test_generate_implementation_exception_propagates(self):
        import descent.qcombine as _qc
        original = _qc._generate_candidates

        def _boom(*_a, **_k):
            raise RuntimeError('generate boom')

        gamma, params, goal = _atom_ctx('a*c>=b*c', ['a>=b', 'c>=0'])
        _qc._generate_candidates = _boom
        try:
            with self.assertRaises(RuntimeError):
                _prove_atom(gamma, params, goal, 'integer',
                            deadline=_time.monotonic() + 5,
                            descent_rules=None, tick=lambda: None)
        finally:
            _qc._generate_candidates = original

    def test_strict_marker_order_scale_and_joint(self):
        # 同规范多项式顺序颠倒不影响严格直证（标记行而非列序依赖）。
        for givens in (['a>=0', 'a>0', 'b>=0'], ['a>0', 'a>=0', 'b>=0']):
            with self.subTest(givens=givens):
                node, info = self._ok('a+b>0', givens)
                self.assertTrue(info['direct'])
        node2, info2, *_ = _call('a+b>0', ['a>=0', 'a>0', 'b>=0'],
                                 compose=False)
        self.assertIsNotNone(node2)
        # 仅非严格来源不能制造严格性。
        node3, _info3, *_ = _call('a+b>0', ['a>=0', 'b>=0'])
        self.assertIsNone(node3)
        # 尺度放大：目标系数整体放大仍可由标记行缩放闭合。
        node4, info4 = self._ok('1000*a+1000*b>0', ['a>0', 'b>=0'])
        self.assertTrue(info4['direct'])
        # 真正需要多列联合的严格例：基列不足，乘积新事实参与后严格闭合。
        node5, info5 = self._ok('a+b+a*b>0', ['a>=0', 'b>0', 'c>=0'],
                                domain='real')
        self.assertFalse(info5['direct'])
        self.assertIn('product_sign',
                      [u['source'] for u in info5['used']])
        node6, _info6, *_ = _call('a+b+a*b>0', ['a>=0', 'b>0', 'c>=0'],
                                  domain='real', compose=False)
        self.assertIsNone(node6)

    def test_generation_toolarge_still_square_direct(self):
        import descent.qcombine as _qc
        from descent.statement import TooLarge as _TooLarge
        original = _qc._generate_candidates

        def _boom(*_a, **_k):
            raise _TooLarge('generate too large')

        goal = _qf_atom(_pf('x*x-2*x*y+y*y>=0').p, '>=')
        _qc._generate_candidates = _boom
        try:
            for compose in (True, False):
                with self.subTest(compose=compose):
                    node, info = _prove_atom(
                        (), ('x', 'y'), goal, 'real',
                        deadline=_time.monotonic() + 5, descent_rules=None,
                        tick=lambda: None, compose=compose)
                    self.assertIsNotNone(node, info)
                    self.assertEqual(info['reason'],
                                     'direct_square_combination')
                    self.assertEqual(info['cost']['generation_failed'],
                                     'TooLarge')
                    self.assertEqual(info['cost']['candidates_generated'], 0)
        finally:
            _qc._generate_candidates = original

    def test_proposed_stats_distinguish_generated_vs_considered(self):
        node, info = self._ok('x*x+y*y=26', ['x+y=6', 'x*y=5'],
                              domain='real')
        node2, info2, *_ = _call('x*x+y*y=26', ['x+y=6', 'x*y=5'],
                                 domain='real', compose=False)
        self.assertIsNone(node2)
        self.assertEqual(info2['cost']['candidates_generated'],
                         info['cost']['candidates_generated'])
        self.assertGreater(info2['cost']['candidates_generated'], 0)
        self.assertEqual(info2['cost']['candidates'], 0)
        self.assertEqual(info2['proposed'], 0)
        self.assertEqual(info['cost']['candidates'],
                         info['cost']['candidates_generated'])

    def test_multi_square_allocation_and_single(self):
        # 含负交叉的多项平方体在配额内可达（不被二项记录占满）。
        goal = _qf_atom(
            _pf('a*a+4*b*b+9*c*c+4*a*b-6*a*c-12*b*c>=0').p, '>=')
        for compose in (True, False):
            with self.subTest(compose=compose):
                node, info = _prove_atom(
                    (), ('a', 'b', 'c'), goal, 'real',
                    deadline=_time.monotonic() + 5, descent_rules=None,
                    tick=lambda: None, compose=compose)
                self.assertIsNotNone(node, info)
                self.assertEqual(info['reason'], 'direct_square_combination')
                self.assertTrue(
                    any("'c': '-3'" in u.get('reason', '')
                        for u in info['used']))
        goal2 = _qf_atom(_pf('a*a+b*b>=0').p, '>=')
        node2, info2 = _prove_atom(
            (), ('a', 'b'), goal2, 'real',
            deadline=_time.monotonic() + 5, descent_rules=None,
            tick=lambda: None, compose=False)
        self.assertIsNotNone(node2, info2)
        self.assertEqual(info2['reason'], 'direct_square_combination')

    def test_injected_bad_candidate_conservatively_rejected(self):
        # 边界：被联合选中的候选逐项核验失败即整体拒绝，不做排除重试
        # （注入/伪造候选不冒充真实触发，见报告边界说明）。
        import descent.qcombine as _qc
        original = _qc._generate_candidates

        def _corrupt(*args, **kwargs):
            cands, directs, info = original(*args, **kwargs)
            out = []
            for cand in cands:
                cand = dict(cand)
                if cand['source'] == 'product_sign':
                    cand['proof'] = {'rule': 'bogus_injected'}
                out.append(cand)
            return out, directs, info

        gamma, params, goal = _atom_ctx(
            'x*x-2*x*y+y*y+x*c-y*c>=0', ['x>=y', 'c>=0'])
        _qc._generate_candidates = _corrupt
        try:
            node, info = _prove_atom(
                gamma, params, goal, 'real',
                deadline=_time.monotonic() + 5, descent_rules=None,
                tick=lambda: None, compose=True)
        finally:
            _qc._generate_candidates = original
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'candidate_verify_failed')


if __name__ == "__main__":
    unittest.main()
