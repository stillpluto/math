"""可变宽度区间分类（interval_induction）的核验与搜索测试。

正例均为手工设计的多项式区间：平方宽度区间、正数下界、变量改名、
多见证交叉项与 ``n*w`` 交叉项，并含等式与严格不等式原子。负例覆盖
过宽区间（右端缺口）、漏起点、非递增、``n`` 二次项端点合法但中间
不合法、错域、非法字段/列表规范、捕获与空前提约束。搜索返回的节点
一律再走独立核验入口复核（测试中直接调用核验器，不采信搜索结论）。
"""
import copy
import json
import time
import unittest
from fractions import Fraction

from descent import qcheck, qinterval_check, qinterval_search, whitelist
from descent.qformula import Exists, ForAll, atom, parse_formula

# n in [w^2, w^2+2w]（严格上界化为 <= w^2+2w），取 w=t、P(t)=t^2。
GOAL_A = 'forall n: exists w: n>=w*w and w*w+2*w+1>n'
NODE_A = {'rule': 'interval_induction', 'index': [0, 1, 2], 'rows': [[0, 1]]}
# 正数域同体：取 w=t+1、P(t)=(t+1)^2，下界 l=1。
NODE_POS = {'rule': 'interval_induction', 'index': [1, 3, 2], 'rows': [[1, 1]]}
# 多见证：u=t, v=t+1, P(t)=t^2+t（原子含 u*v 交叉项、等式与严格不等式）。
GOAL_MULTI = ('forall n: exists u: exists v: n>=u*v and u*v+2*u+2>n '
              'and v=u+1')
NODE_MULTI = {'rule': 'interval_induction', 'index': [0, 2, 2],
              'rows': [[0, 1], [1, 1]]}
# n*w 交叉项：w=t+1, P(t)=t^2+2t，区间 [w^2-1, w^2+2w]。
GOAL_CROSS = ('forall n: exists w: n*w>=w*w*w-w and (w+1)*(w+1)*w>n*w')
NODE_CROSS = {'rule': 'interval_induction', 'index': [0, 3, 2],
              'rows': [[1, 1]]}


def _node(index, rows):
    return {'rule': 'interval_induction', 'index': list(index),
            'rows': [list(r) for r in rows]}


class _Base(unittest.TestCase):
    def assertVerified(self, node, goal_text, domain='natural'):
        goal = parse_formula(goal_text)
        self.assertIs(
            qinterval_check.verify(copy.deepcopy(node), (), (), goal, domain),
            True)
        roundtrip = json.loads(json.dumps(node))
        self.assertIs(
            qinterval_check.verify(roundtrip, (), (), goal, domain), True)

    def assertRejected(self, node, goal, domain='natural', gamma=(),
                       params=()):
        if isinstance(goal, str):
            goal = parse_formula(goal)
        with self.assertRaises(ValueError):
            qinterval_check.verify(copy.deepcopy(node), gamma, params, goal,
                                   domain)

    def assertSearchFound(self, goal_text, domain, expected=None):
        goal = parse_formula(goal_text)
        stats = {}
        node = qinterval_search.search(
            goal, domain, time.monotonic() + 10, stats)
        self.assertIsNotNone(node, stats)
        self.assertTrue(stats['attempted'])
        self.assertEqual(stats['reason'], 'found')
        self.assertGreaterEqual(stats['trials'], 1)
        self.assertIs(
            qinterval_check.verify(node, (), (), goal, domain), True)
        if expected is not None:
            self.assertEqual(node, expected)
        return node


class TestCheckerPositives(_Base):
    def test_square_interval_natural(self):
        self.assertVerified(NODE_A, GOAL_A)

    def test_positive_lower_bound(self):
        self.assertVerified(NODE_POS, GOAL_A, domain='positive')

    def test_renamed_variables(self):
        self.assertVerified(
            NODE_A, 'forall x: exists y: x>=y*y and y*y+2*y+1>x')
        self.assertVerified(
            NODE_A, 'forall q: exists a: a*a<=q and q<a*a+2*a+1')

    def test_multi_witness_cross_and_equality(self):
        self.assertVerified(NODE_MULTI, GOAL_MULTI)

    def test_n_times_witness_cross(self):
        self.assertVerified(NODE_CROSS, GOAL_CROSS)


class TestCheckerNegatives(_Base):
    def test_overwide_interval_right_endpoint_fails(self):
        # P(t)=t^2+2t 太宽：右端点 t^2+4t+3 超出 w=t 的可行上界。
        self.assertRejected(_node([0, 2, 2], [[0, 1]]), GOAL_A)

    def test_missing_start_and_constant(self):
        self.assertRejected(_node([1, 1, 2], [[0, 1]]), GOAL_A)  # P(0)=1
        self.assertRejected(_node([0], [[0, 1]]), GOAL_A)        # P 常数
        self.assertRejected(_node([0, 0, 1], [[0, 1]]), GOAL_A)  # ΔP(0)=0

    def test_wrong_witness(self):
        self.assertRejected(_node([0, 1, 2], [[0]]), GOAL_A)
        self.assertRejected(_node([0, 1, 2], [[1, 1]]), GOAL_A)

    def test_n_quadratic_endpoints_legal_middle_illegal(self):
        # Q=(n-(w^2+w))^2-w^2 在 P(t)=t^2 的两端点取 0，
        # 但区间中点 n=t^2+t 处 Q=-t^2<0；且 Q 含 n^2，必须拒绝。
        goal = parse_formula(
            'forall n: exists w: (n-(w*w+w))*(n-(w*w+w))>=w*w')
        with self.assertRaisesRegex(ValueError, '至多一次'):
            qinterval_check.verify(copy.deepcopy(NODE_A), (), (), goal,
                                   'natural')

    def test_wrong_domain(self):
        self.assertRejected(NODE_POS, GOAL_A, domain='natural')
        self.assertRejected(NODE_A, GOAL_A, domain='positive')
        self.assertRejected(NODE_A, GOAL_A, domain='integer')
        self.assertRejected(NODE_A, GOAL_A, domain='real')

    def test_illegal_fields_and_lists(self):
        bad_nodes = []
        node = copy.deepcopy(NODE_A)
        node['extra'] = 1
        bad_nodes.append(node)
        node = copy.deepcopy(NODE_A)
        del node['rows']
        bad_nodes.append(node)
        node = copy.deepcopy(NODE_A)
        node['rule'] = 'difference_induction'
        bad_nodes.append(node)
        bad_nodes.append(_node([0, True, 2], [[0, 1]]))          # bool
        bad_nodes.append(_node([0, 1.0, 2], [[0, 1]]))           # float
        bad_nodes.append(_node([0, 1, 2, 0], [[0, 1]]))          # 尾零
        bad_nodes.append(_node([0, 1, 2], [[Fraction(0), 1]]))   # Fraction
        bad_nodes.append(_node([0, 1, 2], [[0, 1], [0]]))        # 行数错
        bad_nodes.append({'rule': 'interval_induction',
                          'index': (0, 1, 2), 'rows': [[0, 1]]})  # 非列表
        for node in bad_nodes:
            with self.subTest(node=node):
                self.assertRejected(node, GOAL_A)

    def test_nonempty_gamma_params(self):
        goal = parse_formula(GOAL_A)
        self.assertRejected(
            NODE_A, goal, gamma=(atom({'n': Fraction(1)}, '>='),))
        self.assertRejected(NODE_A, goal, params=('n',))

    def test_capture_and_free_variables(self):
        dup = ForAll('n', Exists('n', atom({'n': Fraction(1)}, '>=')))
        self.assertRejected(NODE_A, dup)
        self.assertRejected(NODE_A, 'forall n: exists w: q>=n')
        self.assertRejected(NODE_A, 'exists w: w>=n')


class TestSearch(_Base):
    def test_find_square_interval(self):
        self.assertSearchFound(GOAL_A, 'natural', NODE_A)

    def test_find_positive(self):
        self.assertSearchFound(GOAL_A, 'positive', NODE_POS)

    def test_find_renamed(self):
        self.assertSearchFound(
            'forall x: exists y: x>=y*y and y*y+2*y+1>x', 'natural', NODE_A)

    def test_find_multi_witness(self):
        self.assertSearchFound(GOAL_MULTI, 'natural', NODE_MULTI)

    def test_find_n_w_cross(self):
        self.assertSearchFound(GOAL_CROSS, 'natural', NODE_CROSS)

    def test_expired_deadline(self):
        stats = {}
        node = qinterval_search.search(
            parse_formula(GOAL_A), 'natural', time.monotonic() - 1, stats)
        self.assertIsNone(node)
        self.assertFalse(stats['attempted'])
        self.assertEqual(stats['reason'], 'deadline')
        self.assertEqual(stats['trials'], 0)

    def test_inapplicable_n_quadratic(self):
        goal = parse_formula(
            'forall n: exists w: (n-(w*w+w))*(n-(w*w+w))>=w*w')
        stats = {}
        node = qinterval_search.search(
            goal, 'natural', time.monotonic() + 10, stats)
        self.assertIsNone(node)
        self.assertFalse(stats['attempted'])
        self.assertTrue(stats['reason'].startswith('inapplicable:'))
        self.assertEqual(stats['trials'], 0)

    def test_inapplicable_wrong_domain(self):
        stats = {}
        node = qinterval_search.search(
            parse_formula(GOAL_A), 'integer', time.monotonic() + 10, stats)
        self.assertIsNone(node)
        self.assertFalse(stats['attempted'])


class TestEvaluate(_Base):
    def test_evaluate_square_interval(self):
        goal = parse_formula(GOAL_A)
        cases = {0: (0, (0,)), 1: (1, (1,)), 3: (1, (1,)),
                 4: (2, (2,)), 8: (2, (2,)), 10: (3, (3,))}
        for nval, expected in cases.items():
            with self.subTest(n=nval):
                self.assertEqual(
                    qinterval_search.evaluate(
                        copy.deepcopy(NODE_A), goal, 'natural', nval),
                    expected)

    def test_evaluate_multi_and_positive(self):
        goal_m = parse_formula(GOAL_MULTI)
        self.assertEqual(
            qinterval_search.evaluate(NODE_MULTI, goal_m, 'natural', 10),
            (2, (2, 3)))
        goal_a = parse_formula(GOAL_A)
        self.assertEqual(
            qinterval_search.evaluate(NODE_POS, goal_a, 'positive', 10),
            (2, (3,)))

    def test_evaluate_rejects(self):
        goal = parse_formula(GOAL_A)
        with self.assertRaises(ValueError):  # 节点未过核验
            qinterval_search.evaluate(
                _node([0, 2, 2], [[0, 1]]), goal, 'natural', 3)
        with self.assertRaises(ValueError):  # 不在正数域
            qinterval_search.evaluate(NODE_POS, goal, 'positive', 0)
        with self.assertRaises(ValueError):  # bool 不是真整数
            qinterval_search.evaluate(NODE_A, goal, 'natural', True)
        with self.assertRaises(ValueError):  # 非整数
            qinterval_search.evaluate(NODE_A, goal, 'natural', 3.5)


class TestQcheckIntegration(_Base):
    """interval_induction 经 qcheck 正常入口与白名单/冻结登记的集成。"""

    def _cert(self, goal_text, node, domain='natural'):
        return {'goal': goal_text, 'given': '', 'domain': domain,
                'proof': {'kind': 'proved', 'tree': copy.deepcopy(node)}}

    def assertQcheckProved(self, goal_text, node, domain='natural'):
        cert = self._cert(goal_text, node, domain)
        self.assertIs(qcheck.verify(goal_text, cert, domain=domain), True)
        cert2 = json.loads(json.dumps(cert))
        self.assertIs(qcheck.verify(goal_text, cert2, domain=domain), True)

    def assertQcheckRejected(self, goal_text, node, domain='natural'):
        cert = self._cert(goal_text, node, domain)
        with self.assertRaises(ValueError):
            qcheck.verify(goal_text, cert, domain=domain)

    def test_whitelist_registered(self):
        self.assertEqual(whitelist.class_of('interval_induction'), 'E2')
        self.assertIn('interval_induction',
                      whitelist.rules_used(
                          {'proof': {'tree': copy.deepcopy(NODE_A)}}))

    def test_qcheck_positive_natural_and_positive(self):
        self.assertQcheckProved(GOAL_A, NODE_A)
        self.assertQcheckProved(GOAL_A, NODE_POS, domain='positive')
        self.assertQcheckProved(GOAL_MULTI, NODE_MULTI)
        self.assertQcheckProved(GOAL_CROSS, NODE_CROSS)

    def test_qcheck_partition_gap_and_forgery_rejected(self):
        # 漏起点：P(0)=1，n=0 无人覆盖。
        self.assertQcheckRejected(GOAL_A, _node([1, 1, 2], [[0, 1]]))
        # 非递增：ΔP(0)=0，区间重叠/停滞。
        self.assertQcheckRejected(GOAL_A, _node([0, 0, 1], [[0, 1]]))
        # 过宽：右端点 t^2+4t+3 超出 w=t 的可行上界。
        self.assertQcheckRejected(GOAL_A, _node([0, 2, 2], [[0, 1]]))
        # 见证篡改与错域。
        self.assertQcheckRejected(GOAL_A, _node([0, 1, 2], [[1, 1]]))
        self.assertQcheckRejected(GOAL_A, NODE_POS, domain='natural')
        self.assertQcheckRejected(GOAL_A, NODE_A, domain='positive')
        # n 二次项：两端点合法但区间中间不合法，必须经 qcheck 拒绝。
        self.assertQcheckRejected(
            'forall n: exists w: (n-(w*w+w))*(n-(w*w+w))>=w*w', NODE_A)


if __name__ == '__main__':
    unittest.main()
