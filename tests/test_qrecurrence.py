"""通用递归见证（recursive_witness）的独立归纳核验。

正例走 qcheck 正常入口并做 JSON 重放；负例篡改基例、漏分支、步矩阵
顺序、域、整数类型、前提与目标，并构造高次非线性反例。矩阵均为测试
文件内手工构造（核验器不查表、不调用搜索器）。
"""
import copy
import json
import unittest
from fractions import Fraction

from descent import qcheck, qrecurrence, whitelist
from descent.qformula import Exists, ForAll, atom, parse_formula


def _cert(goal, node, domain, given=''):
    return {'goal': goal, 'given': given, 'domain': domain,
            'proof': {'kind': 'proved', 'tree': node}}


def _node(mode, k, base, steps):
    return {'rule': 'recursive_witness', 'mode': mode, 'k': k,
            'base': base, 'steps': steps}


def _stride_ge1():
    # x >= n；x' = x+1，n' = n+1
    return _node('stride', 1, [[0]], [[[1, 0, 1]]])


class _Base(unittest.TestCase):
    def assertProved(self, goal, node, domain='natural', given=''):
        cert = _cert(goal, copy.deepcopy(node), domain, given)
        self.assertIs(qcheck.verify(goal, cert, given=given, domain=domain),
                      True)
        cert2 = json.loads(json.dumps(cert))
        self.assertIs(qcheck.verify(goal, cert2, given=given, domain=domain),
                      True)

    def assertRejected(self, goal, node, domain='natural', given=''):
        cert = _cert(goal, copy.deepcopy(node), domain, given)
        with self.assertRaises(ValueError):
            qcheck.verify(goal, cert, given=given, domain=domain)

    def assertDirectRejected(self, node, goal, domain='natural',
                             gamma=(), params=()):
        with self.assertRaises(ValueError):
            qrecurrence.verify(copy.deepcopy(node), gamma, params, goal,
                               domain)


class TestStridePositives(_Base):
    def test_ge_natural_and_positive(self):
        self.assertProved('forall n: exists x: x>=n', _stride_ge1())
        node = _stride_ge1()
        node['base'] = [[1]]
        self.assertProved('forall n: exists x: x>=n', node, 'positive')

    def test_eq(self):
        self.assertProved('forall n: exists x: x=n', _stride_ge1())

    def test_strict(self):
        node = _node('stride', 1, [[1]], [[[1, 0, 1]]])  # x>n, x'=x+1
        self.assertProved('forall n: exists x: x>n', node)
        node = _node('stride', 1, [[2]], [[[1, 0, 1]]])
        self.assertProved('forall n: exists x: x>n', node, 'positive')

    def test_k2_two_bases(self):
        node = _node('stride', 2, [[0], [1]], [[[2, 0, 1]]])  # x'=x+2
        self.assertProved('forall n: exists x: x>=n', node)

    def test_two_witnesses_sum(self):
        node = _node('stride', 1, [[0, 0]],
                     [[[1, 0, 1, 0], [0, 0, 0, 1]]])  # x'=x+1, y'=y
        self.assertProved('forall n: exists x: exists y: x+y=n', node)

    def test_old_upper_bound_retained(self):
        node = _node('stride', 1, [[0]], [[[0, 0, 1]]])  # x'=x
        self.assertProved('forall n: exists x: x<=5', node)

    def test_equality_combination_in_inequality(self):
        # body: x>=0 ∧ y=n；x'=2n-y（= -E + n），y'=y+1
        node = _node('stride', 1, [[0, 0]],
                     [[[0, 2, 0, -1], [1, 0, 0, 1]]])
        self.assertProved('forall n: exists x: exists y: x>=0 and y=n', node)

    def test_renamed_reordered_reversed(self):
        node = _node('stride', 1, [[0, 0]],
                     [[[1, 0, 1, 0], [0, 0, 0, 1]]])
        self.assertProved(
            'forall m: exists u: exists v: m=u+v and u>=v', node)
        self.assertProved('forall nn: exists xx: xx>=nn', _stride_ge1())

    def test_free_variable_wrapped_by_entry(self):
        self.assertProved('exists x: x>=n', _stride_ge1())

    def test_nonlinear_identity_steps(self):
        ident = _node('stride', 1, [[0, 0]],
                      [[[0, 0, 1, 0], [0, 0, 0, 1]]])
        self.assertProved('forall n: exists x: exists y: x*x=y*y', ident)
        self.assertProved('forall n: exists x: exists y: x*x>=y*y', ident)
        pos = copy.deepcopy(ident)
        pos['base'] = [[1, 1]]
        self.assertProved('forall n: exists x: exists y: x*x>=y*y',
                          pos, 'positive')

    def test_whitelist_registered(self):
        self.assertEqual(whitelist.class_of('recursive_witness'), 'E2')


class TestRadixPositives(_Base):
    def test_radix_k2_natural(self):
        # r0: n'=2n, x'=2x; r1: n'=2n+1, x'=2x+1
        node = _node('radix', 2, [[0]], [[[0, 0, 2]], [[1, 0, 2]]])
        self.assertProved('forall n: exists x: x>=n', node)

    def test_radix_k2_positive(self):
        # l=1: r0: n'=2n-1, x'=2x-1; r1: n'=2n, x'=2x
        node = _node('radix', 2, [[1]], [[[-1, 0, 2]], [[0, 0, 2]]])
        self.assertProved('forall n: exists x: x>=n', node, 'positive')

    def test_radix_k3(self):
        steps = [[[r, 0, 3]] for r in range(3)]
        node = _node('radix', 3, [[0]], steps)  # n'=3n+r, x'=3x+r
        self.assertProved('forall n: exists x: x>=n', node)


class TestCandidateValidation(_Base):
    """单纯形/qlinear 只作候选：接受前必须抽点或复算并以原件验证。"""

    def test_lp_point_ok_direct(self):
        f = Fraction
        rows = [[f(1)], [f(-1)]]
        rhs = [f(1), f(0)]
        self.assertTrue(qrecurrence._lp_point_ok([f(1, 2)], rows, rhs))
        self.assertFalse(qrecurrence._lp_point_ok([f(2)], rows, rhs))
        self.assertFalse(qrecurrence._lp_point_ok([f(-1)], rows, rhs))
        self.assertFalse(qrecurrence._lp_point_ok([0.5], rows, rhs))
        self.assertFalse(qrecurrence._lp_point_ok([], rows, rhs))
        self.assertFalse(qrecurrence._lp_point_ok([f(0)], rows, rhs[:1]))

    def test_handcrafted_infeasible_lp(self):
        f = Fraction
        self.assertTrue(qrecurrence._lp_feasible(
            [[f(1)], [f(-1)]], [f(1), f(0)]))
        # x<=0 且 x>=1：手工不可行约束必须拒绝
        self.assertFalse(qrecurrence._lp_feasible(
            [[f(1)], [f(-1)]], [f(0), f(-1)]))
        self.assertFalse(qrecurrence._lp_feasible([[f(1)]], [f(-1)]))
        self.assertTrue(qrecurrence._lp_feasible([[f(0)]], [f(0)]))
        self.assertFalse(qrecurrence._lp_feasible([[f(0)]], [f(-1)]))
        # 两变量：和 <=2 且和 >=1 可行；和 <=0 且和 >=1 不可行
        self.assertTrue(qrecurrence._lp_feasible(
            [[f(1), f(1)], [f(-1), f(-1)]], [f(2), f(-1)]))
        self.assertFalse(qrecurrence._lp_feasible(
            [[f(1), f(1)], [f(-1), f(-1)]], [f(0), f(-1)]))

    def test_prove_nonneg_handcrafted(self):
        f = Fraction
        ineq = [{'x': f(1), 'n': f(-1)}]          # x-n>=0
        self.assertTrue(qrecurrence._prove_nonneg(
            {'x': f(1), 'n': f(-1)}, [], ineq))
        # x-2n>=0 不能由 x-n>=0 加非负余量得到（x=n 处为假）
        self.assertFalse(qrecurrence._prove_nonneg(
            {'x': f(1), 'n': f(-2)}, [], ineq))
        eq = [{'y': f(1), 'n': f(-1)}]            # y=n
        self.assertTrue(qrecurrence._prove_nonneg(
            {'n': f(1), 'y': f(-1)}, eq, []))     # -E + n

    def test_in_span_candidate_not_trusted(self):
        f = Fraction
        basis = [{'x': f(1), 'n': f(-1)}]
        target = {'x': f(2), 'n': f(-2)}
        self.assertTrue(qrecurrence._in_span(target, basis))
        self.assertFalse(qrecurrence._in_span({'x': f(1)}, basis))
        saved = qrecurrence._qlinear_solve
        try:
            # 候选求解器返回全零/None/浮点：复算或类型检查必须拒绝，
            # 即便等式本身成立（见下方恢复后的正例对照）。
            qrecurrence._qlinear_solve = (
                lambda rows, rhs: [f(0)] * len(rows[0]))
            self.assertFalse(qrecurrence._in_span(target, basis))
            self.assertRejected('forall n: exists x: x=n', _stride_ge1())
            qrecurrence._qlinear_solve = lambda rows, rhs: None
            self.assertFalse(qrecurrence._in_span(target, basis))
            qrecurrence._qlinear_solve = lambda rows, rhs: [1.0]
            self.assertFalse(qrecurrence._in_span(basis[0], basis))
        finally:
            qrecurrence._qlinear_solve = saved
        self.assertTrue(qrecurrence._in_span(target, basis))

    def test_infeasible_atomic_and_matrix_counterexamples(self):
        # 原子不等号：x'=x 不能由 x>=n 推出 x>=n+1（旧见证 x=n 已反例）
        node = _node('stride', 1, [[0]], [[[0, 0, 1]]])
        self.assertRejected('forall n: exists x: x>=n', node)
        # 矩阵反例：x'=x+6 在旧见证 x=0 处破坏旧上界 x<=5 的新结论
        node = _node('stride', 1, [[0]], [[[6, 0, 1]]])
        self.assertRejected('forall n: exists x: x<=5', node)


class TestNegatives(_Base):
    def test_tampered_base(self):
        node = _stride_ge1()
        node['base'] = [[1]]  # n=0 时 x=n 不成立
        self.assertRejected('forall n: exists x: x=n', node)

    def test_tampered_base_order_k2(self):
        node = _node('stride', 2, [[1], [0]], [[[2, 0, 1]]])
        self.assertRejected('forall n: exists x: x=n', node)

    def test_missing_branches(self):
        node = _node('stride', 2, [[0]], [[[2, 0, 1]]])
        self.assertRejected('forall n: exists x: x>=n', node)
        node = _node('stride', 1, [[0]], [])
        self.assertRejected('forall n: exists x: x>=n', node)
        node = _node('stride', 1, [[0]], [[[1, 0, 1]], [[1, 0, 1]]])
        self.assertRejected('forall n: exists x: x>=n', node)
        node = _node('radix', 2, [[0]], [[[0, 0, 2]]])  # 缺 r=1 步
        self.assertRejected('forall n: exists x: x>=n', node)
        node = _node('radix', 2, [], [[[0, 0, 2]], [[1, 0, 2]]])
        self.assertRejected('forall n: exists x: x>=n', node)

    def test_radix_step_order_and_self_loop(self):
        # 交换 r0/r1 矩阵：r0 自环步不成立
        node = _node('radix', 2, [[0]], [[[1, 0, 2]], [[0, 0, 2]]])
        self.assertRejected('forall n: exists x: x>=n', node)

    def test_decreasing_matrix_rejected(self):
        node = _node('stride', 1, [[0]], [[[-1, 0, 1]]])  # x'=x-1
        self.assertRejected('forall n: exists x: x>=n', node)

    def test_tampered_matrix_entry(self):
        node = _node('stride', 1, [[0, 0]],
                     [[[1, 0, 1, 0], [1, 0, 0, 1]]])  # y'=y+1 破坏和等式
        self.assertRejected('forall n: exists x: exists y: x+y=n', node)

    def test_negative_domain_and_witness(self):
        self.assertRejected('forall n: exists x: x>=n', _stride_ge1(),
                            'integer')
        self.assertRejected('forall n: exists x: x>=n', _stride_ge1(),
                            'real')
        node = _stride_ge1()
        node['base'] = [[0]]  # 正域基例见证 0 不在域内
        self.assertRejected('forall n: exists x: x>=n', node, 'positive')
        node = _stride_ge1()
        node['base'] = [[-1]]
        self.assertRejected('forall n: exists x: x>=n', node)

    def test_pseudo_float_and_bool_and_text(self):
        for bad in (1.0, True, '1', Fraction(1, 1)):
            node = _stride_ge1()
            node['steps'] = [[[bad, 0, 1]]]
            self.assertRejected('forall n: exists x: x>=n', node)
            node = _stride_ge1()
            node['k'] = bad if not isinstance(bad, float) else 1.0
            self.assertRejected('forall n: exists x: x>=n', node)
            node = _stride_ge1()
            node['base'] = [[bad]]
            self.assertRejected('forall n: exists x: x>=n', node)

    def test_shape_and_bounds(self):
        node = _stride_ge1()
        node['extra'] = 1
        self.assertRejected('forall n: exists x: x>=n', node)
        node = _stride_ge1()
        del node['mode']
        self.assertRejected('forall n: exists x: x>=n', node)
        for node in (_node('stride', 0, [], [[[1, 0, 1]]]),
                     _node('stride', 13, [[0]] * 13, [[[1, 0, 1]]]),
                     _node('radix', 1, [[0]], [[[1, 0, 1]]]),
                     _node('radix', 9, [[0]], [[[1, 0, 1]]] * 9),
                     _node('other', 1, [[0]], [[[1, 0, 1]]])):
            self.assertRejected('forall n: exists x: x>=n', node)
        node = _node('stride', 1, [[0]], [[[1, 0]]])  # 行长错误
        self.assertRejected('forall n: exists x: x>=n', node)
        node = _node('stride', 1, [[0]], [[1, 0, 1]])  # 缺矩阵层
        self.assertRejected('forall n: exists x: x>=n', node)
        node = _stride_ge1()
        node['steps'] = [[[2 ** 200, 0, 1]]]  # 资源边界
        self.assertRejected('forall n: exists x: x>=n', node)

    def test_swapped_goal(self):
        self.assertRejected('forall n: exists x: x>=n+1', _stride_ge1())
        self.assertRejected('forall n: exists x: x=2*n', _stride_ge1())

    def test_illegal_assumptions(self):
        self.assertRejected('forall n: exists x: x>=n', _stride_ge1(),
                            given='a>=0')
        goal = parse_formula('forall n: exists x: x>=n')
        self.assertDirectRejected(_stride_ge1(), goal,
                                  gamma=(atom({'n': Fraction(1)}, '>='),
                                         ))
        self.assertDirectRejected(_stride_ge1(), goal, params=('n',))
        self.assertDirectRejected(_stride_ge1(), goal, gamma=(), params=(),
                                  domain='integer')

    def test_illegal_body_shapes_direct(self):
        node = _stride_ge1()
        for text in ('forall n: exists x: x!=n',
                     'forall n: exists x: x>=n or x=n',
                     'forall n: exists x: gcd(x,n)=x',
                     'exists x: x>=n'):
            self.assertDirectRejected(node, parse_formula(text))
        # 重复绑定 / 捕获
        goal = ForAll('n', Exists('n', atom({'n': Fraction(1)}, '>=')))
        self.assertDirectRejected(node, goal)
        # 作用域外自由变量
        goal = ForAll('n', Exists('x', atom(
            {'x': Fraction(1), 'q': Fraction(1), 'n': Fraction(-1)}, '>=')))
        self.assertDirectRejected(node, goal)
        # 分数系数原子
        goal = ForAll('n', Exists('x', atom(
            {'x': Fraction(1, 2), 'n': Fraction(-1)}, '=')))
        self.assertDirectRejected(node, goal)

    def test_nonlinear_counterexamples(self):
        # x^2=n^2 下 x'=x+n：旧 (n,x)=(1,1) 满足假设，新等式不成立
        node = _node('stride', 1, [[0]], [[[0, 1, 1]]])
        self.assertRejected('forall n: exists x: x*x=n*n', node)
        # x^2>=n^2 下 x'=x：n'=n+1 时新不等式在 x=n 处失败
        node = _node('stride', 1, [[0]], [[[0, 0, 1]]])
        self.assertRejected('forall n: exists x: x*x>=n*n', node)
        # 高次单项式不得靠有限样本放行
        node = _node('stride', 1, [[0]], [[[0, 0, 1]]])
        self.assertRejected('forall n: exists x: x^3>=n^3', node)


if __name__ == '__main__':
    unittest.main()
