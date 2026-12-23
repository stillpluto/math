"""辅助差分不变量（difference_induction）的独立核验。

正例走 qcheck 正常入口并做 JSON 重放；负例篡改初差分、漏/换分支、
域、类型、规范形、资源边界，并构造只在前几个点成立、高阶才暴露
的轨道，确认核验器不靠有限抽样。证书均为本文件手工构造。
"""
import ast
import copy
import json
import unittest
from fractions import Fraction
from pathlib import Path

from descent import qcheck, qinvariant, whitelist
from descent.qformula import Exists, ForAll, atom, parse_formula


def _cert(goal, node, domain, given=''):
    return {'goal': goal, 'given': given, 'domain': domain,
            'proof': {'kind': 'proved', 'tree': node}}


def _node(k, branches):
    return {'rule': 'difference_induction', 'k': k, 'branches': branches}


def _ge_node():
    # natural, k=1: n=t, x=t  ->  初差分 [0, 1]
    return _node(1, [[[0, 1]]])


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
            qinvariant.verify(copy.deepcopy(node), gamma, params, goal,
                              domain)

    def assertFamilyRejected(self, goal, domain, index, rows):
        with self.assertRaises(ValueError):
            qinvariant.verify_family(copy.deepcopy(goal), domain,
                                     copy.deepcopy(index),
                                     copy.deepcopy(rows))


class TestPositives(_Base):
    def test_ge_natural_and_positive(self):
        self.assertProved('forall n: exists x: x>=n', _ge_node())
        # positive: n=t+1, x=t+1 -> [1, 1]
        self.assertProved('forall n: exists x: x>=n',
                          _node(1, [[[1, 1]]]), 'positive')

    def test_eq_and_strict(self):
        self.assertProved('forall n: exists x: x=n', _ge_node())
        self.assertProved('forall n: exists x: x>n',
                          _node(1, [[[1, 1]]]))  # x=t+1>n=t

    def test_k2_classification(self):
        # r0: n=2t, x=2t;  r1: n=2t+1, x=2t+1
        node = _node(2, [[[0, 2]], [[1, 2]]])
        self.assertProved('forall n: exists x: x>=n', node)
        self.assertProved('forall n: exists x: x=n', node)

    def test_quadratic_binomial_orbit(self):
        # x=t^2 = binom(t,1) + 2*binom(t,2) -> [0, 1, 2]
        self.assertProved('forall n: exists x: x>=n*n',
                          _node(1, [[[0, 1, 2]]]))

    def test_two_witnesses_and_renaming(self):
        node = _node(1, [[[0, 1], [0]]])  # x=t, y=0
        self.assertProved('forall n: exists x: exists y: x+y=n', node)
        self.assertProved(
            'forall m: exists u: exists v: m=u+v and u>=v', node)

    def test_constant_witness_upper_bound(self):
        self.assertProved('forall n: exists x: x<=5',
                          _node(1, [[[0]]]))

    def test_negative_difference_but_shift_provable(self):
        # x=(t-1)^2+1 = t^2-2t+2，二项式系数 [2,-1,2]：S=0 有负系数，
        # 但 t=0 前缀为正且 S=1 后差分全非负，故对一切 t>=0 成立。
        self.assertProved('forall n: exists x: x>=0',
                          _node(1, [[[2, -1, 2]]]))

    def test_max_bit_length_boundary_accepted(self):
        # abs(c).bit_length()==128 恰在边界内
        self.assertProved('forall n: exists x: x>=n',
                          _node(1, [[[0, 1 << 127]]]))

    def test_whitelist_registered(self):
        self.assertEqual(whitelist.class_of('difference_induction'), 'E2')

    def test_direct_verify_returns_true(self):
        goal = parse_formula('forall n: exists x: x>=n')
        self.assertIs(qinvariant.verify(_ge_node(), (), (), goal,
                                        'natural'), True)
        self.assertIs(qinvariant.verify(_ge_node(), [], [], goal,
                                        'natural'), True)


class TestFamilyPositives(_Base):
    def test_quadratic_family(self):
        goal = parse_formula('forall n: exists x: x>=n')
        # P(t)=t^2 严格递增（ΔP=2t+1），x=P(t)
        self.assertIs(qinvariant.verify_family(
            goal, 'natural', [0, 1, 2], [[0, 1, 2]]), True)

    def test_positive_linear_family(self):
        goal = parse_formula('forall n: exists x: x>=n')
        self.assertIs(qinvariant.verify_family(
            goal, 'positive', [1, 1], [[1, 1]]), True)

    def test_two_witness_family(self):
        goal = parse_formula('forall n: exists x: exists y: x=n and y=0')
        self.assertIs(qinvariant.verify_family(
            goal, 'natural', [0, 1], [[0, 1], [0]]), True)


class TestNegatives(_Base):
    def test_tampered_initial_difference(self):
        # x=t+1 不能满足 x=n（等式非恒等）
        self.assertRejected('forall n: exists x: x=n',
                            _node(1, [[[1, 1]]]))
        # 交换 r0/r1 分支：r1 分支上 x=2t < n=2t+1
        self.assertRejected('forall n: exists x: x>=n',
                            _node(2, [[[1, 2]], [[0, 2]]]))

    def test_missing_and_extra_branches(self):
        self.assertRejected('forall n: exists x: x>=n',
                            _node(2, [[[0, 2]]]))
        self.assertRejected('forall n: exists x: x>=n',
                            _node(1, [[[0, 1]], [[1, 1]]]))
        self.assertRejected('forall n: exists x: x>=n',
                            _node(1, []))
        self.assertRejected('forall n: exists x: x>=n',
                            _node(2, [[[0, 2]], [[1, 2]], [[2, 2]]]))

    def test_wrong_domain(self):
        self.assertRejected('forall n: exists x: x>=n', _ge_node(),
                            'integer')
        self.assertRejected('forall n: exists x: x>=n', _ge_node(),
                            'real')
        # 正域下轨道 x=t 在 t=0 时 0 不在域内（须 >=1）
        self.assertRejected('forall n: exists x: x>=n', _ge_node(),
                            'positive')

    def test_pseudo_types(self):
        for bad in (1.0, True, '1', Fraction(1, 1), None):
            node = _node(1, [[[0, bad]]])
            self.assertRejected('forall n: exists x: x>=n', node)
            node = _node(1, [[[bad, 1]]])
            self.assertRejected('forall n: exists x: x>=n', node)
        node = _ge_node()
        node['k'] = True
        self.assertRejected('forall n: exists x: x>=n', node)
        node = _ge_node()
        node['k'] = 1.0
        self.assertRejected('forall n: exists x: x>=n', node)
        # JSON 形状之外：行必须是列表而非元组/扁平整数
        node = _node(1, [[(0, 1)]])
        self.assertRejected('forall n: exists x: x>=n', node)
        node = _node(1, [[0, 1]])
        self.assertRejected('forall n: exists x: x>=n', node)

    def test_canonical_trim_and_length_bounds(self):
        for bad_row in ([], [0, 1, 0], [1, 0], [0, 0],
                        [0, 1, 2, 3, 4, 5, 6, 1]):
            self.assertRejected('forall n: exists x: x>=n',
                                _node(1, [[bad_row]]))
        self.assertRejected('forall n: exists x: x>=n',
                            _node(1, [[[0, 1 << 128]]]))

    def test_node_shape_and_k_bounds(self):
        node = _ge_node()
        node['extra'] = 1
        self.assertRejected('forall n: exists x: x>=n', node)
        node = _ge_node()
        del node['branches']
        self.assertRejected('forall n: exists x: x>=n', node)
        node = _ge_node()
        node['rule'] = 'recursive_witness'
        self.assertRejected('forall n: exists x: x>=n', node)
        for node in (_node(0, []), _node(13, [[[0, 1]]] * 13)):
            self.assertRejected('forall n: exists x: x>=n', node)
        # 分支行数必须等于见证个数 m
        self.assertRejected('forall n: exists x: x>=n',
                            _node(1, [[[0, 1], [0]]]))
        self.assertRejected('forall n: exists x: exists y: x+y=n',
                            _ge_node())

    def test_swapped_goal_and_illegal_assumptions(self):
        self.assertRejected('forall n: exists x: x>=n+1', _ge_node())
        self.assertRejected('forall n: exists x: x>=n', _ge_node(),
                            given='a>=0')
        goal = parse_formula('forall n: exists x: x>=n')
        self.assertDirectRejected(
            _ge_node(), goal,
            gamma=(atom({'n': Fraction(1)}, '>='),))
        self.assertDirectRejected(_ge_node(), goal, params=('n',))
        self.assertDirectRejected(_ge_node(), goal, gamma='x>=0')
        self.assertDirectRejected(_ge_node(), goal, domain='integer')

    def test_illegal_body_shapes_direct(self):
        node = _ge_node()
        for text in ('forall n: exists x: x!=n',
                     'forall n: exists x: x>=n or x=n',
                     'forall n: exists x: gcd(x,n)=x',
                     'exists x: x>=n'):
            self.assertDirectRejected(node, parse_formula(text))
        goal = ForAll('n', Exists('n', atom({'n': Fraction(1)}, '>=')))
        self.assertDirectRejected(node, goal)
        goal = ForAll('n', Exists('x', atom(
            {'x': Fraction(1), 'q': Fraction(1), 'n': Fraction(-1)},
            '>=')))
        self.assertDirectRejected(node, goal)
        goal = ForAll('n', Exists('x', atom(
            {'x': Fraction(1, 2), 'n': Fraction(-1)}, '=')))
        self.assertDirectRejected(node, goal)
        goal = ForAll('n', Exists('x', Exists(
            'x', atom({'x': Fraction(1), 'n': Fraction(-1)}, '>='))))
        self.assertDirectRejected(node, goal)

    def test_high_order_not_hidden_by_prefix(self):
        # x=t+binom(t,3)：t=0,1,2 时与 n=t 相等，t=3 起不等；
        # 等式是系数恒等判定而非有限点比对，必须拒绝。
        self.assertRejected('forall n: exists x: x=n',
                            _node(1, [[[0, 1, 0, 1]]]))
        # x=-binom(t,3)：仅在前几点非负，高阶起变负
        goal = parse_formula('forall n: exists x: x>=0')
        self.assertDirectRejected(_node(1, [[[0, 0, 0, -1]]]), goal)

    def test_degree_resource_bound(self):
        # x=binom(t,6) 时 x^20 代入次数 120 超过本模块上限，拒绝
        self.assertRejected('forall n: exists x: x^20>=0',
                            _node(1, [[[0, 0, 0, 0, 0, 0, 1]]]))


class TestFamilyNegatives(_Base):
    def test_constant_family_rejected(self):
        goal = parse_formula('forall n: exists x: x=n')
        self.assertFamilyRejected(goal, 'natural', [3], [[3]])
        self.assertFamilyRejected(goal, 'natural', [0], [[0]])

    def test_not_strictly_increasing_rejected(self):
        goal = parse_formula('forall n: exists x: x=n')
        # P(t)=t^2-2t+2：ΔP(0)=-1，不严格递增
        self.assertFamilyRejected(goal, 'natural', [2, -1, 2],
                                  [[2, -1, 2]])

    def test_family_domain_rejected(self):
        goal = parse_formula('forall n: exists x: x>=n')
        # positive 域下 P(t)=t 在 t=0 不在域内
        self.assertFamilyRejected(goal, 'positive', [0, 1], [[1, 1]])
        # 见证行域外：positive 下 x=0
        self.assertFamilyRejected(goal, 'positive', [1, 1], [[0]])

    def test_family_atoms_and_row_count_rejected(self):
        goal = parse_formula('forall n: exists x: x=n')
        self.assertFamilyRejected(goal, 'natural', [0, 1], [[0, 2]])
        self.assertFamilyRejected(goal, 'natural', [0, 1], [])
        self.assertFamilyRejected(goal, 'natural', [0, 1],
                                  [[0, 1], [0]])
        goal2 = parse_formula(
            'forall n: exists x: exists y: x=n and y=0')
        # 两行换序：x=0、y=t 不满足原子
        self.assertFamilyRejected(goal2, 'natural', [0, 1],
                                  [[0], [0, 1]])

    def test_family_types_and_bounds_rejected(self):
        goal = parse_formula('forall n: exists x: x>=n')
        self.assertFamilyRejected(goal, 'natural', [0, 1, 0], [[0, 1]])
        self.assertFamilyRejected(goal, 'natural', [0, 1.0], [[0, 1]])
        self.assertFamilyRejected(goal, 'natural', [0, True], [[0, 1]])
        self.assertFamilyRejected(goal, 'natural', [0, 1 << 128],
                                  [[0, 1]])
        self.assertFamilyRejected(goal, 'natural', [0, 1], [[0, 1, 0]])
        self.assertFamilyRejected(goal, 'integer', [0, 1], [[0, 1]])
        bad_goal = parse_formula('exists x: x>=n')
        self.assertFamilyRejected(bad_goal, 'natural', [0, 1], [[0, 1]])


class TestVerifierPurity(_Base):
    def test_no_search_module_imports(self):
        src = (Path(__file__).resolve().parent.parent
               / 'descent' / 'qinvariant.py')
        tree = ast.parse(src.read_text(encoding='utf-8'))
        allowed = {'__future__', 'math', 'collections', 'fractions',
                   'qrecurrence'}
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertIn(alias.name.split('.')[0], allowed)
            elif isinstance(node, ast.ImportFrom):
                self.assertEqual(node.level, 1 if node.module
                                 == 'qrecurrence' else 0)
                self.assertIn(node.module, allowed)


if __name__ == '__main__':
    unittest.main()
