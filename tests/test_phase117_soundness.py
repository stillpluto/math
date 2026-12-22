"""第十一阶段 11.7：两组通用健全性回归。

组一（statement/搜索/反例回放）：
- 通分分母非负性中的仿射登记须严格仿射结构：x^2+x>=0 不是仿射，
  不得登记 x 非负（x=-2 时 1/x>=0 被误证）；
- 原始定义域保留：约分、嵌套分式与前提中分式的分母非零条件随
  命题保存，x/x>0 在自然数域 x=0 处母式无定义，不得误否，
  反例回放同样拒收定义域外点。

组二（proofcheck 规则重放）：
- residue_divide 绑定原题除数，实际案例须完整无重复；
- case_split 按 (split, pattern) 统一重建新变量域且逐字相同：
  sign_int 的 pos 支覆盖 0 必须 nnint、sign_real 两支必须 nn、
  integer x=2t+r 的商 t 必须允许负数（int）；
- eliminate 唯一判据：某原始等式恒等为非零常数倍的 (var-expr)，
  禁止由 x^2=1、x^2-3x+2=0 之类多根等式任取单根；
- order_cases 间隙变量在整个作用域新鲜且两两不同；
- 乘子（空变量/指数）、circuit 因子 m 非负、wamgm 权重数、
  引理类型（11.7 replay 独立变异类）：见 test_phase117_replay.py。

每类含邻近负例与合法正例；正例取搜索自产证书与手工合法证书双路。
"""
import unittest
from random import Random
from fractions import Fraction
from itertools import permutations

from descent.proofcheck import encode_poly, verify, InvalidProof
from descent.statement import add, mono, parse_problem
from descent.unified import prove_unified


def _cert(goal, given, domain, proof):
    problem = parse_problem(goal, given, domain)
    return {'goal': problem.goal.source, 'given': problem.header()['given'],
            'domain': domain, 'proof': proof}


def _counter_cert(goal, given, domain, values):
    return _cert(goal, given, domain,
                 {'rule': 'counterexample', 'values': values})


COEFF = {'rule': 'coeff', 'multiplier': None}
IDENTITY = {'rule': 'identity'}


def _sos(squares):
    return {'rule': 'sos', 'multiplier': None,
            'squares': [{'weight': '1', 'poly': encode_poly(s)} for s in squares]}


def _mod_subst(new_var, residue, modulus):
    return add({new_var: Fraction(modulus)}, {'': Fraction(residue)})


class DenominatorSignTests(unittest.TestCase):
    def test_quadratic_premise_is_not_affine_in_x(self):
        # x=-2 满足 x^2+x>=0 且 1/x<0：不得证、不得放行通分证书
        result = prove_unified('1/x>=0', 'x^2+x>=0', 'real', 5)
        self.assertNotEqual(result['status'], 'proved')
        forged = {'goal': '1/x>=0', 'given': ['x^2+x>=0'], 'domain': 'real',
                  'proof': dict(COEFF)}
        with self.assertRaises(InvalidProof):
            verify('1/x>=0', forged, 'x^2+x>=0', 'real')

    def test_affine_thresholds(self):
        # x+1>=0 只给出 x>=-1，不得登记非负
        result = prove_unified('1/x>=0', 'x+1>=0', 'real', 5)
        self.assertNotEqual(result['status'], 'proved')
        # 2x-1>=0 是严格仿射且常数项<=0，可登记 x 非负（正例）
        ok = prove_unified('1/x>=0', '2*x-1>=0', 'real', 10)
        self.assertEqual(ok['status'], 'proved')
        # 分母恒正的控制正例
        ok2 = prove_unified('1/(x^2+1)>=0', '', 'real', 10)
        self.assertEqual(ok2['status'], 'proved')


class DefinednessTests(unittest.TestCase):
    def test_cancelling_fraction_natural(self):
        # x/x 约分后为 1>0 的形式，但原始定义域要求 x!=0；
        # 自然数域上 x=0 不是反例。严格不等式目标保持原语义
        # （搜索不扩展严格推理，记 UNKNOWN 而非误否），非严格版可证。
        result = prove_unified('x/x>0', '', 'natural', 10)
        self.assertIn(result['status'], ('unknown', 'proved'))
        ok = prove_unified('x/x>=1', '', 'natural', 10)
        self.assertEqual(ok['status'], 'proved')

    def test_counterexample_at_undefined_point_rejected(self):
        cert = _counter_cert('x/x>0', '', 'natural', {'x': '0'})
        with self.assertRaises(InvalidProof):
            verify('x/x>0', cert, '', 'natural')

    def test_legitimate_counterexamples_still_accepted(self):
        # 无分式的普通反例不受影响
        verify('x>0', _counter_cert('x>0', '', 'natural', {'x': '0'}),
               '', 'natural')
        # 定义域内、推翻通分结论的真反例仍被接受
        verify('(x^2)/x>=2',
               _counter_cert('(x^2)/x>=2', '', 'natural', {'x': '1'}),
               '', 'natural')

    def test_nested_and_cancelled_fractions_search(self):
        # 嵌套/约分分式的定义域随式保留；非严格版在定义域上可证，
        # 严格版不误否（UNKNOWN 原语义）
        for goal in ('1/(1/x)>=1', '(x^2)/x>=1'):
            result = prove_unified(goal, '', 'natural', 10)
            self.assertEqual(result['status'], 'proved', goal)
        strict = prove_unified('1/(1/x)>0', '', 'natural', 10)
        self.assertNotEqual(strict['status'], 'disproved')

    def test_nested_denominators_on_rationals(self):
        # 外层倒数要求 v != 0，内层的极点 b 也不能因通分消失。
        rng = Random(1172026)
        for v in 'pQz':
            for _ in range(20):
                _, b = sorted(rng.sample(range(1, 20), 2))
                problem = parse_problem(f'1/({v}^2/({v}-{b})^2)>=0')
                sample = Fraction(rng.randint(-40, 40), rng.randint(1, 15))
                for x in (Fraction(0), Fraction(b), sample):
                    with self.subTest(v=v, b=b, x=x):
                        self.assertEqual(problem.defined({v: x}), x not in (0, b))

    def test_fraction_in_premise_domain(self):
        # 前提 x/x>=1 在 x=0 无定义，x=0 不得作为反例
        result = prove_unified('x>=1', 'x/x>=1', 'natural', 10)
        self.assertEqual(result['status'], 'proved')
        cert = _counter_cert('x>0', 'x/x>=1', 'natural', {'x': '0'})
        with self.assertRaises(InvalidProof):
            verify('x>0', cert, 'x/x>=1', 'natural')


class ResidueDivideTests(unittest.TestCase):
    def _node(self, node_modulus, declared, case_residues):
        cases = [{'residue': r, 'new_var': 't',
                  'subst': encode_poly(_mod_subst('t', r, node_modulus)),
                  'child': dict(IDENTITY)} for r in case_residues]
        return {'rule': 'residue_divide', 'modulus': node_modulus, 'var': 'x',
                'residues': declared, 'cases': cases}

    def test_positive_complete(self):
        cert = _cert('2|x^2+x', '', 'integer', self._node(2, [0, 1], [0, 1]))
        verify('2|x^2+x', cert, '', 'integer')
        result = prove_unified('2|x^2+x', '', 'integer', 10)
        self.assertEqual(result['status'], 'proved')
        # residue_divide 搜索侧覆盖正整数域变量（11.7 验收补充）
        pos = prove_unified('2|p^2+p', '', 'positive', 10)
        self.assertEqual(pos['status'], 'proved')

    def test_smaller_modulus_not_bound_to_goal_rejected(self):
        # x=3 时 x^2-x=6 不被 4 整除；按模数 2 的剩余类验证系数全偶，
        # 却推不出原题 4| 的结论——节点模数必须绑定原题除数
        cert = _cert('4|x^2-x', '', 'integer', self._node(2, [0, 1], [0, 1]))
        with self.assertRaises(InvalidProof):
            verify('4|x^2-x', cert, '', 'integer')

    def test_incomplete_or_duplicate_cases_rejected(self):
        for declared, residues in (([0, 1], [0]), ([0, 1], [0, 0]),
                                   ([0], [0, 1]), ([0, 0, 1], [0, 1])):
            cert = _cert('2|x^2+x', '', 'integer',
                         self._node(2, declared, residues))
            with self.assertRaises(InvalidProof, msg=(declared, residues)):
                verify('2|x^2+x', cert, '', 'integer')


class CaseSplitDomainTests(unittest.TestCase):
    def _mod_cases(self, declared_t, omit_domains=False):
        children = [_sos([{'t': 2}]), _sos([{'t': 2, '': 1}])]
        cases = []
        for r in (0, 1):
            case = {'pattern': 'mod', 'new_var': 't', 'residue': r,
                    'modulus': 2, 'subst': encode_poly(_mod_subst('t', r, 2)),
                    'child': children[r]}
            if not omit_domains:
                case['domains'] = {'t': declared_t}
            cases.append(case)
        return {'rule': 'case_split', 'split': 'mod_int', 'var': 'x',
                'cases': cases}

    def test_integer_quotient_must_allow_negative(self):
        # 声明 t>=0 会漏掉 x<0 时的负商分支（x=2t+r, t=-1）
        for declared in ('nnint', 'posint'):
            cert = _cert('x^2>=0', '', 'integer', self._mod_cases(declared))
            with self.assertRaises(InvalidProof, msg=declared):
                verify('x^2>=0', cert, '', 'integer')

    def test_integer_quotient_positive(self):
        cert = _cert('x^2>=0', '', 'integer', self._mod_cases('int'))
        verify('x^2>=0', cert, '', 'integer')
        # 缺声明时采用规则重建域（int），同样合法
        cert2 = _cert('x^2>=0', '', 'integer',
                      self._mod_cases('int', omit_domains=True))
        verify('x^2>=0', cert2, '', 'integer')

    def test_producer_style_declaration_accepted(self):
        # sign_int 的 pos 支覆盖 0，声明 nnint 与统一重建域逐字一致，
        # 也是搜索器的既有合法证书形式
        cases = [
            {'pattern': 'pos', 'new_var': 't', 'subst': encode_poly({'t': 1}),
             'domains': {'t': 'nnint'}, 'child': _sos([{'t': 1}])},
            {'pattern': 'neg', 'new_var': 't',
             'subst': encode_poly({'t': -1, '': -1}),
             'domains': {'t': 'nnint'}, 'child': _sos([{'t': -1, '': -1}])},
        ]
        node = {'rule': 'case_split', 'split': 'sign_int', 'var': 'x',
                'cases': cases}
        cert = _cert('x^2>=0', '', 'integer', node)
        verify('x^2>=0', cert, '', 'integer')

    def test_sign_int_pos_covering_zero_attack(self):
        # x^2>=1 在 x=0 为假。攻击：pos 支声明 t 为 posint（漏 0），
        # 子树 shift t=u+1 后 coeff；neg 支声明 nnint 后 coeff。
        shift_child = {'rule': 'shift', 'var': 't', 'new_var': 'u',
                       'child': dict(COEFF)}
        cases = [
            {'pattern': 'pos', 'new_var': 't', 'subst': encode_poly({'t': 1}),
             'domains': {'t': 'posint'}, 'child': shift_child},
            {'pattern': 'neg', 'new_var': 't',
             'subst': encode_poly({'t': -1, '': -1}),
             'domains': {'t': 'nnint'}, 'child': dict(COEFF)},
        ]
        node = {'rule': 'case_split', 'split': 'sign_int', 'var': 'x',
                'cases': cases}
        cert = _cert('x^2>=1', '', 'integer', node)
        with self.assertRaises(InvalidProof):
            verify('x^2>=1', cert, '', 'integer')

    def test_sign_real_branches_cover_zero(self):
        def node_for(kind):
            cases = [
                {'pattern': 'pos', 'new_var': 't',
                 'subst': encode_poly({'t': 1}), 'domains': {'t': kind},
                 'child': _sos([{'t': 1}])},
                {'pattern': 'neg_real', 'new_var': 't',
                 'subst': encode_poly({'t': -1}), 'domains': {'t': kind},
                 'child': _sos([{'t': -1}])},
            ]
            return {'rule': 'case_split', 'split': 'sign_real', 'var': 'x',
                    'cases': cases}

        bad = _cert('x^2>=0', '', 'real', node_for('pos'))
        with self.assertRaises(InvalidProof):
            verify('x^2>=0', bad, '', 'real')
        ok = _cert('x^2>=0', '', 'real', node_for('nn'))
        verify('x^2>=0', ok, '', 'real')


class EliminateImpliedTests(unittest.TestCase):
    def _elim(self, expr):
        return {'rule': 'eliminate', 'var': 'x', 'expr': encode_poly(expr),
                'child': dict(COEFF)}

    def test_single_root_of_square_eq_rejected(self):
        # x^2=1 在整数/实数域有两根，任取 x=1 未被蕴含
        for domain in ('integer', 'real'):
            cert = _cert('x>=1', 'x^2=1', domain, self._elim({'': 1}))
            with self.assertRaises(InvalidProof, msg=domain):
                verify('x>=1', cert, 'x^2=1', domain)

    def test_linear_implications_accepted(self):
        for given in ('x=1', '2*x=2'):
            cert = _cert('x>=1', given, 'integer', self._elim({'': 1}))
            verify('x>=1', cert, given, 'integer')

    def test_other_root_of_quadratic_rejected(self):
        # 自然数域 x^2-3x+2=0 的根为 1,2：消元 x=2 漏掉 x=1，
        # 不得证明 x>=2（原等式不是 (x-2) 的非零常数倍，唯一判据拒绝）
        cert = _cert('x>=2', 'x^2-3*x+2=0', 'natural', self._elim({'': 2}))
        with self.assertRaises(InvalidProof):
            verify('x>=2', cert, 'x^2-3*x+2=0', 'natural')
        # 非负域单根、平方等式同样不从宽：只认标量恒等式判据
        for goal, given, domain in (('x>=1', 'x^2=1', 'natural'),
                                    ('x>=1', 'x^2-2*x+1=0', 'real')):
            cert = _cert(goal, given, domain, self._elim({'': 1}))
            with self.assertRaises(InvalidProof, msg=given):
                verify(goal, cert, given, domain)

    def test_polynomial_expr_accepted(self):
        # expr 可为含其它声明变量的多项式：x-y^2=0 恒等消元 x=y^2
        cert = _cert('x>=0', 'x-y^2=0', 'natural', self._elim({'yy': 1}))
        verify('x>=0', cert, 'x-y^2=0', 'natural')

    def test_undeclared_expr_var_rejected(self):
        node = dict(self._elim({'': 1, 'z': 1}))
        cert = _cert('x>=1', 'x=1', 'integer', node)
        with self.assertRaises(InvalidProof):
            verify('x>=1', cert, 'x=1', 'integer')
        node2 = {'rule': 'eliminate', 'var': 'z', 'expr': {},
                 'child': dict(COEFF)}
        cert2 = _cert('x>=1', 'x=1', 'integer', node2)
        with self.assertRaises(InvalidProof):
            verify('x>=1', cert2, 'x=1', 'integer')


class OrderCasesFreshnessTests(unittest.TestCase):
    VARIABLES = ['x', 'y', 'z']

    def _node(self, gap_fn):
        branches = {}
        for perm in permutations(self.VARIABLES):
            gaps = gap_fn(perm)
            env = {}
            for i, var in enumerate(perm):
                if i == len(perm) - 1:
                    env[var] = mono(var)
                else:
                    expr = mono(perm[-1])
                    for gap in gaps[i:]:
                        expr = add(expr, mono(gap))
                    env[var] = expr
            branches[''.join(perm)] = {
                'gaps': gaps,
                'child': _sos([env[v] for v in self.VARIABLES])}
        return {'rule': 'order_cases', 'vars': list(self.VARIABLES),
                'branches': branches}

    def test_fresh_distinct_gaps_accepted(self):
        # 各分支复用 t/u 是分支局部作用域，不冲突（搜索器既有形式）
        cert = _cert('x^2+y^2+z^2>=0', '', 'integer',
                     self._node(lambda p: ['t', 'u']))
        verify('x^2+y^2+z^2>=0', cert, '', 'integer')

    def test_duplicate_gaps_rejected(self):
        cert = _cert('x^2+y^2+z^2>=0', '', 'integer',
                     self._node(lambda p: ['t', 't']))
        with self.assertRaises(InvalidProof):
            verify('x^2+y^2+z^2>=0', cert, '', 'integer')

    def test_gap_clashing_scope_rejected(self):
        cert = _cert('x^2+y^2+z^2>=0', '', 'integer',
                     self._node(lambda p: ['x', 'u']))
        with self.assertRaises(InvalidProof):
            verify('x^2+y^2+z^2>=0', cert, '', 'integer')


class FiniteSumNestedFractionTests(unittest.TestCase):
    def test_nested_fraction_in_sum_rejected_at_parse(self):
        # 1/(1/k) 约分后被加项分母为 1，但内层定义域 k!=0 不得丢弃；
        # 有限和不支持此形，解析明确拒绝（搜索记 UNKNOWN 不误证）
        with self.assertRaises(ValueError):
            parse_problem('sum(k,1,n,1/(1/k))>=0', '', 'natural')
        result = prove_unified('sum(k,1,n,1/(1/k))>=0', '', 'natural', 5)
        self.assertEqual(result['status'], 'unknown')

    def test_plain_sum_still_parses(self):
        problem = parse_problem('sum(k,1,n,k)>=0', '', 'natural')
        self.assertTrue(problem.sums)


if __name__ == '__main__':
    unittest.main()
