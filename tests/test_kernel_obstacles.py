"""二次非剩余障碍泛化：y^2+2z^2 的 mod8 障碍、复合因子、变量因子整除与正定型正性。

覆盖真证书搜索+独立重放、端到端证明、不可满足情形的拒绝与篡改拒绝。
数学依据见 descent/qshift.py 模块文档（A>0、A=5/7 (mod 8) 时必有素因子
p=5/7 (mod 8)，而 -2 模这种 p 非剩余）。
"""
import copy
import json
import unittest
from fractions import Fraction

from descent import qcheck, qformula, qsearch, qshift, qshift_search
from descent.qformula import FalseF, atom
from descent.statement import add, mono

ONE = {'': Fraction(1)}


def dvd(k, poly):
    return atom(poly, '|', k)


def gcd1(u, v):
    return qformula.predicate('gcd', mono(u), mono(v), ONE)


FORM2 = {'yy': Fraction(1), 'zz': Fraction(2)}  # y^2 + 2 z^2


class TestForm2Direct(unittest.TestCase):
    def assertNodeOk(self, gamma, goal, domain):
        node = qshift_search.propose(gamma, goal, domain)
        self.assertIsNotNone(node, '期望找到 residue_obstruction 节点')
        self.assertEqual(node['rule'], 'residue_obstruction')
        self.assertIs(qshift.verify(node, gamma, domain, goal), True)
        self.assertIs(qshift.verify(json.loads(json.dumps(node)), gamma, domain, goal), True)
        return node

    def test_dvd_const_form2_with_gcd(self):
        gamma = (dvd(5, FORM2), gcd1('y', 'z'))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['kind'], 'dvd_const')
        self.assertEqual(node['second_coeff'], '2')
        self.assertEqual(node['factor_a'], {'': '5'})

    def test_dvd_const_form2_constant_one(self):
        # y^2 + 2*1^2：第二底为常数 1，coprime 由 unit_const 给出
        gamma = (dvd(7, {'yy': Fraction(1), '': Fraction(2)}),)
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['second_coeff'], '2')
        self.assertEqual(node['square_v'], {'': '1'})
        self.assertEqual(node['coprime'], {'method': 'unit_const', 'which': 'v'})

    def test_dvd_const_composite_modulus_itself(self):
        # 15 = 3*5，15 mod 8 = 7，复合常数因子本身即障碍因子
        gamma = (dvd(15, FORM2), gcd1('y', 'z'))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['factor_a'], {'': '15'})

    def test_dvd_const_composite_subfactor(self):
        # 35 mod 8 = 3 不直接适用，但其子因子 5 (mod 8 = 5) 整除平方和即矛盾
        gamma = (dvd(35, FORM2), gcd1('y', 'z'))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['second_coeff'], '2')
        self.assertIn(node['factor_a'], ({'': '5'}, {'': '7'}))

    def test_dvd_const_coeff1_composite_subfactor(self):
        # 21 mod 4 = 1 不直接适用，子因子 3 (mod 4 = 3) 适用（旧形式回归）
        gamma = (dvd(21, {'yy': Fraction(1), '': Fraction(1)}),)
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertNotIn('second_coeff', node)
        self.assertIn(node['factor_a'], ({'': '3'}, {'': '7'}))

    def test_variable_dvd_form2(self):
        gamma = (dvd(8, {'a': Fraction(1), '': Fraction(-5)}), atom(mono('a'), '>'),
                 gcd1('y', 'z'), qformula.predicate('divides', mono('a'), FORM2))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['kind'], 'dvd')
        self.assertEqual(node['source'], 3)
        self.assertEqual(node['mod8']['residue'], '5')

    def test_variable_dvd_form2_constant_one(self):
        gamma = (dvd(8, {'a': Fraction(1), '': Fraction(-7)}), atom(mono('a'), '>'),
                 qformula.predicate('divides', mono('a'),
                                    {'yy': Fraction(1), '': Fraction(2)}))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['second_coeff'], '2')
        self.assertEqual(node['mod8']['residue'], '7')

    def test_variable_dvd_composite_divisor(self):
        # 源除数为 a*b；子因子 a (>0、=5 mod 8) 整除 a*b | y^2+2z^2 即矛盾
        gamma = (dvd(8, {'a': Fraction(1), '': Fraction(-5)}), atom(mono('a'), '>'),
                 gcd1('y', 'z'), qformula.predicate('divides', {'ab': Fraction(1)}, FORM2))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['factor_a'], {'a': '1'})
        self.assertEqual(node['divisor_quotient'], {'b': '1'})

    def test_variable_dvd_quadratic_divisor_sos_positive(self):
        # 除数 x^2+x+1 由 8|x-3 得 =5 (mod 8)；正性由 SOS (x+1/2)^2+3/4 给出（整数域）
        gamma = (dvd(8, {'x': Fraction(1), '': Fraction(-3)}), gcd1('y', 'z'),
                 qformula.predicate('divides',
                                    {'xx': Fraction(1), 'x': Fraction(1), '': Fraction(1)},
                                    FORM2))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['positive']['method'], 'sos')
        self.assertEqual(node['mod8']['residue'], '5')

    def test_mod8_residue_set_both_5_and_7(self):
        # 8|(x-3)(x-6) 使 x mod 8 只剩 {3,6}，除数 x^2+x+3 的余数恰为 {7,5}
        gamma = (dvd(8, {'xx': Fraction(1), 'x': Fraction(-9), '': Fraction(18)}),
                 gcd1('y', 'z'),
                 qformula.predicate('divides',
                                    {'xx': Fraction(1), 'x': Fraction(1), '': Fraction(3)},
                                    FORM2))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['mod8']['residue'], '5,7')

    def test_product_form2_constant_factor(self):
        # 5*b = y^2+2z^2，gcd(y,z)=1：常数因子 5 直接整除（经移项/乘积证书）
        D = {'b': Fraction(5), 'yy': Fraction(-1), 'zz': Fraction(-2)}
        gamma = (atom(D, '='), gcd1('y', 'z'))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['second_coeff'], '2')
        self.assertEqual(node['factor_a'], {'': '5'})


class TestForm2Rejections(unittest.TestCase):
    def test_residue3_not_obstruction(self):
        # a=3, y=z=1 时 3 | 1+2 且 gcd=1：余数 3 不构成障碍，必须拒绝（搜索与手造证书）
        gamma = (dvd(8, {'a': Fraction(1), '': Fraction(-3)}), atom(mono('a'), '>'),
                 gcd1('y', 'z'), qformula.predicate('divides', mono('a'), FORM2))
        self.assertIsNone(qshift_search.propose(gamma, FalseF(), 'integer'))
        # 手造节点：A=3、mod8 const 余数 '3' 应被核验器拒绝
        g2 = (dvd(3, FORM2), gcd1('y', 'z'))
        A, U, V = {'': Fraction(3)}, mono('y'), mono('z')
        pos = {'method': 'const'}
        mod8 = {'method': 'const', 'residue': '3'}
        cop = {'method': 'ref', 'ref': 1}
        node = {
            'rule': 'residue_obstruction', 'kind': 'dvd_const', 'source': 0,
            'assumed_goal': False, 'second_coeff': '2',
            'factor_a': {'': '3'}, 'square_u': {'y': '1'}, 'square_v': {'z': '1'},
            'positive': pos, 'mod8': mod8, 'coprime': cop,
            'basis': qshift._basis_text('dvd_const', 0, False, A, None, U, V,
                                        pos, mod8, cop, second_coeff=2),
        }
        with self.assertRaises(ValueError):
            qshift.verify(node, g2, 'integer', FalseF())

    def test_residue1_not_obstruction(self):
        gamma = (dvd(8, {'a': Fraction(1), '': Fraction(-1)}), atom(mono('a'), '>'),
                 gcd1('y', 'z'), qformula.predicate('divides', mono('a'), FORM2))
        self.assertIsNone(qshift_search.propose(gamma, FalseF(), 'integer'))

    def test_no_coprime_rejected(self):
        gamma = (dvd(8, {'a': Fraction(1), '': Fraction(-5)}), atom(mono('a'), '>'),
                 qformula.predicate('divides', mono('a'), FORM2))
        self.assertIsNone(qshift_search.propose(gamma, FalseF(), 'integer'))

    def test_divisor_one_rejected(self):
        # 常数因子 1 整除一切，不能作障碍
        gamma = (dvd(1, FORM2), gcd1('y', 'z'))
        self.assertIsNone(qshift_search.propose(gamma, FalseF(), 'integer'))

    def test_tampering_form2_rejected(self):
        gamma = (dvd(8, {'a': Fraction(1), '': Fraction(-5)}), atom(mono('a'), '>'),
                 gcd1('y', 'z'), qformula.predicate('divides', {'ab': Fraction(1)}, FORM2))
        node = qshift_search.propose(gamma, FalseF(), 'integer')
        self.assertIsNotNone(node)
        self.assertIs(qshift.verify(node, gamma, 'integer', FalseF()), True)
        for mutate in (
                lambda n: n.update(second_coeff='1'),
                lambda n: n.update(mod8={'method': 'const', 'residue': '7'}),
                lambda n: n.update(divisor_quotient={'b': '2'}),
                lambda n: n.update(square_v={'z': '2'}),
                lambda n: n.update(basis=n['basis'] + ' (tampered)'),
                lambda n: n.update(positive={'method': 'sos', 'terms': [], 'const': '0'}),
        ):
            bad = copy.deepcopy(node)
            mutate(bad)
            with self.assertRaises(ValueError):
                qshift.verify(bad, gamma, 'integer', FalseF())


class TestShiftPositiveDefinite(unittest.TestCase):
    def assertNodeOk(self, gamma, goal, domain):
        node = qshift_search.propose(gamma, goal, domain)
        self.assertIsNotNone(node, '期望找到 residue_obstruction 节点')
        self.assertIs(qshift.verify(node, gamma, domain, goal), True)
        self.assertIs(qshift.verify(json.loads(json.dumps(node)), gamma, domain, goal), True)
        return node

    def test_power_sum_form2_positive_definite_factor(self):
        # x^3+8 = (x+2)(x^2-2x+4) = y^2+2；8|x-3 时二次因子 =7 (mod 8)，
        # 其正性由 (x-1)^2+3 给出（整数域内线性因子无正性）
        gamma = (dvd(8, {'x': Fraction(1), '': Fraction(-3)}),)
        goal = atom({'xxx': Fraction(1), 'yy': Fraction(-1), '': Fraction(6)}, '!=')
        node = self.assertNodeOk(gamma, goal, 'integer')
        self.assertEqual(node['kind'], 'shift')
        self.assertEqual(node['second_coeff'], '2')
        self.assertEqual(node['factor_a'], {'': '4', 'x': '-2', 'xx': '1'})
        self.assertEqual(node['positive']['method'], 'sos')

    def test_power_difference_form1_positive_definite_factor(self):
        # x^3-8 = (x-2)(x^2+2x+4) = y^2+1；4|x-1 时二次因子 =3 (mod 4)，
        # 正性由 (x+1)^2+3 给出
        gamma = (dvd(4, {'x': Fraction(1), '': Fraction(-1)}),)
        goal = atom({'xxx': Fraction(1), 'yy': Fraction(-1), '': Fraction(-9)}, '!=')
        node = self.assertNodeOk(gamma, goal, 'integer')
        self.assertEqual(node['kind'], 'shift')
        self.assertNotIn('second_coeff', node)
        self.assertEqual(node['factor_a'], {'': '4', 'x': '2', 'xx': '1'})
        self.assertEqual(node['positive']['method'], 'sos')

    def test_shift_form2_two_variables_with_gcd(self):
        gamma = (dvd(8, {'x': Fraction(1), '': Fraction(-3)}), gcd1('y', 'z'))
        goal = atom({'xxx': Fraction(1), 'yy': Fraction(-1),
                     'zz': Fraction(-2), '': Fraction(8)}, '!=')
        node = self.assertNodeOk(gamma, goal, 'integer')
        self.assertEqual(node['second_coeff'], '2')
        self.assertEqual(node['coprime']['method'], 'ref')

    def test_sos_finder_and_checker(self):
        for A in ({'xx': Fraction(1), 'x': Fraction(1), '': Fraction(1)},
                  {'xx': Fraction(1), 'x': Fraction(-2), '': Fraction(4)},
                  {'xx': Fraction(1), 'xy': Fraction(1), 'yy': Fraction(1), '': Fraction(1)}):
            ev = qshift._find_positive_evidence(A, (), 'integer')
            self.assertIsNotNone(ev)
            self.assertEqual(ev['method'], 'sos')
            qshift._check_positive(ev, A, (), 'integer')
            bad = copy.deepcopy(ev)
            bad['const'] = '0'
            with self.assertRaises(ValueError):
                qshift._check_positive(bad, A, (), 'integer')
        # 负定/不定二次型没有 SOS 正性证据
        self.assertIsNone(qshift._find_positive_evidence(
            {'xx': Fraction(-1), '': Fraction(-1)}, (), 'integer'))
        self.assertIsNone(qshift._find_positive_evidence(
            {'xx': Fraction(1), 'yy': Fraction(-1), '': Fraction(1)}, (), 'integer'))


class TestEndToEnd(unittest.TestCase):
    def assertProved(self, goal, given):
        r = qsearch.prove(goal, given=given, domain='integer', time_budget=8.0)
        self.assertEqual(r['status'], 'proved', f'{goal}: {r}')
        self.assertIs(qcheck.verify(goal, r['certificate'], given=given, domain='integer'), True)

    def test_not_divides_form2(self):
        self.assertProved('not (a | y^2+2*z^2)', '8|a-5;a>0;gcd(y,z)=1')

    def test_not_divides_composite_const(self):
        self.assertProved('not (35|y^2+2*z^2)', 'gcd(y,z)=1')

    def test_power_sum_form2(self):
        self.assertProved('x^3+8!=y^2+2', '8|x-3')

    def test_power_difference_form1(self):
        self.assertProved('x^3-8!=y^2+1', '4|x-1')
