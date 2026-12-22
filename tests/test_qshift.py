"""residue_obstruction：常数偏移/平方和整除障碍的搜索、核验、负测与篡改。"""
import copy
import json
import subprocess
import sys
import time
import unittest
from fractions import Fraction
from pathlib import Path

from descent import qcheck, qformula, qsearch, qshift, qshift_search
from descent.qformula import FalseF, atom
from descent.statement import add, mono, mul, scale

ROOT = Path(__file__).resolve().parents[1]
ONE = {'': Fraction(1)}


def eq(left, right):
    return atom(add(left, right, -1), '=')


def dvd(k, poly):
    return atom(poly, '|', k)


class TestFactorPairs(unittest.TestCase):
    def assertFactorsMultiplyBack(self, poly):
        pairs = qshift_search.factor_pairs(poly)
        self.assertTrue(pairs)
        for A, B in pairs:
            self.assertIsInstance(A, dict)
            self.assertIsInstance(B, dict)
            self.assertEqual(mul(A, B), poly)
        return pairs

    def test_power_difference_and_sum(self):
        p = {'xx': Fraction(1), '': Fraction(-1)}
        pairs = self.assertFactorsMultiplyBack(p)
        self.assertIn((add(mono('x'), ONE, -1), add(mono('x'), ONE)), pairs)
        p3 = {'xxx': Fraction(1), '': Fraction(8)}
        pairs3 = self.assertFactorsMultiplyBack(p3)
        self.assertIn((add(mono('x'), {'': Fraction(2)}),
                       {'xx': Fraction(1), 'x': Fraction(-2), '': Fraction(4)}), pairs3)
        self.assertFactorsMultiplyBack({'xxxx': Fraction(1), '': Fraction(-16)})
        self.assertFactorsMultiplyBack({'xxx': Fraction(1), 'x': Fraction(-1)})

    def test_monomial_and_content_extraction(self):
        pairs = self.assertFactorsMultiplyBack({'ab': Fraction(1)})
        self.assertIn((mono('a'), mono('b')), pairs)
        pairs2 = self.assertFactorsMultiplyBack({'x': Fraction(2), '': Fraction(2)})
        self.assertIn(({'': Fraction(2)}, add(mono('x'), ONE)), pairs2)
        pairs3 = self.assertFactorsMultiplyBack({'': Fraction(12)})
        self.assertIn(({'': Fraction(3)}, {'': Fraction(4)}), pairs3)

    def test_zero_and_invalid(self):
        self.assertEqual(qshift_search.factor_pairs({}), [])
        self.assertEqual(qshift_search.factor_pairs({'x': Fraction(0)}), [])

    def test_large_integer_bounds(self):
        # 约数枚举在 _MAX_DIVISOR_N 以上只给平凡约数，不按数值大小循环
        self.assertEqual(qshift_search._divisors(2 ** 80), [1, 2 ** 80])
        divs = qshift_search._divisors(360)
        self.assertTrue(all(360 % d == 0 for d in divs))
        self.assertEqual(divs[0], 1)
        self.assertEqual(divs[-1], 360)
        # 根枚举：比特长度超上限直接放弃；上限内正常求得
        self.assertEqual(qshift_search._int_nth_root(2 ** 300, 3), 2 ** 100)
        self.assertIsNone(qshift_search._int_nth_root(2 ** 10000, 2))
        # 大系数多项式仍快速返回且乘积复核成立
        big = {'x': Fraction(10 ** 30)}
        for A, B in qshift_search.factor_pairs(big):
            self.assertEqual(mul(A, B), big)
        const_big = {'': Fraction(2 ** 80)}
        pairs = qshift_search.factor_pairs(const_big)
        self.assertTrue(pairs)
        for A, B in pairs:
            self.assertEqual(mul(A, B), const_big)


class TestResidueObstruction(unittest.TestCase):
    def assertNodeOk(self, gamma, goal, domain):
        node = qshift_search.propose(gamma, goal, domain)
        self.assertIsNotNone(node, '期望找到 residue_obstruction 节点')
        self.assertEqual(node['rule'], 'residue_obstruction')
        self.assertIs(qshift.verify(node, gamma, domain, goal), True)
        node2 = json.loads(json.dumps(node))
        self.assertIs(qshift.verify(node2, gamma, domain, goal), True)
        return node

    def test_dvd_const_sum_of_squares(self):
        gamma = (dvd(3, {'yy': Fraction(1), '': Fraction(1)}),)
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['kind'], 'dvd_const')

    def test_dvd_const_goal_neq(self):
        gamma = (dvd(3, {'yy': Fraction(1), '': Fraction(1)}),)
        goal = atom(mono('x'), '!=')
        node = self.assertNodeOk(gamma, goal, 'integer')
        self.assertTrue(node['assumed_goal'])

    def test_direct_product_mod4_filter(self):
        D = {'ab': Fraction(1), 'yy': Fraction(-1), '': Fraction(-1)}
        gamma = (atom(D, '='), dvd(4, {'a': Fraction(1), '': Fraction(-3)}))
        node = self.assertNodeOk(gamma, FalseF(), 'positive')
        # 低成本定向移项优先时可返回等价的 shift 节点（证书格式不变）
        self.assertIn(node['kind'], ('shift', 'product'))

    def test_direct_product_without_mod_information_rejected(self):
        D = {'ab': Fraction(1), 'yy': Fraction(-1), '': Fraction(-1)}
        self.assertIsNone(qshift_search.propose((atom(D, '='),), FalseF(), 'positive'))

    def test_constant_shift_search(self):
        D = {'ab': Fraction(1), 'a': Fraction(-1), 'b': Fraction(2),
             'yy': Fraction(-1), 'y': Fraction(-2), '': Fraction(-4)}
        gamma = (atom(D, '='), dvd(4, {'a': Fraction(1), '': Fraction(-1)}))
        node = self.assertNodeOk(gamma, FalseF(), 'positive')
        self.assertEqual(node['kind'], 'shift')

    def test_variable_dvd_predicate(self):
        # Predicate('divides', a, y^2+1)：a>0 由引用、a=3 (mod 4) 由 4|a-3 筛选
        gamma = (dvd(4, {'a': Fraction(1), '': Fraction(-3)}),
                 atom(mono('a'), '>'),
                 qformula.predicate('divides', mono('a'),
                                    {'yy': Fraction(1), '': Fraction(1)}))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['kind'], 'dvd')
        self.assertEqual(node['source'], 2)
        self.assertEqual(node['positive'], {'method': 'ref', 'ref': 1, 'const': '0'})

    def test_variable_dvd_predicate_with_gcd(self):
        gamma = (dvd(4, {'a': Fraction(1), '': Fraction(-3)}),
                 atom(mono('a'), '>'),
                 qformula.predicate('gcd', mono('y'), mono('z'), ONE),
                 qformula.predicate('divides', mono('a'),
                                    {'yy': Fraction(1), 'zz': Fraction(1)}))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['kind'], 'dvd')
        self.assertEqual(node['coprime'], {'method': 'ref', 'ref': 2})

    def test_variable_dvd_end_to_end(self):
        for goal, given in [('not (a | y^2+1)', '4|a-3;a>0'),
                            ('not (a | y^2+z^2)', '4|a-3;a>0;gcd(y,z)=1')]:
            r = qsearch.prove(goal, given=given, domain='integer', time_budget=8.0)
            self.assertEqual(r['status'], 'proved', f'{goal}: {r}')
            self.assertIs(qcheck.verify(goal, r['certificate'], given=given,
                                        domain='integer'), True)

    def test_variable_dvd_rejected_without_positivity_or_mod4(self):
        pred = qformula.predicate('divides', mono('a'),
                                  {'yy': Fraction(1), '': Fraction(1)})
        no_pos = (dvd(4, {'a': Fraction(1), '': Fraction(-3)}), pred)
        self.assertIsNone(qshift_search.propose(no_pos, FalseF(), 'integer'))
        no_mod = (atom(mono('a'), '>'), pred)
        self.assertIsNone(qshift_search.propose(no_mod, FalseF(), 'integer'))

    def test_variable_dvd_tampering_rejected(self):
        gamma = (dvd(4, {'a': Fraction(1), '': Fraction(-3)}),
                 atom(mono('a'), '>'),
                 qformula.predicate('divides', mono('a'),
                                    {'yy': Fraction(1), '': Fraction(1)}))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        for mutate in (
                lambda n: n.update(source=0),
                lambda n: n.update(factor_a={'b': '1'}),
                lambda n: n.update(square_u={'y': '-1', '': '1'}),
                lambda n: n.update(kind='dvd_const'),
        ):
            bad = copy.deepcopy(node)
            mutate(bad)
            with self.assertRaises(ValueError):
                qshift.verify(bad, gamma, 'integer', FalseF())

    def test_cube_rearrangement_both_writings(self):
        # x^3 = y^2-7 移项为 y^2+1 = x^3+8 = (x+2)(x^2-2x+4)；正反书写都应闭合
        for goal_text in ('x^3!=y^2-7', 'y^2-7!=x^3'):
            r = qsearch.prove(goal_text, given='4|x-1', domain='positive',
                              time_budget=8.0)
            self.assertEqual(r['status'], 'proved', f'{goal_text}: {r}')
            self.assertIs(qcheck.verify(goal_text, r['certificate'],
                                        given='4|x-1', domain='positive'), True)

    def test_cube_shift_node_both_directions(self):
        gamma = (dvd(4, {'x': Fraction(1), '': Fraction(-1)}),)
        for poly in ({'xxx': Fraction(1), 'yy': Fraction(-1), '': Fraction(7)},
                     {'xxx': Fraction(-1), 'yy': Fraction(1), '': Fraction(-7)}):
            goal = atom(poly, '!=')
            node = qshift_search.propose(gamma, goal, 'positive',
                                         deadline=time.monotonic() + 10)
            self.assertIsNotNone(node)
            self.assertEqual(node['kind'], 'shift')
            self.assertEqual(node['shift'], '1')
            self.assertEqual(node['factor_a'], {'': '2', 'x': '1'})
            self.assertIs(qshift.verify(node, gamma, 'positive', goal), True)

    def test_other_power_fifth(self):
        for goal_text in ('x^5!=y^2-31', 'y^2-31!=x^5'):
            r = qsearch.prove(goal_text, given='4|x-1', domain='positive',
                              time_budget=8.0)
            self.assertEqual(r['status'], 'proved', f'{goal_text}: {r}')
            self.assertIs(qcheck.verify(goal_text, r['certificate'],
                                        given='4|x-1', domain='positive'), True)

    def test_two_squares_rearrangement(self):
        # x^3 = y^2+z^2-8 移项为 y^2+z^2 = x^3+8，gcd(y,z)=1
        gamma = (dvd(4, {'x': Fraction(1), '': Fraction(-1)}),
                 qformula.predicate('gcd', mono('y'), mono('z'), ONE))
        goal = atom({'xxx': Fraction(1), 'yy': Fraction(-1),
                     'zz': Fraction(-1), '': Fraction(8)}, '!=')
        node = qshift_search.propose(gamma, goal, 'positive')
        self.assertIsNotNone(node)
        self.assertEqual(node['coprime']['method'], 'ref')
        self.assertIs(qshift.verify(node, gamma, 'positive', goal), True)

    def test_deadline(self):
        gamma = (dvd(3, {'yy': Fraction(1), '': Fraction(1)}),)
        # 已过期立即返回 None
        self.assertIsNone(qshift_search.propose(
            gamma, FalseF(), 'integer', deadline=time.monotonic() - 1))
        # 非法 deadline 返回 None
        self.assertIsNone(qshift_search.propose(
            gamma, FalseF(), 'integer', deadline='soon'))
        # deadline 必须是 kw-only
        with self.assertRaises(TypeError):
            qshift_search.propose(gamma, FalseF(), 'integer', 0)
        # 远期截止不影响证明与证书格式
        node = qshift_search.propose(
            gamma, FalseF(), 'integer', deadline=time.monotonic() + 30)
        self.assertIsNotNone(node)
        self.assertIs(qshift.verify(json.loads(json.dumps(node)), gamma,
                                    'integer', FalseF()), True)
        # 紧迫截止在昂贵搜索上尽快退出（结果只能是 None 或经核验节点）
        g2 = (dvd(4, {'x': Fraction(1), '': Fraction(-1)}),)
        goal2 = atom({'xxx': Fraction(-1), 'yy': Fraction(1), '': Fraction(-7)}, '!=')
        start = time.monotonic()
        node2 = qshift_search.propose(g2, goal2, 'positive',
                                      deadline=time.monotonic() + 0.001)
        self.assertLess(time.monotonic() - start, 3.0)
        if node2 is not None:
            self.assertIs(qshift.verify(node2, g2, 'positive', goal2), True)

    def test_coprime_via_gcd_predicate(self):
        gamma = (dvd(7, {'yy': Fraction(1), 'zz': Fraction(1)}),
                 qformula.predicate('gcd', mono('y'), mono('z'), ONE))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        self.assertEqual(node['coprime']['method'], 'ref')

    def test_non_coprime_rejected(self):
        gamma = (dvd(3, {'yy': Fraction(1), 'zz': Fraction(1)}),)
        self.assertIsNone(qshift_search.propose(gamma, FalseF(), 'integer'))

    def test_negative_factor_rejected(self):
        # 手造节点：A=-a，恒等式与模 4、互素都成立，只剩正性不成立 -> 核验拒绝
        D = {'ab': Fraction(-1), 'yy': Fraction(-1), '': Fraction(-1)}
        gamma = (atom(D, '='), dvd(4, {'a': Fraction(1), '': Fraction(-1)}))
        A = scale(mono('a'), -1)
        U, V = mono('y'), ONE
        pos = {'method': 'domain'}
        mod4 = qshift._find_mod4_evidence(A, gamma)
        cop = qshift._find_coprime_evidence(U, V, gamma)
        self.assertIsNotNone(mod4)
        self.assertIsNotNone(cop)
        self.assertIsNone(qshift._find_positive_evidence(A, gamma, 'positive'))
        node = {
            'rule': 'residue_obstruction', 'kind': 'product', 'source': 0,
            'assumed_goal': False,
            'factor_a': {'a': '-1'}, 'factor_b': {'b': '1'},
            'square_u': {'y': '1'}, 'square_v': {'': '1'},
            'positive': pos, 'mod4': mod4, 'coprime': cop,
            'basis': qshift._basis_text('product', 0, False, A, mono('b'), U, V,
                                        pos, mod4, cop),
        }
        with self.assertRaises(ValueError):
            qshift.verify(node, gamma, 'positive', FalseF())

    def test_real_domain_rejected(self):
        gamma = (dvd(3, {'yy': Fraction(1), '': Fraction(1)}),)
        self.assertIsNone(qshift_search.propose(gamma, FalseF(), 'real'))
        node = qshift_search.propose(gamma, FalseF(), 'integer')
        self.assertIsNotNone(node)
        with self.assertRaises(ValueError):
            qshift.verify(node, gamma, 'real', FalseF())

    def test_unsupported_goal_rejected(self):
        gamma = (dvd(3, {'yy': Fraction(1), '': Fraction(1)}),)
        self.assertIsNone(qshift_search.propose(gamma, atom(mono('y'), '='), 'integer'))
        node = qshift_search.propose(gamma, FalseF(), 'integer')
        with self.assertRaises(ValueError):
            qshift.verify(node, gamma, 'integer', atom(mono('y'), '='))

    def test_empty_mod_class_false_promotion_rejected(self):
        # 4|a-3 与 4|a-1 同时筛选后剩余类为空：不得假晋升为 A=3 (mod 4)
        D = {'ab': Fraction(1), 'yy': Fraction(-1), '': Fraction(-1)}
        gamma = (atom(D, '='), dvd(4, {'a': Fraction(1), '': Fraction(-3)}),
                 dvd(4, {'a': Fraction(1), '': Fraction(-1)}))
        self.assertIsNone(qshift_search.propose(gamma, FalseF(), 'positive'))
        eff = gamma
        A, B, U, V = mono('a'), mono('b'), mono('y'), ONE
        pos = qshift._find_positive_evidence(A, eff, 'positive')
        cop = qshift._find_coprime_evidence(U, V, eff)
        self.assertIsNotNone(pos)
        self.assertIsNotNone(cop)
        mod4 = {'method': 'enum', 'modulus': '4', 'residue': '3',
                'vars': ['a', 'b', 'y']}
        node = {
            'rule': 'residue_obstruction', 'kind': 'product', 'source': 0,
            'assumed_goal': False, 'factor_a': {'a': '1'}, 'factor_b': {'b': '1'},
            'square_u': {'y': '1'}, 'square_v': {'': '1'},
            'positive': pos, 'mod4': mod4, 'coprime': cop,
            'basis': qshift._basis_text('product', 0, False, A, B, U, V, pos, mod4, cop),
        }
        with self.assertRaises(ValueError):
            qshift.verify(node, gamma, 'positive', FalseF())

    def test_tampering_rejected(self):
        D = {'ab': Fraction(1), 'a': Fraction(-1), 'b': Fraction(2),
             'yy': Fraction(-1), 'y': Fraction(-2), '': Fraction(-4)}
        gamma = (atom(D, '='), dvd(4, {'a': Fraction(1), '': Fraction(-1)}))
        node = self.assertNodeOk(gamma, FalseF(), 'positive')
        self.assertIs(qshift.verify(node, gamma, 'positive', FalseF()), True)

        bad = copy.deepcopy(node)
        bad['shift'] = str(int(node['shift']) + 1)
        with self.assertRaises(ValueError):
            qshift.verify(bad, gamma, 'positive', FalseF())

        bad = copy.deepcopy(node)
        bad['source'] = 1
        with self.assertRaises(ValueError):
            qshift.verify(bad, gamma, 'positive', FalseF())

        bad = copy.deepcopy(node)
        bad['factor_a'] = scale({k: Fraction(v) for k, v in node['factor_a'].items()}, -1) \
            and {k: str(-Fraction(v)) for k, v in node['factor_a'].items()}
        with self.assertRaises(ValueError):
            qshift.verify(bad, gamma, 'positive', FalseF())

        bad = copy.deepcopy(node)
        bad['basis'] = bad['basis'] + ' (tampered)'
        with self.assertRaises(ValueError):
            qshift.verify(bad, gamma, 'positive', FalseF())

        bad = copy.deepcopy(node)
        bad['mod4'] = {'method': 'const', 'residue': '3'}
        with self.assertRaises(ValueError):
            qshift.verify(bad, gamma, 'positive', FalseF())

        bad = copy.deepcopy(node)
        bad['coprime'] = {'method': 'unit_const', 'which': 'v'}
        with self.assertRaises(ValueError):
            qshift.verify(bad, gamma, 'positive', FalseF())

        bad = copy.deepcopy(node)
        bad['square_u'] = {'y': '1/2'}
        with self.assertRaises(ValueError):
            qshift.verify(bad, gamma, 'positive', FalseF())

        bad = copy.deepcopy(node)
        bad['extra_field'] = 'x'
        with self.assertRaises(ValueError):
            qshift.verify(bad, gamma, 'positive', FalseF())

    def test_tamper_coprime_ref_rejected(self):
        gamma = (dvd(7, {'yy': Fraction(1), 'zz': Fraction(1)}),
                 qformula.predicate('gcd', mono('y'), mono('z'), ONE))
        node = self.assertNodeOk(gamma, FalseF(), 'integer')
        bad = copy.deepcopy(node)
        bad['coprime'] = {'method': 'ref', 'ref': 0}  # 0 是整除原子而非 gcd
        with self.assertRaises(ValueError):
            qshift.verify(bad, gamma, 'integer', FalseF())
        bad2 = copy.deepcopy(node)
        bad2['kind'] = 'product'
        with self.assertRaises(ValueError):
            qshift.verify(bad2, gamma, 'integer', FalseF())

    def test_positive_ref_evidence(self):
        # 用手造节点验证 ref 型正性证据：gamma 给出 A>0
        A = mono('a')
        gamma = (dvd(3, {'yy': Fraction(1), '': Fraction(1)}),
                 atom(A, '>'))
        # dvd_const 的 A 是常数 3，不走 ref；改用核验器的查找器直接断言
        ev = qshift._find_positive_evidence(A, gamma, 'integer')
        self.assertEqual(ev, {'method': 'ref', 'ref': 1, 'const': '0'})
        qshift._check_positive(ev, A, gamma, 'integer')
        bad = {'method': 'ref', 'ref': 1, 'const': '1'}  # 与 a>0 不匹配
        with self.assertRaises(ValueError):
            qshift._check_positive(bad, A, gamma, 'integer')

    def test_verifier_does_not_import_search(self):
        code = ("import sys; import descent.qshift; "
                "assert 'descent.qshift_search' not in sys.modules, 'qshift 导入了搜索'; "
                "assert 'descent.qsearch' not in sys.modules; print('ok')")
        out = subprocess.run([sys.executable, '-c', code], cwd=str(ROOT),
                             capture_output=True, text=True, timeout=60)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertIn('ok', out.stdout)


if __name__ == '__main__':
    unittest.main()
