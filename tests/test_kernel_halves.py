"""带系数半和半差归一化（half_obstruction）：证明、未知边界、篡改与原题绑定。"""
import copy
import json
import time
import unittest
from pathlib import Path

from descent import qcheck, qformula as qf, qhalf, qsearch
from descent.qhalf_search import propose

ROOT = Path(__file__).resolve().parents[1]


def gamma_of(*parts):
    return tuple(qf.parse_formula(p) for p in parts)


def rules_in(node, acc=None):
    if acc is None:
        acc = []
    if isinstance(node, dict):
        if 'rule' in node:
            acc.append(node['rule'])
        for v in node.values():
            rules_in(v, acc)
    elif isinstance(node, list):
        for v in node:
            rules_in(v, acc)
    return acc


def find_rule(node, rule):
    if isinstance(node, dict):
        if node.get('rule') == rule:
            return node
        for v in node.values():
            got = find_rule(v, rule)
            if got is not None:
                return got
    elif isinstance(node, list):
        for v in node:
            got = find_rule(v, rule)
            if got is not None:
                return got
    return None


class TestHalvesProved(unittest.TestCase):
    def assertNodeOk(self, gamma, goal=None, domain='integer'):
        goal = qf.FalseF() if goal is None else goal
        node = propose(gamma, goal, domain)
        self.assertIsNotNone(node, f'应找到半和半差证明: gamma={gamma} goal={goal}')
        self.assertEqual(node['rule'], 'half_obstruction')
        node = json.loads(json.dumps(node))  # 必须可序列化、JSON 后可重放
        self.assertIs(qhalf.verify(node, gamma, domain, goal), True)
        return node

    def test_even_sum_gcd_equation_implied_parity(self):
        # x^2+y^2=4z^2 与 gcd=1：模 2 推出 x≡y，互质推出二者皆奇，
        # 正规化方程 a^2+b^2=2z^2 在模 4 下与互质过滤矛盾。
        node = self.assertNodeOk(gamma_of('x^2+y^2=4*z^2', 'gcd(x,y)=1'))
        self.assertEqual(node['coeffs'], ['1', '1', '-4'])
        self.assertEqual(node['content'], '2')
        self.assertEqual(node['factors'], [{'': '1'}, {'aa': '1', 'bb': '1'}])
        self.assertEqual(node['parity']['method'], 'enum')
        self.assertEqual(node['coprime'], {'method': 'ref', 'ref': 1})
        # 新鲜有符号坐标：a、b 不在原作用域，v=b 声明为有符号
        self.assertEqual((node['u'], node['v']), ('a', 'b'))
        self.assertIs(node['v_signed'], True)

    def test_scaled_coefficients_normalized(self):
        # 带系数缩放 (2,2,-8) 经本原归一与内容约分后与上例同形
        node = self.assertNodeOk(gamma_of('2*x^2+2*y^2=8*z^2', 'gcd(x,y)=1'))
        self.assertEqual(node['coeffs'], ['1', '1', '-4'])
        self.assertEqual(node['content'], '2')

    def test_unequal_coefficients(self):
        # 1*x^2+3*y^2=8*z^2：系数不等，展开约公因子 4 后模 8/4 排除
        node = self.assertNodeOk(gamma_of('x^2+3*y^2=8*z^2', 'gcd(x,y)=1'))
        self.assertEqual(node['coeffs'], ['1', '3', '-8'])
        self.assertEqual(node['content'], '4')
        self.assertEqual(node['factors'][1], {'aa': '1', 'ab': '-1', 'bb': '1'})

    def test_difference_factor_is_signed_v(self):
        # 差情形正规化乘积的第一因子是 v 本身（有符号，不得当作正数）；
        # z 为奇数由显式余数 2|z-1 给出并被下游同余实际消费。
        node = self.assertNodeOk(
            gamma_of('x^4-y^4=8*z^2', 'gcd(x,y)=1', '2|z-1'))
        self.assertEqual(node['factors'], [{'b': '1'}, {'aaa': '1', 'abb': '1'}])
        self.assertIn(2, node['downstream']['premises'])

    def test_odd_sum_factor_is_u(self):
        # 奇次和情形第一因子为 u；附加等式 z=1 来自前提并被下游消费
        node = self.assertNodeOk(
            gamma_of('x^3+y^3=4*z^2', 'gcd(x,y)=1', 'z=1'))
        self.assertEqual(node['factors'], [{'a': '1'}, {'aa': '1', 'bb': '3'}])
        self.assertIn(2, node['downstream']['premises'])

    def test_explicit_residues_parity(self):
        # 显式余数 2|x-1、2|y-1 直接给出同奇偶（无须互质）
        node = self.assertNodeOk(
            gamma_of('x^2+y^2=4*z^2', '2|x-1', '2|y-1'))
        self.assertEqual(node['parity'], {'method': 'explicit', 'refs': [1, 2]})
        self.assertEqual(node['coprime'], {'method': 'none'})

    def test_explicit_difference_parity_with_gcd(self):
        node = self.assertNodeOk(
            gamma_of('x^2+y^2=4*z^2', '2|x-y', 'gcd(x,y)=1'))
        self.assertEqual(node['parity'], {'method': 'explicit', 'refs': [1]})

    def test_constant_rhs_and_renamed_variables(self):
        # 常数右端（m=0、z=None）与变量改名都不依赖具体题目形状
        node = self.assertNodeOk(gamma_of('x^2+y^2=4', 'gcd(x,y)=1'))
        self.assertIsNone(node['z'])
        self.assertEqual(node['m'], 0)
        node = self.assertNodeOk(gamma_of('a^2+b^2=4*c^2', 'gcd(a,b)=1'))
        self.assertEqual((node['x'], node['y'], node['z']), ('a', 'b', 'c'))
        self.assertEqual((node['u'], node['v']), ('d', 'e'))

    def test_fractional_coefficients_normalized(self):
        # 源方程整体缩放 1/2：本原归一后与整系数情形同形，模枚举不得截断分数
        from fractions import Fraction
        scaled = qf.atom({'xx': Fraction(1, 2), 'yy': Fraction(1, 2),
                          'zz': Fraction(-2)}, '=')
        gamma = (scaled,) + gamma_of('gcd(x,y)=1')
        node = self.assertNodeOk(gamma)
        self.assertEqual(node['coeffs'], ['1', '1', '-4'])

    def test_neq_and_not_goals(self):
        gamma = gamma_of('gcd(x,y)=1')
        goal = qf.parse_formula('x^2+y^2!=4*z^2')
        node = self.assertNodeOk(gamma, goal)
        self.assertTrue(node['assumed_goal'])
        self.assertEqual(node['source'], 1)  # 追加的等式假设
        goal2 = qf.parse_formula('!(x^2+y^2=4*z^2)')
        node2 = self.assertNodeOk(gamma, goal2)
        self.assertTrue(node2['assumed_goal'])


class TestHalvesUnknown(unittest.TestCase):
    def test_solvable_returns_none(self):
        # (1,1,1) 满足 x^2+y^2=2z^2 且 gcd=1：不得假定无解
        self.assertIsNone(propose(gamma_of('x^2+y^2=2*z^2', 'gcd(x,y)=1'),
                                  qf.FalseF(), 'integer'))
        # (3,4,5) 本原勾股解奇偶不同：同奇偶枚举应失败
        self.assertIsNone(propose(gamma_of('x^2+y^2=z^2', 'gcd(x,y)=1'),
                                  qf.FalseF(), 'integer'))

    def test_missing_exclusions_returns_none(self):
        # 无互质/非零排除时 (0,0,0) 与同步缩放的局部赋值未被排除
        self.assertIsNone(propose(gamma_of('x^2+y^2=4*z^2'), qf.FalseF(), 'integer'))
        # 仅有同奇偶差前提时二者皆偶的赋值仍合法
        self.assertIsNone(propose(gamma_of('x^2+y^2=4*z^2', '2|x-y'),
                                  qf.FalseF(), 'integer'))

    def test_shape_mismatch_returns_none(self):
        self.assertIsNone(propose(gamma_of('x^2+y^3=4*z^2', 'gcd(x,y)=1'),
                                  qf.FalseF(), 'integer'))  # 指数不同
        self.assertIsNone(propose(gamma_of('x*y=4*z^2', 'gcd(x,y)=1'),
                                  qf.FalseF(), 'integer'))  # 混合单项式

    def test_tautological_scaled_difference_is_not_parity(self):
        # 2|2(x-y) 恒真（偶倍式），不得冒充同奇偶前提；
        # (3,4,5) 是 x^2+y^2=z^2 的本原解，搜索必须返回 None
        self.assertIsNone(propose(
            gamma_of('x^2+y^2=z^2', '2|2*x-2*y', 'gcd(x,y)=1'),
            qf.FalseF(), 'integer'))

    def test_real_domain_returns_none(self):
        self.assertIsNone(propose(gamma_of('x^2+y^2=4*z^2', 'gcd(x,y)=1'),
                                  qf.FalseF(), 'real'))


class TestHalvesTamper(unittest.TestCase):
    def setUp(self):
        self.gamma = gamma_of('x^2+y^2=4*z^2', 'gcd(x,y)=1')
        node = propose(self.gamma, qf.FalseF(), 'integer')
        self.assertIsNotNone(node)
        self.node = json.loads(json.dumps(node))

    def assertRejected(self, node, gamma=None, domain='integer', goal=None):
        with self.assertRaises(ValueError):
            qhalf.verify(node, self.gamma if gamma is None else gamma, domain,
                         qf.FalseF() if goal is None else goal)

    def test_tamper_signed_and_freshness(self):
        bad = copy.deepcopy(self.node); bad['v_signed'] = False
        self.assertRejected(bad)
        bad = copy.deepcopy(self.node); bad['v_positive'] = True  # 不得把 v 当正数
        self.assertRejected(bad)
        bad = copy.deepcopy(self.node); bad['u'] = 'x'  # 捕获原变量
        self.assertRejected(bad)
        bad = copy.deepcopy(self.node); bad['v'] = bad['u']
        self.assertRejected(bad)

    def test_tamper_source_coeffs_content_factors(self):
        for mutate in (
                lambda n: n.update(source=1),
                lambda n: n.update(coeffs=['1', '1', '-5']),
                lambda n: n.update(k=3),
                lambda n: n.update(m=3),
                lambda n: n.update(content='1'),
                lambda n: n['factors'].__setitem__(1, {'aa': '1', 'bb': '2'}),
                lambda n: n.update(u='b', v='a'),
                lambda n: n.update(assumed_goal=True),
        ):
            bad = copy.deepcopy(self.node); mutate(bad)
            self.assertRejected(bad)

    def test_tamper_parity_coprime_downstream_basis(self):
        bad = copy.deepcopy(self.node)
        bad['parity'] = {'method': 'explicit', 'refs': [1]}  # 1 是 gcd 非整除原子
        self.assertRejected(bad)
        bad = copy.deepcopy(self.node)
        bad['coprime'] = {'method': 'none'}  # 下游随即存在皆偶合法赋值
        self.assertRejected(bad)
        bad = copy.deepcopy(self.node)
        bad['downstream'] = {'kind': 'congruence', 'modulus': 8, 'premises': []}
        self.assertRejected(bad)  # basis 与已验字段不符
        bad = copy.deepcopy(self.node); bad['basis'] += ' '
        self.assertRejected(bad)

    def test_wrong_gamma_goal_domain(self):
        self.assertRejected(copy.deepcopy(self.node),
                            gamma=gamma_of('x^2+y^2=5*z^2', 'gcd(x,y)=1'))
        self.assertRejected(copy.deepcopy(self.node),
                            goal=qf.parse_formula('x^2+y^2!=4*z^2'))
        self.assertRejected(copy.deepcopy(self.node), domain='real')
        self.assertRejected(copy.deepcopy(self.node),
                            gamma=gamma_of('x^2+y^2=4*z^2'))

    def test_tamper_tautological_parity_premise(self):
        # 同奇偶差前提换成偶倍恒真式 2|2(x-y) 后原节点必须被拒；
        # 奇倍式 2|3(x-y) 仍给出同奇偶信息（见 TestHalvesProved 同类情形）
        gamma1 = gamma_of('x^2+y^2=4*z^2', '2|x-y', 'gcd(x,y)=1')
        node = propose(gamma1, qf.FalseF(), 'integer')
        self.assertIsNotNone(node)
        self.assertEqual(node['parity'], {'method': 'explicit', 'refs': [1]})
        gamma2 = gamma_of('x^2+y^2=4*z^2', '2|2*x-2*y', 'gcd(x,y)=1')
        with self.assertRaises(ValueError):
            qhalf.verify(copy.deepcopy(node), gamma2, 'integer', qf.FalseF())

    def test_verifier_does_not_import_search(self):
        src = (ROOT / 'descent' / 'qhalf.py').read_text(encoding='utf-8')
        self.assertNotIn('qhalf_search', src)
        self.assertNotIn('qsearch', src)


class TestHalvesQsearchIntegration(unittest.TestCase):
    def assertProved(self, goal, given=''):
        r = qsearch.prove(goal, given=given, domain='integer', time_budget=10.0)
        self.assertEqual(r['status'], 'proved', f'{goal!r} given={given!r}: {r}')
        self.assertIs(qcheck.verify(goal, r['certificate'], given=given,
                                    domain='integer'), True)
        cert2 = json.loads(json.dumps(r['certificate']))
        self.assertIs(qcheck.verify(goal, cert2, given=given, domain='integer'), True)
        self.assertIn('half_obstruction', rules_in(r['certificate']['proof']))
        return r

    def test_unused_outer_parameter_is_reserved(self):
        self.assertProved('forall a. (x^2+y^2!=4*z^2)', given='gcd(x,y)=1')

    def test_prove_neq_with_gcd(self):
        self.assertProved('x^2+y^2!=4*z^2', given='gcd(x,y)=1')

    def test_prove_neq_with_explicit_residues(self):
        self.assertProved('x^2+y^2!=4*z^2', given='2|x-1\n2|y-1')

    def test_prove_difference_neq(self):
        self.assertProved('x^4-y^4!=8*z^2', given='gcd(x,y)=1\n2|z-1')

    def test_prove_negation_branch(self):
        self.assertProved('!(x^2+y^2=4*z^2)', given='gcd(x,y)=1')

    def test_special_hook_direct(self):
        gamma = gamma_of('x^2+y^2=4*z^2', 'gcd(x,y)=1')
        node = qsearch._special(gamma, qf.FalseF(), 'integer',
                                time.monotonic() + 5)
        self.assertIsNotNone(node)
        self.assertIs(qhalf.verify(node, gamma, 'integer', qf.FalseF()), True)

    def test_certificate_original_binding_tamper(self):
        r = self.assertProved('x^2+y^2!=4*z^2', given='gcd(x,y)=1')
        cert = json.loads(json.dumps(r['certificate']))
        bad = copy.deepcopy(cert); bad['goal'] = 'x^2+y^2!=5*z^2'
        with self.assertRaises(ValueError):
            qcheck.verify(bad['goal'], bad, given='gcd(x,y)=1', domain='integer')
        bad = copy.deepcopy(cert)
        with self.assertRaises(ValueError):
            qcheck.verify('x^2+y^2!=4*z^2', bad, given='', domain='integer')
        bad = copy.deepcopy(cert)
        node = find_rule(bad['proof'], 'half_obstruction')
        self.assertIsNotNone(node)
        node['coeffs'] = ['9', '1', '-4']
        with self.assertRaises(ValueError):
            qcheck.verify('x^2+y^2!=4*z^2', bad, given='gcd(x,y)=1',
                          domain='integer')


if __name__ == '__main__':
    unittest.main()
