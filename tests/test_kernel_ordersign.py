"""乘积序隐式等式消元与正整数域平方严格性：迁移样例、双入口重放、篡改与零边界。

数学依据（有序环）：等式 E 的任意有理倍 kE 仍为零，故 XY-kE 可作乘积
右侧 Z；正整数域中非零单项式必非零（正变量之积倍非零常数），其平方
与正系数倍严格正，单项式平方和至少含一项即严格正。自然数/整数/实数
域中变量可为零，差的平方（如 (e-f)^2 当 e=f 时）也可为零，二者只能
给非严格结论。下例均为自造，与既有样例的因子、系数与等式形态不同：
差因子、展开的 AB-C=0、带系数的因子/等式/平方项。
"""
import copy
import json
import unittest

from descent import qcheck
from descent.logic import InvalidProof
from descent.logic import verify as legacy_verify
from descent.prover import prove as legacy_prove
from descent.qformula import parse_formula
from descent.qorder import verify as qorder_verify
from descent.qorder_search import propose, propose_composite
from descent.qsearch import prove as qsearch_prove


def gamma_of(*texts):
    return tuple(parse_formula(t) for t in texts)


def proved(texts, goal_text, domain='positive'):
    gamma, goal = gamma_of(*texts), parse_formula(goal_text)
    node = propose_composite(gamma, goal, domain)
    if node is None:
        raise AssertionError(f'composite 未证明 {goal_text} given={texts}')
    if node['rule'] != 'product_order' or qorder_verify(node, gamma, domain, goal) is not True:
        raise AssertionError(f'composite 节点未过核验 {goal_text}')
    if qorder_verify(json.loads(json.dumps(node)), gamma, domain, goal) is not True:
        raise AssertionError(f'composite 节点 JSON 重放失败 {goal_text}')
    node2 = propose(gamma, goal, domain)
    if node2 is None or qorder_verify(node2, gamma, domain, goal) is not True:
        raise AssertionError(f'propose 未证明 {goal_text} given={texts}')
    return gamma, goal, node


class TestEliminationMigration(unittest.TestCase):
    def test_expanded_ab_minus_sos_zero_diff_factor(self):
        # (a-b)(c+d) = e^2+f^2 写成展开的 AB-C=0；a-b 符号未知（差因子），
        # 消元生成 Z=e^2+f^2（非任一前提本身），正域中严格正给出 a-b>0。
        gamma, goal, node = proved(("(a-b)*(c+d)-e^2-f^2=0",), "a-b>0")
        self.assertEqual(node['z'], {'ee': '1', 'ff': '1'})
        self.assertEqual(node['z_sign']['op'], '>')

    def test_scaled_equation_variable_coefficients(self):
        # 等式整体带系数 5：XY-(1/5)E = (e^2+3f^2)/5，因子 (3a-2b) 带变量系数。
        gamma, goal, node = proved(("5*(3*a-2*b)*(c+d)-e^2-3*f^2=0",), "3*a-2*b>0")
        self.assertEqual(node['z'], {'ee': '1/5', 'ff': '3/5'})
        self.assertEqual(node['product_terms'], [{'ref': 0, 'coeff': '1/5'}])

    def test_variable_coefficient_divisor_monomial_square(self):
        # 除数 (c+3d) 由前提给出严格正，右侧 4e^2 由消元生成（系数 4）。
        proved(("(a-2*b)*(c+3*d)=4*e^2", "c+3*d>0"), "a-2*b>0")

    def test_eliminated_composite_rhs_not_a_single_premise(self):
        # AB-C=0 且 C=s+t 仅以两个单独正前提出现，消元后须组合才得严格正。
        proved(("(p-q)*r-s-t=0", "s>0", "t>0"), "p-q>0")


class TestZeroBoundaryAndDomainPrivilege(unittest.TestCase):
    def test_natural_sos_only_weak(self):
        texts = ("(a-b)*(c+d)=e^2+f^2", "c+d>0")
        gamma, goal = gamma_of(*texts), parse_formula("a-b>0")
        # e=f=0 时右端为 0、a-b=0，严格结论为假；弱结论成立。
        self.assertIsNone(propose_composite(gamma, goal, 'natural'))
        self.assertIsNone(propose(gamma, goal, 'natural'))
        proved(texts, "a-b>=0", domain='natural')

    def test_difference_square_never_strict(self):
        texts = ("(a-b)*(c+d)=(e-f)^2", "(e-f)^2>=0")
        gamma, goal = gamma_of(*texts), parse_formula("a-b>0")
        self.assertIsNone(propose_composite(gamma, goal, 'positive'))
        self.assertIsNone(propose(gamma, goal, 'positive'))
        proved(texts, "a-b>=0", domain='positive')

    def test_integer_real_monomial_square_not_strict(self):
        for domain in ('integer', 'real'):
            gamma = gamma_of("(a-b)*c=e^2", "c>0")
            self.assertIsNone(propose_composite(gamma, parse_formula("a-b>0"), domain))

    def test_forged_monomial_square_strict_only_positive(self):
        # 同一手工节点：e^2 的组合证据在正域为严格正，在可取零的域必须拒绝。
        gamma = gamma_of("(a-b)*c=e^2", "c>0")
        goal = parse_formula("a-b>0")
        node = {'rule': 'product_order', 'y': {'c': '1'}, 'z': {'ee': '1'},
                'product_terms': [{'ref': 0, 'coeff': '1'}],
                'y_sign': {'poly': {'c': '1'}, 'op': '>',
                           'evidence': {'kind': 'combination',
                                        'terms': [{'ref': 1, 'coeff': '1'}],
                                        'squares': [], 'offset': '0'}},
                'z_sign': {'poly': {'ee': '1'}, 'op': '>',
                           'evidence': {'kind': 'combination', 'terms': [],
                                        'squares': [{'poly': {'e': '1'}, 'coeff': '1'}],
                                        'offset': '0'}}}
        self.assertIs(qorder_verify(node, gamma, 'positive', goal), True)
        for domain in ('natural', 'integer', 'real'):
            with self.assertRaises(ValueError, msg=domain):
                qorder_verify(copy.deepcopy(node), gamma, domain, goal)

    def test_forged_difference_square_strict_rejected_positive(self):
        gamma = gamma_of("(a-b)*(c+d)=(e-f)^2", "c+d>0")
        z = {'ee': '1', 'ef': '-2', 'ff': '1'}
        node = {'rule': 'product_order', 'y': {'c': '1', 'd': '1'}, 'z': z,
                'product_terms': [{'ref': 0, 'coeff': '1'}],
                'y_sign': {'poly': {'c': '1', 'd': '1'}, 'op': '>',
                           'evidence': {'kind': 'combination',
                                        'terms': [{'ref': 1, 'coeff': '1'}],
                                        'squares': [], 'offset': '0'}},
                'z_sign': {'poly': z, 'op': '>',
                           'evidence': {'kind': 'combination', 'terms': [],
                                        'squares': [{'poly': {'e': '1', 'f': '-1'},
                                                     'coeff': '1'}],
                                        'offset': '0'}}}
        with self.assertRaises(ValueError):  # e=f 时 (e-f)^2=0，不得冒充严格正
            qorder_verify(node, gamma, 'positive', parse_formula("a-b>0"))
        weak = copy.deepcopy(node)
        weak['z_sign']['op'] = '>='
        self.assertIs(qorder_verify(weak, gamma, 'positive', parse_formula("a-b>=0")), True)


class TestTamperAndMainEntries(unittest.TestCase):
    def test_tampered_genuine_node_rejected(self):
        gamma, goal, node = proved(("(a-b)*(c+d)-e^2-f^2=0",), "a-b>0")

        def rejected(mutate):
            bad = copy.deepcopy(node)
            mutate(bad)
            with self.assertRaises(ValueError):
                qorder_verify(bad, gamma, 'positive', goal)

        rejected(lambda b: b.__setitem__('y', {'c': '1'}))
        rejected(lambda b: b.__setitem__('z', {'ee': '1'}))
        rejected(lambda b: b.__setitem__('extra', 'tamper'))
        rejected(lambda b: b['product_terms'][0].__setitem__('coeff', '2'))
        rejected(lambda b: b['z_sign']['evidence']['squares'][0].__setitem__('coeff', '2'))
        with self.assertRaises(ValueError):  # 正域节点不能在自然域重放（平方和可为零）
            qorder_verify(copy.deepcopy(node), gamma, 'natural', goal)

    def test_legacy_and_qsearch_prove_and_replay(self):
        cases = [
            ("a-b>0", "(a-b)*(c+d)-e^2-f^2=0"),
            ("3*a-2*b>0", "5*(3*a-2*b)*(c+d)-e^2-3*f^2=0"),
            ("a-2*b>0", "(a-2*b)*(c+3*d)=4*e^2;c+3*d>0"),
        ]
        for goal, given in cases:
            result = legacy_prove(goal, given=given, domain='positive')
            self.assertEqual(result['status'], 'proved', goal)
            self.assertEqual(result['certificate']['method'], 'PRODUCT')
            self.assertEqual(legacy_verify(goal, result['certificate'],
                                             given=given, domain='positive'), 1, goal)
            qresult = qsearch_prove(goal, given, 'positive', time_budget=5)
            self.assertEqual(qresult['status'], 'proved', goal)
            self.assertIs(qcheck.verify(goal, qresult['certificate'], given, 'positive'), True)

    def test_legacy_tampered_certificate_rejected(self):
        goal, given = "a-b>0", "(a-b)*(c+d)-e^2-f^2=0"
        result = legacy_prove(goal, given=given, domain='positive')
        self.assertEqual(result['status'], 'proved')
        bad = copy.deepcopy(result['certificate'])
        bad['steps'][-1]['node']['product_terms'][0]['coeff'] = '2'
        with self.assertRaises(InvalidProof):
            legacy_verify(goal, bad, given=given, domain='positive')


if __name__ == '__main__':
    unittest.main()
