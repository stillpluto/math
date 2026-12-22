"""第十一阶段 11.6：独立审查 8 项测试的永久回归（自有变体构造）。

禁止修改根目录独立测试文件；此处用独立构造的同类变体固化
每类缺陷的修复：分母符号不变性、递降正整数域门禁、零整体因子、
叶子不得自设目标为前提、空赋值划分、分类不得收紧无关变量域、
和度量全部分量链核查框架（经独立测试原例覆盖，此处补证书级变体）。
"""
import copy
import unittest

from descent.proofcheck import encode_poly, verify, InvalidProof
from descent.proofplan import verify_tree
from descent.unified import prove_unified
from tests.ntdata import divides, eq

FLT = 'x^4+y^4!=z^4'


class Phase116RegressionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.valid = prove_unified(FLT, domain='positive',
                                  time_budget=10)['certificate']

    def reject(self, cert, goal=None, domain=None, given=''):
        with self.assertRaises(InvalidProof):
            verify(goal or cert['goal'], cert, given,
                   domain or cert['domain'])

    def test_valid_flt4_control(self):
        self.assertIsNotNone(self.valid)
        verify(FLT, self.valid, domain='positive')

    def test_denominator_sign_not_assumed(self):
        # y=-2 使 1/y<0；分母 y 在 y>=-3 下不可判非负，不得通分证明
        result = prove_unified('1/y>=0', 'y>=-3,y=-2', 'real', 5)
        self.assertIn(result['status'], ('unknown', 'disproved'))
        # 正控制：分母恒正（y=x^2+1 型）时通分合法，命题可证路径不被误杀
        ok = prove_unified('1/(x^2+1)>=0', '', 'real', 10)
        self.assertEqual(ok['status'], 'proved')

    def test_descent_rejected_over_integer_domain(self):
        cert = copy.deepcopy(self.valid)
        cert['domain'] = 'integer'
        self.reject(cert, domain='integer')

    def test_zero_factor_rejected(self):
        cert = copy.deepcopy(self.valid)
        cert['goal'] = '0!=0'
        cert['proof']['factor'] = '0'
        # goal 与原题一致性须先行通过：用 FLT 目标但因子为零同样拒绝
        cert2 = copy.deepcopy(self.valid)
        cert2['proof']['factor'] = '0'
        self.reject(cert2)
        self.reject(cert, goal='0!=0', domain='positive')

    def test_leaf_cannot_assume_goal_variant(self):
        goal = divides({'': 2}, {'x': 1})
        dom = {'x': 'int'}
        root = dict(id=0, kind='goal', goal=goal, domains=dom, context=[],
                    status='proved', children=[1])
        leaf = dict(id=1, kind='leaf', goal=goal, domains=dom,
                    context=[goal], status='proved', children=[],
                    certificate=dict(givens=[goal], steps=[], domains=dom,
                                     target=0))
        tree = dict(givens=[], domains=dom, target=goal, root=0,
                    nodes=[root, leaf])
        ok, fully, errors = verify_tree(tree)
        self.assertFalse(fully)
        self.assertFalse(ok)

    def test_empty_valuation_partition_variant(self):
        x = encode_poly({'x': 1})
        eqx = dict(kind='eq', poly=encode_poly({'x': 1, '': -1}))
        steps = [dict(rule='nonzero_of_posint_coeff', premises=[],
                      aux=dict(poly=x), fact=dict(kind='nonzero', poly=x)),
                 dict(rule='case_false', premises=[1],
                      aux=dict(prime=3, modulus=0, branches={}, expr=x),
                      fact=dict(kind='false'))]
        nt = dict(givens=[eqx], domains={'x': 'posint'}, steps=steps, target=2)
        cert = dict(goal='x!=1', domain='positive', given=[],
                    proof=dict(rule='nt_kernel', kernel_cert=nt))
        with self.assertRaises(InvalidProof):
            verify('x!=1', cert, domain='positive')

    def test_split_cannot_restrict_unrelated_variable_variant(self):
        # z 在两支中被自行收紧为 nnint，x^2+z>=0 在整数域为假（x=0,z=-1）
        cases = [dict(pattern=k, new_var='t', subst=encode_poly(s),
                      domains={'t': 'nnint', 'z': 'nnint'},
                      child=dict(rule='coeff', multiplier=None))
                 for k, s in [('pos', {'t': 1}), ('neg', {'t': -1, '': -1})]]
        cert = dict(goal='x^2+z>=0', domain='integer', given=[],
                    proof=dict(rule='case_split', split='sign_int', var='x',
                               cases=cases))
        with self.assertRaises(InvalidProof):
            verify('x^2+z>=0', cert, domain='integer')

    def test_sum_measure_all_chains_checked(self):
        cert = copy.deepcopy(self.valid)

        def corrupt(node):
            if 'action' not in node:
                return 0
            action = node['action']
            if action[0] == 'MIN' and len(action) == 3:
                # 把单链度量包装为和度量，并损坏第二条分量链；
                # 和度量必须逐条验证所有分量链（禁止 any 短路跳过）
                endpoint = action[2][-1][2]
                chains = {endpoint: action[2], 'x': [['bogus', '<', 'bogus2']]}
                node['action'] = ['MIN', action[1], chains,
                                  dict(kind='sum', vars=[endpoint, 'x'])]
                return 1
            return sum(corrupt(v) for v in node['branches'].values())

        self.assertGreater(corrupt(cert['proof']['cert']['tree']), 0)
        self.reject(cert)


if __name__ == '__main__':
    unittest.main()
