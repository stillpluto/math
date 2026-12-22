"""联合见证 (qjoint) 迁移测试: 不同变量名/次数/权重/符号/参数个数。

每条 proved 证书都经未改动的 qcheck 独立重放 (含 JSON 往返);
joint 返回空或搜索失败只回落原枚举, 不得冒充反例。
"""
import json
import subprocess
import sys
import time
import unittest
from fractions import Fraction
from pathlib import Path

from descent import qcheck, qjoint, qsearch
from descent.qformula import Exists, ForAll, parse_formula
from descent.statement import replace

ROOT = Path(__file__).resolve().parents[1]


def chain_of(goal):
    """剥离外层 ForAll 后取出连续 Exists 链与正文, 参数取全称变量序。"""
    node = parse_formula(goal)
    params = []
    while isinstance(node, ForAll):
        params.append(node.var)
        node = node.body
    chain = []
    while isinstance(node, Exists):
        chain.append(node.var)
        node = node.body
    return tuple(params), tuple(chain), node


class TestJointDirect(unittest.TestCase):
    def assert_identity_tuples(self, goal, domain='integer'):
        params, chain, body = chain_of(goal)
        tuples = qjoint.joint_witnesses(params, chain, body, domain)
        self.assertTrue(tuples, goal)
        self.assertLessEqual(len(tuples), qjoint.MAX_TUPLES)
        return tuples

    def test_nested_linear_joint(self):
        tuples = self.assert_identity_tuples(
            'forall a,b. exists y,z. y+z=a+b and y-z=a-b')
        self.assertIn(({'a': Fraction(1)}, {'b': Fraction(1)}), tuples)

    def test_weighted_mixed_degrees_linear(self):
        self.assert_identity_tuples(
            'forall a,b. exists y,z. 2*y+3*z=2*a+3*b^2 and y-z=a-b^2')

    def test_param_coefficient_linear(self):
        tuples = self.assert_identity_tuples(
            'forall a,b,p,q. exists y,z. a*y+b*z=a*p+b*q and y=p')
        self.assertIn(({'p': Fraction(1)}, {'q': Fraction(1)}), tuples)

    def test_monomial_product_basis(self):
        tuples = self.assert_identity_tuples(
            'forall s,t. exists m,n. m-n=s*t and m+n=s*t')
        self.assertTrue(tuples)

    def test_separable_different_powers(self):
        self.assert_identity_tuples(
            'forall p,q,r. exists u,v. u^2+v^3=p^2*q^2+r^3')
        self.assert_identity_tuples(
            'forall a,b. exists y,z. 3*y^3-z^2=3*a^3-b^2')

    def test_high_power_rest_stripped_fully(self):
        # 高次存在因子须全部剥离: witness 单项式只能含参数字母,
        # 不得残留 y/z (回归: 旧实现只剥一个因子污染候选基)。
        params, chain, body = chain_of(
            'forall a,b. exists y,z. y^3+z^2=a^3+b^2')
        tuples = qjoint.joint_witnesses(params, chain, body, 'integer')
        self.assertTrue(tuples)
        for tup in tuples:
            for w in tup:
                self.assertTrue(set(''.join(w)) <= set(params))
                self.assertTrue(all(set(m) <= set(params) for m in w))

    def test_four_var_separable(self):
        self.assert_identity_tuples(
            'forall a,b,c,d. exists y,z,w,v. '
            'y^2+z^2+w^2+v^2=a^2+b^2+c^2+d^2')
        self.assert_identity_tuples(
            'forall a,b,c,d. exists y,z,w,v. '
            '2*y^3+z^2+w^4-v^2=2*a^3+b^2+c^4-d^2')

    def test_scalar_monomial_root(self):
        tuples = self.assert_identity_tuples(
            'forall a,b. exists y. y^2=4*a^2*b^2')
        self.assertTrue(any(w == {'ab': Fraction(2)} or w == {'ab': Fraction(-2)}
                            for (w,) in tuples))

    def test_binomial_pair_candidates(self):
        self.assert_identity_tuples(
            'forall a,b. exists y,z. y^2+z^2=(a+b)^2+(a-b)^2')
        self.assert_identity_tuples(
            'forall a,b. exists y,z. y^2+z^2=a^2+2*a*b+b^2 and z=0')

    def test_constant_construction_no_params(self):
        tuples = self.assert_identity_tuples('exists y,z. y+z=2 and y-z=0')
        self.assertEqual(tuples[0], ({'': Fraction(1)}, {'': Fraction(1)}))

    def test_mixed_product_falls_back(self):
        params, chain, body = chain_of('forall a,b. exists y,z. y*z=a*b')
        self.assertEqual(qjoint.joint_witnesses(params, chain, body, 'integer'), [])

    def test_non_equality_body_falls_back(self):
        params, chain, body = chain_of('forall a,b. exists y,z. y=a and z>b')
        self.assertEqual(qjoint.joint_witnesses(params, chain, body, 'integer'), [])

    def test_expired_deadline_returns_empty(self):
        params, chain, body = chain_of(
            'forall a,b. exists y,z. y+z=a+b and y-z=a-b')
        self.assertEqual(
            qjoint.joint_witnesses(params, chain, body, 'integer',
                                   deadline=time.monotonic() - 1), [])

    def test_too_many_exist_vars_returns_empty(self):
        params, chain, body = chain_of(
            'forall a. exists y,z,w,v,u. y=a and z=a and w=a and v=a and u=a')
        self.assertEqual(qjoint.joint_witnesses(params, chain, body, 'integer'), [])

    def test_returned_tuples_are_exact_identities(self):
        goal = 'forall a,b. exists y,z. y^2+2*z^3=a^2*b^2+2*b^3'
        params, chain, body = chain_of(goal)
        tuples = qjoint.joint_witnesses(params, chain, body, 'integer')
        self.assertTrue(tuples)
        polys = []
        # 正文为单个等式原子: 逐组代入须得零多项式。
        from descent.qformula import Atom
        for tup in tuples:
            inst = body
            self.assertIsInstance(inst, Atom)
            p = dict(inst.p)
            for var, w in zip(chain, tup):
                p = replace(p, var, w)
            polys.append(p)
            self.assertEqual(p, {})
            self.assertTrue(all(set(''.join(w)) <= set(params) for w in tup))

    def test_qjoint_does_not_import_searcher(self):
        code = ("import sys; import descent.qjoint; "
                "assert 'descent.qsearch' not in sys.modules; print('ok')")
        out = subprocess.run([sys.executable, '-c', code], cwd=str(ROOT),
                             capture_output=True, text=True, timeout=60)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertIn('ok', out.stdout)


class TestJointProve(unittest.TestCase):
    def assertProved(self, goal, given='', domain='integer', budget=8.0, **kw):
        r = qsearch.prove(goal, given=given, domain=domain,
                          time_budget=budget, **kw)
        self.assertEqual(r['status'], 'proved', f"{goal!r} dom={domain}: {r}")
        self.assertIs(qcheck.verify(goal, r['certificate'], given=given,
                                    domain=domain), True)
        cert2 = json.loads(json.dumps(r['certificate']))
        self.assertIs(qcheck.verify(goal, cert2, given=given,
                                    domain=domain), True)
        return r

    def assertUnknown(self, goal, given='', domain='integer', budget=8.0, **kw):
        r = qsearch.prove(goal, given=given, domain=domain,
                          time_budget=budget, **kw)
        self.assertEqual(r['status'], 'unknown', f"{goal!r}: {r}")
        self.assertIsNone(r['certificate'])
        return r

    def test_nested_linear_proved_costs_k_candidates(self):
        # k=2 组联合见证计 2 个全局候选 (各层各一份), 非笛卡尔积。
        r = self.assertProved('forall a,b. exists y,z. y+z=a+b and y-z=a-b')
        self.assertEqual(r['stats']['candidates'], 2)

    def test_weighted_and_monomial_basis_proved(self):
        self.assertProved(
            'forall a,b. exists y,z. 2*y+3*z=2*a+3*b^2 and y-z=a-b^2')
        self.assertProved('forall a,b. exists y,z. y+z=a*b and y-z=a*b')
        self.assertProved('forall s,t. exists m,n. m-n=s*t and m+n=s*t')

    def test_separable_nonlinear_proved(self):
        self.assertProved('forall a,b. exists y,z. y^2+z^3=a^2+b^3')
        self.assertProved('forall a,b,c. exists y,z,w. y^2+z^2+w^2=a^2+b^2+c^2')
        self.assertProved('forall a,b. exists y,z. y^2+z^2=4*a^2+9*b^2')
        self.assertProved('forall a,b. exists y,z. y^4+z^2=a^4+b^2')
        self.assertProved(
            'forall p,q,r. exists u,v. u^2+v^3=p^2*q^2+r^3')

    def test_single_monomial_root_after_original_enum(self):
        self.assertProved('forall a,b. exists y. y^2=a^2*b^2')
        self.assertProved('forall a,b. exists y. y^2=4*a^2*b^2')

    def test_binomial_pair_proved(self):
        self.assertProved(
            'forall a,b. exists y,z. y^2+z^2=(a+b)^2+(a-b)^2')
        self.assertProved(
            'forall a,b. exists y,z. y^2+z^2=a^2+2*a*b+b^2 and z=0')

    def test_three_and_four_exist_vars(self):
        self.assertProved(
            'forall a,b,c. exists y,z,w. y+z+w=a+b+c and y=a and z=b')
        self.assertProved(
            'forall a,b,c,d. exists y,z,w,v. '
            'y+z+w+v=a+b+c+d and y=a and z=b and w=c')
        # 四元可分离非线性走同一联合回溯 (步数上限内)。
        self.assertProved(
            'forall a,b,c,d. exists y,z,w,v. '
            'y^2+z^2+w^2+v^2=a^2+b^2+c^2+d^2')
        self.assertProved(
            'forall a,b,c,d. exists y,z,w,v. '
            '2*y^3+z^2+w^4-v^2=2*a^3+b^2+c^4-d^2')

    def test_domains(self):
        self.assertProved('forall a,b. exists y,z. y^2+z^2=a^2+b^2',
                          domain='natural')
        self.assertProved('forall a,b. exists y,z. y^2+z^2=a^2+b^2',
                          domain='positive')
        self.assertProved('forall a,b. exists y,z. y+z=a+b and y=a',
                          domain='positive')
        # 自然域下无解 (a=0 时须 y=-1): 联合见证被域条件拒绝后回落, 仍 unknown。
        self.assertUnknown('forall a. exists y,z. y+z=a-1 and z=0',
                           domain='natural')
        self.assertProved('forall a. exists y,z. y+z=a-1 and z=0',
                          domain='integer')

    def test_constant_construction_proved(self):
        self.assertProved('exists y,z. y+z=2 and y-z=0')

    def test_mixed_product_still_proved_by_original(self):
        # joint 不处理混合单项式; 原枚举 (y=a, z=b) 仍须成功。
        self.assertProved('forall a,b. exists y,z. y*z=a*b')

    def test_impossible_identities_not_proved(self):
        self.assertUnknown('forall a,b. exists y,z. y^2+z^2=a^2+b^2+1')
        self.assertUnknown('exists y. y^2=2', domain='integer')
        self.assertUnknown('forall a,b. exists y,z. y^2+z^2=a+b')

    def test_budgets_not_enlarged(self):
        # 无恒等见证的嵌套题: 全局预算语义与原版一致 (不被联合尝试绕过)。
        r = qsearch.prove('forall x. exists y,z. y^3+z^3=x', witness_budget=5)
        self.assertEqual((r['status'], r['stats']['candidates'],
                          r['stats']['reason']),
                         ('unknown', 5, 'witness_budget'))
        # 单变量本节点熔断优先于事后联合: exists_budget=3 时不得补证。
        r = self.assertUnknown('forall a,b. exists y. y^2=a^2*b^2',
                               exists_budget=3)
        self.assertGreaterEqual(r['stats']['reasons']['exists_budget'], 1)
        self.assertEqual(r['stats']['candidates'], 3)

    def test_joint_witness_budget_below_k_falls_back(self):
        # k=2 组见证需 2 份全局额度: witness_budget=1 不越界联合,
        # 回落原枚举并以 witness_budget 熔断 (candidates=1)。
        r = self.assertUnknown(
            'forall a,b. exists y,z. y+z=a+b and y-z=a-b', witness_budget=1)
        self.assertEqual(r['stats']['candidates'], 1)
        self.assertGreaterEqual(r['stats']['reasons']['witness_budget'], 1)
        r = self.assertProved(
            'forall a,b. exists y,z. y+z=a+b and y-z=a-b', witness_budget=2)
        self.assertEqual(r['stats']['candidates'], 2)
        # 本节点 exists_budget=1 同理不足整组 k=2: 不联合, 原枚举熔断。
        r = self.assertUnknown(
            'forall a,b. exists y,z. y+z=a+b and y-z=a-b', exists_budget=1)
        self.assertGreaterEqual(r['stats']['reasons']['exists_budget'], 1)

    def test_tampered_joint_certificate_rejected(self):
        goal = 'forall a,b. exists y,z. y+z=a+b and y-z=a-b'
        cert = json.loads(json.dumps(
            self.assertProved(goal)['certificate']))

        def find(node):
            if isinstance(node, dict):
                if node.get('rule') == 'exists_intro':
                    return node
                for v in node.values():
                    got = find(v)
                    if got is not None:
                        return got
            elif isinstance(node, list):
                for v in node:
                    got = find(v)
                    if got is not None:
                        return got
            return None

        node = find(cert['proof'])
        self.assertIsNotNone(node)
        node['witness'] = {'': '7'}
        with self.assertRaises(ValueError):
            qcheck.verify(goal, cert, domain='integer')


if __name__ == '__main__':
    unittest.main()
