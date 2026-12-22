"""乘积序复合引理与 Vieta/见证序串联：正例、严格性拒绝、篡改重放与主入口。

数学柄（有序环，A/B/C 为任意多项式，B 须已证严格正）：
  A*B=C 且 C>0  =>  A>0；
  A*B=C 且 C<B^2 严格  =>  (B-A)*B=B^2-C>0  =>  A<B；
  A*B=C 且 C<=B(B-1)  =>  (B-A)*B=(B(B-1)-C)+B>0  =>  A<B（只用 B>0，不用整数性）。
C<=B^2 只给 A<=B；B 非负/零/负、C 非正时不得推出严格结论。
"""
import copy
import json
import unittest
from fractions import Fraction

from descent import qcheck, qroots
from descent.logic import ALL_RULES, InvalidProof
from descent.logic import verify as legacy_verify
from descent.prover import prove as legacy_prove
from descent.qdescent import verify as well_order_verify
from descent.qdescent_search import propose as well_order_propose
from descent.qformula import FalseF, parse_formula, poly_from_json
from descent.qorder import verify as qorder_verify
from descent.qorder_search import propose, propose_composite
from descent.qsearch import prove as qsearch_prove


def gamma_of(*texts):
    return tuple(parse_formula(t) for t in texts)


def proved(texts, goal_text, domain='integer'):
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


class TestCompositeProductOrder(unittest.TestCase):
    def test_A_lt_B_square_composite(self):
        proved(("(a+b)*(c+d)=e", "c+d>0", "e>0", "e<(c+d)^2"), "a+b<c+d")

    def test_positive_product_composite(self):
        proved(("(a+b)*(c+d)=e", "c+d>0", "e>0"), "a+b>0")

    def test_shifted_divisor_lt_and_le(self):
        proved(("a*(b+1)=c", "b+1>0", "c>0", "c<(b+1)^2"), "a<b+1")
        proved(("a*(b+1)=c", "b+1>0", "c>0", "c<=(b+1)*b"), "a<b+1")
        proved(("(a+1)*(b+1)=c", "b+1>0", "c>0", "c<(b+1)^2"), "a+1<b+1")

    def test_scaled_shifted_divisor(self):
        proved(("a*(2*b-c)=d", "2*b-c>0", "d>0", "d<(2*b-c)^2"), "a<2*b-c")

    def test_composite_C_sum_lt_and_le(self):
        proved(("a*b=f+g", "b>0", "f+g>0", "f+g<b^2"), "a<b")
        proved(("a*b=f+g", "b>0", "f+g>0", "f+g<=b*(b-1)"), "a<b")

    def test_le_from_B_at_least_1(self):
        proved(("a*b=c", "c>0", "c<=b*(b-1)", "b>=1"), "a<b")
        proved(("(a+b)*(c+d)=e", "c+d>=1", "e>0", "e<=(c+d)*(c+d-1)"), "a+b<c+d")

    def test_positive_domain_composite_divisor(self):
        proved(("(a+b)*(c+d)=e", "e>0", "e<(c+d)^2"), "a+b<c+d", domain='positive')

    def test_lt_does_not_need_positive_C_but_pos_goal_does(self):
        # C 的符号未给时 A<B 仍可由 C<B^2 与 B>0 得到，A>0 不能
        proved(("a*b=c", "b>0", "c<b^2"), "a<b")
        gamma, goal = gamma_of("a*b=c", "b>0", "c<b^2"), parse_formula("a>0")
        self.assertIsNone(propose_composite(gamma, goal, 'integer'))
        self.assertIsNone(propose(gamma, goal, 'integer'))

    def test_weak_bound_gives_only_le_not_lt(self):
        gamma = gamma_of("a*b=c", "b>0", "c>0", "c<=b^2")
        self.assertIsNone(propose_composite(gamma, parse_formula("a<b"), 'integer'))
        self.assertIsNone(propose(gamma, parse_formula("a<b"), 'integer'))
        proved(("a*b=c", "b>0", "c>0", "c<=b^2"), "a<=b")

    def test_nonpositive_or_negative_divisor_rejected(self):
        gamma = gamma_of("a*b=c", "b>=0", "c>0")  # 除数可为零
        self.assertIsNone(propose_composite(gamma, parse_formula("a>0"), 'integer'))
        self.assertIsNone(propose(gamma, parse_formula("a>0"), 'integer'))
        gamma2 = gamma_of("a*b=c", "b<0", "c>0")  # a 必负，与 a>0 矛盾
        self.assertIsNone(propose_composite(gamma2, parse_formula("a>0"), 'integer'))
        self.assertIsNone(propose(gamma2, parse_formula("a>0"), 'integer'))
        gamma3 = gamma_of("(a+b)*(c+d)=e", "e>0", "e<(c+d)^2")  # 未给 B>0（整数域）
        self.assertIsNone(propose_composite(gamma3, parse_formula("a+b<c+d"), 'integer'))

    def test_weak_C_gives_only_weak_A(self):
        gamma = gamma_of("a*b=c", "b>0", "c>=0")
        self.assertIsNone(propose_composite(gamma, parse_formula("a>0"), 'integer'))
        proved(("a*b=c", "b>0", "c>=0"), "a>=0")

    def test_tampered_nodes_rejected(self):
        gamma, goal, node = proved(("(a+b)*(c+d)=e", "c+d>0", "e>0", "e<(c+d)^2"), "a+b<c+d")

        def rejected(mutate):
            bad = copy.deepcopy(node)
            mutate(bad)
            with self.assertRaises(ValueError):
                qorder_verify(bad, gamma, 'integer', goal)

        rejected(lambda b: b.__setitem__('y', {'c': '1'}))
        rejected(lambda b: b.__setitem__('z', {'e': '1'}))
        rejected(lambda b: b.__setitem__('extra', 'tamper'))
        if node['product_terms']:
            rejected(lambda b: b['product_terms'][0].__setitem__('coeff', '2'))
        if node['z_sign']['evidence'].get('terms'):
            rejected(lambda b: b['z_sign']['evidence']['terms'][0].__setitem__('coeff', '2'))
        with self.assertRaises(ValueError):  # 换目标
            qorder_verify(node, gamma, 'integer', parse_formula("a+b>0"))

    def test_positive_domain_node_rejected_in_integer(self):
        gamma, goal, node = proved(("(a+b)*(c+d)=e", "e>0", "e<(c+d)^2"),
                                   "a+b<c+d", domain='positive')
        with self.assertRaises(ValueError):
            qorder_verify(node, gamma, 'integer', goal)


class TestVietaOtherRootRealBranch(unittest.TestCase):
    """真实衔接回归: 公开搜索入口 propose 产出的 well_order 分支自带
    other_root_order 乘积序附件, 经 qdescent.verify 从 plain Rest 证明
    重建 gamma 重放通过; 篡改被拒; 剥离附件的旧格式仍兼容。"""

    def setUp(self):
        self.gamma = gamma_of('x^2+y^2+1=4*x*y')
        node = well_order_propose(self.gamma, FalseF(), 'positive')
        self.assertIsNotNone(node)
        self.node = json.loads(json.dumps(node))

    def test_public_entry_branch_carries_and_verifies(self):
        self.assertIs(well_order_verify(self.node, self.gamma, 'positive', FalseF()), True)
        for br, expect in ((next(b for b in self.node['branches'] if b['larger'] == 'x'),
                            {'x': Fraction(-1), 'y': Fraction(4)}),
                           (next(b for b in self.node['branches'] if b['larger'] == 'y'),
                            {'y': Fraction(-1), 'x': Fraction(4)})):
            self.assertEqual(poly_from_json(br['other_root']), expect)
            self.assertIn('other_root_order', br)
            self.assertEqual(br['other_root_order']['rule'], 'product_order')

    def test_tampered_attachment_rejected(self):
        def rejected(mutate):
            bad = copy.deepcopy(self.node)
            mutate(bad['branches'][0]['other_root_order'])
            with self.assertRaises(ValueError):
                well_order_verify(bad, self.gamma, 'positive', FalseF())

        rejected(lambda n: n.__setitem__('y', {'x': '1', 'y': '1'}))
        rejected(lambda n: n.__setitem__('z', {'x': '1'}))
        rejected(lambda n: n.__setitem__('extra', 'tamper'))
        if self.node['branches'][0]['other_root_order']['product_terms']:
            rejected(lambda n: n['product_terms'][0].__setitem__('coeff', '2'))
        terms = self.node['branches'][0]['other_root_order']['z_sign']['evidence'].get('terms')
        if terms:
            rejected(lambda n: n['z_sign']['evidence']['terms'][0].__setitem__('coeff', '2'))
        with self.assertRaises(ValueError):  # 附件节点不能在自然域冒充 (L 可为 0)
            well_order_verify(copy.deepcopy(self.node), self.gamma, 'natural', FalseF())

    def test_old_format_without_attachment_still_verifies(self):
        old = copy.deepcopy(self.node)
        for br in old['branches']:
            br.pop('other_root_order', None)
        self.assertIs(well_order_verify(old, self.gamma, 'positive', FalseF()), True)

    def test_attachments_only_in_positive_domain(self):
        gamma_n = gamma_of('x^2+y^2+1=4*x*y')
        node_n = well_order_propose(gamma_n, FalseF(), 'natural')
        self.assertIsNotNone(node_n)
        self.assertTrue(all('other_root_order' not in b for b in node_n['branches']))
        self.assertIs(well_order_verify(node_n, gamma_n, 'natural', FalseF()), True)

    def test_solvable_case_still_no_proof(self):
        gamma3 = gamma_of('x^2+y^2+1=3*x*y')  # 有解 (1,1)，良序递降必须拒绝给出证明
        self.assertIsNone(well_order_propose(gamma3, FalseF(), 'positive'))


class TestQrootsWitnessOrder(unittest.TestCase):
    GIVEN = 'a*b=c^2;gcd(a,b)=1'

    def assert_goal(self, goal):
        proof = qroots.try_prove(goal, self.GIVEN, 'positive')
        self.assertIsNotNone(proof, goal)
        proof = json.loads(json.dumps(proof))
        self.assertIs(qroots.verify(goal, proof, self.GIVEN, 'positive'), True)
        return proof

    def test_product_order_clauses(self):
        # m<=m*n（差 m*(n-1)）、a<=a*b（差 a*(b-1)）：旧 power_compare 因差含负系数未覆盖
        p1 = self.assert_goal('exists m: exists n: (m^2=a ∧ n^2=b ∧ m*n=c ∧ m<=m*n)')
        self.assertEqual(p1['order'][0]['method'], 'product_compare')
        p2 = self.assert_goal('exists m: exists n: (m^2=a ∧ n^2=b ∧ m*n=c ∧ a<=a*b)')
        self.assertEqual(p2['order'][0]['method'], 'product_compare')

    def test_chain_cannot_upgrade_weak_product_steps(self):
        # a*b*c >= a*b >= a，b=c=1 时两处均取等。
        left, mid, right = ({m: Fraction(1)} for m in ('abc', 'ab', 'a'))
        steps = [qroots._product_entry(a, b, False, 'abc')
                 for a, b in ((left, mid), (mid, right))]
        entry = dict(method='chain', left={'abc': '1'}, right={'a': '1'},
                     strict=False, steps=steps)
        self.assertTrue(qroots._check_order_entry(entry, left, right, False, [], 'abc'))
        entry['strict'] = True
        self.assertFalse(qroots._check_order_entry(entry, left, right, False, [], 'abc'))

    def test_strict_product_claim_rejected(self):
        # n=1 时 m=m*n，严格 m<m*n 为假，不得由弱乘积证据冒充
        self.assertIsNone(qroots.try_prove(
            'exists m: exists n: (m^2=a ∧ n^2=b ∧ m*n=c ∧ m<m*n)', self.GIVEN, 'positive'))

    def test_tampered_product_entry_rejected(self):
        goal = 'exists m: exists n: (m^2=a ∧ n^2=b ∧ m*n=c ∧ m<=m*n)'
        proof = self.assert_goal(goal)

        def rejected(mutate):
            bad = copy.deepcopy(proof)
            mutate(bad['order'][0])
            with self.assertRaises(ValueError):
                qroots.verify(goal, bad, self.GIVEN, 'positive')

        rejected(lambda e: e.__setitem__('strict', True))
        rejected(lambda e: e['factor_left'].__setitem__('m', '2'))
        rejected(lambda e: e.__setitem__('factor_right', {'n': '1'}))
        rejected(lambda e: e.__setitem__('right', {'n': '1'}))


class TestMainProverEntryPoints(unittest.TestCase):
    def test_qsearch_proves_composite_and_replays(self):
        for goal, given in [
            ("a+b>0", "(a+b)*(c+d)=e;c+d>0;e>0"),
            ("a+b<c+d", "(a+b)*(c+d)=e;c+d>0;e>0;e<(c+d)^2"),
            ("a<b+1", "a*(b+1)=c;b+1>0;c>0;c<=(b+1)*b"),
        ]:
            result = qsearch_prove(goal, given, 'integer', time_budget=5)
            self.assertEqual(result['status'], 'proved', goal)
            self.assertIs(qcheck.verify(goal, result['certificate'], given, 'integer'), True)

    def test_legacy_prover_proves_composite_and_replays(self):
        for goal, given in [
            ("a+b>0", "(a+b)*(c+d)=e;c+d>0;e>0"),
            ("a+b<c+d", "(a+b)*(c+d)=e;c+d>0;e>0;e<(c+d)^2"),
            ("a<b+1", "a*(b+1)=c;b+1>0;c>0;c<=(b+1)*b"),
        ]:
            result = legacy_prove(goal, given=given, domain='integer')
            self.assertEqual(result['status'], 'proved', goal)
            self.assertEqual(result['certificate']['method'], 'PRODUCT')
            self.assertEqual(legacy_verify(goal, result['certificate'],
                                           given=given, domain='integer'), 1)

    def test_legacy_tampered_node_and_ablation(self):
        goal, given = "a+b>0", "(a+b)*(c+d)=e;c+d>0;e>0"
        result = legacy_prove(goal, given=given, domain='integer')
        self.assertEqual(result['status'], 'proved')
        bad = copy.deepcopy(result['certificate'])
        bad['steps'][-1]['node']['y'] = {'c': '1'}
        with self.assertRaises(InvalidProof):
            legacy_verify(goal, bad, given=given, domain='integer')
        off = legacy_prove(goal, given=given, domain='integer', rules=ALL_RULES - {'PRODUCT'})
        self.assertEqual(off['status'], 'unknown')
        off2 = legacy_prove(goal, given=given, domain='integer', rules=ALL_RULES - {'COMBINE'})
        self.assertEqual(off2['status'], 'unknown')  # 符号证据是前提组合，须组合规则在场

    def test_legacy_weak_bound_not_strict(self):
        result = legacy_prove("a<b", given="a*b=c;b>0;c>0;c<=b^2", domain='integer',
                              rules=ALL_RULES - {'WITNESS'}, max_depth=1)
        self.assertEqual(result['status'], 'unknown')


if __name__ == '__main__':
    unittest.main()
