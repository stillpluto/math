"""通用整数见证构造：欧几里得行约化事实（euclid_facts 续延节点）、
整除商提取与联合线性见证。

正例走正常 prove/verify 入口并做 JSON 重放；篡改模板字段（归纳步定义、
基例、除法方程、度量、新鲜字母、g 模式）必须被拒；旧专用规则名与
分数缩放必须被拒；假目标（#6 回归）不得被证出。
"""
import copy
import json
import time
import unittest
from fractions import Fraction

from descent import qcheck, qsearch
from descent.qformula import FalseF, atom, parse_formula


def _find(node, rule):
    if isinstance(node, dict):
        if node.get('rule') == rule:
            return node
        for v in node.values():
            got = _find(v, rule)
            if got is not None:
                return got
    elif isinstance(node, list):
        for v in node:
            got = _find(v, rule)
            if got is not None:
                return got
    return None


class TestEuclidFacts(unittest.TestCase):
    def assertProved(self, goal, given='', domain='integer', budget=10.0):
        r = qsearch.prove(goal, given=given, domain=domain, time_budget=budget)
        self.assertEqual(r['status'], 'proved', f"{goal!r} given={given!r}: {r}")
        self.assertIs(qcheck.verify(goal, r['certificate'],
                                     given=given, domain=domain), True)
        cert2 = json.loads(json.dumps(r['certificate']))
        self.assertIs(qcheck.verify(goal, cert2, given=given, domain=domain), True)
        return r

    def assertNotProved(self, goal, given='', domain='integer', budget=5.0):
        r = qsearch.prove(goal, given=given, domain=domain, time_budget=budget)
        self.assertNotEqual(r['status'], 'proved', f"{goal!r}: {r}")
        if r['certificate'] is not None:
            self.assertIs(qcheck.verify(goal, r['certificate'],
                                         given=given, domain=domain), True)
        return r

    # --- 行约化事实 + 普通存在引入：符号裴蜀组合 ---
    def test_symbolic_bezout(self):
        r = self.assertProved(
            'forall a b d: gcd(a,b)=d => exists x: exists y: a*x+b*y=d')
        self.assertIsNotNone(_find(r['certificate']['proof'], 'euclid_facts'))

    def test_bezout_given_form(self):
        self.assertProved('exists x: exists y: a*x+b*y=d', given='gcd(a,b)=d')

    def test_bezout_coprime_one(self):
        self.assertProved(
            'forall a b: gcd(a,b)=1 => exists x: exists y: a*x+b*y=1')

    def test_bezout_scaled_coefficients_and_rhs(self):
        self.assertProved(
            'forall a b d: gcd(a,b)=d => exists x: exists y: (2*a)*x+(2*b)*y=2*d')
        self.assertProved(
            'forall a b d: gcd(6*a,10*b)=2*d => '
            'exists x: exists y: (6*a)*x+(10*b)*y=2*d')

    def test_bezout_swapped_premise_and_polynomials(self):
        self.assertProved('exists x: exists y: a*x+b*y=d', given='gcd(b,a)=d')
        self.assertProved(
            'forall a b d: gcd(a+1,b)=d => exists x: exists y: (a+1)*x+b*y=d')

    def test_bezout_inside_connectives(self):
        self.assertProved(
            'forall a b d: gcd(a,b)=d => '
            '((exists x: exists y: a*x+b*y=d) ∧ (exists z: z=d))')

    def test_false_bezout_not_proved(self):
        self.assertNotProved(
            'forall a b d: gcd(a,b)=d => exists x: exists y: a*x+b*y=d+1')
        self.assertNotProved(
            'forall a b d: gcd(a,b)=d => exists x: exists y: a*x+b*y=2*d+1')

    def test_forbidden_fractional_scaling_regressions(self):
        # #6 回归：有理缩放冒充整数见证不得证明
        self.assertNotProved('exists x: exists y: 2*x+2*y=1',
                             given='gcd(2,2)=2', budget=4.0)
        self.assertNotProved(
            'forall a b d: gcd(a,b)=d => '
            'exists x: exists y: (2*a)*x+(2*b)*y=d', budget=4.0)

    def test_bezout_wrong_domains_not_proved(self):
        self.assertNotProved(
            'forall a b d: gcd(a,b)=d => exists x: exists y: a*x+b*y=d',
            domain='natural')
        self.assertNotProved(
            'forall a b d: gcd(a,b)=d => exists x: exists y: a*x+b*y=d',
            domain='positive')
        self.assertNotProved(
            'forall a b d: gcd(a,b)=d => exists x: exists y: a*x+b*y=d',
            domain='real')

    # --- 双向链与验收原式 ---
    def test_combo_to_gcd_divides(self):
        r = self.assertProved('gcd(a,b)|c', given='a*x+b*y=c')
        # fresh 模式必须真实可用（g 字母不得与 forbidden 自身重合拒绝）
        fresh_nodes = []

        def _collect(node):
            if isinstance(node, dict):
                if node.get('rule') == 'euclid_facts' and 'fresh' in node.get('g', {}):
                    fresh_nodes.append(node)
                for v in node.values():
                    _collect(v)
            elif isinstance(node, list):
                for v in node:
                    _collect(v)

        _collect(r['certificate']['proof'])
        self.assertTrue(fresh_nodes, '应含 fresh 模式 euclid_facts 节点')
        self.assertProved(
            '(exists x: exists y: a*x+b*y=c) => gcd(a,b)|c',
            given='a!=0 ∨ b!=0')

    def test_gcd_divides_to_combo(self):
        self.assertProved(
            'gcd(a,b)|c => exists x: exists y: a*x+b*y=c',
            given='a!=0 ∨ b!=0')

    def test_main_01_original(self):
        # 验收原式（仅测试文件出现；求解器不复制其信息）
        self.assertProved(
            '((exists x: exists y: a*x+b*y=c) => gcd(a,b)|c) ∧ '
            '(gcd(a,b)|c => exists x: exists y: a*x+b*y=c)',
            given='a!=0 ∨ b!=0')

    # --- 常系数与联合见证 ---
    def test_big_constant_bezout(self):
        self.assertProved('exists x: exists y: 101*x+57*y=1')
        self.assertProved('exists x: exists y: 101*x-57*y=1')
        self.assertNotProved('exists x: exists y: 6*x+10*y=3')

    def test_quotient_sum(self):
        self.assertProved('exists y: b+c=a*y', given='a|b\na|c')
        self.assertProved(
            'forall a b c: (a|b) => (a|c) => exists y: b+c=a*y')

    def test_two_step_chain_joint_witness(self):
        self.assertProved(
            'forall a b q r s t: (a=q*b+r) => (b=s*r+t) => '
            'exists y: exists z: a*y+b*z=t')

    # --- 篡改拒绝 ---
    def _bezout_cert(self):
        return self.assertProved(
            'exists x: exists y: a*x+b*y=d', given='gcd(a,b)=d')['certificate']

    def _assert_tamper_rejected(self, cert, mutate):
        bad = copy.deepcopy(cert)
        node = _find(bad['proof'], 'euclid_facts')
        self.assertIsNotNone(node)
        mutate(node)
        with self.assertRaises(ValueError):
            qcheck.verify(bad['goal'], bad, given=bad['given'], domain='integer')

    def test_tamper_euclid_facts_fields_rejected(self):
        cert = self._bezout_cert()
        node0 = _find(cert['proof'], 'euclid_facts')
        qn = node0['step']['quotient']
        other = 'z' if qn != 'z' else 'w'

        def m_step_s(node):
            node['step']['s'] = {}

        def m_step_h_fraction(node):
            node['step']['h'] = {qn: '1/2'}

        def m_base_neg(node):
            node['base']['neg']['s'] = {'': '1'}

        def m_base_nonneg_fraction(node):
            node['base']['nonneg']['s'] = {'': '1/2'}

        def m_divmod(node):
            node['step']['divmod']['equation'] = {}

        def m_measure(node):
            node['step']['measure']['after'] = {}

        def m_quotient(node):
            node['step']['quotient'] = other

        def m_fresh_collision(node):
            node['fresh']['s'] = 'a'

        def m_g_mode(node):
            node['g'] = {'poly': {'': '1/2'}}

        def m_old_rule_name(node):
            node['rule'] = 'euclid_combination'

        def m_base_const_wrong(node):
            node['base']['nonneg']['s'] = {'': '2'}

        def m_step_swap(node):
            node['step']['s'], node['step']['t'] = \
                node['step']['t'], node['step']['s']

        for mutate in (m_step_s, m_step_h_fraction, m_base_neg,
                       m_base_nonneg_fraction, m_divmod, m_measure,
                       m_quotient, m_fresh_collision, m_g_mode,
                       m_old_rule_name, m_base_const_wrong, m_step_swap):
            with self.subTest(mutate=mutate.__name__):
                self._assert_tamper_rejected(cert, mutate)

    def test_falsef_atom_branch_reachable(self):
        # FalseF 分支必须可达，不得被 _poly_eq_combination 的插入
        # 吞为死代码（与 TestAtomProofBranchOrder 互补：实数域与公开证明）
        from descent.qformula import FalseF, parse_given
        gamma = tuple(parse_given('a^2+1=0'))
        prover = qsearch._Prover('real', time.monotonic() + 5)
        node = prover.atom_proof(gamma, ('a',), FalseF())
        self.assertIsNotNone(node)
        self.assertTrue(qcheck._Verifier('real').verify_node(
            node, gamma, ('a',), FalseF()))
        self.assertProved('¬(exists y: y^2=-1)', domain='real')
        self.assertProved('¬(exists y: y^2=-1)', domain='integer')

    def test_verify_independent_of_generator(self):
        # 生成侧失效/出错时，独立核验既有正确证书仍成功；错误基例与
        # 错误递推在生成器失效状态下仍被拒绝（核验不依赖生成答案表）
        cert = self._bezout_cert()
        from descent import qeuclid

        def boom(*args, **kwargs):
            raise AssertionError('verifier must not call the generator')

        saved = (qeuclid._base_defs, qeuclid._step_defs, qeuclid.build_facts)
        try:
            qeuclid._base_defs = boom
            qeuclid._step_defs = boom
            qeuclid.build_facts = boom
            self.assertIs(qcheck.verify(cert['goal'], cert,
                                         given=cert['given'],
                                         domain='integer'), True)
            bad = copy.deepcopy(cert)
            node = _find(bad['proof'], 'euclid_facts')
            node['base']['neg']['h'] = {'': '1'}
            with self.assertRaises(ValueError):
                qcheck.verify(bad['goal'], bad, given=bad['given'],
                              domain='integer')
            bad2 = copy.deepcopy(cert)
            node2 = _find(bad2['proof'], 'euclid_facts')
            node2['step']['k'] = {}
            with self.assertRaises(ValueError):
                qcheck.verify(bad2['goal'], bad2, given=bad2['given'],
                              domain='integer')
        finally:
            qeuclid._base_defs, qeuclid._step_defs, qeuclid.build_facts = saved

    def test_tamper_then_witness_rejected(self):
        cert = self._bezout_cert()
        bad = copy.deepcopy(cert)
        node = _find(bad['proof'], 'euclid_facts')
        intro = _find(node['then'], 'exists_intro')
        self.assertIsNotNone(intro)
        intro['witness'] = {'': '7'}
        with self.assertRaises(ValueError):
            qcheck.verify(bad['goal'], bad, given=bad['given'], domain='integer')

    def test_tamper_divides_elim_ref_rejected(self):
        r = self.assertProved('exists y: b+c=a*y', given='a|b\na|c')
        bad = copy.deepcopy(r['certificate'])
        node = _find(bad['proof'], 'divides_elim')
        self.assertIsNotNone(node)
        node['ref'] = 1 - node['ref']
        with self.assertRaises(ValueError):
            qcheck.verify(bad['goal'], bad, given=bad['given'], domain='integer')


class TestAtomProofBranchOrder(unittest.TestCase):
    """定向回归：_atom_proof_inner 的 FalseF 分支须在多项式等式组合
    方法之前恢复原顺序，不得被误置于其 return 之后成为死代码。"""

    def test_falsef_clash_proof_restored(self):
        prover = qsearch._Prover('integer', time.monotonic() + 10)
        gamma = (parse_formula('a=1'), parse_formula('a=2'))
        node = prover.atom_proof(gamma, ('a',), FalseF())
        self.assertIsNotNone(node)
        self.assertIsNot(
            qcheck._Verifier('integer').verify_node(
                node, gamma, ('a',), FalseF()), False)

    def test_poly_eq_combination_still_reachable(self):
        prover = qsearch._Prover('integer', time.monotonic() + 10)
        gamma = (parse_formula('a+b=e'), parse_formula('a-b=f'))
        params = ('a', 'b', 'e', 'f')
        target = {'a': Fraction(2), 'e': Fraction(-1), 'f': Fraction(-1)}
        node = prover._poly_eq_combination(gamma, params, target)
        self.assertIsNotNone(node)
        self.assertEqual(node['rule'], 'eq_combination')
        self.assertIsNot(
            qcheck._Verifier('integer').verify_node(
                node, gamma, params, atom(target, '=')), False)


class TestPureAffineReuseFallback(unittest.TestCase):
    """纯仿射复用须回单个联合见证元组：调用方以 joint[0] 取单个见证
    多项式；联合组超过节点/全局预算时回落单变量枚举，不得抛异常。"""

    GOAL = 'forall a b. exists y z. y+z=a+b and y-z=a-b'

    def test_reuse_returns_single_tuple_of_polynomials(self):
        prover = qsearch._Prover('integer', time.monotonic() + 10)
        gamma = (parse_formula('a!=0'),)
        body = parse_formula('exists z: y+z=a+b and y-z=a-b')
        joint = prover._joint_witnesses(gamma, ('a', 'b'), body, 'y')
        self.assertIsNotNone(joint)
        self.assertEqual(len(joint), 2)
        self.assertTrue(all(isinstance(w, dict) for w in joint))
        self.assertEqual(joint[0], {'a': Fraction(1)})
        self.assertEqual(joint[1], {'b': Fraction(1)})
        cands = prover.witness_candidates(body, 'y', ('a', 'b'), gamma)
        self.assertTrue(cands)
        self.assertTrue(all(isinstance(w, dict) for w in cands))

    def test_fallback_when_joint_exceeds_exists_budget(self):
        # 节点额度 1 < 联合组份数 2：联合不尝试，回落枚举仍须证出。
        r = qsearch.prove(self.GOAL, given='a!=0', domain='integer',
                          exists_budget=1)
        self.assertEqual(r['status'], 'proved', r)
        cert = json.loads(json.dumps(r['certificate']))
        self.assertIs(qcheck.verify(self.GOAL, cert, given='a!=0',
                                    domain='integer'), True)

    def test_fallback_when_joint_exceeds_global_budget(self):
        # 全局额度 1 < 联合组份数 2：回落枚举以 witness_budget 熔断，
        # 只记 UNKNOWN，不抛异常、不冒充反例。
        r = qsearch.prove(self.GOAL, given='a!=0', domain='integer',
                          witness_budget=1)
        self.assertEqual(r['status'], 'unknown', r)
        self.assertIsNone(r['certificate'])
        self.assertEqual(r['stats']['candidates'], 1)
        self.assertEqual(r['stats']['reason'], 'witness_budget')


class TestSchedulingRegression(unittest.TestCase):
    """调度回归：平凡析取分支与精确线性见证须优先于复杂/猜测候选，
    在小预算下不得退化（预算不变，仅调整尝试次序）。"""

    def _assert_proved(self, goal, given='', domain='integer', **kw):
        r = qsearch.prove(goal, given, domain, **kw)
        self.assertEqual(r['status'], 'proved', f"{goal!r}: {r}")
        cert = json.loads(json.dumps(r['certificate']))
        self.assertIs(qcheck.verify(goal, cert, given=given,
                                    domain=domain), True)
        return r

    def test_or_trivial_left_uses_no_candidates(self):
        r = self._assert_proved(
            "(0=0) ∨ (exists x: exists y: x^2+y^2=a)")
        self.assertEqual(r['stats']['candidates'], 0)

    def test_or_given_left_uses_no_candidates(self):
        r = self._assert_proved(
            "(a=b) ∨ (exists x: exists y: x^2+y^2=a)", given='a=b')
        self.assertEqual(r['stats']['candidates'], 0)

    def test_prime_exact_linear_witness_within_budget_one(self):
        r = self._assert_proved(
            'exists x: x=p+1', given='is_prime(p)', witness_budget=1)
        self.assertEqual(r['stats']['candidates'], 1)

    def test_gcd_exact_linear_witness_within_budget_one(self):
        r = self._assert_proved(
            'exists x: x=a+1', given='gcd(a,b)=d', witness_budget=1)
        self.assertEqual(r['stats']['candidates'], 1)


if __name__ == '__main__':
    unittest.main()
