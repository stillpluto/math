"""--discover 合取中间结论复用测试（自拟小题，real 域）。

缺口对照（同题同预算）：
- A=a*c>=b*d 在 given 下 discovery 可证；
- B=a*a*c*c>=b*b*d*d 单独 discovery 不可证，但以 A 为额外前提可证；
- 旧 And(A,B) 独立两侧搜索因此 UNKNOWN；修复后常规失败再经
  cut+and_intro 复用首次子证明，discovery+compose 下可证。
覆盖双向、改名、三重嵌套、蕴含/全称包裹、默认与 compose=False
消融、同预算负例、作用域/平凡门控、节点预算与超时上抛。
所有 proved 均以 qcheck.verify(..., qrep=False) 对原题复验。
"""
import time
import unittest

from descent import qcheck, qsearch
from descent.qformula import parse_formula, parse_given

GIVEN = 'a>=b\nb>=0\nc>=d\nd>=0'
A = 'a*c>=b*d'
B = 'a*a*c*c>=b*b*d*d'
C = 'a*a*a*c*c*c>=b*b*b*d*d*d'


def prove(goal, given=GIVEN, domain='real', **kw):
    return qsearch.prove(goal, given, domain, 5.0, **kw)


def disc(r):
    return r['stats']['discovery']


def assert_verified(case, goal, given, domain, r):
    case.assertEqual(r['status'], 'proved', r['stats'].get('reason'))
    case.assertIs(qcheck.verify(goal, r['certificate'], given=given,
                                 domain=domain, qrep=False), True)


def reuse_dirs(r):
    return [e.get('direction') for e in disc(r)['final_used']
            if e.get('kind') == 'and_reuse']


class AndReuseTests(unittest.TestCase):
    def test_left_to_right_reuses_first_left_proof(self):
        # 基线：A 单独可证，B 单独不可证（discovery 下）。
        assert_verified(self, A, GIVEN, 'real', prove(A, discovery=True))
        self.assertNotEqual(prove(B, discovery=True)['status'], 'proved')
        goal = f'({A}) and ({B})'
        r = prove(goal, discovery=True)
        assert_verified(self, goal, GIVEN, 'real', r)
        self.assertEqual(reuse_dirs(r), ['left_to_right'])
        self.assertEqual(disc(r)['and_reuse_actions'], 1)
        self.assertLessEqual(disc(r)['and_reuse_actions'], 4)
        self.assertEqual(r['stats']['candidates'], 0)

    def test_right_to_left_when_left_alone_fails(self):
        goal = f'({B}) and ({A})'
        r = prove(goal, discovery=True)
        assert_verified(self, goal, GIVEN, 'real', r)
        self.assertEqual(reuse_dirs(r), ['right_to_left'])

    def test_renamed_variables_transfer(self):
        goal = '(u*v>=p*q) and (u*u*v*v>=p*p*q*q)'
        given = 'u>=p\np>=0\nv>=q\nq>=0'
        r = prove(goal, given, discovery=True)
        assert_verified(self, goal, given, 'real', r)
        self.assertEqual(reuse_dirs(r), ['left_to_right'])

    def test_nested_triple_both_associations(self):
        for goal in (f'(({A}) and ({B})) and ({C})',
                     f'({A}) and (({B}) and ({C}))'):
            with self.subTest(goal=goal):
                r = prove(goal, discovery=True)
                assert_verified(self, goal, GIVEN, 'real', r)
                self.assertTrue(reuse_dirs(r))
                self.assertLessEqual(disc(r)['and_reuse_actions'], 4)

    def test_imp_and_forall_wrapped(self):
        goal = f'a>=b -> (({A}) and ({B}))'
        given = 'b>=0\nc>=d\nd>=0\na>=b'
        r = prove(goal, given, discovery=True)
        assert_verified(self, goal, given, 'real', r)
        self.assertEqual(reuse_dirs(r), ['left_to_right'])
        goal2 = ('forall a. forall b. forall c. forall d. '
                 f'b>=0 -> d>=0 -> a>=b -> c>=d -> (({A}) and ({B}))')
        r2 = prove(goal2, '', discovery=True)
        assert_verified(self, goal2, '', 'real', r2)
        self.assertEqual(reuse_dirs(r2), ['left_to_right'])

    def test_same_budget_ablations_stay_unknown(self):
        goal = f'({A}) and ({B})'
        for kw in ({}, dict(discovery=True, discovery_compose=False)):
            with self.subTest(kw=kw):
                r = prove(goal, **kw)
                self.assertNotEqual(r['status'], 'proved')
                self.assertEqual(disc(r)['and_reuse_actions']
                                 if 'and_reuse_actions' in disc(r) else 0, 0)
        # 默认普通证明不受影响。
        r = prove('a*a+b*b>=a*b', '', discovery=False)
        assert_verified(self, 'a*a+b*b>=a*b', '', 'real', r)

    def test_insufficient_or_false_lemma_not_proved(self):
        # 帮助子目标太弱（仅 a*a>=b*b）不足以推出 B：不得误证。
        r = prove(f'(a*a>=b*b) and ({B})', discovery=True)
        self.assertNotEqual(r['status'], 'proved')
        # 反向不等式为假命题：复用失败后回退反例通道，结论为
        # disproved 且证书可独立复验，不冒充 proved。
        goal = f'({A}) and (b*b*d*d>=a*a*c*c)'
        r = prove(goal, discovery=True)
        self.assertEqual(r['status'], 'disproved')
        self.assertIs(qcheck.verify(goal, r['certificate'], given=GIVEN,
                                     domain='real', qrep=False), True)
        # 前件本身为假（a*c<b*d）同样不得经复用误证。
        r = prove(f'(a*c<b*d) and ({B})', discovery=True)
        self.assertNotEqual(r['status'], 'proved')

    def test_false_left_or_branch_not_starved_by_reverse_reuse(self):
        # 独审回归：左侧合取含恒假原子且右侧为嵌套 Exists 时，反向
        # 复用不得先搜右侧 Exists 烧尽候选；便宜形状/常量假门控直接
        # 跳过本方向，Or 右支以 1 个候选正常证明。
        goal = ('((0=1) and (exists t. exists u. t*t+u*u=3)) '
                'or (exists v. v=a+b+c)')
        r = prove(goal, '', 'integer', discovery=True)
        assert_verified(self, goal, '', 'integer', r)
        self.assertEqual(r['stats']['candidates'], 1)
        self.assertEqual(disc(r)['and_reuse_actions'], 0)

    def test_node_budget_not_exceeded(self):
        goal = f'({A}) and ({B})'
        r = prove(goal, discovery=True, node_budget=5)
        self.assertNotEqual(r['status'], 'proved')
        self.assertEqual(r['stats']['reason'], 'node_budget')

    def test_deterministic(self):
        goal = f'({A}) and ({B})'
        r1 = prove(goal, discovery=True)
        r2 = prove(goal, discovery=True)
        self.assertEqual((r1['status'], r1['stats']['nodes'],
                          r1['stats']['candidates']),
                         (r2['status'], r2['stats']['nodes'],
                          r2['stats']['candidates']))


class AndReuseGateTests(unittest.TestCase):
    def _prover(self, **kw):
        kw.setdefault('discovery', True)
        return qsearch._Prover('real', time.monotonic() + 5, **kw)

    def test_helpable_scope_and_trivial_gates(self):
        prov = self._prover()
        proof = {'rule': 'atom', 'evidence': {'method': 'combination',
                 'terms': [], 'squares': [], 'offset': '0'}}
        help_f = parse_formula(A)
        other = parse_formula(B)
        # 正常帮助侧：共享变量、作用域内、非恒真。
        self.assertTrue(prov._and_reuse_helpable(
            (), ('a', 'b', 'c', 'd'), help_f, proof, other))
        # 作用域外自由变量：拒绝（cut 核验会拒绝）。
        self.assertFalse(prov._and_reuse_helpable(
            (), ('a', 'b'), help_f, proof, other))
        # 已在 gamma 中：拒绝（原搜索已有）。
        self.assertFalse(prov._and_reuse_helpable(
            (help_f,), ('a', 'b', 'c', 'd'), help_f, proof, other))
        # 假设型平凡证明：拒绝。
        self.assertFalse(prov._and_reuse_helpable(
            (), ('a', 'b', 'c', 'd'), help_f,
            {'rule': 'assumption', 'index': 0}, other))
        # 恒真原子帮助侧（零多项式等式）：拒绝。
        trivial = parse_formula('a>=a')
        self.assertFalse(prov._and_reuse_helpable(
            (), ('a', 'b', 'c', 'd'), trivial, proof, other))
        # 非纯原子/合取形状（Exists 帮助侧）：拒绝，不启动见证枚举。
        exists_help = parse_formula('exists y. y>=0 and y*y=x*x')
        self.assertFalse(prov._and_reuse_helpable(
            (), ('a', 'b', 'c', 'd', 'x'), exists_help, proof, other))
        # 常量假的目标侧：拒绝（增广前提不能使常量假原子成立）。
        self.assertFalse(prov._and_reuse_helpable(
            (), ('a', 'b', 'c', 'd'), help_f, proof, parse_formula('0=1')))
        # 纯合取帮助侧仍可复用（嵌套 And 原子叶）。
        conj_help = parse_formula(f'({A}) and (a>=b)')
        self.assertTrue(prov._and_reuse_helpable(
            (), ('a', 'b', 'c', 'd'), conj_help, proof, other))
        # 无共享变量的无关原子帮助侧：拒绝。
        unrelated = parse_formula('z*z>=0')
        self.assertFalse(prov._and_reuse_helpable(
            (), ('a', 'b', 'c', 'd', 'z'), unrelated, proof, other))

    def test_timeout_and_budget_propagate_not_swallowed(self):
        goal = parse_formula(f'({A}) and ({B})')
        proof = {'rule': 'atom', 'evidence': {'method': 'combination',
                 'terms': [], 'squares': [], 'offset': '0'}}
        # 已过期截止：增广搜索的 _tick 超时必须原样上抛。
        prov = qsearch._Prover('real', time.monotonic() - 1,
                               discovery=True)
        with self.assertRaises(qsearch._Timeout):
            list(prov._and_reuse((), ('a', 'b', 'c', 'd'), goal, 0,
                                 frozenset(), proof))
        # 节点预算为零：_Budget 原样上抛，不降为普通失败继续空转。
        prov = qsearch._Prover('real', time.monotonic() + 5,
                               node_budget=0, discovery=True)
        with self.assertRaises(qsearch._Budget):
            list(prov._and_reuse((), ('a', 'b', 'c', 'd'), goal, 0,
                                 frozenset(), proof))

    def test_late_candidate_after_self_check_discarded(self):
        # 自检通过但已过截止的候选必须丢弃：上抛 _Timeout 且不记
        # and_reuse 记录。patched search 只回一个预先取得的真实
        # 增广子证明，截止在拼装前已过期，故验证必过、截止复查必拦。
        gamma = tuple(parse_given(GIVEN))
        params = ('a', 'b', 'c', 'd')
        goal = parse_formula(f'({A}) and ({B})')
        helper = self._prover()
        lp = next(iter(helper.search(gamma, params, parse_formula(A))))
        rp = next(iter(helper.search(gamma + (parse_formula(A),), params,
                                     parse_formula(B))))
        prov = qsearch._Prover('real', time.monotonic() - 1,
                               discovery=True)
        prov.search = lambda *args: iter([rp])
        with self.assertRaises(qsearch._Timeout):
            list(prov._and_reuse_finish(
                gamma, params, goal, 0, frozenset(), ('andreuse', goal),
                parse_formula(A), lp, parse_formula(B), 'left_to_right',
                lambda other: {'rule': 'and_intro',
                               'left': {'rule': 'assumption',
                                        'index': len(gamma)},
                               'right': other}))
        self.assertEqual(prov.discovery_summary()['records'], [])


if __name__ == '__main__':
    unittest.main()
