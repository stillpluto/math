"""qwitness_poly 多项式见证提议测试（自拟跨结构题，不依赖外部题集）。

覆盖：参数系数一次式的精确整商（含系数可为零求值、非整除跳过）、
判别式为多项式平方时的两根与选择、合取/蕴涵后件/嵌套量词中的
真子目标、蕴涵前件与否定位置的伪目标排除、分数候选的域引用、
与已有池候选的重叠去重、discovery 下经 _try_witness 的真实计费
与最终 qcheck 重放、共享时间切片计时与迟到丢弃、默认关不变。
"""
import copy
import time
import unittest
from fractions import Fraction

from descent import qwitness_poly, qcheck, qsearch
from descent.qformula import atom, parse_formula, parse_given, prepare
from descent.qwitness_poly import _divide_exact, poly_square_root, poly_witnesses
from descent.statement import mul


def cands(text, var='v', params=('a', 'b'), gamma=(), domain='integer'):
    return poly_witnesses(parse_formula(text), var, params, gamma, domain)


def prove(goal, given='', domain='integer', **kw):
    kw.setdefault('recurrence', False)
    kw.setdefault('invariants', False)
    return qsearch.prove(goal, given, domain, 5.0, **kw)


def disc(r):
    return r['stats']['discovery']


def assert_verified(case, goal, given, domain, r):
    case.assertEqual(r['status'], 'proved', r['stats'].get('reason'))
    case.assertIs(qcheck.verify(goal, r['certificate'], given=given,
                                 domain=domain, qrep=False), True)


def cert_witnesses(cert):
    out = []

    def walk(node):
        if isinstance(node, dict):
            if node.get('rule') == 'exists_intro':
                out.append(node.get('witness'))
            for value in node.values():
                walk(value)
        elif isinstance(node, list):
            for value in node:
                walk(value)

    walk(cert['proof']['tree'])
    return out


class GenerationTests(unittest.TestCase):
    def test_linear_polynomial_coefficient_exact_quotient(self):
        self.assertEqual(cands('(a+b)*v+(a+b)*a*b=0'),
                         [{'ab': Fraction(-1)}])
        self.assertEqual(cands('(a+b)*v-(a+b)*(a*a+b)=0 and v>=0'),
                         [{'aa': Fraction(1), 'b': Fraction(1)}])

    def test_coefficient_can_evaluate_zero_but_identity_holds(self):
        # A=x 在 x=0 处取零，但 A*v+B 有商多项式恒等式 -y。
        self.assertEqual(cands('x*v+x*y=0', params=('x', 'y')),
                         [{'y': Fraction(-1)}])
        # A=x、B=1 无多项式商：跳过而非造伪候选。
        self.assertEqual(cands('x*v+1=0', params=('x', 'y')), [])

    def test_zero_coefficient_independent_and_high_degree_skipped(self):
        self.assertEqual(cands('a=0'), [])
        self.assertEqual(cands('(a-a)*v+b=0'), [])
        self.assertEqual(cands('v*v*v+a=0'), [])

    def test_imp_consequent_required_premise_is_pseudo(self):
        got = cands('(a*v+a*c=0) => ((a+b)*v+(a+b)*a*b=0 and v>=0)',
                    params=('a', 'b', 'c'))
        self.assertEqual(got, [{'ab': Fraction(-1)}])

    def test_not_pseudo_excluded_double_negation_required(self):
        got = cands('not (a*v+a*c=0) and (a+b)*v+(a+b)*a*b=0',
                    params=('a', 'b', 'c'))
        self.assertEqual(got, [{'ab': Fraction(-1)}])
        got = cands('not not ((a+b)*v+(a+b)*a*b=0)')
        self.assertEqual(got, [{'ab': Fraction(-1)}])

    def test_or_branches_are_optional_proposals(self):
        got = cands('((a+b)*v+(a+b)*a*b=0) or (a*v+a*c=0)',
                    params=('a', 'b', 'c'))
        self.assertEqual(got, [{'ab': Fraction(-1)}, {'c': Fraction(-1)}])

    def test_nested_exists_inner_var_excluded_at_outer_level(self):
        got = cands('exists u. ((a+b)*v+(a+b)*a*b=0 '
                    'and (a+b)*u+(a+b)*c=0)', params=('a', 'b', 'c'))
        self.assertEqual(got, [{'ab': Fraction(-1)}])

    def test_nested_forall(self):
        # 与 forall 变量无关的等式仍是普遍义务；含 forall 变量的
        # 等式在当前层不是只含当前见证与参数，跳过。
        self.assertEqual(
            cands('forall t. (a+b)*v+(a+b)*a*b=0', params=('a', 'b')),
            [{'ab': Fraction(-1)}])
        self.assertEqual(cands('forall t. t*v+t*a*b=0', params=('a', 'b')),
                         [])

    def test_other_free_var_excluded_and_duplicate_atoms_deduped(self):
        got = cands('(a+b)*v+(a+b)*a*b=0 and t*v+t*c=0', params=('a', 'b'))
        self.assertEqual(got, [{'ab': Fraction(-1)}])
        got = cands('(a+b)*v+(a+b)*a*b=0 and (a+b)*v+(a+b)*a*b=0')
        self.assertEqual(got, [{'ab': Fraction(-1)}])

    def test_quadratic_two_roots(self):
        got = cands('(v-a*b)*(v-(a*a+b))=0')
        self.assertEqual(got, [{'aa': Fraction(1), 'b': Fraction(1)},
                               {'ab': Fraction(1)}])
        self.assertEqual(cands('v*v-(a+b)*v+a*b=0'),
                         [{'a': Fraction(1)}, {'b': Fraction(1)}])

    def test_quadratic_non_square_discriminant(self):
        self.assertEqual(cands('v*v-a=0'), [])

    def test_quadratic_root_division_and_domain_filter(self):
        # 两根 a/2 与 b：整数域无引用时只提整数根 b。
        self.assertEqual(cands('(2*v-a)*(v-b)=0'), [{'b': Fraction(1)}])
        gamma = (atom({'a': Fraction(1)}, '|', 2),)
        self.assertEqual(cands('(2*v-a)*(v-b)=0', gamma=gamma),
                         [{'a': Fraction(1, 2)}, {'b': Fraction(1)}])

    def test_fractional_linear_domain_filter(self):
        self.assertEqual(cands('2*v+a*b=0'), [])
        gamma = (atom({'ab': Fraction(-1)}, '|', 2),)
        self.assertEqual(cands('2*v+a*b=0', gamma=gamma),
                         [{'ab': Fraction(-1, 2)}])
        self.assertEqual(cands('2*v+a*b=0', domain='real'),
                         [{'ab': Fraction(-1, 2)}])

    def test_poly_square_root_cases(self):
        # 系数消去例：(1+2a-2a^2)^2 的 a^2 项系数为 0，朴素半次数
        # 支撑会漏掉 a 项；首项系数规范为正时返回其相反底。
        base = {'': Fraction(1), 'a': Fraction(2), 'aa': Fraction(-2)}
        root = poly_square_root(mul(base, base))
        self.assertEqual(root, {'': Fraction(-1), 'a': Fraction(-2),
                                'aa': Fraction(2)})
        frac_base = {'': Fraction(1, 2), 'a': Fraction(1)}
        self.assertEqual(poly_square_root(mul(frac_base, frac_base)),
                         frac_base)
        self.assertIsNone(poly_square_root({'aa': Fraction(1),
                                            'b': Fraction(1)}))
        self.assertEqual(poly_square_root({}), {})

    def test_high_degree_exact_quotient_still_reached(self):
        got = cands('(a*a*a+2*a+1)*v'
                    '-(a*a*a+2*a+1)*(a*a*a*a*a+a*a+2)=0', params=('a',))
        self.assertEqual(got, [{'': Fraction(2), 'aa': Fraction(1),
                                'aaaaa': Fraction(1)}])

    def test_long_division_deadline_aborts_high_degree_nonmultiple(self):
        # 严格小预算墙钟计时只作本地复现记录，不进正式断言；
        # 此处用受控时钟断言长除确实按协作截止中止（旧无截止
        # 长除不会在数步内返回 None），并以无截止工作量上限兜底。
        body = parse_formula('(z*z-a-b-c)*t=' + '*'.join(['z'] * 36))
        got = poly_witnesses(body, 't', ('a', 'b', 'c', 'z'), (),
                             'integer', deadline=time.monotonic() + 0.01)
        self.assertEqual(got, [])

        class StepClock:
            def __init__(self):
                self.now = 1000.0
                self.calls = 0

            def monotonic(self):
                self.calls += 1
                cur = self.now
                self.now += 0.01
                return cur

        clock = StepClock()
        orig_time = qwitness_poly.time
        qwitness_poly.time = clock
        self.addCleanup(setattr, qwitness_poly, 'time', orig_time)
        num = {'z' * 36: Fraction(1)}
        den = {'zz': Fraction(1), 'a': Fraction(-1),
               'b': Fraction(-1), 'c': Fraction(-1)}
        self.assertIsNone(_divide_exact(num, den, deadline=1000.05))
        self.assertLessEqual(clock.calls, 20)
        # 无截止时只靠步数/项数硬限返回 None，结果确定性可复现。
        self.assertIsNone(_divide_exact(num, den))
        self.assertLessEqual(qwitness_poly._MAX_DIVIDE_STEPS, 256)
        self.assertLessEqual(qwitness_poly._MAX_DIVIDE_TERMS, 128)

    def test_deadline_past_and_large_atom(self):
        body = parse_formula('(a+b)*v+(a+b)*a*b=0')
        self.assertEqual(
            poly_witnesses(body, 'v', ('a', 'b'), (), 'integer',
                           deadline=time.monotonic() - 1), [])
        big = {'%sv' % ('a' * i): Fraction(1) for i in range(66)}
        self.assertEqual(
            poly_witnesses(atom(big, '='), 'v', ('a',), (), 'integer'), [])


LINEAR_GOAL = 'exists v. (a+b)*v-(a+b)*(a*a+b)=0 and v>=0'
QUAD_GOAL = 'exists v. (v-a*b)*(v-(a*a+b))=0 and v*v>=a*a*b*b'


class IntegrationTests(unittest.TestCase):
    def test_linear_discovery_only_and_default_unchanged(self):
        off = prove(LINEAR_GOAL, domain='natural', discovery=False)
        self.assertEqual(off['status'], 'unknown')
        self.assertEqual(disc(off)['status'], 'disabled')
        on = prove(LINEAR_GOAL, domain='natural', discovery=True)
        assert_verified(self, LINEAR_GOAL, '', 'natural', on)
        d = disc(on)
        self.assertEqual(d['status'], 'used_in_final')
        self.assertGreaterEqual(d['local_used_in_final'], 1)
        self.assertEqual(d['branch_actions'], 0)

    def test_same_budget_comparison(self):
        first = prove(LINEAR_GOAL, domain='natural', discovery=True)
        assert_verified(self, LINEAR_GOAL, '', 'natural', first)
        budget = first['stats']['candidates']
        self.assertGreater(budget, 0)
        off = prove(LINEAR_GOAL, domain='natural', discovery=False,
                    witness_budget=budget)
        self.assertEqual(off['status'], 'unknown')
        self.assertLessEqual(off['stats']['candidates'], budget)
        on = prove(LINEAR_GOAL, domain='natural', discovery=True,
                   witness_budget=budget)
        assert_verified(self, LINEAR_GOAL, '', 'natural', on)
        self.assertLessEqual(on['stats']['candidates'], budget)

    def test_quadratic_two_root_selection(self):
        # 第一根 aa+b 不满足后件 v^2>=a^2b^2，被真实尝试淘汰；
        # 第二根 ab 进入终局证书（特征元改名后 ab 记为 ac）。
        off = prove(QUAD_GOAL, domain='integer', discovery=False)
        self.assertEqual(off['status'], 'unknown')
        on = prove(QUAD_GOAL, domain='integer', discovery=True)
        assert_verified(self, QUAD_GOAL, '', 'integer', on)
        witnesses = cert_witnesses(on['certificate'])
        self.assertIn({'ac': '1'}, witnesses)
        self.assertNotIn({'a': '1', 'cc': '1'}, witnesses)
        self.assertGreaterEqual(disc(on)['local_used_in_final'], 1)

    def test_imp_premise_subgoal(self):
        goal = ('exists v. (a>0 => ((a+b)*v-(a+b)*(a*a+b)=0 '
                'and v>=0))')
        off = prove(goal, domain='natural', discovery=False)
        self.assertEqual(off['status'], 'unknown')
        on = prove(goal, domain='natural', discovery=True)
        assert_verified(self, goal, '', 'natural', on)
        self.assertGreaterEqual(disc(on)['local_used_in_final'], 1)

    def test_gamma_premise_subgoal(self):
        given = 'a>=0\nb>=0'
        off = prove(LINEAR_GOAL, given, 'natural', discovery=False)
        self.assertEqual(off['status'], 'unknown')
        on = prove(LINEAR_GOAL, given, 'natural', discovery=True)
        assert_verified(self, LINEAR_GOAL, given, 'natural', on)
        self.assertIn({'aa': '1', 'b': '1'},
                      cert_witnesses(on['certificate']))

    def test_nested_exists_in_conjunction(self):
        goal = ('exists v. ((a+b)*v-(a+b)*(a*a+b)=0 and v>=0 '
                'and exists u. ((a+b)*u-(a+b)*(b*b+a)=0 and u>=0))')
        off = prove(goal, domain='natural', discovery=False)
        self.assertEqual(off['status'], 'unknown')
        on = prove(goal, domain='natural', discovery=True)
        assert_verified(self, goal, '', 'natural', on)
        self.assertGreaterEqual(disc(on)['local_used_in_final'], 2)

    def test_high_degree_univariate_integer_quotient(self):
        goal = ('exists v. (a*a*a+2*a+1)*v'
                '-(a*a*a+2*a+1)*(a*a*a*a*a+a*a+2)=0 '
                'and v*v=(a*a*a*a*a+a*a+2)*(a*a*a*a*a+a*a+2)')
        off = prove(goal, domain='integer', discovery=False)
        self.assertEqual(off['status'], 'unknown')
        on = prove(goal, domain='integer', discovery=True)
        assert_verified(self, goal, '', 'integer', on)
        self.assertGreaterEqual(disc(on)['local_used_in_final'], 1)

    def test_existing_success_path_not_displaced(self):
        goal = 'exists v. v*v=a*a and v=a'
        off = prove(goal, domain='integer', discovery=False)
        on = prove(goal, domain='integer', discovery=True)
        assert_verified(self, goal, '', 'integer', off)
        assert_verified(self, goal, '', 'integer', on)
        # 旧线性候选首试即成功；新候选在其后且与旧池重叠去重，
        # 故候选计数与旧路径逐项一致、无局部新增。
        self.assertEqual(on['stats']['candidates'],
                         off['stats']['candidates'])
        self.assertEqual(disc(on)['local_witnesses_added'], 0)
        self.assertEqual(disc(on)['local_used_in_final'], 0)

    def test_tampered_witness_rejected(self):
        on = prove(LINEAR_GOAL, 'a>=0\nb>=0', 'natural', discovery=True)
        assert_verified(self, LINEAR_GOAL, 'a>=0\nb>=0', 'natural', on)
        bad = copy.deepcopy(on['certificate'])

        def tamper(node):
            if isinstance(node, dict):
                if node.get('rule') == 'exists_intro':
                    node['witness'] = {'aa': '2', 'b': '1'}
                    return True
                return any(tamper(v) for v in node.values())
            if isinstance(node, list):
                return any(tamper(v) for v in node)
            return False

        self.assertTrue(tamper(bad['proof']['tree']))
        with self.assertRaises(ValueError):
            qcheck.verify(LINEAR_GOAL, bad, given='a>=0\nb>=0',
                          domain='natural', qrep=False)


class LongDivisionRegressionTests(unittest.TestCase):
    def test_long_division_does_not_starve_refutation(self):
        # 给足合理时限的重放（非墙钟紧预算断言）：discovery 下
        # 高次非整除不得吞掉反例通道，证书经 qcheck 复验。
        goal = 'exists t. (z*z-a-b-c)*t=' + '*'.join(['z'] * 36)
        r = qsearch.prove(goal, '', 'integer', 2.0, discovery=True)
        self.assertEqual(r['status'], 'disproved', r['stats'].get('reason'))
        self.assertIs(qcheck.verify(goal, r['certificate'],
                                     domain='integer', qrep=False), True)


class _FakeTime:
    def __init__(self):
        self.now = time.monotonic()

    def monotonic(self):
        return self.now

    def advance(self, delta):
        self.now += delta


class TimingAndErrorTests(unittest.TestCase):
    def _setup(self):
        goal_f = parse_formula(LINEAR_GOAL)
        gamma, wrapped, params, _ = prepare(
            goal_f, parse_given('a>=0\nb>=0'))
        prov = qsearch._Prover('natural', time.monotonic() + 5,
                               discovery=True)
        return prov, gamma, params, wrapped

    def test_generation_slice_timed_and_late_discarded(self):
        prov, gamma, params, goal = self._setup()
        fake = _FakeTime()
        orig_time = qsearch.time
        qsearch.time = fake
        self.addCleanup(setattr, qsearch, 'time', orig_time)
        start = fake.now
        prov.deadline = start + 100
        prov._disc_time_cap = 10.0
        prov._disc_time = 9.5
        calls = []
        orig = qwitness_poly.poly_witnesses

        def late(*args, **kwargs):
            calls.append(kwargs.get('deadline'))
            fake.advance(0.6)
            return [{'aa': Fraction(1), 'b': Fraction(1)}]

        self.addCleanup(setattr, qwitness_poly, 'poly_witnesses', orig)
        qwitness_poly.poly_witnesses = late
        self.assertEqual(list(prov.search(gamma, params, goal)), [])
        self.assertEqual(len(calls), 1)
        # 子截止 = now + min(共享剩余 0.5, 总剩余 100)。
        self.assertAlmostEqual(calls[0], start + 0.5, places=6)
        # 生成耗时真实计入共享时间（9.5 + 0.6），迟到结果丢弃。
        self.assertAlmostEqual(prov._disc_time, 10.1, places=6)
        self.assertEqual(prov._disc_local_added, 0)
        self.assertEqual(prov._disc_local_nodes, [])

    def test_shared_cap_exhausted_skips_generation(self):
        prov, gamma, params, goal = self._setup()
        prov._disc_time = prov._disc_time_cap
        calls = []
        orig = qwitness_poly.poly_witnesses

        def counting(*args, **kwargs):
            calls.append(1)
            return orig(*args, **kwargs)

        self.addCleanup(setattr, qwitness_poly, 'poly_witnesses', orig)
        qwitness_poly.poly_witnesses = counting
        list(prov.search(gamma, params, goal))
        self.assertEqual(calls, [])
        self.assertEqual(prov._disc_local_added, 0)

    def test_type_error_not_swallowed(self):
        prov, gamma, params, goal = self._setup()
        orig = qwitness_poly.poly_witnesses

        def boom(*args, **kwargs):
            raise TypeError('inject-poly')

        self.addCleanup(setattr, qwitness_poly, 'poly_witnesses', orig)
        qwitness_poly.poly_witnesses = boom
        with self.assertRaisesRegex(TypeError, 'inject-poly'):
            list(prov.search(gamma, params, goal))


if __name__ == '__main__':
    unittest.main()
