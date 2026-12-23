"""差分轨道搜索 (qinvsearch) 定向测试。

覆盖：逐类最少分类搜索、变量改名、natural/positive 边界、不同次数
与多见证耦合、fit_family 在见证迅速增大时的消元开根/整根/双半索引、
evaluate_certificate 先核验后求值、篡改/漏类/错基点拒绝、关闭消融、
显式小预算与域/前提门控、内部核验失败不冒充结论。所有 proved 结论
均以 qcheck.verify 按原题复核；无 skip。
"""
import copy
import json
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from descent import qcheck, qinvsearch, qsearch
from descent.qformula import compile_context, parse_formula
from descent.qinvariant import verify, verify_family

CUBIC = 'forall n. exists w. 6*w=n*n*n-3*n*n+2*n'
COUPLED = ('forall n. exists q,r,s. n=3*q+r and 3>r '
           'and 6*s=q*q*q-3*q*q+2*q')


def parsed(text):
    encoded, _, _ = compile_context(text, '')
    return parse_formula(encoded)


def direct_search(text, domain='natural', budget=15):
    f = parsed(text)
    stats = {}
    node = qinvsearch.search(f, domain,
                             deadline=time.monotonic() + budget,
                             stats=stats)
    return f, node, stats


def row_value(row, t):
    return qinvsearch._eval_row(row, t)


class TestFitFamily(unittest.TestCase):
    def fit(self, text, domain, index, budget=20):
        f = parsed(text)
        stats = {}
        rows = qinvsearch.fit_family(
            f, domain, index, time.monotonic() + budget, stats=stats)
        return f, rows, stats

    def test_monomial_power_fast_growth(self):
        # n=P(1)=1000 时见证 1000 远超盒界：单项幂精确开根补点。
        f, rows, stats = self.fit(
            'forall n. exists w. w*w=n*n', 'natural', [0, 1000, 2000])
        self.assertEqual(rows, [[0, 1000, 2000]])
        self.assertTrue(stats['attempted'])
        self.assertEqual(stats['reason'], 'found')
        self.assertGreater(stats['enhance_attempts'], 0)
        self.assertGreaterEqual(stats['trials'], 1)
        self.assertIs(verify_family(f, 'natural', [0, 1000, 2000], rows),
                      True)

    def test_general_univariate_integer_root(self):
        # w^2-w=n^2-n 在 n=100 的根 100 由有理根定理因子枚举得到。
        f, rows, stats = self.fit(
            'forall n. exists w. w*w-w=n*n-n', 'natural', [0, 100])
        self.assertEqual(rows, [[0, 100]])
        self.assertIs(verify_family(f, 'natural', [0, 100], rows), True)

    def test_cubic_monomial_power(self):
        f, rows, _ = self.fit(
            'forall n. exists w. w*w*w=n*n*n', 'natural', [0, 1000, 2000])
        self.assertEqual(rows, [[0, 1000, 2000]])
        self.assertIs(verify_family(f, 'natural', [0, 1000, 2000], rows),
                      True)

    def test_separable_meet_in_middle(self):
        # a,b 均在数百量级且无小分量解时双半索引补点；轨道任意缩放
        # 的勾股族均可，只断言在 t=0,1 处满足原方程且族核验通过。
        text = ('forall n. exists a,b. a*a+b*b=n*n and a>=1 and b>=1 '
                'and b>=a')
        f, rows, stats = self.fit(text, 'natural', [500, 500])
        self.assertIsNotNone(rows, stats)
        self.assertGreater(stats['enhance_attempts'], 0)
        self.assertIs(verify_family(f, 'natural', [500, 500], rows), True)
        for t in (0, 1, 3):
            n = row_value([500, 500], t)
            a = row_value(rows[0], t)
            b = row_value(rows[1], t)
            self.assertEqual(a * a + b * b, n * n)

    def test_family_along_squares(self):
        f, rows, _ = self.fit(
            'forall n. exists w. w*w=n*n', 'natural', [0, 1, 2])
        self.assertEqual(rows, [[0, 1, 2]])
        self.assertIs(verify_family(f, 'natural', [0, 1, 2], rows), True)

    def test_two_witness_family(self):
        text = 'forall n. exists a,b. a+b=n*n and b>=1'
        f, rows, _ = self.fit(text, 'natural', [1, 1])
        self.assertIsNotNone(rows)
        self.assertIs(verify_family(f, 'natural', [1, 1], rows), True)
        # t=2 时 n=3，a+b=9。
        self.assertEqual(row_value(rows[0], 2) + row_value(rows[1], 2), 9)

    def test_overlimit_equation_does_not_mask_other_equation(self):
        # 回归：一般式 w^2-w-10^6*n^2+1000*n 在具体 n 处常数项超因子
        # 枚举上界时只能“不能由该式限定候选”，不得当无整根遮掉同变量
        # 的线性式 w=1000*n（旧实现返回空集误剪枝为 no_points）。
        self.assertIsNone(qinvsearch._univariate_roots(
            {2: 1, 1: -1, 0: -999000}))
        text = ('forall n. exists w. w*w-w-1000000*n*n+1000*n=0 '
                'and w=1000*n')
        f, rows, _ = self.fit(text, 'natural', [0, 1])
        self.assertEqual(rows, [[0, 1000]])
        self.assertIs(verify_family(f, 'natural', [0, 1], rows), True)

    def test_forced_propagation_chain(self):
        # a 由单变量等式强制为 n，b/c 再逐级由只含一个未赋值见证的
        # 等式回代解出；b、c 在 t=1 已达 1000、10^6，不要求其余分量
        # 全部落在小盒内（旧有界消元在此族无点）。
        text = ('forall n. exists a,b,c. a*a=n*n and b=a*a*a '
                'and c=b*b')
        f, rows, stats = self.fit(text, 'natural', [0, 10])
        self.assertEqual(rows, [[0, 10], [0, 1000, 6000, 6000],
                                [0, 1000000, 62000000, 540000000,
                                 1560000000, 1800000000, 720000000]])
        self.assertIs(verify_family(f, 'natural', [0, 10], rows), True)
        self.assertLess(stats['enhance_attempts'], 1000)

    def test_highdim_lazy_enumeration_respects_cap(self):
        # 11 个见证时其余 10 变量的组合空间指数级：必须惰性生成，
        # 额度（此处压到 500）耗尽即停，计数先核限不越界，且不预分配。
        text = ('forall n. exists a,b,c,d,e,f,g,h,i,j,k. '
                'a+b+c+d+e+f+g+h+i+j+k=n')
        start = time.monotonic()
        with mock.patch.object(qinvsearch, '_MAX_ENHANCE_ATTEMPTS', 500):
            _, rows, stats = self.fit(text, 'natural', [100, 1])
        self.assertLess(time.monotonic() - start, 5)
        self.assertIsNone(rows)
        self.assertEqual(stats['enhance_attempts'], 500)
        self.assertEqual(stats['reason'], 'no_points')

    def test_dfs_nodes_never_exceed_cap(self):
        # 结点计数先核限再计数：压低上限后 stats['nodes'] 不越界。
        with mock.patch.object(qinvsearch, '_MAX_NODES_TOTAL', 4):
            _, rows, stats = self.fit(
                'forall n. exists w. n>=2*w and 2*w+1>=n',
                'natural', [0, 2])
        self.assertIsNone(rows)
        self.assertLessEqual(stats['nodes'], 4)
        self.assertEqual(stats['reason'], 'search_limit')

    def test_no_family_is_not_a_proof(self):
        # ceil(n/2) 沿步长 1 的 n=t+1 不是多项式轨道。
        _, rows, stats = self.fit(
            'forall n. exists w. 2*w<=n+1 and n<=2*w', 'positive', [1, 1])
        self.assertIsNone(rows)
        self.assertEqual(stats['reason'], 'no_family_found')

    def test_invalid_index_rejected(self):
        for bad in ([5], [0, True], [], 'x'):
            with self.subTest(bad=bad):
                stats = {}
                rows = qinvsearch.fit_family(
                    parsed('forall n. exists w. w=n'), 'natural', bad,
                    time.monotonic() + 5, stats=stats)
                self.assertIsNone(rows)
        # 格式非法不算尝试；常数索引格式合法但不严格递增，记为尝试后拒绝。
        stats = {}
        qinvsearch.fit_family(parsed('forall n. exists w. w=n'), 'natural',
                              [0, True], time.monotonic() + 5, stats=stats)
        self.assertFalse(stats['attempted'])
        self.assertEqual(stats['reason'], 'invalid_index')
        stats = {}
        qinvsearch.fit_family(parsed('forall n. exists w. w=n'), 'natural',
                              [5], time.monotonic() + 5, stats=stats)
        self.assertTrue(stats['attempted'])
        self.assertEqual(stats['reason'],
                         'index_not_increasing_or_out_of_domain')

    def test_expired_deadline(self):
        stats = {}
        rows = qinvsearch.fit_family(
            parsed('forall n. exists w. w=n'), 'natural', [0, 1],
            time.monotonic() - 1, stats=stats)
        self.assertIsNone(rows)
        self.assertEqual(stats['reason'], 'timeout')


class TestSearchDirect(unittest.TestCase):
    def assert_node(self, node, f, domain, k):
        self.assertIsNotNone(node)
        self.assertEqual(set(node), {'rule', 'k', 'branches'})
        self.assertEqual(node['rule'], 'difference_induction')
        self.assertEqual(node['k'], k)
        self.assertEqual(len(node['branches']), k)
        for branch in node['branches']:
            for row in branch:
                self.assertTrue(1 <= len(row) <= 7)
                self.assertTrue(all(type(x) is int for x in row))
                self.assertTrue(len(row) == 1 or row[-1] != 0)
        self.assertIs(verify(node, (), (), f, domain), True)
        return node

    def test_cubic_binom_single_class(self):
        text = CUBIC
        f, node, stats = direct_search(text)
        self.assert_node(node, f, 'natural', 1)
        self.assertEqual(node['branches'], [[[0, 0, 0, 1]]])
        self.assertEqual(stats['classes'], 1)
        self.assertEqual(
            [qinvsearch.evaluate(node, f, 'natural', nv)[0]
             for nv in range(8)],
            [0, 0, 0, 1, 4, 10, 20, 35])

    def test_degree_six_integer_valued(self):
        text = ('forall n. exists w. 720*w=n*n*n*n*n*n-15*n*n*n*n*n'
                '+85*n*n*n*n-225*n*n*n+274*n*n-120*n')
        f, node, _ = direct_search(text)
        self.assert_node(node, f, 'natural', 1)
        self.assertEqual(node['branches'], [[[0, 0, 0, 0, 0, 0, 1]]])
        self.assertEqual(qinvsearch.evaluate(node, f, 'natural', 10), (210,))

    def test_floor_half_minimal_two_classes(self):
        text = 'forall n. exists w. n>=2*w and 2*w+1>=n'
        f, node, stats = direct_search(text)
        self.assert_node(node, f, 'natural', 2)
        self.assertEqual(stats['k'], 2)
        self.assertEqual(
            [qinvsearch.evaluate(node, f, 'natural', nv)[0]
             for nv in range(8)],
            [0, 0, 1, 1, 2, 2, 3, 3])

    def test_variable_renaming(self):
        text = 'forall t. exists u. t>=2*u and 2*u+1>=t'
        f, node, _ = direct_search(text)
        self.assert_node(node, f, 'natural', 2)
        self.assertEqual(
            [qinvsearch.evaluate(node, f, 'natural', nv)[0]
             for nv in range(6)],
            [0, 0, 1, 1, 2, 2])

    def test_positive_boundary(self):
        text = 'forall n. exists w. 2*w<=n+1 and n<=2*w'
        f, node, _ = direct_search(text, 'positive')
        self.assert_node(node, f, 'positive', 2)
        self.assertEqual(node['branches'], [[[1, 1]], [[1, 1]]])
        self.assertEqual(
            [qinvsearch.evaluate(node, f, 'positive', nv)[0]
             for nv in range(1, 9)],
            [1, 1, 2, 2, 3, 3, 4, 4])

    def test_remainder_four_classes(self):
        text = 'forall n. exists q,r. n=4*q+r and 4>r'
        f, node, _ = direct_search(text)
        self.assert_node(node, f, 'natural', 4)
        self.assertEqual(
            [qinvsearch.evaluate(node, f, 'natural', nv)
             for nv in range(9)],
            [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0),
             (1, 1), (1, 2), (1, 3), (2, 0)])

    def test_coupled_remainder_and_cubic(self):
        f, node, stats = direct_search(COUPLED)
        self.assert_node(node, f, 'natural', 3)
        self.assertEqual(node['branches'][1], [[0, 1], [1], [0, 0, 0, 1]])
        self.assertGreater(stats['trials'], 0)
        self.assertEqual(qinvsearch.evaluate(node, f, 'natural', 10),
                         (3, 1, 1))

    def test_tampered_missing_and_bool_rejected(self):
        text = 'forall n. exists w. n>=2*w and 2*w+1>=n'
        f, node, _ = direct_search(text)
        self.assert_node(node, f, 'natural', 2)
        changed_tail = copy.deepcopy(node)
        changed_tail['branches'][0][0][-1] += 1
        changed_base = copy.deepcopy(node)
        changed_base['branches'][0][0][0] += 1
        missing = copy.deepcopy(node)
        missing['branches'] = missing['branches'][:1]
        as_bool = copy.deepcopy(node)
        as_bool['branches'][0][0][0] = True
        for bad in (changed_tail, changed_base, missing, as_bool):
            with self.subTest(bad=str(bad)[:80]):
                with self.assertRaises(ValueError):
                    qinvsearch.evaluate(bad, f, 'natural', 4)

    def test_evaluate_rejects_bad_n(self):
        text = CUBIC
        f, node, _ = direct_search(text)
        for bad_n in (-1, True, 1.5, '3'):
            with self.subTest(n=bad_n):
                with self.assertRaises(ValueError):
                    qinvsearch.evaluate(node, f, 'natural', bad_n)

    def test_inapplicable_and_expired(self):
        stats = {}
        node = qinvsearch.search(parsed(CUBIC), 'integer',
                                 deadline=time.monotonic() + 5,
                                 stats=stats)
        self.assertIsNone(node)
        self.assertFalse(stats['attempted'])
        self.assertEqual(stats['reason'], 'inapplicable:domain')
        stats = {}
        node = qinvsearch.search(parsed(CUBIC), 'natural',
                                 deadline=time.monotonic() - 1,
                                 stats=stats)
        self.assertIsNone(node)
        self.assertEqual(stats['reason'], 'timeout')


class TestEvaluateCertificate(unittest.TestCase):
    def cubic_cert(self):
        r = qsearch.prove(CUBIC, domain='natural', time_budget=8)
        self.assertEqual(r['status'], 'proved', r)
        cert = json.loads(json.dumps(r['certificate']))
        self.assertEqual(cert['proof']['tree']['rule'],
                         'difference_induction')
        return cert

    def test_evaluate_certificate_dict_and_path(self):
        cert = self.cubic_cert()
        self.assertEqual(
            [qinvsearch.evaluate_certificate(cert, nv)
             for nv in (0, 3, 4, 7, 20)],
            [(0,), (1,), (4,), (35,), (1140,)])
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'cert.proof.json'
            path.write_text(json.dumps(cert), encoding='utf-8')
            self.assertEqual(qinvsearch.evaluate_certificate(str(path), 7),
                             (35,))

    def test_implicit_forall_certificate_evaluation(self):
        r = qsearch.prove('exists x: 6*x=n*n*n-3*n*n+2*n',
                          domain='natural', time_budget=8)
        self.assertEqual(r['status'], 'proved', r)
        self.assertEqual(
            [qinvsearch.evaluate_certificate(r['certificate'], nv)
             for nv in (0, 4, 7)],
            [(0,), (4,), (35,)])

    def test_tampered_certificate_rejected(self):
        cert = self.cubic_cert()
        cases = []
        tampered = copy.deepcopy(cert)
        tampered['proof']['tree']['branches'][0][0][-1] += 1
        cases.append(tampered)
        missing = copy.deepcopy(cert)
        del missing['domain']
        cases.append(missing)
        wrong_rule = copy.deepcopy(cert)
        wrong_rule['proof']['tree']['rule'] = 'recursive_witness'
        cases.append(wrong_rule)
        with_params = copy.deepcopy(cert)
        with_params['given'] = 'n>=0'
        cases.append(with_params)
        for bad in cases:
            with self.subTest(bad=str(bad)[:80]):
                with self.assertRaises(ValueError):
                    qinvsearch.evaluate_certificate(bad, 4)
        with self.assertRaises(ValueError):
            qinvsearch.evaluate_certificate(cert, -1)


class TestProveIntegration(unittest.TestCase):
    def assert_proved_by_invariants(self, text, domain='natural', **kw):
        r = qsearch.prove(text, domain=domain, time_budget=10, **kw)
        self.assertEqual(r['status'], 'proved', r)
        self.assertIs(qcheck.verify(text, r['certificate'],
                                     domain=domain), True)
        tree = r['certificate']['proof']['tree']
        self.assertEqual(tree['rule'], 'difference_induction')
        inv = r['stats']['invariants']
        self.assertTrue(inv['attempted'], r['stats'])
        self.assertEqual(inv['reason'], 'found')
        self.assertEqual(inv['classes'], tree['k'])
        self.assertGreaterEqual(inv['trials'], 1)
        self.assertLessEqual(inv['time'], 2.5)
        return r

    def test_cubic_via_prove_and_disabled_ablation(self):
        self.assert_proved_by_invariants(CUBIC)
        r = qsearch.prove(CUBIC, domain='natural', time_budget=8,
                          invariants=False)
        self.assertEqual(r['status'], 'unknown', r)
        self.assertIsNone(r['certificate'])
        inv = r['stats']['invariants']
        self.assertFalse(inv['attempted'])
        self.assertEqual(inv['reason'], 'disabled')

    def test_coupled_via_prove(self):
        r = self.assert_proved_by_invariants(COUPLED)
        self.assertEqual(r['certificate']['proof']['tree']['k'], 3)

    def test_recurrence_success_not_squeezed(self):
        text = 'forall n. exists w. n>=2*w and 2*w+1>=n'
        r = qsearch.prove(text, domain='natural', time_budget=8)
        self.assertEqual(r['status'], 'proved', r)
        self.assertEqual(r['certificate']['proof']['tree']['rule'],
                         'recursive_witness')
        inv = r['stats']['invariants']
        self.assertFalse(inv['attempted'])
        self.assertEqual(inv['reason'], 'not_started')

    def test_original_success_not_squeezed(self):
        text = 'forall a,b. exists y,z. y+z=a+b and y-z=a-b'
        r = qsearch.prove(text, domain='integer', time_budget=6)
        self.assertEqual(r['status'], 'proved', r)
        self.assertEqual(r['stats']['invariants']['reason'], 'not_started')

    def test_explicit_small_budget_blocks_invariants(self):
        r = qsearch.prove(CUBIC, domain='natural', time_budget=8,
                          witness_budget=1)
        self.assertEqual(r['status'], 'unknown', r)
        inv = r['stats']['invariants']
        self.assertFalse(inv['attempted'])
        self.assertEqual(inv['reason'], 'explicit_budget_small')

    def test_domain_and_params_gates(self):
        r = qsearch.prove(CUBIC, domain='integer', time_budget=8)
        self.assertEqual(r['status'], 'unknown', r)
        self.assertEqual(r['stats']['invariants']['reason'],
                         'inapplicable:domain')
        self.assertFalse(r['stats']['invariants']['attempted'])
        r = qsearch.prove(CUBIC, given='n>=0', domain='natural',
                          time_budget=8)
        self.assertEqual(r['stats']['invariants']['reason'],
                         'inapplicable:params_present')
        self.assertFalse(r['stats']['invariants']['attempted'])

    def test_internal_verify_failure_not_leaked(self):
        fake = {'rule': 'difference_induction', 'k': 1,
                'branches': [[[999]]]}
        with mock.patch.object(qinvsearch, 'search_both',
                               return_value=fake):
            r = qsearch.prove(CUBIC, domain='natural', time_budget=8)
        self.assertEqual(r['status'], 'unknown', r)
        self.assertIsNone(r['certificate'])
        inv = r['stats']['invariants']
        self.assertTrue(inv['reason'].startswith('verify_failed'), inv)
        self.assertIn('内部核验未通过', r['stats']['reason'])

    def test_no_family_stays_unknown(self):
        r = qsearch.prove('forall n. exists w. w*w=n and w<n',
                          domain='natural', time_budget=8)
        self.assertEqual(r['status'], 'unknown', r)
        self.assertIsNone(r['certificate'])
        self.assertTrue(r['stats']['invariants']['attempted'])


SQRT_GOAL = 'forall n. exists x. n>=x*x and x*x+2*x>=n'
CUBE_GOAL = ('forall n. exists x. n>=x*x*x '
             'and x*x*x+3*x*x+3*x+1>n')


class TestIntervalIntegration(unittest.TestCase):
    def assert_interval_proved(self, text, domain, **kw):
        r = qsearch.prove(text, domain=domain, time_budget=10, **kw)
        self.assertEqual(r['status'], 'proved', r)
        self.assertIs(qcheck.verify(text, r['certificate'],
                                     domain=domain), True)
        tree = r['certificate']['proof']['tree']
        self.assertEqual(tree['rule'], 'interval_induction')
        self.assertEqual(set(tree), {'rule', 'index', 'rows'})
        inv = r['stats']['invariants']
        self.assertTrue(inv['attempted'], r['stats'])
        self.assertEqual(inv['reason'], 'found')
        self.assertEqual(inv['rule'], 'interval_induction')
        self.assertIsNone(inv['k'])
        self.assertEqual(inv['classes'], 1)
        self.assertGreaterEqual(inv['trials'], 1)
        self.assertLessEqual(inv['time'], 2.5)
        self.assertTrue(inv['interval']['attempted'])
        self.assertEqual(inv['interval']['reason'], 'found')
        self.assertGreaterEqual(inv['interval']['trials'], 1)
        # 区间先命中则差分路线未被触动，计数如实为零。
        self.assertFalse(inv['difference']['attempted'])
        return r

    def test_sqrt_interval_via_prove(self):
        r = self.assert_interval_proved(SQRT_GOAL, 'natural')
        cert = json.loads(json.dumps(r['certificate']))
        self.assertEqual(
            [qinvsearch.evaluate_certificate(cert, nv)
             for nv in (0, 1, 3, 8, 10)],
            [(0,), (1,), (1,), (2,), (3,)])

    def test_cube_interval_positive_via_prove(self):
        r = self.assert_interval_proved(CUBE_GOAL, 'positive')
        cert = json.loads(json.dumps(r['certificate']))
        self.assertEqual(qinvsearch.evaluate_certificate(cert, 10), (2,))
        self.assertEqual(qinvsearch.evaluate_certificate(cert, 1), (1,))

    def test_interval_tampered_gap_and_overwide_rejected(self):
        r = qsearch.prove(SQRT_GOAL, domain='natural', time_budget=10)
        self.assertEqual(r['status'], 'proved', r)
        good = r['certificate']
        self.assertEqual(good['proof']['tree']['rule'],
                         'interval_induction')
        # 分区缺口：P(0)=1 漏掉 n=0 的起点。
        missing_start = copy.deepcopy(good)
        missing_start['proof']['tree']['index'] = [1, 1, 2]
        # 分区过宽：右端点越出左端点见证的可行上界。
        overwide = copy.deepcopy(good)
        overwide['proof']['tree']['index'] = [0, 2, 2]
        # 见证行篡改。
        wrong_row = copy.deepcopy(good)
        wrong_row['proof']['tree']['rows'] = [[0, 2]]
        for bad in (missing_start, overwide, wrong_row):
            with self.subTest(bad=str(bad['proof']['tree'])[:80]):
                with self.assertRaises(ValueError):
                    qcheck.verify(SQRT_GOAL, bad, domain='natural')
                with self.assertRaises(ValueError):
                    qinvsearch.evaluate_certificate(bad, 4)

    def test_invariants_false_closes_both_routes(self):
        r = qsearch.prove(SQRT_GOAL, domain='natural', time_budget=8,
                          invariants=False)
        self.assertEqual(r['status'], 'unknown', r)
        self.assertIsNone(r['certificate'])
        inv = r['stats']['invariants']
        self.assertFalse(inv['attempted'])
        self.assertEqual(inv['reason'], 'disabled')
        self.assertFalse(inv['interval']['attempted'])
        self.assertFalse(inv['difference']['attempted'])

    def test_explicit_small_budget_blocks_both_routes(self):
        r = qsearch.prove(SQRT_GOAL, domain='natural', time_budget=8,
                          witness_budget=1)
        self.assertEqual(r['status'], 'unknown', r)
        inv = r['stats']['invariants']
        self.assertFalse(inv['attempted'])
        self.assertEqual(inv['reason'], 'explicit_budget_small')
        self.assertFalse(inv['interval']['attempted'])
        self.assertFalse(inv['difference']['attempted'])

    def test_search_both_interval_inapplicable_uses_difference(self):
        f = parsed(CUBIC)
        stats = {}
        node = qinvsearch.search_both(
            f, 'natural', deadline=time.monotonic() + 5, stats=stats)
        self.assertIsNotNone(node, stats)
        self.assertEqual(node['rule'], 'difference_induction')
        self.assertEqual(stats['rule'], 'difference_induction')
        self.assertFalse(stats['interval']['attempted'])
        self.assertEqual(stats['interval']['reason'],
                         'inapplicable:n_degree')
        self.assertTrue(stats['difference']['attempted'])
        self.assertEqual(stats['difference']['reason'], 'found')
        self.assertEqual(stats['k'], 1)
        self.assertEqual(stats['classes'], 1)

    def test_search_both_difference_after_interval_exhaustion(self):
        # COUPLED 对 n 至多一次（区间适用），区间搜索内部限额耗尽
        # 未解后差分路线仍得到剩余时间并解出，stats 如实区分两路。
        f = parsed(COUPLED)
        stats = {}
        node = qinvsearch.search_both(
            f, 'natural', deadline=time.monotonic() + 5, stats=stats)
        self.assertIsNotNone(node, stats)
        self.assertEqual(node['rule'], 'difference_induction')
        self.assertEqual(node['k'], 3)
        self.assertTrue(stats['interval']['attempted'])
        self.assertNotEqual(stats['interval']['reason'], 'found')
        self.assertEqual(stats['difference']['reason'], 'found')
        self.assertEqual(stats['trials'],
                         stats['interval']['trials']
                         + stats['difference']['trials'])
        self.assertLessEqual(stats['time'], 5.0)

    def test_search_both_interval_retry_after_difference(self):
        # 首片区间仅因截止未判定时，差分先穷尽、再用剩余时间重试
        # 区间一次；两轮 trials 累计，attempted 不被第二轮覆盖。
        from descent import qinterval_search
        calls = []

        def fake_interval(goal_f, domain, deadline, stats=None):
            calls.append(deadline)
            if len(calls) == 1:
                stats.update(attempted=True, reason='deadline', trials=2)
                return None
            stats.update(attempted=True, reason='found', trials=3)
            return {'rule': 'interval_induction',
                    'index': [0, 1, 2], 'rows': [[0, 1]]}

        def fake_difference(goal_f, domain='natural', deadline=None,
                            stats=None):
            stats.update(attempted=True, reason='no_family_found',
                         k=None, classes=0, trials=0, point_attempts=0,
                         enhance_attempts=0, tracks=0, leaves=0)
            return None

        stats = {}
        with mock.patch.object(qinterval_search, 'search',
                               side_effect=fake_interval), \
                mock.patch.object(qinvsearch, 'search',
                                  side_effect=fake_difference):
            node = qinvsearch.search_both(
                parsed(SQRT_GOAL), 'natural',
                deadline=time.monotonic() + 5, stats=stats)
        self.assertIsNotNone(node, stats)
        self.assertEqual(node['rule'], 'interval_induction')
        self.assertEqual(len(calls), 2)
        self.assertEqual(stats['reason'], 'found')
        self.assertEqual(stats['rule'], 'interval_induction')
        self.assertTrue(stats['interval']['attempted'])
        self.assertEqual(stats['interval']['trials'], 5)
        self.assertEqual(stats['trials'], 5)
        self.assertEqual(stats['difference']['reason'],
                         'no_family_found')

    def test_search_both_shared_deadline_not_exceeded(self):
        # 总截止远小于差分路线单独所需：两路共用同一截止，不得各自
        # 放宽；失败原因须同时区分两条路线（而非只报其一）。
        f = parsed(COUPLED)
        stats = {}
        t0 = time.monotonic()
        node = qinvsearch.search_both(
            f, 'natural', deadline=t0 + 0.15, stats=stats)
        elapsed = time.monotonic() - t0
        self.assertIsNone(node, stats)
        self.assertLess(elapsed, 1.5)
        self.assertTrue(stats['attempted'])
        self.assertTrue(stats['interval']['attempted'], stats)
        self.assertTrue(stats['difference']['attempted'], stats)
        self.assertIn('difference:timeout', stats['reason'])
        self.assertIn('interval:', stats['reason'])


if __name__ == '__main__':
    unittest.main()
