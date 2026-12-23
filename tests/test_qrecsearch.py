"""递归见证搜索 (qrecsearch) 迁移测试。

直接搜索器断言：节点结构、evaluate 前向构造的期望值、变量改名、
natural 零边界与 positive 下界、篡改拒绝、步数上限；prove 接入
断言原搜索先行、递归补救的独立限额与 stats。集成树必有
qrecurrence：结论一律经 qcheck.verify，无 skip 掩盖。
evaluate_certificate 断言：从全证书（dict/JSON 路径）以 prepare
包装隐式全称原题并绑定核验；_fit_candidates 断言叶/组合双界，
各候选循环另断言小限额下计数不溢出界。
"""
import copy
import json
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from descent import qcheck, qrecsearch, qsearch
from descent.qformula import compile_context, parse_formula
from descent.statement import TooLarge

ROOT = Path(__file__).resolve().parents[1]


def parsed(text):
    encoded, _, _ = compile_context(text, '')
    return parse_formula(encoded)


def search_node(text, domain, modes=('stride', 'radix')):
    f = parsed(text)
    stats = {}
    node = qrecsearch.search(f, domain, deadline=time.monotonic() + 15,
                             stats=stats, modes=modes)
    return f, node, stats


class TestRecsearchDirect(unittest.TestCase):
    def assert_node_shape(self, node, mode=None):
        self.assertIsNotNone(node)
        self.assertEqual(set(node), {'rule', 'mode', 'k', 'base', 'steps'})
        self.assertEqual(node['rule'], 'recursive_witness')
        if mode:
            self.assertEqual(node['mode'], mode)
        if node['mode'] == 'stride':
            self.assertTrue(1 <= node['k'] <= 12)
            self.assertEqual(len(node['base']), node['k'])
            self.assertEqual(len(node['steps']), 1)
        else:
            self.assertTrue(2 <= node['k'] <= 8)
            self.assertEqual(len(node['base']), 1)
            self.assertEqual(len(node['steps']), node['k'])
        return node

    def test_floor_half_natural_zero_boundary(self):
        f, node, stats = search_node(
            'forall n. exists w. n>=2*w and 2*w+1>=n', 'natural')
        self.assert_node_shape(node, 'stride')
        self.assertTrue(stats['attempted'])
        self.assertEqual(stats['reason'], 'found')
        self.assertEqual([qrecsearch.evaluate(node, f, 'natural', nv)
                          for nv in range(8)],
                         [(0,), (0,), (1,), (1,), (2,), (2,), (3,), (3,)])

    def test_ceil_half_positive_lower_boundary(self):
        f, node, _ = search_node(
            'forall n. exists w. 2*w<=n+1 and n<=2*w', 'positive')
        self.assert_node_shape(node, 'stride')
        self.assertEqual(node['base'], [[1]])
        self.assertEqual([qrecsearch.evaluate(node, f, 'positive', nv)
                          for nv in range(1, 9)],
                         [(1,), (1,), (2,), (2,), (3,), (3,), (4,), (4,)])

    def test_variable_renaming(self):
        f, node, _ = search_node(
            'forall t. exists u. t>=2*u and 2*u+1>=t', 'natural')
        self.assert_node_shape(node)
        self.assertEqual([qrecsearch.evaluate(node, f, 'natural', nv)[0]
                          for nv in range(6)], [0, 0, 1, 1, 2, 2])

    def test_coupled_remainder_two_witnesses(self):
        f, node, _ = search_node(
            'forall n. exists q,r. n=2*q+r and 2>r', 'natural')
        self.assert_node_shape(node, 'stride')
        self.assertEqual([qrecsearch.evaluate(node, f, 'natural', nv)
                          for nv in range(7)],
                         [(0, 0), (0, 1), (1, 0), (1, 1),
                          (2, 0), (2, 1), (3, 0)])

    def test_remainder_three_stride(self):
        f, node, _ = search_node(
            'forall n. exists q,r. n=3*q+r and 3>r', 'natural')
        self.assert_node_shape(node, 'stride')
        self.assertEqual(node['k'], 3)
        self.assertEqual([qrecsearch.evaluate(node, f, 'natural', nv)
                          for nv in range(7)],
                         [(0, 0), (0, 1), (0, 2), (1, 0),
                          (1, 1), (1, 2), (2, 0)])

    def test_radix_split(self):
        f, node, _ = search_node(
            'forall n. exists a,b. n=a+b and 1>=a-b and 1>=b-a',
            'natural', modes=('radix',))
        self.assert_node_shape(node, 'radix')
        for nv in range(21):
            a, b = qrecsearch.evaluate(node, f, 'natural', nv)
            self.assertEqual(a + b, nv)
            self.assertLessEqual(abs(a - b), 1)

    def test_nonlinear_body(self):
        f, node, _ = search_node('forall n. exists w. w*w=n*n', 'natural')
        self.assert_node_shape(node)
        self.assertEqual([qrecsearch.evaluate(node, f, 'natural', nv)
                          for nv in range(7)],
                         [(nv,) for nv in range(7)])

    def test_relation_preserving_fast_growth(self):
        # 自选迁移样例：纯见证关系 a^2-ab-b^2=1 与 n 的下界耦合，
        # 见证按耦合矩阵指数增长；逐点小整数解在较大 n 超盒界，
        # 平移拟合难以命中，应由关系保持来源发现。
        goal = ('forall n. exists a,b. a*a-a*b-b*b=1 and b>=n '
                'and a>=1 and 2*b>=a and a>=b')
        f, node, stats = search_node(goal, 'natural')
        self.assert_node_shape(node, 'stride')
        self.assertGreater(stats['relation_attempts'], 0)
        self.assertEqual(stats['relation_status'], 'found')
        vals = [qrecsearch.evaluate(node, f, 'natural', nv)
                for nv in range(7)]
        self.assertEqual(vals, [(2, 1), (5, 3), (13, 8), (34, 21),
                                (89, 55), (233, 144), (610, 377)])
        self.assertTrue(all(vals[i + 1][1] > vals[i][1]
                            for i in range(1, len(vals) - 1)))

    def test_relation_candidates_direct(self):
        # 另一关系型（平方 Pell 型）上同一通用来源应给出耦合矩阵，
        # 不依赖特定目标/矩阵预置：仅检查样本保持与增长的候选表。
        goal = ('forall n. exists a,b. (a*a-2*b*b)^2=1 and b>=n '
                'and a>=1 and a<=2*b+1')
        shape, reason = qrecsearch.parse_shape(parsed(goal))
        self.assertIsNone(reason)
        cnt = {'transforms': 0, 'base_attempts': 0, 'fit_attempts': 0,
               'relation_attempts': 0}
        mats, status = qrecsearch._relation_candidates(
            shape, 'natural', cnt, {}, time.monotonic() + 15)
        self.assertEqual(status, 'searched')
        self.assertIn([[0, 0, 1, 2], [0, 0, 1, 1]], mats)
        self.assertGreater(cnt['relation_attempts'], 0)

    def test_relation_not_run_when_fit_succeeds(self):
        # 原拟合可解案例不被新来源挤占：floor 先拟合命中，统计显示
        # 关系来源未运行（计数仍在 stats 中明确呈现）。
        f, node, stats = search_node(
            'forall n. exists w. n>=2*w and 2*w+1>=n', 'natural')
        self.assert_node_shape(node)
        self.assertEqual(stats['relation_attempts'], 0)
        self.assertEqual(stats['relation_status'], 'not_run')

    def test_relation_status_no_witness_relation(self):
        stats = {}
        node = qrecsearch.search(
            parsed('forall n. exists w. w*w=n and w<n'), 'natural',
            deadline=time.monotonic() + 15, stats=stats)
        self.assertIsNone(node)
        self.assertEqual(stats['relation_attempts'], 0)
        self.assertEqual(stats['relation_status'],
                         'no_witness_only_relation')

    def test_evaluate_step_limit_and_domain(self):
        f, node, _ = search_node(
            'forall n. exists w. n>=2*w and 2*w+1>=n', 'natural')
        with self.assertRaises(ValueError):
            qrecsearch.evaluate(node, f, 'natural', 100, max_steps=3)
        with self.assertRaises(ValueError):
            qrecsearch.evaluate(node, f, 'natural', -1)

    def test_tampered_node_rejected(self):
        f, node, _ = search_node(
            'forall n. exists w. n>=2*w and 2*w+1>=n', 'natural')
        bad = copy.deepcopy(node)
        bad['base'][0][0] += 1
        with self.assertRaises(ValueError):
            qrecsearch.evaluate(bad, f, 'natural', 4)
        bad2 = copy.deepcopy(node)
        bad2['steps'][0][0][0] += 1
        with self.assertRaises(ValueError):
            qrecsearch.evaluate(bad2, f, 'natural', 4)

    def test_bool_entries_rejected(self):
        f, node, _ = search_node(
            'forall n. exists w. n>=2*w and 2*w+1>=n', 'natural')
        bad = copy.deepcopy(node)
        bad['base'][0][0] = True
        with self.assertRaises(ValueError):
            qrecsearch.evaluate(bad, f, 'natural', 4)

    def test_inapplicable_reasons(self):
        stats = {}
        node = qrecsearch.search(parsed('forall n. exists w. n=2*w'),
                                 'integer', stats=stats)
        self.assertIsNone(node)
        self.assertFalse(stats['attempted'])
        self.assertEqual(stats['reason'], 'inapplicable:domain')
        stats = {}
        node = qrecsearch.search(parsed('forall n. exists w. w=a'),
                                 'natural', stats=stats)
        self.assertIsNone(node)
        self.assertEqual(stats['reason'], 'inapplicable:params_present')

    def test_expired_deadline(self):
        stats = {}
        node = qrecsearch.search(
            parsed('forall n. exists w. n>=2*w and 2*w+1>=n'), 'natural',
            deadline=time.monotonic() - 1, stats=stats)
        self.assertIsNone(node)
        self.assertTrue(stats['attempted'])
        self.assertEqual(stats['reason'], 'timeout')

    def test_no_solution_is_not_a_counterexample(self):
        stats = {}
        node = qrecsearch.search(
            parsed('forall n. exists w. w*w=n and w<n'), 'natural',
            deadline=time.monotonic() + 15, stats=stats)
        self.assertIsNone(node)
        self.assertEqual(stats['reason'], 'no_recurrence_found')

    def _fit_shape_and_fakes(self):
        shape, reason = qrecsearch.parse_shape(
            parsed('forall n. exists w. n>=2*w and 2*w+1>=n'))
        self.assertIsNone(reason)

        def fake_solutions(shape_, domain, pos, cnt_, cache, deadline,
                           keep=6):
            return [(0,), (1,), (2,)]

        fit_pairs = lambda assign: tuple(sorted(assign.items()))  # noqa: E731
        all_pairs = lambda assign: []  # noqa: E731
        return shape, fake_solutions, fit_pairs, all_pairs

    def test_fit_candidates_leaf_cap_when_rows_empty(self):
        # 回归：行候选全空时叶入口也计数，250 叶硬停（旧实现 checked
        # 永不增、无 deadline 可枚举 3**12 个赋值组合）。
        shape, fake, fit_pairs, all_pairs = self._fit_shape_and_fakes()
        cnt = {'transforms': 0, 'base_attempts': 0, 'fit_attempts': 0,
               'relation_attempts': 0}
        with mock.patch.object(qrecsearch, '_solutions_at', fake), \
                mock.patch.object(qrecsearch, '_row_candidates',
                                  return_value=[]) as row_mock:
            out = qrecsearch._fit_candidates(
                shape, 'natural', None, cnt, {}, list(range(12)),
                fit_pairs, all_pairs)
        self.assertEqual(out, [])
        self.assertEqual(cnt['fit_attempts'], qrecsearch._FIT_CHECK_LIMIT)
        self.assertLessEqual(cnt['fit_attempts'],
                             qrecsearch._FIT_CHECK_LIMIT)
        self.assertEqual(cnt['transforms'], 0)
        self.assertEqual(row_mock.call_count, qrecsearch._FIT_CHECK_LIMIT)

    def test_fit_candidates_combo_cap_retained(self):
        # 矩阵组合界独立保留：每叶 4 组合全不匹配时 transforms 恰达界停。
        shape, fake, fit_pairs, all_pairs = self._fit_shape_and_fakes()
        cnt = {'transforms': 0, 'base_attempts': 0, 'fit_attempts': 0,
               'relation_attempts': 0}
        rows = [(0, 0, 1), (0, 1, 0), (1, 0, 1), (0, 0, 2)]
        with mock.patch.object(qrecsearch, '_solutions_at', fake), \
                mock.patch.object(qrecsearch, '_row_candidates',
                                  return_value=rows), \
                mock.patch.object(qrecsearch, '_matches', return_value=False):
            out = qrecsearch._fit_candidates(
                shape, 'natural', None, cnt, {}, list(range(12)),
                fit_pairs, all_pairs)
        self.assertEqual(out, [])
        self.assertEqual(cnt['transforms'], qrecsearch._FIT_CHECK_LIMIT)
        self.assertLessEqual(cnt['fit_attempts'],
                             qrecsearch._FIT_CHECK_LIMIT)

    def test_search_fallback_after_fit_exhausted_no_deadline(self):
        # 拟合无果（行候选全空）不丢后备：无 deadline 仍达关系来源命中。
        goal = ('forall n. exists a,b. a*a-a*b-b*b=1 and b>=n '
                'and a>=1 and 2*b>=a and a>=b')
        stats = {}
        with mock.patch.object(qrecsearch, '_row_candidates',
                               return_value=[]):
            node = qrecsearch.search(parsed(goal), 'natural', deadline=None,
                                     stats=stats, modes=('stride',))
        self.assertIsNotNone(node)
        self.assertEqual(stats['relation_status'], 'found')
        self.assertEqual(stats['reason'], 'found')
        a, b = qrecsearch.evaluate(node, parsed(goal), 'natural', 4)
        self.assertEqual(a * a - a * b - b * b, 1)
        self.assertGreaterEqual(b, 4)

    def test_search_too_large_is_resource_limit(self):
        # 求解真实超界 TooLarge 保守回退并记 reason（不冒充结论）。
        stats = {}
        with mock.patch.object(qrecsearch, '_solve_parametric',
                               side_effect=TooLarge('too large')):
            node = qrecsearch.search(
                parsed('forall n. exists w. n>=2*w and 2*w+1>=n'),
                'natural', deadline=None, stats=stats)
        self.assertIsNone(node)
        self.assertTrue(stats['attempted'])
        self.assertEqual(stats['reason'], 'resource_limit:TooLarge')

    def test_base_attempts_never_exceed_small_limit(self):
        # 两个 base 循环统一先查 >=limit 再累计：第 limit+1 次在
        # 真正尝试前被拦下，不计入 base_attempts（旧实现计为 limit+1）。
        def fresh_cnt():
            return {'transforms': 0, 'base_attempts': 0, 'fit_attempts': 0,
                    'relation_attempts': 0}

        def shape_of(text):
            shape, reason = qrecsearch.parse_shape(parsed(text))
            self.assertIsNone(reason)
            return shape

        cnt = fresh_cnt()
        with mock.patch.object(qrecsearch, '_BASE_LIMIT', 5):
            with self.assertRaises(qrecsearch._RecCap):
                qrecsearch._solutions_at(
                    shape_of('forall n. exists w. n>=2*w and 2*w+1>=n'),
                    'natural', 10, cnt, {}, None)
        self.assertEqual(cnt['base_attempts'], 5)
        cnt = fresh_cnt()
        with mock.patch.object(qrecsearch, '_BASE_LIMIT', 4):
            with self.assertRaises(qrecsearch._RecCap):
                qrecsearch._solutions_at(
                    shape_of('forall n. exists a,b. a+b=n'),
                    'natural', 10, cnt, {}, None)
        self.assertEqual(cnt['base_attempts'], 4)

    def test_direct_and_relation_attempts_never_exceed_small_limit(self):
        def shape_of(text):
            shape, reason = qrecsearch.parse_shape(parsed(text))
            self.assertIsNone(reason)
            return shape

        cnt = {'transforms': 0, 'base_attempts': 0, 'fit_attempts': 0,
               'relation_attempts': 0}
        with mock.patch.object(qrecsearch, '_DIRECT_CHECK_LIMIT', 3):
            out = qrecsearch._direct_candidates(
                shape_of('forall n. exists w. n>=2*w and 2*w+1>=n'),
                None, cnt, [])
        self.assertEqual(len(out), 3)
        self.assertEqual(cnt['transforms'], 3)
        cnt = {'transforms': 0, 'base_attempts': 0, 'fit_attempts': 0,
               'relation_attempts': 0}
        with mock.patch.object(qrecsearch, '_RELATION_LIMIT', 10):
            mats, status = qrecsearch._relation_candidates(
                shape_of('forall n. exists a,b. (a*a-2*b*b)^2=1 and b>=n '
                         'and a>=1 and a<=2*b+1'),
                'natural', cnt, {}, time.monotonic() + 15)
        self.assertEqual(status, 'searched_limit')
        self.assertEqual(cnt['relation_attempts'], 10)
        self.assertEqual(cnt['transforms'], 10)
        self.assertLessEqual(len(mats), 10)

    def test_qrecsearch_does_not_import_searcher(self):
        code = ("import sys; import descent.qrecsearch; "
                "assert 'descent.qsearch' not in sys.modules; print('ok')")
        out = subprocess.run([sys.executable, '-c', code], cwd=str(ROOT),
                             capture_output=True, text=True, timeout=60)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertIn('ok', out.stdout)


class TestEvaluateCertificate(unittest.TestCase):
    def implicit_recursive_cert(self, goal, domain='natural'):
        r = qsearch.prove(goal, domain=domain, time_budget=8)
        self.assertEqual(r['status'], 'proved', r)
        cert = json.loads(json.dumps(r['certificate']))
        self.assertEqual(cert['proof']['tree']['rule'], 'recursive_witness')
        return cert

    def test_implicit_forall_certificate_evaluation(self):
        # 原题为隐式全称 Exists 形：evaluate_certificate 内部经
        # compile_context+prepare 包装后求值，不直接把 Exists 传 evaluate。
        cert = self.implicit_recursive_cert('exists x: 2*x=n^2+n')
        self.assertEqual(
            [qrecsearch.evaluate_certificate(cert, nv)
             for nv in (0, 1, 2, 7, 13, 50)],
            [(0,), (1,), (3,), (28,), (91,), (1275,)])
        cert2 = self.implicit_recursive_cert(
            'exists q: exists r: n=5*q+r ∧ r<5')
        self.assertEqual(
            [qrecsearch.evaluate_certificate(cert2, nv)
             for nv in (0, 5, 17, 23, 100)],
            [(0, 0), (1, 0), (3, 2), (4, 3), (20, 0)])

    def test_certificate_from_json_file_path(self):
        cert = self.implicit_recursive_cert('exists x: 2*x=n^2+n')
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'cert.proof.json'
            path.write_text(json.dumps(cert), encoding='utf-8')
            self.assertEqual(qrecsearch.evaluate_certificate(str(path), 13),
                             (91,))
            self.assertEqual(qrecsearch.evaluate_certificate(path, 7),
                             (28,))

    def test_rejects_nonrecursive_tampered_and_malformed(self):
        cert = self.implicit_recursive_cert('exists x: 2*x=n^2+n')
        cases = []
        nonrec = copy.deepcopy(cert)
        nonrec['proof']['tree']['rule'] = 'atom'
        cases.append(nonrec)
        tampered = copy.deepcopy(cert)
        tampered['proof']['tree']['steps'][0][0][0] += 1
        cases.append(tampered)
        wrong_kind = copy.deepcopy(cert)
        wrong_kind['proof']['kind'] = 'counterexample'
        cases.append(wrong_kind)
        missing = copy.deepcopy(cert)
        del missing['domain']
        cases.append(missing)
        with_params = copy.deepcopy(cert)
        with_params['given'] = 'n>=0'
        cases.append(with_params)
        for bad in cases:
            with self.subTest(bad=str(bad)[:80]):
                with self.assertRaises(ValueError):
                    qrecsearch.evaluate_certificate(bad, 4)
        with self.assertRaises(ValueError):
            qrecsearch.evaluate_certificate(['not', 'a', 'cert'], 4)
        with self.assertRaises(ValueError):
            qrecsearch.evaluate_certificate(cert, -1)
        with self.assertRaises(ValueError):
            qrecsearch.evaluate_certificate(cert, 100, max_steps=3)

    def test_archived_recursive_certificates(self):
        # 归档的本次递归证书可直接经公开入口复现构造。
        for case_id, nv, expected in (
                ('rec-f', 13, (91,)), ('rec-c', 17, (3, 2))):
            path = ROOT / 'results/recursive-witnesses/certs' \
                / f'{case_id}-api.proof.json'
            cert = json.loads(path.read_text(encoding='utf-8'))
            self.assertEqual(qrecsearch.evaluate_certificate(cert, nv),
                             expected)


class TestRecsearchProve(unittest.TestCase):
    def assert_recurrence_outcome(self, goal, domain):
        r = qsearch.prove(goal, domain=domain, time_budget=8)
        rec = r['stats']['recurrence']
        self.assertTrue(rec['attempted'], r)
        self.assertGreater(rec['transforms'], 0, r)
        self.assertGreater(rec['base_attempts'], 0, r)
        self.assertEqual(r['status'], 'proved', r)
        self.assertIs(qcheck.verify(goal, r['certificate'],
                                    domain=domain), True)
        cert2 = json.loads(json.dumps(r['certificate']))
        self.assertIs(qcheck.verify(goal, cert2, domain=domain), True)
        self.assertEqual(cert2['proof']['tree']['rule'],
                         'recursive_witness')
        return r

    def test_floor_and_remainder_via_prove(self):
        self.assert_recurrence_outcome(
            'forall n. exists w. n>=2*w and 2*w+1>=n', 'natural')
        self.assert_recurrence_outcome(
            'forall n. exists q,r. n=2*q+r and 2>r', 'natural')
        self.assert_recurrence_outcome(
            'forall t. exists u. t>=2*u and 2*u+1>=t', 'natural')

    def test_fibonacci_fast_growth_via_prove(self):
        self.assert_recurrence_outcome(
            'forall n. exists a,b. a*a-a*b-b*b=1 and b>=n '
            'and a>=1 and 2*b>=a and a>=b', 'natural')

    def test_positive_via_prove(self):
        self.assert_recurrence_outcome(
            'forall n. exists w. 2*w<=n+1 and n<=2*w', 'positive')

    def test_disabled_ablation(self):
        # 两条补救策略均关闭才是递归消融；invariants 默认开启时同一
        # 目标可由差分轨道证明（见 tests/test_qinvsearch.py）。
        r = qsearch.prove('forall n. exists w. n>=2*w and 2*w+1>=n',
                          domain='natural', time_budget=6, recurrence=False,
                          invariants=False)
        self.assertEqual(r['status'], 'unknown', r)
        self.assertFalse(r['stats']['recurrence']['attempted'])
        self.assertEqual(r['stats']['recurrence']['reason'], 'disabled')
        self.assertEqual(r['stats']['invariants']['reason'], 'disabled')

    def test_explicit_small_budgets_block_recurrence(self):
        # 负测：调用者任一预算显式小于默认时，不得以附加递归搜索
        # 越过上限（即使目标本可由递归补救证明）。
        goal = 'forall n. exists w. n>=2*w and 2*w+1>=n'
        for kw in ({'witness_budget': 1}, {'node_budget': 1},
                   {'exists_budget': 1}, {'quantifier_budget': 1}):
            with self.subTest(**kw):
                r = qsearch.prove(goal, domain='natural', time_budget=6,
                                  **kw)
                self.assertEqual(r['status'], 'unknown', r)
                self.assertIsNone(r['certificate'])
                rec = r['stats']['recurrence']
                self.assertFalse(rec['attempted'])
                self.assertEqual(rec['reason'], 'explicit_budget_small')

    def test_params_present_inapplicable(self):
        r = qsearch.prove('forall n. exists w. n>=2*w and 2*w+1>=n',
                          given='n>=0', domain='natural', time_budget=6)
        self.assertEqual(r['status'], 'unknown', r)
        rec = r['stats']['recurrence']
        self.assertFalse(rec['attempted'])
        self.assertEqual(rec['reason'], 'inapplicable:params_present')

    def test_domain_inapplicable(self):
        r = qsearch.prove('forall n. exists w. n=2*w', domain='integer',
                          time_budget=6)
        self.assertEqual(r['status'], 'unknown', r)
        self.assertEqual(r['stats']['recurrence']['reason'],
                         'inapplicable:domain')

    def test_no_recurrence_stays_unknown_not_disproved(self):
        r = qsearch.prove('forall n. exists w. w*w=n and w<n',
                          domain='natural', time_budget=8)
        self.assertEqual(r['status'], 'unknown', r)
        self.assertIsNone(r['certificate'])
        self.assertTrue(r['stats']['recurrence']['attempted'])
        self.assertEqual(r['stats']['recurrence']['reason'],
                         'no_recurrence_found')

    def test_explicit_recurrence_budget_is_bounded(self):
        start = time.monotonic()
        r = qsearch.prove('forall n. exists w. n>=2*w and 2*w+1>=n',
                          domain='natural', time_budget=8,
                          recurrence_budget=0.05)
        elapsed = time.monotonic() - start
        self.assertLess(elapsed, 4.0)
        if r['status'] == 'proved':
            self.assertIs(qcheck.verify(
                'forall n. exists w. n>=2*w and 2*w+1>=n',
                r['certificate'], domain='natural'), True)

    def test_recurrence_too_large_fallback_not_logic_error(self):
        goal = 'forall n. exists w. n>=2*w and 2*w+1>=n'
        with mock.patch.object(qrecsearch, 'search',
                               side_effect=TooLarge('too large')):
            # invariants=False 隔离递归补救本身的 TooLarge 语义。
            r = qsearch.prove(goal, domain='natural', time_budget=6,
                              invariants=False)
        self.assertEqual(r['status'], 'unknown', r)
        self.assertIsNone(r['certificate'])
        rec = r['stats']['recurrence']
        self.assertTrue(rec['attempted'])
        self.assertTrue(rec['reason'].startswith('resource_limit:TooLarge'),
                        rec)
        # 普通逻辑错误不吞：RuntimeError 照常冒出 prove。
        with mock.patch.object(qrecsearch, 'search',
                               side_effect=RuntimeError('logic bug')):
            with self.assertRaises(RuntimeError):
                qsearch.prove(goal, domain='natural', time_budget=6)

    def test_original_budgets_not_enlarged(self):
        # integer 域递归不适用：原 witness_budget 熔断语义保持不变。
        r = qsearch.prove('forall x. exists y,z. y^3+z^3=x', witness_budget=5)
        self.assertEqual((r['status'], r['stats']['candidates'],
                          r['stats']['reason']),
                         ('unknown', 5, 'witness_budget'))
        self.assertEqual(r['stats']['recurrence']['reason'],
                         'inapplicable:domain')
        # 原策略已证出的例子不启动递归补救，签名不变。
        r = qsearch.prove('forall a,b. exists y,z. y+z=a+b and y-z=a-b',
                          domain='integer', time_budget=6)
        self.assertEqual(r['status'], 'proved', r)
        self.assertEqual(r['stats']['recurrence']['reason'], 'not_started')

    def test_tampered_recurrence_certificate_rejected(self):
        r = self.assert_recurrence_outcome(
            'forall n. exists w. n>=2*w and 2*w+1>=n', 'natural')
        cert = json.loads(json.dumps(r['certificate']))
        cert['proof']['tree']['steps'][0][0][0] += 1
        with self.assertRaises(ValueError):
            qcheck.verify('forall n. exists w. n>=2*w and 2*w+1>=n', cert,
                          domain='natural')


if __name__ == '__main__':
    unittest.main()
