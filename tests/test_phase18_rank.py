import json
import time
import unittest
from fractions import Fraction
from pathlib import Path

import descent.lemma_search as lemma_search
import phase18_rank
from descent.lemma_cone import solve_cone
from descent.lemma_bank import LemmaBank
from descent.lemma_net import load_model
from descent.statement import parse_problem

ROOT = Path(__file__).resolve().parents[1]


def _arm(status='unresolved', verified=False, contrib=None, reason=None):
    return {'status': status, 'combined': contrib is not None,
            'verified': verified, 'combine_seconds': 0.01,
            'contribution_ids': contrib, 'error': None,
            'cone_diag': {'reason': reason} if reason else None}


class TestPureHelpers(unittest.TestCase):
    def test_stable_order_ties_keep_insertion_order(self):
        self.assertEqual(phase18_rank.stable_order([1.0, 2.0, 2.0, 0.5]),
                         [1, 2, 0, 3])

    def test_coverage_recall_and_full(self):
        cov = phase18_rank.coverage([3, 5, 9], [9, 3, 1, 5], topk=2)
        self.assertEqual(cov['hits'], 2)
        self.assertAlmostEqual(cov['recall'], 2 / 3)
        self.assertFalse(cov['full_coverage'])
        cov = phase18_rank.coverage([3, 5], [5, 3, 1], topk=2)
        self.assertTrue(cov['full_coverage'])

    def test_reference_prefers_original_full_then_model_full(self):
        arms = {'original_full': _arm('verified', True, [2, 1]),
                'model_full': _arm('verified', True, [9])}
        self.assertEqual(phase18_rank.select_reference(arms),
                         ('original_full', [1, 2]))
        arms['original_full'] = _arm('unresolved')
        self.assertEqual(phase18_rank.select_reference(arms),
                         ('model_full', [9]))
        arms['model_full'] = _arm('unresolved')
        self.assertEqual(phase18_rank.select_reference(arms), (None, []))

    def test_classify_flags(self):
        arms = {'original_full': _arm('verified', True, [1]),
                'original_top24': _arm('unresolved'),
                'model_top24': _arm('verified', True, [1]),
                'model_full': _arm('verified', True, [1])}
        flags = phase18_rank.classify(
            arms, 'original_full',
            phase18_rank.coverage([1], [2, 1], topk=1),
            phase18_rank.coverage([1], [1], topk=1))
        self.assertIn('model_top24_verified', flags)
        self.assertIn('top24_ranking_gain', flags)
        no_ref = phase18_rank.classify(arms, None, None, None)
        self.assertIn('no_full_pool_verified_cert', no_ref)
        # 无参考证书时臂间增益/损失仍独立记录，不依赖覆盖率
        self.assertIn('top24_ranking_gain', no_ref)
        self.assertNotIn('model_top24_misses_ref_items', no_ref)

    def test_summarize_conditional_denominator_per_pool(self):
        def pool(ref, cov):
            return {'pool_size': 30, 'generation_seconds': 0.1,
                    'scoring_seconds': 0.2, 'scoring_error': None,
                    'generation_error': None, 'reference_ids': ref,
                    'coverage_original_topk': cov, 'coverage_model_topk': cov,
                    'flags': [], 'arms': {a: _arm() for a in phase18_rank.ARMS}}
        hit = phase18_rank.coverage([1], [1], topk=24)
        rows = [{'pools': {'transfer': pool([1], hit),
                           'transfer+residual+discover': pool([], None)}},
                {'pools': {'transfer': pool([], None),
                           'transfer+residual+discover': pool([], None)}}]
        summary = phase18_rank.summarize(rows)
        rows[0]['pools']['transfer']['arms']['original_full'] = _arm(
            'unresolved', reason='phase1_optimum_positive_artificial')
        summary = phase18_rank.summarize(rows)
        self.assertEqual(summary['transfer']['full_pool_cone_infeasible'],
                         {'original_full': 1, 'model_full': 0})
        # 条件分母只计有参考证书的题，且两池不混合
        self.assertEqual(summary['transfer']['coverage_model_topk']['denominator'], 1)
        self.assertEqual(summary['transfer']['with_reference_cert'], 1)
        other = summary['transfer+residual+discover']
        self.assertEqual(other['coverage_model_topk']['denominator'], 0)
        self.assertIsNone(other['coverage_model_topk']['micro_recall'])


class TestPoolGeneration(unittest.TestCase):
    def test_combine_restored_and_pool_ids_sequential(self):
        cases = json.loads((ROOT / 'tests/phase17_holdout.json').read_text())
        bank = LemmaBank(json.loads((ROOT / 'results/phase15-bank.json').read_text()))
        q = cases[1]
        problem = parse_problem(q['goal'], q.get('given', ''), q.get('domain', 'real'))
        before = lemma_search._combine
        pool = phase18_rank.generate_pool(problem, bank, 'transfer', False)
        self.assertIs(lemma_search._combine, before)
        self.assertEqual(pool['ids'], list(range(len(pool['ids']))))
        self.assertGreater(len(pool['ids']), 0)

    def test_none_before_deadline_is_unresolved_not_failed(self):
        cases = json.loads((ROOT / 'tests/phase17_holdout.json').read_text())
        q = cases[0]
        problem = parse_problem(q['goal'], q.get('given', ''), q.get('domain', 'real'))
        before = lemma_search._combine
        lemma_search._combine = lambda *a, **k: None
        try:
            arm = phase18_rank.attempt_arm(
                q, problem, [], [], [(problem.goal.fact.p, None, None)], [0], [0],
                budget=5.0)
        finally:
            lemma_search._combine = before
        self.assertEqual(arm['status'], 'unresolved')

    def test_none_after_actual_deadline_is_timeout(self):
        cases = json.loads((ROOT / 'tests/phase17_holdout.json').read_text())
        q = cases[0]
        problem = parse_problem(q['goal'], q.get('given', ''), q.get('domain', 'real'))

        def slow_none(*a, **k):
            time.sleep(0.05)
            return None
        before = lemma_search._combine
        lemma_search._combine = slow_none
        try:
            arm = phase18_rank.attempt_arm(
                q, problem, [], [], [(problem.goal.fact.p, None, None)], [0], [0],
                budget=0.01)
        finally:
            lemma_search._combine = before
        self.assertEqual(arm['status'], 'timeout')

    def test_equalities_alone_do_not_count_as_lemma_success(self):
        query = dict(goal='a^2+b^2>=0', given='a^2+b^2=1', domain='real')
        problem = parse_problem(**query)
        result = phase18_rank.attempt_arm(
            query, problem, [problem.given[0].fact.p], [],
            [({'aa': Fraction(1)}, None, None)], [0], [0])
        self.assertEqual(result['status'], 'unresolved')
        self.assertEqual(result['cone_diag']['reason'], 'no_candidate_used')

    def test_attempt_arm_stores_cone_diag(self):
        cases = json.loads((ROOT / 'tests/phase17_holdout.json').read_text())
        q = cases[0]
        problem = parse_problem(q['goal'], q.get('given', ''), q.get('domain', 'real'))

        def fake_combine(*a, cone_diag=None, **k):
            cone_diag.update({'reason': 'missing_monomial'})
            return None
        before = lemma_search._combine
        lemma_search._combine = fake_combine
        try:
            arm = phase18_rank.attempt_arm(
                q, problem, [], [], [(problem.goal.fact.p, None, None)], [0], [0],
                budget=5.0)
        finally:
            lemma_search._combine = before
        self.assertEqual(arm['status'], 'unresolved')
        self.assertEqual(arm['cone_diag']['reason'], 'missing_monomial')

    def test_scoring_exception_propagates_not_partial(self):
        cases = json.loads((ROOT / 'tests/phase17_holdout.json').read_text())
        bank = LemmaBank(json.loads((ROOT / 'results/phase15-bank.json').read_text()))
        q = cases[1]
        calls = [0]

        def bad_ranker(*a):
            calls[0] += 1
            if calls[0] > 1:
                raise RuntimeError('score boom')
            return 0.0
        with self.assertRaises(RuntimeError):
            phase18_rank.diagnose_pool(q, bank, bad_ranker, 'transfer', False)

    def test_empty_arm_not_attempted_without_combine(self):
        cases = json.loads((ROOT / 'tests/phase17_holdout.json').read_text())
        q = cases[0]
        problem = parse_problem(q['goal'], q.get('given', ''), q.get('domain', 'real'))
        arm = phase18_rank.attempt_arm(q, problem, [], [], [], [], [], budget=0.1)
        self.assertEqual(arm['status'], 'not_attempted')


class TestConeDiag(unittest.TestCase):
    def test_success_and_no_diag_compat(self):
        gens = [{'a': Fraction(1)}]
        self.assertEqual(solve_cone({'a': Fraction(2)}, gens,
                                    deadline=time.monotonic() + 5),
                         [Fraction(2)])
        diag = {}
        self.assertEqual(solve_cone({'a': Fraction(2)}, gens,
                                    deadline=time.monotonic() + 5, diag=diag),
                         [Fraction(2)])
        self.assertEqual(diag['reason'], 'success')

    def test_missing_monomial(self):
        diag = {}
        out = solve_cone({'a': Fraction(1)}, [{'b': Fraction(1)}],
                         deadline=time.monotonic() + 5, diag=diag)
        self.assertIsNone(out)
        self.assertEqual(diag['reason'], 'missing_monomial')
        self.assertEqual(diag['monomial'], 'a')

    def test_phase1_optimum_positive_artificial(self):
        diag = {}
        out = solve_cone({'a': Fraction(1)}, [{'a': Fraction(-1)}],
                         deadline=time.monotonic() + 5, diag=diag)
        self.assertIsNone(out)
        self.assertEqual(diag['reason'],
                         'phase1_optimum_positive_artificial')
        self.assertGreater(diag['artificial_positive_count'], 0)

    def test_pivot_limit_and_deadline(self):
        diag = {}
        out = solve_cone({'a': Fraction(1), 'b': Fraction(1)},
                         [{'a': Fraction(1)}, {'b': Fraction(1)}],
                         deadline=time.monotonic() + 5, max_pivots=0, diag=diag)
        self.assertIsNone(out)
        self.assertEqual(diag['reason'], 'pivot_limit')
        diag = {}
        out = solve_cone({'a': Fraction(1)}, [{'a': Fraction(1)}],
                         deadline=time.monotonic() - 1, diag=diag)
        self.assertIsNone(out)
        self.assertEqual(diag['reason'], 'deadline')

    def test_combine_default_does_not_pass_diag(self):
        seen = []

        def fake_solve(*a, **k):
            seen.append(k)
            return None
        before = lemma_search.solve_cone
        lemma_search.solve_cone = fake_solve
        try:
            poly = {'a': Fraction(1)}
            lemma_search._combine(poly, {'a': 'real'}, [], [], [], 0.0)
            self.assertNotIn('diag', seen[-1])
            diag = {}
            lemma_search._combine(poly, {'a': 'real'}, [], [], [], 0.0,
                                  cone_diag=diag)
            self.assertIs(seen[-1].get('diag'), diag)
        finally:
            lemma_search.solve_cone = before


if __name__ == '__main__':
    unittest.main()
