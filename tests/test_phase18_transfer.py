"""阶段18定量四臂脚本回归: 题单/乱序/汇总/审计拒绝/单题纯迁移试验。"""
import time
import unittest

import phase17_benchmark as b17
import phase18_benchmark as b18
import phase18_transfer as t18
from descent.lemma_bank import LemmaBank
from descent.lemma_search import search
from descent.statement import parse_problem


class TransferScriptTests(unittest.TestCase):
    def test_cases_36_unique(self):
        ids, queries = t18._cases()
        self.assertEqual(len(ids), 36)
        self.assertEqual(len(set(ids)), 36)
        self.assertEqual(len(queries), 36)

    def test_arms_and_fixed_order(self):
        self.assertEqual(t18.ARM_NAMES, ('old_nomatch', 'old_match',
                                         'grown_nomatch', 'grown_match'))
        first = t18._order(0, 'F01')
        self.assertEqual(sorted(first), sorted(t18.ARMS))
        self.assertEqual(first, t18._order(0, 'F01'))

    def test_summary_counts(self):
        def runs(**kw):
            base = {a: {'status': 'unknown', 'elapsed': 0.1, 'tactic': None,
                        'candidates': None, 'refs': []} for a in t18.ARM_NAMES}
            for arm, status in kw.items():
                base[arm].update(status=status, tactic='auxiliary',
                                 candidates=3, refs=[0])
            return base

        rows = [{'id': 'A', 'runs': runs(old_match='proved',
                                         grown_match='proved')},
                {'id': 'B', 'runs': runs(old_nomatch='proved',
                                         old_match='proved',
                                         grown_nomatch='proved')}]
        summary = t18._summary(rows)
        self.assertEqual(summary['proved'], {'old_nomatch': 1, 'old_match': 2,
                                             'grown_nomatch': 1,
                                             'grown_match': 1})
        self.assertEqual(summary['any_proved'], ['A', 'B'])
        self.assertEqual(summary['match_effect']['old'],
                         {**summary['match_effect']['old'],
                          'gained': 1, 'lost': 0})

    def test_audit_rows_rejects_bad_rows(self):
        _ids, queries = t18._cases()
        base = {'status': 'unknown', 'refs': [], 'phase': None,
                'match_positions': None, 'reduce_positions': None,
                'certificate': None, 'tactic': None, 'candidates': None,
                'residual_used': None, 'ranked': None,
                'residual_positions': None, 'elapsed': 0}

        def row_with(arm, **kw):
            runs = {a: dict(base) for a in t18.ARM_NAMES}
            runs[arm].update(kw)
            return [{'query': queries[0], 'runs': runs}]

        cases = [
            ('old_nomatch', {'status': 'timeout'}),
            ('old_match', {'status': 'proved', 'phase': 'discover',
                           'refs': [0]}),
            ('grown_match', {'status': 'proved', 'phase': 'transfer',
                             'refs': [None]}),
            ('old_nomatch', {'match_positions': [0]}),
        ]
        for arm, kw in cases:
            with self.subTest(arm=arm, kw=kw):
                with self.assertRaises(ValueError):
                    t18._audit_rows(row_with(arm, **kw), LemmaBank(),
                                    LemmaBank())

    def test_audit_rejects_error_row_with_certificate(self):
        _ids, queries = t18._cases()
        row = b17._row('error', 0.0, error='x', certificate={'proof': {}})
        with self.assertRaises(ValueError):
            b18.audit(queries[0], 'old', row, LemmaBank(), LemmaBank())

    def test_trial_transfer_only_small_case(self):
        src_goal = ("u^2+4*v^2+w^2+4*u*v+x^2+2*x*y+y^2>=2*u*w+4*v*w")
        found = search(parse_problem(src_goal), LemmaBank(),
                       deadline=time.monotonic() + 10, mode='discover',
                       lemma_residual=True, lemma_batch=24)
        self.assertIsNotNone(found)
        cert = {'goal': src_goal, 'given': [], 'domain': 'real',
                'proof': found[0]}
        bank = LemmaBank()
        bank.learn(src_goal, '', 'real', cert)
        q = {'goal': '6*a^2+6*c^2+4*a*b^2>=4*b^2*c',
             'given': 'b^4=a^2+c^2', 'domain': 'real'}
        matched = t18._trial(q, bank, True)
        self.assertEqual(matched['status'], 'proved')
        self.assertEqual(matched['refs'], [0, 0])
        self.assertTrue(matched['match_positions'])
        self.assertEqual(t18._trial(q, bank, False)['status'], 'unknown')


if __name__ == '__main__':
    unittest.main()
