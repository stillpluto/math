"""lemma_trace 定向测试: 只测 lemma_search.search 与 prove_unified 透传。"""
import inspect
import json
import time
import unittest
from fractions import Fraction
from unittest.mock import patch

from descent.lemma_bank import LemmaBank, ray
from descent.lemma_search import search
from descent.proofcheck import decode_poly, verify
from descent.statement import parse_problem
from descent.unified import prove_unified


def _bank_from(goal, given=''):
    bank = LemmaBank()
    problem = parse_problem(goal, given)
    found = search(problem, bank, mode='discover', deadline=time.monotonic() + 2)
    if not found:
        raise AssertionError(f'冷发现训练失败: {goal}')
    cert = dict(goal=problem.goal.source, given=problem.header()['given'],
                domain=problem.domain, proof=found[0])
    bank.learn(goal, given, problem.domain, cert)
    return bank


def _events(trace, name):
    return [e for e in trace if e['event'] == name]


def _cert_contributions(node):
    """从证书按多项式读出 (多项式, 精确系数) 对, 不复用轨迹计数逻辑。"""
    polys, cur = [], node
    while cur.get('rule') == 'lemma':
        if cur.get('lemma_op') == '>=':
            polys.append(decode_poly(cur['lemma_poly']))
        cur = cur['child']
    return list(zip(polys, cur['ge_coeffs']))


class LemmaTraceTests(unittest.TestCase):
    def test_discover_candidates_and_combined_contributions(self):
        goal = 'a^2+b^2+c^2>=a*b+b*c+c*a'
        problem = parse_problem(goal)
        trace = []
        found = search(problem, LemmaBank(), mode='discover',
                       deadline=time.monotonic() + 2, lemma_trace=trace)
        self.assertIsNotNone(found)
        node, _evidence = found
        cert = dict(goal=problem.goal.source, given=problem.header()['given'],
                    domain=problem.domain, proof=json.loads(json.dumps(node)))
        verify(goal, cert)
        self.assertEqual(json.loads(json.dumps(trace)), trace)

        cands = _events(trace, 'candidate')
        self.assertEqual([c['candidate_id'] for c in cands], list(range(len(cands))))
        self.assertEqual(len({ray(decode_poly(c['poly'])) for c in cands}), len(cands))
        for cand in cands:
            self.assertEqual(set(cand), {'event', 'round', 'phase', 'candidate_id',
                                         'poly', 'proof', 'bank_record_index'})
            self.assertEqual((cand['round'], cand['phase'], cand['bank_record_index']),
                             (0, 'discover', None))

        combos = _events(trace, 'combination')
        self.assertEqual(len(combos), 1)
        combo = combos[0]
        self.assertEqual(set(combo), {'event', 'round', 'phase', 'pool_size',
                                      'result', 'contributions'})
        self.assertEqual((combo['round'], combo['phase'], combo['pool_size'], combo['result']),
                         (0, 'discover', len(cands), 'combined'))
        self.assertGreater(len(cands), len(combo['contributions']))  # 有未选中候选
        by_id = {c['candidate_id']: c for c in cands}
        got = [(decode_poly(by_id[cid]['poly']), coeff)
               for cid, coeff in combo['contributions']]
        self.assertEqual(got, _cert_contributions(node))
        for _poly, coeff in got:
            self.assertGreater(Fraction(coeff), 0)
        # 组合形成不等于统一核验通过: 终局称 combined, 不称 proved。
        self.assertEqual(_events(trace, 'finished'), [{'event': 'finished', 'result': 'combined'}])
        self.assertNotIn('proved', {e.get('result') for e in trace})

    def test_transfer_candidate_source(self):
        bank = _bank_from('x^4+y^4>=x^3*y+x*y^3', 'x>=0,y>=0')
        problem = parse_problem('u^8+v^8+w^8>=u^6*v^2+v^6*w^2+w^6*u^2')
        trace = []
        found = search(problem, bank, mode='transfer',
                       deadline=time.monotonic() + 2, lemma_trace=trace)
        self.assertIsNotNone(found)
        node, evidence = found
        cands = _events(trace, 'candidate')
        self.assertTrue(cands)
        self.assertTrue(all(c['phase'] == 'transfer' for c in cands))
        combo = _events(trace, 'combination')[0]
        by_id = {c['candidate_id']: c for c in cands}
        self.assertEqual(evidence['lemma_sources'],
                         [by_id[cid]['bank_record_index'] for cid, _c in combo['contributions']])
        self.assertTrue(all(by_id[cid]['bank_record_index'] == 0
                            for cid, _c in combo['contributions']))
        got = [(decode_poly(by_id[cid]['poly']), coeff)
               for cid, coeff in combo['contributions']]
        self.assertEqual(got, _cert_contributions(node))

    def test_hybrid_rounds_cumulative_pool(self):
        bank = _bank_from('a^2+b^2+c^2>=a*b+b*c+c*a')
        problem = parse_problem('a^3+b^3>=a^2*b+a*b^2', 'a>=0,b>=0')
        trace = []
        found = search(problem, bank, mode='hybrid',
                       deadline=time.monotonic() + 3, lemma_trace=trace)
        self.assertIsNotNone(found)
        self.assertEqual(found[1]['phase'], 'discover')
        combos = _events(trace, 'combination')
        self.assertEqual([(c['round'], c['phase'], c['result']) for c in combos],
                         [(0, 'transfer', 'failed'), (1, 'discover', 'combined')])
        self.assertEqual(combos[0]['contributions'], [])
        self.assertGreater(combos[1]['pool_size'], combos[0]['pool_size'])
        by_id = {c['candidate_id']: c for c in _events(trace, 'candidate')}
        for cid, _coeff in combos[1]['contributions']:
            self.assertEqual((by_id[cid]['round'], by_id[cid]['phase']), (1, 'discover'))
        self.assertEqual(_events(trace, 'finished'), [{'event': 'finished', 'result': 'combined'}])

    def test_failed_combination_has_empty_contributions(self):
        problem = parse_problem('x^2+y^2>=3*x*y', 'x>=0,y>=0')
        trace = []
        self.assertIsNone(search(problem, LemmaBank(), mode='discover',
                                 deadline=time.monotonic() + 2, lemma_trace=trace))
        self.assertTrue(_events(trace, 'candidate'))  # 候选已入池, 不得由失败判其为假
        combo = _events(trace, 'combination')[0]
        self.assertEqual((combo['result'], combo['contributions']), ('failed', []))
        self.assertEqual(_events(trace, 'finished'), [{'event': 'finished', 'result': 'failed'}])

    def test_timeout_before_search(self):
        problem = parse_problem('x^2+y^2>=2*x*y')
        trace = []
        self.assertIsNone(search(problem, LemmaBank(), deadline=time.monotonic() - 1,
                                 lemma_trace=trace))
        self.assertEqual(trace, [{'event': 'finished', 'result': 'timeout'}])

    def test_timeout_during_generation(self):
        problem = parse_problem('x^2+y^2>=2*x*y')
        candidate = ({'xx': Fraction(1), 'yy': Fraction(1)},
                     {'rule': 'sos', 'multiplier': None,
                      'squares': [{'weight': '1', 'poly': {'x': '1'}},
                                  {'weight': '1', 'poly': {'y': '1'}}]})

        def slow_propose(*_args, **_kwargs):
            time.sleep(0.05)
            yield candidate  # 恢复后的 (poly, proof) 二元形态

        trace = []
        with patch('descent.lemma_search._propose', side_effect=slow_propose):
            self.assertIsNone(search(problem, LemmaBank(), mode='discover',
                                     deadline=time.monotonic() + 0.01, lemma_trace=trace))
        self.assertEqual(trace, [{'event': 'finished', 'result': 'timeout'}])

    def test_transfer_without_sources(self):
        problem = parse_problem('x^2+y^2>=2*x*y')
        trace = []
        self.assertIsNone(search(problem, LemmaBank(), mode='transfer',
                                 deadline=time.monotonic() + 1, lemma_trace=trace))
        self.assertEqual(trace, [{'event': 'finished', 'result': 'not_attempted'}])

    def test_prove_unified_passthrough_and_trace_off(self):
        self.assertEqual(inspect.signature(prove_unified).parameters['lemma_trace'].kind,
                         inspect.Parameter.KEYWORD_ONLY)
        self.assertIsNone(inspect.signature(prove_unified).parameters['lemma_trace'].default)
        goal = 'a^2+b^2+c^2>=a*b+b*c+c*a'
        trace = []
        result = prove_unified(goal, lemma_bank=LemmaBank(), lemma_mode='discover',
                               lemma_trace=trace, time_budget=2)
        self.assertEqual((result['status'], result['stats']['tactic']), ('proved', 'auxiliary'))
        self.assertEqual(_events(trace, 'finished'), [{'event': 'finished', 'result': 'combined'}])
        by_id = {c['candidate_id']: c for c in _events(trace, 'candidate')}
        combo = _events(trace, 'combination')[0]
        got = [(decode_poly(by_id[cid]['poly']), coeff)
               for cid, coeff in combo['contributions']]
        self.assertEqual(got, _cert_contributions(result['certificate']['proof']))

        # 不开启轨迹时不构造记录器、不生成日志, 且证书不变。
        with patch('descent.lemma_search._Trace', side_effect=AssertionError):
            off = prove_unified(goal, lemma_bank=LemmaBank(), lemma_mode='discover',
                                time_budget=2)
        self.assertEqual(off['certificate'], result['certificate'])
        empty = []
        self.assertEqual(prove_unified('x^2>=0', lemma_trace=empty, time_budget=1)['status'],
                         'proved')
        self.assertEqual(empty, [])  # 无引理库时没有辅助搜索


if __name__ == '__main__':
    unittest.main()
