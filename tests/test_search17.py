"""阶段17定向测试: 残差发现优先、神经排序/批次消融、统计口径与 CLI 透传。

同事模块 (lemma_residual/lemma_net) 未就绪时以受控假模块/排序函数注入,
不读写真实库; 所有临时文件均在仓外临时目录。
"""
import inspect
import io
import json
import sys
import tempfile
import time
import types
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

from descent import lemmas as lemmas_cli
from descent.lemma_bank import LemmaBank, ray
from descent.lemma_search import search
from descent.local_bank import LocalBankError, LocalLemmaBank
from descent.proofcheck import decode_poly, verify
from descent.statement import parse_problem, scale
from descent.unified import prove_unified

GOAL = 'a^2+b^2+c^2>=a*b+b*c+c*a'
TRAIN_GOAL = 'x^4+y^4>=x^3*y+x*y^3'
TRAIN_GIVEN = 'x>=0,y>=0'
TRANSFER_GOAL = 'u^8+v^8+w^8>=u^6*v^2+v^6*w^2+w^6*u^2'


def _events(trace, name):
    return [e for e in trace if e['event'] == name]


def _cert_contributions(node):
    polys, cur = [], node
    while cur.get('rule') == 'lemma':
        if cur.get('lemma_op') == '>=':
            polys.append(decode_poly(cur['lemma_poly']))
        cur = cur['child']
    return list(zip(polys, cur['ge_coeffs']))


def _fake_residual(items, calls):
    mod = types.ModuleType('descent.lemma_residual')

    def discover(poly, domains, givens, *, deadline, limit=64):
        calls.append((poly, domains, givens, deadline, limit))
        yield from deepcopy(items)

    mod.discover = discover
    return mod


def _bank_from(goal, given=''):
    bank = LemmaBank()
    problem = parse_problem(goal, given)
    found = search(problem, bank, mode='discover', deadline=time.monotonic() + 3)
    if not found:
        raise AssertionError(f'训练冷发现失败: {goal}')
    cert = dict(goal=problem.goal.source, given=problem.header()['given'],
                domain=problem.domain, proof=found[0])
    bank.learn(goal, given, problem.domain, cert)
    return bank


def _check_trace_cert(case, trace, node):
    """轨迹组合贡献须与证书逐项对应 (编号->多项式/系数)。"""
    combos = _events(trace, 'combination')
    case.assertEqual(combos[-1]['result'], 'combined')
    by_id = {c['candidate_id']: c for c in _events(trace, 'candidate')}
    case.assertEqual([c['candidate_id'] for c in _events(trace, 'candidate')],
                     list(range(len(by_id))))  # 入池序编号, 不随排序重排
    got = [(decode_poly(by_id[cid]['poly']), coeff)
           for cid, coeff in combos[-1]['contributions']]
    case.assertEqual(got, _cert_contributions(node))


class _RealPool(unittest.TestCase):
    """真实冷发现池: 提供可信的贡献者/额外候选 (多项式, 证明) 对。"""

    @classmethod
    def setUpClass(cls):
        problem = parse_problem(GOAL)
        trace = []
        found = search(problem, LemmaBank(), mode='discover',
                       deadline=time.monotonic() + 5, lemma_trace=trace)
        if not found:
            raise AssertionError('真实冷发现失败')
        cls.problem = problem
        cls.evidence = found[1]
        cands = _events(trace, 'candidate')
        contrib_ids = {cid for cid, _c in _events(trace, 'combination')[0]['contributions']}
        cls.contrib = [(decode_poly(c['poly']), deepcopy(c['proof']))
                       for c in cands if c['candidate_id'] in contrib_ids]
        cls.extras = [(decode_poly(c['poly']), deepcopy(c['proof']))
                      for c in cands if c['candidate_id'] not in contrib_ids]
        cls.contrib_by_id_order = [c['candidate_id']
                                   for c in cands if c['candidate_id'] in contrib_ids]


class SignatureTests(unittest.TestCase):
    def test_keyword_defaults(self):
        for func in (prove_unified, search):
            params = inspect.signature(func).parameters
            for name, default in (('lemma_residual', False), ('lemma_ranker', None),
                                  ('lemma_batch', None)):
                self.assertEqual(params[name].kind, inspect.Parameter.KEYWORD_ONLY, name)
                self.assertEqual(params[name].default, default, name)

    def test_invalid_batch_rejected(self):
        with self.assertRaises(ValueError):
            prove_unified('x^2>=0', time_budget=1, lemma_batch=0)
        with self.assertRaises(ValueError):
            prove_unified('x^2>=0', time_budget=1, lemma_batch=True)
        with self.assertRaises(ValueError):
            search(parse_problem('x^2>=0'), LemmaBank(),
                   deadline=time.monotonic() + 1, lemma_batch=-1)


class DefaultCompatTests(_RealPool):
    def test_default_evidence_keys_unchanged(self):
        self.assertEqual(set(self.evidence),
                         {'lemma_candidates_tried', 'lemmas_proved', 'lemma_sources',
                          'reused', 'phase'})
        self.assertEqual(self.evidence['lemma_candidates_tried'],
                         len(self.contrib) + len(self.extras))

    def test_default_prove_stats_unchanged(self):
        result = prove_unified(GOAL, lemma_bank=LemmaBank(), lemma_mode='discover',
                               time_budget=3)
        self.assertEqual((result['status'], result['stats']['tactic']),
                         ('proved', 'auxiliary'))
        self.assertNotIn('residual_used', result['stats'])
        self.assertNotIn('residual_positions', result['stats'])
        self.assertNotIn('ranked', result['stats'])
        verify(GOAL, result['certificate'])


class ResidualTests(_RealPool):
    def test_residual_priority_replay_dedup_and_used(self):
        problem = self.problem
        first = self.contrib[0]
        items = [
            (scale(problem.goal.fact.p, 2), {}),          # 整题正比例: 排除
            (dict(first[0]), {}),                          # 坏证明: 重放淘汰
            first,                                         # 有效残差候选: 优先入池
            (scale(first[0], 3), {}),                     # 比例重复: 排除
            first,                                         # 重复: 排除
        ]
        calls = []
        mod = _fake_residual(items, calls)
        with patch.dict(sys.modules, {'descent.lemma_residual': mod}), \
                patch('descent.lemma_search._propose',
                      return_value=iter(deepcopy(self.contrib))):
            trace = []
            found = search(parse_problem(GOAL), LemmaBank(), mode='discover',
                           deadline=time.monotonic() + 5, lemma_trace=trace,
                           lemma_residual=True, lemma_batch=24)
        self.assertIsNotNone(found)
        node, evidence = found
        self.assertEqual(len(calls), 1)
        _poly, _domains, givens, _dl, limit = calls[0]
        self.assertEqual((givens, limit), ([], 64))
        self.assertEqual(evidence['residual_used'], 1)   # 仅首项按实际入池来源计
        self.assertEqual(evidence['residual_positions'], [0])  # >=序列中正贡献位置
        self.assertEqual(evidence['ranked'], 0)
        self.assertEqual(evidence['lemma_candidates_tried'], 3)
        self.assertEqual(evidence['phase'], 'discover')
        self.assertEqual(evidence['lemma_sources'], [None, None, None])
        cands = _events(trace, 'candidate')
        self.assertEqual([ray(decode_poly(c['poly'])) for c in cands],
                         [ray(p) for p, _n in self.contrib])  # 残差首项在最前, 垃圾未入池
        self.assertTrue(all(c['bank_record_index'] is None for c in cands))
        _check_trace_cert(self, trace, node)
        cert = dict(goal=problem.goal.source, given=problem.header()['given'],
                    domain='real', proof=json.loads(json.dumps(node)))
        verify(GOAL, cert)

    def test_residual_never_called_in_pure_transfer(self):
        bank = _bank_from(TRAIN_GOAL, TRAIN_GIVEN)
        calls = []
        mod = types.ModuleType('descent.lemma_residual')

        def discover(*_args, **_kwargs):
            calls.append(1)
            raise AssertionError('纯迁移不得调用残差发现')
            yield

        mod.discover = discover
        with patch.dict(sys.modules, {'descent.lemma_residual': mod}):
            found = search(parse_problem(TRANSFER_GOAL), bank, mode='transfer',
                           deadline=time.monotonic() + 3,
                           lemma_residual=True, lemma_batch=24)
        self.assertIsNotNone(found)
        self.assertEqual(calls, [])
        self.assertEqual(found[1]['phase'], 'transfer')
        self.assertEqual(found[1]['residual_used'], 0)
        self.assertEqual(found[1]['residual_positions'], [])
        self.assertTrue(found[1]['lemma_sources']
                        and all(s is not None for s in found[1]['lemma_sources']))

    def test_residual_non_invalidproof_error_not_swallowed(self):
        # 残差校验只跳过预期 InvalidProof; proof=None 触发的实现异常须上抛,
        # 不得被当作无效候选静默吞掉 ({} 的 InvalidProof 跳过见优先用例)。
        items = [(dict(self.contrib[0][0]), None)]
        mod = _fake_residual(items, [])
        with patch.dict(sys.modules, {'descent.lemma_residual': mod}), \
                patch('descent.lemma_search._propose', return_value=iter([])):
            with self.assertRaises(AttributeError):
                search(parse_problem(GOAL), LemmaBank(), mode='discover',
                       deadline=time.monotonic() + 5, lemma_residual=True)

    def test_prove_unified_residual_success_stats(self):
        calls = []
        mod = _fake_residual([self.contrib[0]], calls)
        with patch.dict(sys.modules, {'descent.lemma_residual': mod}), \
                patch('descent.lemma_search._propose',
                      return_value=iter(deepcopy(self.contrib))):
            result = prove_unified(GOAL, lemma_bank=LemmaBank(), lemma_mode='discover',
                                   lemma_residual=True,
                                   lemma_ranker=lambda poly, p, proof: 1.0,
                                   lemma_batch=24, time_budget=3)
        self.assertEqual((result['status'], result['stats']['tactic']),
                         ('proved', 'auxiliary'))
        stats = result['stats']
        self.assertEqual((stats['phase'], stats['residual_used'], stats['ranked'],
                          stats['lemma_candidates_tried']), ('discover', 1, 3, 3))
        self.assertEqual(stats['residual_positions'], [0])
        verify(GOAL, result['certificate'])


class RankingBatchTests(_RealPool):
    def test_ranked_batch_then_full_trace_mapping(self):
        score_by_ray = {ray(p): s for (p, _n), s in
                        zip(self.contrib, (1.0, 2.0, 10.0))}
        rank_calls = []

        def ranker(_poly, p, _proof):
            rank_calls.append(ray(p))
            return score_by_ray[ray(p)]

        with patch('descent.lemma_search._propose',
                   return_value=iter(deepcopy(self.contrib))):
            trace = []
            found = search(parse_problem(GOAL), LemmaBank(), mode='discover',
                           deadline=time.monotonic() + 5, lemma_trace=trace,
                           lemma_ranker=ranker, lemma_batch=1)
        self.assertIsNotNone(found)
        node, evidence = found
        combos = _events(trace, 'combination')
        self.assertEqual([(c['pool_size'], c['result']) for c in combos],
                         [(1, 'failed'), (3, 'combined')])  # 先试榜首1项, 失败试全池
        self.assertEqual(combos[0]['candidate_ids'], [2])        # 实际送入编号
        self.assertEqual(combos[-1]['candidate_ids'], [2, 1, 0])  # 原始编号按尝试序
        self.assertEqual([cid for cid, _c in combos[-1]['contributions']], [2, 1, 0])
        self.assertEqual((evidence['ranked'], len(rank_calls)), (3, 3))  # 各打一次
        self.assertEqual(len(set(rank_calls)), 3)
        self.assertEqual(evidence['lemma_candidates_tried'], 3)
        self.assertEqual(evidence['residual_used'], 0)
        _check_trace_cert(self, trace, node)
        cert = dict(goal=self.problem.goal.source,
                    given=self.problem.header()['given'], domain='real',
                    proof=json.loads(json.dumps(node)))
        verify(GOAL, cert)

    def test_batch_first_success_counts_sent_not_generated(self):
        pool = deepcopy(self.contrib) + deepcopy(self.extras[:3])
        top = {ray(p) for p, _n in self.contrib}

        def ranker(_poly, p, _proof):
            return 10.0 if ray(p) in top else 0.0

        with patch('descent.lemma_search._propose', return_value=iter(pool)):
            trace = []
            found = search(parse_problem(GOAL), LemmaBank(), mode='discover',
                           deadline=time.monotonic() + 5, lemma_trace=trace,
                           lemma_ranker=ranker, lemma_batch=3)
        self.assertIsNotNone(found)
        _node, evidence = found
        self.assertEqual(len(_events(trace, 'candidate')), 6)   # 生成6
        self.assertEqual(len(_events(trace, 'combination')), 1)  # 首批即成功
        self.assertEqual(_events(trace, 'combination')[0]['pool_size'], 3)
        self.assertEqual(evidence['lemma_candidates_tried'], 3)  # 实际送入组合器3
        self.assertEqual(evidence['ranked'], 6)                  # 全池打分定榜首
        self.assertEqual(_events(trace, 'combination')[0]['candidate_ids'], [0, 1, 2])

    def test_batch_first_success_sent_ids_and_local_db_count_sent(self):
        # 真实池84项: 贡献者排在入池末尾, 神经榜首送入前24首试即成功。
        pool = deepcopy(self.extras) + deepcopy(self.contrib)
        offset = len(self.extras)
        contrib_ids = list(range(offset, offset + len(self.contrib)))
        top = {ray(p) for p, _n in self.contrib}

        def ranker(_poly, p, _proof):
            return 10.0 if ray(p) in top else 0.0

        with patch('descent.lemma_search._propose',
                   return_value=iter(deepcopy(pool))):
            trace = []
            found = search(parse_problem(GOAL), LemmaBank(), mode='discover',
                           deadline=time.monotonic() + 5, lemma_trace=trace,
                           lemma_ranker=ranker, lemma_batch=24)
        self.assertIsNotNone(found)
        node, evidence = found
        self.assertEqual(len(_events(trace, 'candidate')), len(pool))  # 生成84
        combos = _events(trace, 'combination')
        self.assertEqual(len(combos), 1)                               # 首批即成功
        self.assertEqual(combos[0]['candidate_ids'],
                         contrib_ids + list(range(24 - len(self.contrib))))
        self.assertEqual(evidence['lemma_candidates_tried'], 24)       # 只送入24
        _check_trace_cert(self, trace, node)  # 贡献仍按原始编号对应证书

        # 本地落库不得按生成数84写, 须按实际送入的不同编号24计。
        with tempfile.TemporaryDirectory() as tmp:
            trace2 = []
            with patch('descent.lemma_search._propose',
                       return_value=iter(deepcopy(pool))):
                result = prove_unified(GOAL, lemma_bank=LemmaBank(),
                                       lemma_mode='discover', lemma_trace=trace2,
                                       lemma_ranker=ranker, lemma_batch=24,
                                       time_budget=3)
            self.assertEqual(result['status'], 'proved')
            db = Path(tmp) / 'lemmas.sqlite3'
            local = LocalLemmaBank(db, include_frozen=False)
            recorded = local.record_search(goal=GOAL, given='', domain='real',
                                           elapsed_s=0.1, result=result,
                                           trace=trace2)
            self.assertEqual(recorded['candidates_tried'], 24)
            history = LocalLemmaBank(db, include_frozen=False) \
                .search_history(limit=1)[-1]
            self.assertEqual(history['candidates_tried'], 24)
            self.assertEqual(history['stats']['lemma_candidates_tried'], 24)
            self.assertEqual(
                sum(1 for e in history['trace'] if e['event'] == 'candidate'),
                len(pool))

    def test_ranker_stops_scoring_after_deadline(self):
        pool = deepcopy(self.contrib) + deepcopy(self.extras[:3])
        now = [time.monotonic()]
        start = now[0]
        calls = []

        def ranker(_poly, p, _proof):
            calls.append(ray(p))
            now[0] += 6.0  # 每次打分推进假时钟, 两次后越过 deadline
            return 0.0

        trace = []
        with patch('descent.lemma_search._propose', return_value=iter(pool)), \
                patch.object(time, 'monotonic', lambda: now[0]):
            found = search(parse_problem(GOAL), LemmaBank(), mode='discover',
                           deadline=start + 10, lemma_trace=trace,
                           lemma_ranker=ranker, lemma_batch=2)
        self.assertIsNone(found)
        self.assertEqual(len(calls), 2)  # 越过 deadline 后不再继续打分
        self.assertLess(len(calls), len(pool))
        self.assertEqual(trace[-1], {'event': 'finished', 'result': 'timeout'})

    def test_no_ranker_batch_uses_entry_order(self):
        with patch('descent.lemma_search._propose',
                   return_value=iter(deepcopy(self.contrib))):
            trace = []
            found = search(parse_problem(GOAL), LemmaBank(), mode='discover',
                           deadline=time.monotonic() + 5, lemma_trace=trace,
                           lemma_batch=1)
        self.assertIsNotNone(found)
        combos = _events(trace, 'combination')
        self.assertEqual([(c['pool_size'], c['result']) for c in combos],
                         [(1, 'failed'), (3, 'combined')])
        self.assertEqual([c['candidate_ids'] for c in combos], [[0], [0, 1, 2]])
        self.assertEqual(found[1]['ranked'], 0)
        self.assertEqual(found[1]['lemma_candidates_tried'], 3)

    def test_hybrid_cumulative_pool_scored_once_each(self):
        bank = _bank_from(GOAL)
        calls = []
        mod = _fake_residual([], calls)
        rank_calls = []

        def ranker(_poly, p, _proof):
            rank_calls.append(ray(p))
            return 0.0

        problem = parse_problem('a^3+b^3>=a^2*b+a*b^2', 'a>=0,b>=0')
        with patch.dict(sys.modules, {'descent.lemma_residual': mod}):
            trace = []
            found = search(problem, bank, mode='hybrid',
                           deadline=time.monotonic() + 5, lemma_trace=trace,
                           lemma_residual=True, lemma_ranker=ranker, lemma_batch=2)
        self.assertIsNotNone(found)
        node, evidence = found
        combos = _events(trace, 'combination')
        self.assertEqual([(c['round'], c['phase'], c['result']) for c in combos],
                         [(0, 'transfer', 'failed'), (0, 'transfer', 'failed'),
                          (1, 'discover', 'failed'), (1, 'discover', 'combined')])
        self.assertEqual([c['pool_size'] for c in combos[:3:2]], [2, 2])
        self.assertGreater(combos[3]['pool_size'], combos[1]['pool_size'])
        cands = _events(trace, 'candidate')
        self.assertEqual(evidence['ranked'], len(cands))       # 跨轮仅新候选补打分
        self.assertEqual(len(rank_calls), len(cands))
        self.assertEqual(evidence['lemma_candidates_tried'], combos[-1]['pool_size'])
        self.assertEqual(len(calls), 1)                        # 残差仅发现轮调用
        _check_trace_cert(self, trace, node)
        by_id = {c['candidate_id']: c for c in cands}
        self.assertTrue(all(by_id[cid]['round'] == 1
                            for cid, _c in combos[-1]['contributions']))

    def test_failure_fallback_retains_three_stats(self):
        rank_calls = []

        def ranker(_poly, _p, _proof):
            rank_calls.append(1)
            return 0.0

        trace = []
        result = prove_unified('x^2+y^2>=3*x*y', 'x>=0,y>=0', 'real', time_budget=3,
                               lemma_bank=LemmaBank(), lemma_mode='discover',
                               lemma_trace=trace, lemma_batch=1, lemma_ranker=ranker)
        stats = result['stats']
        self.assertNotEqual(stats.get('tactic'), 'auxiliary')  # 回退不得冒认迁移
        self.assertNotIn('phase', stats)
        self.assertEqual(stats['residual_used'], 0)            # 无证书不记使用
        self.assertEqual(stats['residual_positions'], [])
        combos = _events(trace, 'combination')
        self.assertTrue(combos)
        self.assertEqual(stats['ranked'], len(rank_calls))
        self.assertGreater(stats['ranked'], 0)
        self.assertEqual(stats['lemma_candidates_tried'],
                         max(c['pool_size'] for c in combos))


class LocalBatchCountTests(unittest.TestCase):
    """本地落库计数: 批次轨迹按送入编号去重, 旧轨迹按候选事件 (原契约)。"""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.dir = Path(self._tmp.name)
        self._n = 0

    def _record(self, trace, stats=None):
        self._n += 1
        db = self.dir / f'count{self._n}.sqlite3'
        local = LocalLemmaBank(db, include_frozen=False)
        recorded = local.record_search(
            goal='x^2>=0', given='', domain='real', elapsed_s=0.1,
            result={'status': 'unknown', 'certificate': None,
                    'stats': stats if stats is not None
                    else {'lemma_candidates_tried': 999}},
            trace=trace)
        history = LocalLemmaBank(db, include_frozen=False) \
            .search_history(limit=1)[-1]
        return recorded, history

    @staticmethod
    def _candidates(count):
        return [{'event': 'candidate', 'candidate_id': i} for i in range(count)]

    def test_batch_trace_counts_distinct_sent_ids(self):
        trace = self._candidates(5) + [
            {'event': 'combination', 'pool_size': 3, 'result': 'failed',
             'contributions': [], 'candidate_ids': [2, 2, 4]},
            {'event': 'combination', 'pool_size': 3, 'result': 'combined',
             'contributions': [[4, '1']], 'candidate_ids': [4, 1]},
        ]
        recorded, history = self._record(trace)
        self.assertEqual(recorded['candidates_tried'], 3)  # {2,4,1} 去重, 非生成5
        self.assertEqual(history['candidates_tried'], 3)
        self.assertEqual(history['stats']['lemma_candidates_tried'], 3)

    def test_old_trace_counts_candidate_events(self):
        trace = self._candidates(4) + [
            {'event': 'combination', 'pool_size': 4, 'result': 'combined',
             'contributions': [[0, '1']]},
        ]
        recorded, history = self._record(trace)
        self.assertEqual(recorded['candidates_tried'], 4)
        self.assertEqual(history['candidates_tried'], 4)

    def test_batch_no_combination_before_deadline_counts_zero(self):
        # 打分/生成耗尽期限、未提交组合: 有 candidate 无 combination,
        # 批次 stats.lemma_candidates_tried=0 为准, 不按生成数计。
        trace = self._candidates(3) + [{'event': 'finished', 'result': 'timeout'}]
        stats = {'lemma_candidates_tried': 0, 'residual_used': 0,
                 'residual_positions': [], 'ranked': 2}
        recorded, history = self._record(trace, stats)
        self.assertEqual(recorded['candidates_tried'], 0)
        self.assertEqual(history['candidates_tried'], 0)
        self.assertEqual(history['stats']['lemma_candidates_tried'], 0)

    def test_old_fallback_zero_stats_still_counts_candidates(self):
        # 旧回退: stats 同样是重建的 0, 但无批次标志, 仍按候选事件计。
        trace = self._candidates(3) + [{'event': 'finished', 'result': 'failed'}]
        recorded, history = self._record(trace, {'lemma_candidates_tried': 0})
        self.assertEqual(recorded['candidates_tried'], 3)
        self.assertEqual(history['candidates_tried'], 3)

    def test_batch_trace_bad_sent_ids_rejected(self):
        trace = self._candidates(1) + [
            {'event': 'combination', 'pool_size': 1, 'result': 'failed',
             'contributions': [], 'candidate_ids': ['x']},
        ]
        with self.assertRaises(LocalBankError):
            self._record(trace)


def _run_cli(argv):
    out, err = io.StringIO(), io.StringIO()
    code = 0
    with patch.object(sys, 'argv', ['descent.lemmas'] + argv), \
            redirect_stdout(out), redirect_stderr(err):
        try:
            lemmas_cli.main()
        except SystemExit as exc:
            code = exc.code if isinstance(exc.code, int) else 1
    return code, out.getvalue(), err.getvalue()


def _run_ok(argv):
    code, out, err = _run_cli(argv)
    if code != 0:
        raise AssertionError(f'CLI 失败 rc={code}: {err}\n{out}')
    return json.loads(out)


class CliTests(_RealPool):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.dir = Path(self._tmp.name)

    def _template(self):
        problem = parse_problem(TRAIN_GOAL, TRAIN_GIVEN)
        found = search(problem, LemmaBank(), mode='discover',
                       deadline=time.monotonic() + 3)
        cert = dict(goal=problem.goal.source, given=problem.header()['given'],
                    domain='real', proof=found[0])
        return {'status': 'proved', 'certificate': cert,
                'stats': {'tactic': 'auxiliary', 'lemma_sources': [None]}}

    def test_help_and_stats_conflict(self):
        _code, out, _err = _run_cli(['--help'])
        self.assertIn('--residual', out)
        self.assertIn('--neural', out)
        self.assertNotEqual(_run_cli(['--stats', '--residual'])[0], 0)
        self.assertNotEqual(_run_cli(['--stats', '--neural'])[0], 0)

    def test_flags_pass_batch24_default_unchanged(self):
        template = self._template()
        calls = []

        def fake(**kwargs):
            calls.append(kwargs)
            return deepcopy(template)

        base = [TRAIN_GOAL, '--given', TRAIN_GIVEN, '--empty', '--seconds', '1']
        with patch.object(lemmas_cli, 'prove_unified', fake):
            _run_ok(base)
            for key in ('lemma_batch', 'lemma_residual', 'lemma_ranker', 'lemma_trace'):
                self.assertNotIn(key, calls[-1])  # 默认旧契约调用形态不变
            _run_ok(base + ['--residual'])
            self.assertEqual(calls[-1]['lemma_batch'], 24)
            self.assertIs(calls[-1]['lemma_residual'], True)
            self.assertNotIn('lemma_ranker', calls[-1])

            net = types.ModuleType('descent.lemma_net')
            seen = {}
            sentinel = object()

            def load_model(path):
                seen['path'] = str(path)
                return sentinel

            net.load_model = load_model
            with patch.dict(sys.modules, {'descent.lemma_net': net}):
                _run_ok(base + ['--neural'])
                self.assertTrue(seen['path'].endswith('results/phase17-net.json'))
                self.assertEqual(calls[-1]['lemma_batch'], 24)
                self.assertIs(calls[-1]['lemma_ranker'], sentinel)
                self.assertNotIn('lemma_residual', calls[-1])
                _run_ok(base + ['--residual', '--neural'])
                self.assertIs(calls[-1]['lemma_residual'], True)
                self.assertIs(calls[-1]['lemma_ranker'], sentinel)

    def test_local_mode_cli_and_db_stats_consistent(self):
        net = types.ModuleType('descent.lemma_net')
        net.load_model = lambda path: (lambda poly, p, proof: 0.0)
        residual = _fake_residual([], [])
        db = self.dir / 'nested' / 'lemmas.sqlite3'
        with patch.dict(sys.modules, {'descent.lemma_net': net,
                                      'descent.lemma_residual': residual}):
            out = _run_ok([TRANSFER_GOAL, '--seconds', '3', '--local-db', str(db),
                           '--residual', '--neural'])
        self.assertEqual(out['status'], 'proved')
        for key in ('residual_used', 'ranked', 'lemma_candidates_tried'):
            self.assertIn(key, out['stats'])
        self.assertGreater(out['stats']['ranked'], 0)
        history = LocalLemmaBank(db, include_frozen=False).search_history(limit=1)[-1]
        for key in ('residual_used', 'ranked', 'lemma_candidates_tried'):
            self.assertEqual(out['stats'][key], history['stats'][key], key)
        self.assertEqual(out['stats']['lemma_candidates_tried'],
                         history['candidates_tried'])

    def test_batch_cli_local_db_counts_sent_distinct_ids(self):
        net = types.ModuleType('descent.lemma_net')
        net.load_model = lambda path: (lambda poly, p, proof: 0.0)
        residual = _fake_residual([], [])
        db = self.dir / 'batch_count.sqlite3'
        with patch.dict(sys.modules, {'descent.lemma_net': net,
                                      'descent.lemma_residual': residual}):
            out = _run_ok([TRANSFER_GOAL, '--seconds', '3', '--local-db', str(db),
                           '--residual', '--neural'])
        self.assertEqual(out['status'], 'proved')
        history = LocalLemmaBank(db, include_frozen=False).search_history(limit=1)[-1]
        combos = [e for e in history['trace'] if e['event'] == 'combination']
        self.assertTrue(combos)
        self.assertTrue(all('candidate_ids' in e for e in combos))  # 批次轨迹记送入编号
        sent = {cid for e in combos for cid in e['candidate_ids']}
        self.assertEqual(history['candidates_tried'], len(sent))
        self.assertEqual(out['stats']['lemma_candidates_tried'], len(sent))
        self.assertEqual(history['stats']['lemma_candidates_tried'], len(sent))

    def test_isolated_mode_does_not_write_local_db(self):
        sentinel = self.dir / 'sentinel.sqlite3'
        sentinel.write_bytes(b'sentinel-not-sqlite')
        before = sentinel.read_bytes()
        residual = _fake_residual([], [])
        with patch.dict(sys.modules, {'descent.lemma_residual': residual}):
            out = _run_ok([GOAL, '--empty', '--residual', '--seconds', '2',
                           '--local-db', str(sentinel)])
        self.assertEqual(out['status'], 'proved')
        self.assertEqual(sentinel.read_bytes(), before)
        self.assertNotIn('local_search_id', out['stats'])
        self.assertNotIn('lemma_source_refs', out['stats'])
        self.assertEqual((out['stats']['residual_used'], out['stats']['ranked']), (0, 0))
        self.assertGreater(out['stats']['lemma_candidates_tried'], 0)


if __name__ == '__main__':
    unittest.main()
