"""本地 SQLite 增量库 v2：唯一写入口、内容引用、隔离、热路径与并发回归。"""
import gc
import hashlib
import io
import json
import os
import sqlite3
import subprocess
import sys
import tempfile
import unittest
import warnings
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

from descent import lemmas as lemmas_cli
from descent.lemma_bank import LemmaBank
from descent.local_bank import (LocalBankError, LocalLemmaBank,
                                default_frozen_bank_path, default_local_db_path,
                                record_hash)
from descent.unified import prove_unified as real_prove

ROOT = Path(__file__).resolve().parents[1]
TRANSFER_GOAL = 'u^8+v^8+w^8>=u^6*v^2+v^6*w^2+w^6*u^2'
SCALED_GOAL = '2*u^8+2*v^8+2*w^8>=2*u^6*v^2+2*v^6*w^2+2*w^6*u^2'
TRAIN_GOAL = 'x^4+y^4>=x^3*y+x*y^3'
TRAIN_GIVEN = 'x>=0,y>=0'
FROZEN_REF_6 = 'frozen:' + record_hash(
    json.loads(default_frozen_bank_path().read_text())[6])


def run_cli(argv):
    out, err = io.StringIO(), io.StringIO()
    code = 0
    with patch.object(sys, 'argv', ['descent.lemmas'] + argv), \
            redirect_stdout(out), redirect_stderr(err):
        try:
            lemmas_cli.main()
        except SystemExit as exc:
            code = exc.code if isinstance(exc.code, int) else 1
    return code, out.getvalue(), err.getvalue()


def run_ok(argv):
    code, out, err = run_cli(argv)
    if code != 0:
        raise AssertionError(f'CLI 失败 rc={code}: {err}\n{out}')
    return json.loads(out)


def run_fail(argv):
    code, out, err = run_cli(argv)
    assert code != 0, f'预期 CLI 失败却成功: {out}'
    return err


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class LocalBankTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.dir = Path(self._tmp.name)
        self.db = self.dir / 'nested' / 'lemmas.sqlite3'

    def test_default_paths(self):
        with patch.dict(os.environ, {'HOME': str(self.dir / 'home')}):
            self.assertEqual(default_local_db_path(),
                             self.dir / 'home' / '.local/share/descent/lemmas.sqlite3')
        self.assertTrue(default_frozen_bank_path().is_file())

    def test_cli_local_content_refs_dedup_scaled_unknown_and_stats(self):
        argv = [TRANSFER_GOAL, '--seconds', '2', '--local-db', str(self.db)]
        out = run_ok(argv)
        self.assertEqual(out['status'], 'proved')
        self.assertEqual(out['stats']['lemma_source_refs'], [FROZEN_REF_6] * 3)
        self.assertEqual(out['stats']['learned'], 1)
        self.assertTrue(out['stats']['lemma_ref'].startswith('local:'))

        self.assertEqual(run_ok(argv)['stats']['learned'], 0)
        # 正比例改写是同一数学来源: 不重复入库。
        self.assertEqual(run_ok([SCALED_GOAL, '--seconds', '2',
                                 '--local-db', str(self.db)])['stats']['learned'], 0)

        out = run_ok(['x^>=1', '--seconds', '1', '--local-db', str(self.db)])
        self.assertEqual(out['status'], 'unknown')
        self.assertEqual(out['stats']['lemma_source_refs'], [])
        out = run_ok(['x^2>=1', '--seconds', '1', '--local-db', str(self.db)])
        self.assertEqual(out['status'], 'disproved')

        stats = run_ok(['--stats', '--local-db', str(self.db)])
        self.assertEqual(stats['lemmas'], {'frozen': 26, 'local': 1,
                                           'total': 27, 'signatures': 15})
        self.assertEqual(stats['searches']['total'], 5)
        self.assertEqual(stats['searches']['by_status'],
                         {'disproved': 1, 'proved': 3, 'unknown': 1})
        self.assertEqual(stats['source_refs'], {FROZEN_REF_6: 9})
        self.assertNotIn('lemmas_total', stats)
        self.assertNotIn('searches_total', stats)

        history = LocalLemmaBank(self.db).search_history()
        self.assertEqual([h['status'] for h in history],
                         ['proved', 'proved', 'proved', 'unknown', 'disproved'])
        self.assertEqual(history[0]['goal'], TRANSFER_GOAL)
        self.assertGreaterEqual(history[0]['elapsed_s'], 0)
        self.assertEqual(history[0]['source_refs'], [FROZEN_REF_6] * 3)
        self.assertEqual(history[3]['source_refs'], [])
        self.assertEqual(history[3]['learned'], 0)

    def test_frozen_content_ref_survives_reorder(self):
        records = json.loads(default_frozen_bank_path().read_text())
        reversed_path = self.dir / 'frozen-reversed.json'
        reversed_path.write_text(json.dumps(list(reversed(records))))
        local = LocalLemmaBank(self.db, frozen_path=reversed_path)
        result = real_prove(TRANSFER_GOAL, time_budget=2, lemma_bank=local.bank,
                            lemma_mode='transfer')
        self.assertEqual(result['status'], 'proved')
        recorded = local.record_search(goal=TRANSFER_GOAL, given='', domain='real',
                                       elapsed_s=0.1, result=result, trace=[])
        # 库内下标已随重排改变; 内容引用必须精确命名该下标对应的那条原记录
        # (lookup 可能改选同签名另一来源), 而不是位置编号。
        reversed_records = list(reversed(records))
        index = result['stats']['lemma_sources'][0]
        expected = 'frozen:' + record_hash(reversed_records[index])
        self.assertEqual(recorded['lemma_source_refs'], [expected] * 3)
        self.assertIn(expected, {'frozen:' + record_hash(r) for r in records})

    def test_local_only_reuse_and_trace_candidate_refs(self):
        local = LocalLemmaBank(self.db, include_frozen=False)
        query = dict(goal=TRAIN_GOAL, given=TRAIN_GIVEN, domain='real')
        trace1 = []
        first = real_prove(time_budget=2, lemma_bank=local.bank,
                           lemma_mode='discover', lemma_trace=trace1, **query)
        self.assertEqual(first['status'], 'proved')
        recorded = local.record_search(elapsed_s=0.25, result=first,
                                       trace=trace1, **query)
        self.assertEqual(recorded['learned'], 1)
        self.assertTrue(recorded['lemma_ref'].startswith('local:'))
        self.assertEqual(recorded['lemma_source_refs'], [None, None])

        fresh = LocalLemmaBank(self.db, include_frozen=False)
        trace2 = []
        second = real_prove(TRANSFER_GOAL, time_budget=2, lemma_bank=fresh.bank,
                            lemma_mode='transfer', lemma_trace=trace2)
        self.assertEqual(second['status'], 'proved')
        self.assertEqual(second['stats']['lemma_sources'], [0, 0, 0])
        recorded2 = fresh.record_search(
            goal=TRANSFER_GOAL, given='', domain='real', elapsed_s=0.25,
            result=second, trace=trace2)
        self.assertEqual(recorded2['lemma_source_refs'],
                         [recorded['lemma_ref']] * 3)
        stored = fresh.search_history(limit=1)[-1]
        candidates = [e for e in stored['trace'] if e['event'] == 'candidate']
        self.assertTrue(candidates)
        self.assertTrue(all(e['bank_record_index'] == recorded['lemma_ref']
                            for e in candidates))

    def test_provenance_mixed_order_and_discover_cold_none(self):
        local = LocalLemmaBank(self.db)
        first_goal = '49*x^2+9*y^2+z^2>=42*x*y'
        first = real_prove(first_goal, time_budget=3, lemma_bank=local.bank,
                           lemma_mode='discover')
        self.assertEqual(first['status'], 'proved')
        self.assertEqual(first['stats']['lemma_sources'], [None])
        recorded1 = local.record_search(goal=first_goal, given='', domain='real',
                                        elapsed_s=0.1, result=first, trace=[])
        self.assertEqual(recorded1['learned'], 1)
        self.assertEqual(recorded1['lemma_source_refs'], [None])

        second_goal = '(7*a-3*b)^2+(2*b-c)^2>=0'
        second = real_prove(second_goal, time_budget=3, lemma_bank=local.bank,
                            lemma_mode='hybrid')
        self.assertEqual(second['status'], 'proved')
        # 26 条冻结记录在前、新本地记录为下标 26；现场顺序是 local、frozen。
        self.assertEqual(second['stats']['lemma_sources'], [26, 17])
        frozen17 = 'frozen:' + record_hash(
            json.loads(default_frozen_bank_path().read_text())[17])
        recorded2 = local.record_search(goal=second_goal, given='', domain='real',
                                        elapsed_s=0.1, result=second, trace=[])
        self.assertEqual(recorded2['lemma_source_refs'],
                         [recorded1['lemma_ref'], frozen17])
        # 篡改来源顺序与证书签名不符，交叉核实拒绝且不落盘。
        tampered = deepcopy(second)
        tampered['stats']['lemma_sources'] = [17, 26]
        with self.assertRaises(LocalBankError):
            local.record_search(goal=second_goal, given='', domain='real',
                                elapsed_s=0.1, result=tampered, trace=[])
        self.assertEqual(len(local.search_history()), 2)

        # 同一库 discover 冷发现：签名形似可复用也不冒充，三个现场 None 保持。
        third_goal = 'a^2+b^2+c^2>=a*b+b*c+c*a'
        trace3 = []
        third = real_prove(third_goal, time_budget=3, lemma_bank=local.bank,
                           lemma_mode='discover', lemma_trace=trace3)
        self.assertEqual(third['status'], 'proved')
        self.assertEqual(third['stats']['lemma_sources'], [None, None, None])
        recorded3 = local.record_search(goal=third_goal, given='', domain='real',
                                        elapsed_s=0.1, result=third, trace=trace3)
        self.assertEqual(recorded3['lemma_source_refs'], [None, None, None])
        self.assertEqual(local.search_history(limit=1)[-1]['source_refs'],
                         [None, None, None])

    def test_fallback_candidates_counted_from_trace(self):
        local = LocalLemmaBank(self.db)
        goal = 'x^2+y^2>=3*x*y'
        trace = []
        result = real_prove(goal, time_budget=3, lemma_bank=local.bank,
                            lemma_trace=trace)
        traced = sum(1 for e in trace
                     if isinstance(e, dict) and e.get('event') == 'candidate')
        self.assertGreater(traced, 0)
        # 统一搜索回退重建 stats，候选数回到 0；存储须按实际 trace 计数。
        self.assertEqual(result['stats'].get('lemma_candidates_tried'), 0)
        local.record_search(goal=goal, given='', domain='real', elapsed_s=0.1,
                            result=result, trace=trace)
        history = local.search_history(limit=1)[-1]
        self.assertEqual(history['candidates_tried'], traced)
        self.assertEqual(history['stats']['lemma_candidates_tried'], traced)
        self.assertEqual(local.stats()['searches']['candidates_tried'], traced)

        cli_db = self.dir / 'cli.sqlite3'
        out = run_ok([goal, '--seconds', '3', '--local-db', str(cli_db)])
        cli_history = LocalLemmaBank(cli_db, include_frozen=False) \
            .search_history(limit=1)[-1]
        self.assertGreater(cli_history['candidates_tried'], 0)
        self.assertEqual(out['stats']['lemma_candidates_tried'],
                         cli_history['candidates_tried'])

    def test_failed_ro_validation_closes_connection(self):
        wrong = self.dir / 'wrong-close.sqlite3'
        conn = sqlite3.connect(wrong)
        conn.execute('CREATE TABLE foo(x)')
        conn.commit()
        conn.close()
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter('always', ResourceWarning)
            with self.assertRaises(LocalBankError):
                LocalLemmaBank(wrong)
            gc.collect()
        self.assertEqual([w for w in caught
                          if issubclass(w.category, ResourceWarning)], [])

    def test_forged_entries_rejected_and_never_reach_formal_bank(self):
        local = LocalLemmaBank(self.db, include_frozen=False)
        query = dict(goal=TRAIN_GOAL, given=TRAIN_GIVEN, domain='real')
        good = real_prove(time_budget=2, lemma_bank=LemmaBank(),
                          lemma_mode='discover', **query)
        recorded = local.record_search(elapsed_s=0.1, result=good, trace=[], **query)
        self.assertEqual(recorded['learned'], 1)

        tampered = deepcopy(good)
        tampered['certificate']['proof']['lemma_poly'] = {'': '-1'}
        flipped = real_prove('x^2>=1', time_budget=1)  # 反例证书, 改标 proved
        flipped = dict(status='proved', certificate=flipped['certificate'], stats={})
        attempts = [
            dict(result=tampered),                                            # 篡改证书
            dict(result=good, goal=TRANSFER_GOAL, given=''),                  # 张冠李戴
            dict(result=dict(status='unknown',
                             certificate=good['certificate'], stats={})),    # unknown 带证书
            dict(result=dict(status='conjectured',
                             certificate=good['certificate'], stats={})),    # 猜想冒充
            dict(result=dict(status='proved', certificate=good['certificate'],
                             stats={'bad': object()})),                      # 不可序列化
            dict(result=flipped, goal='x^2>=1', given=''),                    # 反例改标 proved
            dict(result=dict(status='disproved',
                             certificate=good['certificate'], stats={})),    # 证明改标 disproved
        ]
        for attempt in attempts:
            kwargs = dict(elapsed_s=0.1, trace=[], result=good, **query)
            kwargs.update(attempt)
            with self.assertRaises(LocalBankError):
                local.record_search(**kwargs)
        # 旧签名(调用者自带记录/贡献)在入口上根本不存在。
        with self.assertRaises(TypeError):
            local.record_search(elapsed_s=0.1, result=good, trace=[],
                                learned_record=dict(certificate=good['certificate']),
                                learned=99, **query)

        fresh = LocalLemmaBank(self.db, include_frozen=False)
        stats = fresh.stats()
        self.assertEqual(stats['lemmas']['local'], 1)
        self.assertEqual(stats['searches']['total'], 1)  # 伪造尝试一条未落盘

        # 真实反例只记搜索行、不是正式引理。
        bad = real_prove('x^2>=1', time_budget=1)
        out = local.record_search(goal='x^2>=1', given='', domain='real',
                                  elapsed_s=0.1, result=bad, trace=[])
        self.assertEqual((out['learned'], out['lemma_ref']), (0, None))
        stats = LocalLemmaBank(self.db, include_frozen=False).stats()
        self.assertEqual(stats['lemmas']['local'], 1)
        self.assertEqual(stats['searches']['by_status'],
                         {'disproved': 1, 'proved': 1})

    def test_corrupt_and_wrong_schema_protect_original(self):
        garbage = self.dir / 'garbage.sqlite3'
        garbage.write_bytes(b'not a database' * 8)
        before = sha256(garbage)
        err = run_fail(['x^2>=0', '--local-db', str(garbage)])
        self.assertIn('文件头无效', err)
        self.assertEqual(sha256(garbage), before)

        wrong = self.dir / 'wrong.sqlite3'
        conn = sqlite3.connect(wrong)
        conn.execute('CREATE TABLE foo(x)')
        conn.commit()
        conn.close()
        before = sha256(wrong)
        err = run_fail(['x^2>=0', '--local-db', str(wrong)])
        self.assertIn('结构不符', err)
        self.assertEqual(sha256(wrong), before)

        truncated = self.dir / 'truncated.sqlite3'
        run_ok([TRANSFER_GOAL, '--seconds', '2', '--local-db', str(truncated)])
        truncated.write_bytes(truncated.read_bytes()[:100])
        before = sha256(truncated)
        run_fail(['x^2>=0', '--local-db', str(truncated)])
        self.assertEqual(sha256(truncated), before)

    def test_tampered_record_and_stored_sigs_rejected_on_load(self):
        run_ok([TRANSFER_GOAL, '--seconds', '2', '--local-db', str(self.db)])
        conn = sqlite3.connect(self.db)
        record = json.loads(conn.execute(
            'SELECT record_json FROM lemmas').fetchone()[0])
        record['certificate']['proof'] = {'rule': 'bogus'}
        conn.execute('UPDATE lemmas SET record_json=?, content_hash=?',
                     (json.dumps(record), record_hash(record)))
        conn.commit()
        conn.close()
        before = sha256(self.db)
        with self.assertRaises(LocalBankError):
            LocalLemmaBank(self.db)
        self.assertEqual(sha256(self.db), before)

        sig_db = self.dir / 'sigs.sqlite3'
        run_ok([TRANSFER_GOAL, '--seconds', '2', '--local-db', str(sig_db)])
        conn = sqlite3.connect(sig_db)
        conn.execute("UPDATE lemmas SET sigs_json='[]'")
        conn.commit()
        conn.close()
        before = sha256(sig_db)
        with self.assertRaises(LocalBankError):
            LocalLemmaBank(sig_db)
        self.assertEqual(sha256(sig_db), before)

        frozen_copy = self.dir / 'frozen-bad.json'
        frozen = json.loads(default_frozen_bank_path().read_text())
        frozen[0]['certificate']['proof'] = {'rule': 'bogus'}
        frozen_copy.write_text(json.dumps(frozen))
        with self.assertRaises(LocalBankError):
            LocalLemmaBank(self.dir / 'other.sqlite3', frozen_path=frozen_copy)

    def test_isolated_modes_do_not_read_or_write_local(self):
        sentinel = self.dir / 'sentinel.sqlite3'
        sentinel.write_bytes(b'sentinel-not-sqlite')
        before = sha256(sentinel)
        base = ['--local-db', str(sentinel), '--seconds', '2']
        out = run_ok([TRANSFER_GOAL] + base + ['--frozen'])
        self.assertEqual(out['stats']['lemma_sources'], [6, 6, 6])
        self.assertNotIn('lemma_source_refs', out['stats'])
        self.assertNotIn('local_search_id', out['stats'])

        out = run_ok([TRAIN_GOAL, '--given', TRAIN_GIVEN] + base + ['--empty'])
        self.assertEqual(out['status'], 'proved')
        empty_bank = self.dir / 'empty-bank.json'
        empty_bank.write_text('[]')
        out = run_ok([TRAIN_GOAL, '--given', TRAIN_GIVEN] + base
                     + ['--bank', str(empty_bank)])
        self.assertEqual(out['status'], 'proved')

        save = self.dir / 'saved-bank.json'
        out = run_ok([TRAIN_GOAL, '--given', TRAIN_GIVEN] + base
                     + ['--empty', '--save-bank', str(save)])
        self.assertEqual(out['stats']['learned'], 1)
        self.assertEqual(len(json.loads(save.read_text())), 1)
        saved_before = sha256(save)
        run_fail([TRAIN_GOAL, '--given', TRAIN_GIVEN] + base
                 + ['--empty', '--save-bank', str(save)])
        self.assertEqual(sha256(save), saved_before)
        self.assertEqual(sha256(sentinel), before)

    def test_stats_missing_db_creates_nothing_and_conflicts(self):
        stats = run_ok(['--stats', '--local-db', str(self.db)])
        self.assertEqual(stats['searches']['total'], 0)
        self.assertEqual(stats['lemmas']['frozen'], 26)
        self.assertFalse(self.db.exists())
        run_fail(['--stats', '--empty', '--local-db', str(self.db)])
        run_fail(['--stats', TRAIN_GOAL, '--local-db', str(self.db)])
        run_fail(['--local-db', str(self.db)])
        self.assertFalse(self.db.exists())

    def test_stats_ignores_corrupt_trace_history_reads_on_demand(self):
        run_ok([TRANSFER_GOAL, '--seconds', '2', '--local-db', str(self.db)])
        conn = sqlite3.connect(self.db)
        conn.execute("UPDATE searches SET trace_json='not-json'")
        conn.commit()
        conn.close()
        fresh = LocalLemmaBank(self.db)  # 加载只读正式记录, 不受轨迹损坏影响
        self.assertEqual(fresh.stats()['searches']['total'], 1)
        self.assertEqual(fresh.search_history(limit=0), [])
        self.assertEqual(fresh.search_history(limit=-1), [])
        with self.assertRaises(LocalBankError):
            fresh.search_history()

    def test_trace_passed_only_in_local_mode(self):
        query = dict(goal=TRAIN_GOAL, given=TRAIN_GIVEN, domain='real')
        template = real_prove(time_budget=2, lemma_bank=LemmaBank(),
                              lemma_mode='discover', **query)
        calls = []

        def fake_prove(goal, given='', domain='real', time_budget=5.,
                       lemma_bank=None, lemma_mode='hybrid', lemma_trace=None):
            calls.append(lemma_trace)
            if lemma_trace is not None:
                lemma_trace.append({'event': 'demo'})
            return deepcopy(template)

        with patch.object(lemmas_cli, 'prove_unified', fake_prove):
            run_ok([TRAIN_GOAL, '--given', TRAIN_GIVEN,
                    '--local-db', str(self.db)])
            self.assertEqual(calls[-1], [{'event': 'demo'}])
            history = LocalLemmaBank(self.db, include_frozen=False).search_history()
            self.assertEqual(history[-1]['trace'], [{'event': 'demo'}])
            run_ok([TRAIN_GOAL, '--given', TRAIN_GIVEN, '--empty',
                    '--local-db', str(self.db)])
            self.assertIsNone(calls[-1])  # 其他模式不传 lemma_trace
            self.assertEqual(len(history), 1)

    def test_real_trace_candidate_indices_become_content_refs(self):
        out = run_ok([TRANSFER_GOAL, '--seconds', '2', '--local-db', str(self.db)])
        self.assertEqual(out['status'], 'proved')
        trace = LocalLemmaBank(self.db, include_frozen=False).search_history(
            limit=1)[-1]['trace']
        candidates = [e for e in trace if e['event'] == 'candidate']
        self.assertTrue(candidates)
        # 每个候选下标都已翻为内容引用; 实际选中贡献者来自冻结记录6。
        self.assertTrue(all(e['bank_record_index'] is None or
                            (isinstance(e['bank_record_index'], str) and
                             len(e['bank_record_index'].split(':', 1)[1]) == 64)
                            for e in candidates))
        by_id = {e['candidate_id']: e for e in candidates}
        combo = [e for e in trace if e['event'] == 'combination'][-1]
        self.assertTrue(all(by_id[cid]['bank_record_index'] == FROZEN_REF_6
                            for cid, _coeff in combo['contributions']))
        self.assertEqual(trace[-1], {'event': 'finished', 'result': 'combined'})
        json.dumps(trace)

    def test_conjectured_status_rejected_not_promoted(self):
        query = dict(goal=TRAIN_GOAL, given=TRAIN_GIVEN, domain='real')
        template = real_prove(time_budget=2, lemma_bank=LemmaBank(),
                              lemma_mode='discover', **query)

        def fake_conjectured(goal, given='', domain='real', time_budget=5.,
                               lemma_bank=None, lemma_mode='hybrid',
                               lemma_trace=None):
            return dict(status='conjectured',
                        certificate=deepcopy(template['certificate']),
                        stats=dict(tactic='auxiliary', lemma_sources=[0]))

        with patch.object(lemmas_cli, 'prove_unified', fake_conjectured):
            run_fail([TRAIN_GOAL, '--given', TRAIN_GIVEN,
                      '--local-db', str(self.db)])
        self.assertFalse(self.db.exists())

    def test_api_and_lemma_bank_have_no_implicit_local_io(self):
        home = self.dir / 'home'
        with patch.dict(os.environ, {'HOME': str(home)}):
            LemmaBank(json.loads(default_frozen_bank_path().read_text()))
            result = real_prove('x^2>=0', time_budget=1)
            self.assertEqual(result['status'], 'proved')
            self.assertFalse(default_local_db_path().exists())

    def test_concurrent_cli_writes_no_loss_and_scaled_dedup(self):
        cases = [
            [TRANSFER_GOAL, '--seconds', '3'],
            ['a^3+b^3>=a^2*b+a*b^2', '--given', 'a>=0,b>=0', '--seconds', '3'],
            ['a^2+b^2+c^2>=a*b+b*c+c*a', '--seconds', '3'],
            [SCALED_GOAL, '--seconds', '3'],
        ]
        procs = [subprocess.Popen(
            [sys.executable, '-m', 'descent.lemmas'] + args
            + ['--local-db', str(self.db)],
            cwd=str(ROOT), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True) for args in cases]
        for proc in procs:
            out, err = proc.communicate(timeout=60)
            self.assertEqual(proc.returncode, 0, err)
            self.assertEqual(json.loads(out)['status'], 'proved')
        stats = LocalLemmaBank(self.db).stats()
        self.assertEqual(stats['searches']['total'], 4)
        self.assertEqual(stats['lemmas']['local'], 2)


if __name__ == '__main__':
    unittest.main()
