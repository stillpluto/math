import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import phase14_benchmark
import phase17_benchmark as b17

Q = {'goal': 'a^2+b^2>=2*a*b', 'given': '', 'domain': 'real'}
BENCH = ROOT / 'phase17_benchmark.py'


def _run(status, elapsed=1.0, candidates=None, refs=(), tactic=None,
         phase=None, certificate=None, error=None, residual_used=None,
         ranked=None, residual_positions=None):
    return {
        'status': status, 'elapsed': elapsed, 'tactic': tactic,
        'refs': list(refs), 'candidates': candidates, 'phase': phase,
        'certificate': certificate, 'error': error,
        'residual_used': residual_used, 'ranked': ranked,
        'residual_positions': residual_positions,
    }


def _sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class ModeQueryTests(unittest.TestCase):
    def test_ten_modes_baseline_legacy_and_factorial(self):
        self.assertEqual(len(b17.MODES), 10)
        self.assertEqual(b17.MODES[:2], ('baseline', 'legacy'))
        self.assertEqual(b17.MODES[2:], tuple(
            f'd{d}b{b}n{n}' for d in (0, 1) for b in (0, 1) for n in (0, 1)))
        self.assertEqual(b17.mode_bits('baseline'), (0, 0, 0))
        self.assertEqual(b17.mode_bits('legacy'), (0, 1, 0))
        self.assertEqual(b17.mode_bits('d1b0n1'), (1, 0, 1))
        with self.assertRaises(ValueError):
            b17.mode_bits('discover')

    def test_query_keeps_only_search_inputs(self):
        self.assertEqual(b17.query(dict(Q, id='c1')), Q)
        self.assertEqual(b17.query({'goal': 'x>=0'}),
                         {'goal': 'x>=0', 'given': '', 'domain': 'real'})

    def test_shuffled_modes_deterministic_permutation(self):
        for i in range(5):
            order = b17.shuffled_modes(i, f'c{i}')
            self.assertEqual(set(order), set(b17.MODES))
            self.assertEqual(order, b17.shuffled_modes(i, f'c{i}'))
        orders = {b17.shuffled_modes(i, f'c{i}') for i in range(20)}
        self.assertGreater(len(orders), 1)

    def test_validate_cases_strict_fields_and_unique_id(self):
        ids, queries = b17._validate_cases([dict(Q, id='a')])
        self.assertEqual((ids, queries), (['a'], [Q]))
        for bad in ([dict(Q)], [dict(Q, id='a', expect='proved')],
                    [dict(Q, id='a'), dict(Q, id='a')],
                    [dict(Q, id='a', goal='')]):
            with self.assertRaises(ValueError):
                b17._validate_cases(bad)


class TrialTests(unittest.TestCase):
    def _fake(self, **stats):
        base = {'tactic': 'auxiliary', 'lemma_sources': [0],
                'lemma_candidates_tried': 7, 'phase': 'transfer',
                'residual_used': 2, 'ranked': 24,
                'residual_positions': [1, 3]}
        base.update(stats)
        return {'status': 'proved', 'certificate': {'proof': {}}, 'stats': base}

    def test_baseline_calls_plain_c(self):
        with patch.object(b17, 'prove_unified',
                          return_value=self._fake()) as prove:
            b17.trial(Q, 'baseline', SimpleNamespace())
        self.assertEqual(set(prove.call_args.kwargs),
                         {'goal', 'given', 'domain', 'time_budget', 'level'})
        self.assertEqual(prove.call_args.kwargs['time_budget'], 2.4)

    def test_legacy_only_bank_and_hybrid(self):
        bank = SimpleNamespace(records=[])
        with patch.object(b17, 'prove_unified',
                          return_value=self._fake()) as prove:
            b17.trial(Q, 'legacy', bank)
        kw = prove.call_args.kwargs
        self.assertIs(kw['lemma_bank'], bank)
        self.assertEqual((kw['lemma_mode'], kw['level']), ('hybrid', 'C'))
        self.assertNotIn('lemma_residual', kw)
        self.assertNotIn('lemma_ranker', kw)
        self.assertNotIn('lemma_batch', kw)

    def test_factorial_arm_kwargs_and_empty_bank(self):
        bank = SimpleNamespace(records=[1])
        ranker = SimpleNamespace(tag='net')
        with patch.object(b17, 'prove_unified',
                          return_value=self._fake()) as prove:
            b17.trial(Q, 'd1b0n1', bank, ranker)
        kw = prove.call_args.kwargs
        self.assertEqual(kw['lemma_mode'], 'discover')  # b=0
        self.assertEqual(bank.records, [1])  # 调用方库不被改动
        self.assertIs(type(kw['lemma_bank']).__name__, 'LemmaBank')
        self.assertEqual(kw['lemma_bank'].records(), [])
        self.assertIs(kw['lemma_residual'], True)
        self.assertIs(kw['lemma_ranker'], ranker)
        self.assertEqual(kw['lemma_batch'], 24)

    def test_factorial_arm_without_residual_or_ranker(self):
        bank = SimpleNamespace()
        with patch.object(b17, 'prove_unified',
                          return_value=self._fake()) as prove:
            b17.trial(Q, 'd0b1n0', bank, SimpleNamespace())
        kw = prove.call_args.kwargs
        self.assertIs(kw['lemma_bank'], bank)
        self.assertEqual(kw['lemma_mode'], 'hybrid')
        self.assertIs(kw['lemma_residual'], False)
        self.assertIsNone(kw['lemma_ranker'])  # n=0 不传 ranker

    def test_trial_records_new_stats_and_missing_stays_none(self):
        with patch.object(b17, 'prove_unified', return_value=self._fake()):
            row = b17.trial(Q, 'd1b1n1', SimpleNamespace())
        self.assertEqual(
            (row['candidates'], row['residual_used'], row['ranked']),
            (7, 2, 24))
        self.assertEqual(row['residual_positions'], [1, 3])
        bare = {'status': 'unknown', 'certificate': None, 'stats': {}}
        with patch.object(b17, 'prove_unified', return_value=bare):
            row = b17.trial(Q, 'd1b1n1', SimpleNamespace())
        self.assertIsNone(row['residual_used'])
        self.assertIsNone(row['residual_positions'])
        self.assertIsNone(row['ranked'])
        self.assertIsNone(row['candidates'])

    def test_trial_exception_preserved_as_error_row(self):
        with patch.object(b17, 'prove_unified',
                          side_effect=RuntimeError('boom')):
            row = b17.trial(Q, 'd0b1n0', SimpleNamespace())
        self.assertEqual(row['status'], 'error')
        self.assertIn('boom', row['error'])
        self.assertIsNone(row['residual_used'])
        self.assertIsNone(row['ranked'])
        self.assertEqual(row['refs'], [])


class AuditTests(unittest.TestCase):
    def test_unenabled_contributions_cannot_be_claimed(self):
        cases = [
            ('baseline', _run('unknown', residual_used=1)),
            ('baseline', _run('unknown', ranked=1)),
            ('legacy', _run('unknown', residual_used=3)),
            ('legacy', _run('unknown', ranked=3)),
            ('d0b1n1', _run('unknown', residual_used=1)),
            ('d1b1n0', _run('unknown', ranked=1)),
            ('d0b0n0', _run('unknown', residual_used=1, ranked=1)),
            ('d1b1n1', _run('error', error='x', residual_used=1)),
            ('d1b1n1', _run('unknown', residual_used=-1)),
            ('d1b1n1', _run('unknown', ranked=True)),
            ('d1b0n1', _run('unknown', refs=[0])),
            ('baseline', _run('unknown', refs=[0])),
            # 残差计数不得自报: 无位置、位置与计数不符、非 proved discover 均拒绝
            ('d1b1n1', _run('unknown', residual_used=1)),
            ('d1b1n1', _run('unknown', residual_used=1, residual_positions=[0])),
            ('d1b1n1', _run('unknown', residual_used=0, residual_positions=[0])),
            ('d1b1n1', _run('unknown', residual_used=2, residual_positions=[0])),
            ('d1b1n1', _run('unknown', residual_used=2,
                            residual_positions=[1, 1])),
            ('d1b1n1', _run('error', error='x', residual_positions=[0])),
            ('d0b1n1', _run('unknown', residual_used=1, residual_positions=[0])),
        ]
        for mode, row in cases:
            with self.assertRaises(ValueError, msg=mode):
                b17.audit(Q, mode, row, b17.LemmaBank())

    def test_enabled_contributions_pass_type_gate(self):
        # ranked 是尝试统计: 真实回退 (unknown) 时可以存在。
        b17.audit(Q, 'd1b1n1',
                  _run('unknown', residual_used=0, ranked=5,
                       residual_positions=[]),
                  b17.LemmaBank())
        b17.audit(Q, 'd1b0n0', _run('unknown'), b17.LemmaBank())
        # 零贡献是真实记录，不是虚报。
        b17.audit(Q, 'd1b1n1',
                  _run('unknown', residual_used=0, ranked=0),
                  b17.LemmaBank())

    def test_nonempty_refs_still_checked_by_phase14(self):
        proof = {
            'rule': 'wamgm',
            'groups': [{'weights': ['1/2', '1/2']}],
            'remainder_poly': {},
            'multiplier': None,
        }
        key = phase14_benchmark.signature(proof)
        self.assertIsNotNone(key)
        bank = SimpleNamespace(lookup=lambda poly: {key: 0})

        def row(refs=(0,), phase='transfer'):
            combo = dict(rule='lemma_combo', ge_coeffs=['1'])
            node = dict(rule='lemma', lemma_op='>=', lemma_poly={},
                        lemma_proof=proof, child=combo)
            return _run('proved', refs=refs, tactic='auxiliary', phase=phase,
                        certificate=dict(proof=node))

        with patch.object(phase14_benchmark, 'verify', lambda **kw: None):
            b17.audit(Q, 'd0b1n0', row(), bank)
            b17.audit(Q, 'legacy', row(), bank)
            b17.audit(Q, 'd1b0n1', row(refs=(None,), phase='discover'), bank)
            b17.audit(Q, 'd1b1n1', row(refs=(None,), phase='discover'), bank)
            for mode, bad in [
                ('d1b0n1', row()),                    # 空库不得有来源
                ('d1b1n1', row(refs=(1,))),           # 来源与库不符
                ('d1b1n1', row(refs=(None,), phase='transfer')),  # 纯迁移含新发现
                ('d1b0n1', row(refs=(None,), phase='transfer')),  # 空库纯迁移
            ]:
                with self.assertRaises(ValueError, msg=mode):
                    b17.audit(Q, mode, bad, bank)

    def test_residual_positions_audited_against_certificate(self):
        proof = {
            'rule': 'wamgm',
            'groups': [{'weights': ['1/2', '1/2']}],
            'remainder_poly': {},
            'multiplier': None,
        }
        key = phase14_benchmark.signature(proof)
        bank = SimpleNamespace(lookup=lambda poly: {key: 0})

        def row(refs=(None, 0, None), coeffs=('1', '1/2', '2'),
                positions=(0, 2), used=2, phase='discover',
                status='proved', tactic='auxiliary'):
            node = dict(rule='lemma_combo', ge_coeffs=list(coeffs))
            for _ in coeffs:
                node = dict(rule='lemma', lemma_op='>=', lemma_poly={},
                            lemma_proof=proof, child=node)
            cert = dict(proof=node) if status == 'proved' else None
            return _run(status, refs=refs, tactic=tactic, phase=phase,
                        certificate=cert, residual_used=used,
                        residual_positions=(list(positions)
                                            if positions is not None else None))

        with patch.object(phase14_benchmark, 'verify', lambda **kw: None):
            # 真实归因: 位置 0/2 系数正且 ref 为 None, 中间为库来源。
            b17.audit(Q, 'd1b1n1', row(), bank)
            b17.audit(Q, 'd1b0n1',
                      row(refs=(None, None, None), positions=(0, 1, 2), used=3),
                      bank)
            # 零残差的纯迁移记录位置为空合法。
            b17.audit(Q, 'd1b1n1',
                      row(refs=(0, 0, 0), positions=(), used=0, phase='transfer'),
                      bank)
            for mode, bad in [
                ('d1b1n1', row(positions=(0,))),                # 与计数不符
                ('d1b1n1', row(positions=(0, 1))),               # 位置1非残差来源
                ('d1b1n1', row(positions=(0, 3))),               # 越界
                ('d1b1n1', row(positions=(2, 0))),               # 非递增
                ('d1b1n1', row(phase='transfer')),               # 非 discover
                ('d1b1n1', row(status='unknown', refs=(), positions=(0,),
                               used=1, phase=None, tactic=None)),  # 非 proved
                ('d1b1n1', row(tactic='phase5', refs=(), positions=(0,),
                               used=1, phase=None)),            # 非 auxiliary
                ('d1b1n1', row(coeffs=('-1', '1', '1'), positions=(0, 1))),  # 非正系数
                ('d0b1n1', row()),                               # 未启用残差
            ]:
                with self.assertRaises(ValueError, msg=(mode, bad)):
                    b17.audit(Q, mode, bad, bank)

    def test_error_rows_carry_no_evidence(self):
        b17.audit(Q, 'd1b1n1', _run('error', error='x'), b17.LemmaBank())
        for bad in (_run('error', error='x', refs=[0]),
                    _run('error', error='x', certificate={'proof': {}}),
                    _run('error', error='x', phase='transfer')):
            with self.assertRaises(ValueError):
                b17.audit(Q, 'd1b1n1', bad, b17.LemmaBank())


class RunOneAndSummaryTests(unittest.TestCase):
    def test_timeout_and_crash_preserved(self):
        with patch.object(
                b17.subprocess, 'run',
                side_effect=subprocess.TimeoutExpired(cmd='w', timeout=6)):
            row = b17.run_one(Q, 'd1b1n1', Path('b.json'), Path('m.json'))
        self.assertEqual((row['status'], row['elapsed']), ('timeout', 6))
        error = subprocess.CalledProcessError(3, cmd='w', stderr='a\nboom')
        with patch.object(b17.subprocess, 'run', side_effect=error):
            row = b17.run_one(Q, 'legacy', Path('b.json'))
        self.assertEqual((row['status'], row['error']), ('error', 'boom'))

    def test_run_one_worker_command_carries_bank_and_model(self):
        seen = {}

        def fake_run(command, **kw):
            seen['command'] = command
            return SimpleNamespace(stdout=json.dumps(_run(
                'unknown', residual_used=0, ranked=0, residual_positions=[])))

        with patch.object(b17.subprocess, 'run', side_effect=fake_run):
            row = b17.run_one(Q, 'd1b1n1', Path('bank.json'), Path('net.json'))
        self.assertEqual(row['status'], 'unknown')
        self.assertEqual(row['residual_positions'], [])
        self.assertIn('--worker', seen['command'])
        self.assertIn('d1b1n1', seen['command'])
        self.assertIn('net.json', seen['command'][-1])

    def test_summary_counts_new_fields_and_deltas(self):
        def runs(**overrides):
            base = {m: _run('unknown', 2.4) for m in b17.MODES}
            base.update(overrides)
            return base

        rows = [
            {'runs': runs(
                baseline=_run('unknown', 2.4, 10),
                d1b1n1=_run('proved', 1.0, 5, refs=[0], tactic='auxiliary',
                            phase='transfer', residual_used=2, ranked=24))},
            {'runs': runs(
                baseline=_run('proved', 1.0, tactic='phase5'),
                d1b1n1=_run('unknown', 2.4, residual_used=0))},
        ]
        result = b17.summary(rows)
        arm = result['modes']['d1b1n1']
        self.assertEqual(arm['residual_used'], 2)
        self.assertEqual(arm['residual_used_recorded'], 2)
        self.assertEqual(arm['ranked'], 24)
        self.assertEqual(arm['ranked_recorded'], 1)
        self.assertEqual(arm['candidates'], 5)
        self.assertEqual(arm['transferred'], 1)
        delta = result['vs_baseline']['d1b1n1']
        self.assertEqual((delta['gained'], delta['lost'], delta['net']),
                         (1, 1, 0))
        self.assertEqual(set(result['vs_baseline']), set(b17.MODES[1:]))

    def test_save_refuses_overwrite(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'out.json'
            b17.save(path, {'rows': []})
            with self.assertRaises(FileExistsError):
                b17.save(path, {'rows': [1]})
            self.assertEqual(json.loads(path.read_text()), {'rows': []})


class CliTests(unittest.TestCase):
    def _argv_fails(self, argv):
        with patch.object(sys, 'argv', argv):
            with self.assertRaises(SystemExit):
                b17.main()

    def test_model_required_and_jobs_capped_at_four(self):
        self._argv_fails(['phase17_benchmark.py', 'out.json',
                          '--cases', 'c.json', '--bank', 'b.json'])
        for jobs in ('0', '5'):
            self._argv_fails(['phase17_benchmark.py', 'out.json',
                              '--cases', 'c.json', '--bank', 'b.json',
                              '--model', 'm.json', '--jobs', jobs])


class SmokeTests(unittest.TestCase):
    def test_eval_replay_and_hash_tamper_in_tempdir(self):
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory)
            bank_path = tmp / 'bank.json'
            bank_path.write_text('[]')
            model_path = tmp / 'net.json'
            model_path.write_text('{}')
            case_path = tmp / 'cases.json'
            case_path.write_text(json.dumps([dict(Q, id='synthetic-1')]))
            out = tmp / 'out.json'
            base = [sys.executable, str(BENCH), str(out), '--cases',
                    str(case_path), '--bank', str(bank_path), '--model',
                    str(model_path), '--jobs', '4']
            done = subprocess.run(base, cwd=ROOT, capture_output=True,
                                  text=True, timeout=300)
            self.assertEqual(done.returncode, 0, done.stderr[-3000:])
            payload = json.loads(out.read_text())
            self.assertEqual(payload['inputs'], {
                'cases_sha256': _sha(case_path),
                'bank_sha256': _sha(bank_path),
                'model_sha256': _sha(model_path),
            })
            self.assertEqual(len(payload['rows']), 1)
            row = payload['rows'][0]
            self.assertEqual(row['id'], 'synthetic-1')
            self.assertEqual(row['query'], Q)
            self.assertEqual(set(row['runs']), set(b17.MODES))
            # baseline 对该公开旧题可直接证明；其余臂失败须保留为行而非崩溃。
            self.assertEqual(row['runs']['baseline']['status'], 'proved')
            for run in row['runs'].values():
                self.assertIn('residual_used', run)
                self.assertIn('residual_positions', run)
                self.assertIn('ranked', run)
                self.assertIn(run['status'],
                              ('proved', 'disproved', 'unknown',
                               'timeout', 'error'))
            self.assertIn('vs_baseline', json.loads(done.stdout))

            replay = subprocess.run(base + ['--replay'], cwd=ROOT,
                                    capture_output=True, text=True,
                                    timeout=300)
            self.assertEqual(replay.returncode, 0, replay.stderr[-3000:])

            model_path.write_text('{"tampered": true}')
            bad = subprocess.run(base + ['--replay'], cwd=ROOT,
                                 capture_output=True, text=True, timeout=60)
            self.assertNotEqual(bad.returncode, 0)  # 哈希不符必须拒绝重放
            model_path.write_text('{}')
            again = subprocess.run(base, cwd=ROOT, capture_output=True,
                                   text=True, timeout=60)
            self.assertNotEqual(again.returncode, 0)  # 输出不可覆盖


if __name__ == '__main__':
    unittest.main()
