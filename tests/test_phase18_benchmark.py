import copy
import hashlib
from copy import deepcopy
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
import phase18_benchmark as b18

Q = {'goal': 'a^2+b^2>=2*a*b', 'given': '', 'domain': 'real'}
BENCH = ROOT / 'phase18_benchmark.py'


def _run(status, elapsed=1.0, candidates=None, refs=(), tactic=None,
         phase=None, certificate=None, error=None, residual_used=None,
         ranked=None, residual_positions=None, match_positions=None,
         reduce_positions=None):
    return {
        'status': status, 'elapsed': elapsed, 'tactic': tactic,
        'refs': list(refs), 'candidates': candidates, 'phase': phase,
        'certificate': certificate, 'error': error,
        'residual_used': residual_used, 'ranked': ranked,
        'residual_positions': residual_positions,
        'match_positions': match_positions,
        'reduce_positions': reduce_positions,
    }


def _sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _fake(**stats):
    base = {'tactic': 'auxiliary', 'lemma_sources': [0],
            'lemma_candidates_tried': 7, 'phase': 'transfer'}
    base.update(stats)
    return {'status': 'proved', 'certificate': {'proof': {}}, 'stats': base}


class ArmTests(unittest.TestCase):
    def test_six_arms_single_spec_mapping(self):
        self.assertEqual(b18.ARMS,
                         ('old', 'cold', 'reduce', 'match', 'grown', 'full'))
        # (库, phase17 等价模式, lemma_reduce, lemma_match)；old 与其余同开残差/批次。
        self.assertEqual(b18.ARM_SPEC, {
            'old': ('old', 'd1b1n0', False, False),
            'cold': ('empty', 'd1b0n0', True, False),
            'reduce': ('old', 'd1b1n0', True, False),
            'match': ('old', 'd1b1n0', True, True),
            'grown': ('grown', 'd1b1n0', True, False),
            'full': ('grown', 'd1b1n0', True, True)})
        self.assertEqual((b18.BUDGET, b18.PROCESS_TIMEOUT), (2.4, 6))

    def test_shuffled_arms_deterministic_permutation(self):
        for i in range(5):
            order = b18.shuffled_arms(i, f'c{i}')
            self.assertEqual(set(order), set(b18.ARMS))
            self.assertEqual(order, b18.shuffled_arms(i, f'c{i}'))
        self.assertGreater(len({b18.shuffled_arms(i, f'c{i}')
                                for i in range(20)}), 1)


class TrialTests(unittest.TestCase):
    def test_old_arm_same_residual_batch_only_reduce_match_off(self):
        # protocol: old 与其它组一样 residual/batch，仅 reduce/match 关闭。
        bank = SimpleNamespace(records=[1])
        with patch.object(b18, 'prove_unified', return_value=_fake()) as prove:
            b18.trial(Q, 'old', bank)
        kw = prove.call_args.kwargs
        self.assertIs(kw['lemma_bank'], bank)
        self.assertEqual(kw['lemma_mode'], 'hybrid')
        self.assertIs(kw['lemma_residual'], True)
        self.assertIs(kw['lemma_reduce'], False)
        self.assertIs(kw['lemma_match'], False)
        self.assertIsNone(kw['lemma_ranker'])
        self.assertEqual(kw['lemma_batch'], 24)
        self.assertEqual(kw['time_budget'], 2.4)
        self.assertEqual(b18.ARM_SPEC['old'][1], 'd1b1n0')  # 审计等价 d1b1n0

    def test_new_arms_kwargs_banks_and_no_neural(self):
        old_bank = SimpleNamespace(records=[1])
        grown_bank = SimpleNamespace(records=[2])
        expected = {
            'cold': (old_bank, 'discover', True, False, 'empty'),
            'reduce': (old_bank, 'hybrid', True, False, 'old'),
            'match': (old_bank, 'hybrid', True, True, 'old'),
            'grown': (grown_bank, 'hybrid', True, False, 'grown'),
            'full': (grown_bank, 'hybrid', True, True, 'grown'),
        }
        for arm, (bank, mode, reduce_, match, kind) in expected.items():
            with patch.object(b18, 'prove_unified',
                              return_value=_fake()) as prove:
                b18.trial(Q, arm, old_bank, grown_bank)
            kw = prove.call_args.kwargs
            self.assertEqual(kw['lemma_mode'], mode, arm)
            self.assertIs(kw['lemma_residual'], True, arm)
            self.assertIs(kw['lemma_reduce'], reduce_, arm)
            self.assertIs(kw['lemma_match'], match, arm)
            self.assertIsNone(kw['lemma_ranker'], arm)
            self.assertEqual(kw['lemma_batch'], 24, arm)
            self.assertEqual(kw['time_budget'], 2.4, arm)
            if kind == 'empty':
                self.assertEqual(kw['lemma_bank'].records(), [])
            else:
                self.assertIs(kw['lemma_bank'], bank, arm)

    def test_grown_arm_without_grown_bank_is_error_row(self):
        with patch.object(b18, 'prove_unified', return_value=_fake()) as prove:
            row = b18.trial(Q, 'full', SimpleNamespace())
        prove.assert_not_called()
        self.assertEqual(row['status'], 'error')
        self.assertIn('增长库', row['error'])

    def test_trial_records_match_reduce_positions_or_none(self):
        with patch.object(b18, 'prove_unified',
                          return_value=_fake(match_positions=[1],
                                             reduce_positions=[2])):
            row = b18.trial(Q, 'full', SimpleNamespace(), SimpleNamespace())
        self.assertEqual(row['match_positions'], [1])
        self.assertEqual(row['reduce_positions'], [2])
        with patch.object(b18, 'prove_unified', return_value=_fake()):
            row = b18.trial(Q, 'old', SimpleNamespace())
        self.assertIsNone(row['match_positions'])
        self.assertIsNone(row['reduce_positions'])

    def test_trial_exception_preserved_as_error_row(self):
        with patch.object(b18, 'prove_unified',
                          side_effect=RuntimeError('boom')):
            row = b18.trial(Q, 'cold', SimpleNamespace())
        self.assertEqual(row['status'], 'error')
        self.assertIn('boom', row['error'])


class GrownBankTests(unittest.TestCase):
    def _record(self):
        return json.loads(b18.OLD_BANK_PATH.read_text())[0]

    def _cold_run(self, record, **overrides):
        n = len(b17._ge_coeffs({'certificate': record['certificate']}))
        run = _run('proved', tactic='auxiliary', phase='discover',
                   refs=[None] * n, certificate=record['certificate'],
                   residual_used=0, residual_positions=[])
        run.update(overrides)
        return run

    def test_build_learns_proved_skips_others_and_dedups(self):
        record = self._record()
        proved = {'id': 'g1', 'query': {k: record[k] for k in
                                        ('goal', 'given', 'domain')},
                  'runs': {'d1b0n0': self._cold_run(record)}}
        other = {'id': 'g2', 'query': dict(Q),
                 'runs': {'d1b0n0': {'status': 'unknown', 'certificate': None}}}
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory)
            (tmp / 'old.json').write_text('[]')
            src = tmp / 'src.json'
            src.write_text(json.dumps({'rows': [deepcopy(proved), other]}))
            src2 = tmp / 'src2.json'
            src2.write_text(json.dumps({'rows': [deepcopy(proved)]}))
            bank = b18.build_grown_bank(tmp / 'old.json', (src, src2))
        self.assertEqual(bank.record_count(), 1)

    def test_proved_any_reuse_or_wrong_phase_rejected(self):
        record = self._record()
        for overrides in ({'phase': 'transfer'}, {'tactic': 'phase5'},
                          {'refs': [0] * len(self._cold_run(record)['refs'])}):
            bad = {'id': 'bad', 'query': {k: record[k] for k in
                                          ('goal', 'given', 'domain')},
                   'runs': {'d1b0n0': self._cold_run(record, **overrides)}}
            with tempfile.TemporaryDirectory() as directory:
                tmp = Path(directory)
                (tmp / 'old.json').write_text('[]')
                src = tmp / 'src.json'
                src.write_text(json.dumps({'rows': [bad]}))
                with self.assertRaises(ValueError, msg=str(overrides)):
                    b18.build_grown_bank(tmp / 'old.json', (src,))

    def test_proved_without_certificate_rejected(self):
        bad = {'id': 'bad', 'query': dict(Q),
               'runs': {'d1b0n0': self._cold_run(
                   self._record(), certificate=None)}}
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory)
            (tmp / 'old.json').write_text('[]')
            src = tmp / 'src.json'
            src.write_text(json.dumps({'rows': [bad]}))
            with self.assertRaises(ValueError):
                b18.build_grown_bank(tmp / 'old.json', (src,))

    def test_real_grown_bank_has_65_records(self):
        self.assertEqual(b18.build_grown_bank().record_count(), 65)


class AuditTests(unittest.TestCase):
    def test_error_rows_never_silently_pass(self):
        for arm in b18.ARMS:
            with self.assertRaises(ValueError, msg=arm):
                b18.audit(Q, arm, _run('error', error='boom'),
                          b18.LemmaBank(), b18.LemmaBank())

    def test_cold_refs_and_grown_missing_bank_rejected(self):
        with self.assertRaises(ValueError):
            b18.audit(Q, 'cold', _run('unknown', refs=[0]), b18.LemmaBank())
        with self.assertRaises(ValueError):
            b18.audit(Q, 'full', _run('unknown'), b18.LemmaBank())

    def test_ranked_claim_rejected_for_all_arms(self):
        # 无神经：等价模式 n=0，ranked>0 一律拒绝（error 行已单独拒绝）。
        for arm in b18.ARMS:
            with self.assertRaises(ValueError, msg=arm):
                b18.audit(Q, arm, _run('unknown', ranked=1),
                          b18.LemmaBank(), b18.LemmaBank())

    def test_old_audits_as_d1b1n0(self):
        # old 按 d1b1n0 审计：零残差记录合法，残差自报（无 proved discover 证书）拒绝。
        b18.audit(Q, 'old', _run('unknown', residual_used=0,
                                 residual_positions=[]),
                  b18.LemmaBank(), b18.LemmaBank())
        with self.assertRaises(ValueError):
            b18.audit(Q, 'old', _run('unknown', residual_used=1,
                                     residual_positions=[0]),
                      b18.LemmaBank(), b18.LemmaBank())

    def _cert_row(self, refs=(None, 0, None), coeffs=('1', '1/2', '2'),
                  phase='discover', residual=(0,), match=(), reduce_pos=(),
                  status='proved', tactic='auxiliary'):
        proof = {
            'rule': 'sos',
            'squares': [{'weight': '1', 'poly': {'a': '1', 'b': '2', 'c': '-1'}}],
            'multiplier': None,
        }
        node = dict(rule='lemma_combo', ge_coeffs=list(coeffs))
        for _ in coeffs:
            node = dict(rule='lemma', lemma_op='>=', lemma_poly={},
                        lemma_proof=proof, child=node)
        return _run(status, refs=refs, tactic=tactic, phase=phase,
                    certificate=dict(proof=node) if status == 'proved' else None,
                    residual_used=len(residual),
                    residual_positions=list(residual),
                    match_positions=list(match),
                    reduce_positions=list(reduce_pos))

    def test_match_reduce_positions_audited_against_certificate(self):
        proof = {
            'rule': 'sos',
            'squares': [{'weight': '1', 'poly': {'a': '1', 'b': '2', 'c': '-1'}}],
            'multiplier': None,
        }
        key = phase14_benchmark.signature(proof)
        bank = SimpleNamespace(lookup=lambda poly: {key: 0})
        with patch.object(phase14_benchmark, 'verify', lambda **kw: None):
            # match 允许 discover 阶段用迁移候选；三源位置互不重叠。
            b18.audit(Q, 'full', self._cert_row(match=(1,), reduce_pos=(2,)), bank, bank)
            b18.audit(Q, 'match', self._cert_row(refs=(0,), coeffs=('1',),
                                                  phase='transfer',
                                                  residual=(), match=(0,)), bank)
            bad_cases = [
                ('old', self._cert_row(match=(1,), reduce_pos=(2,))),   # 开关关
                ('old', self._cert_row(reduce_pos=(2,))),               # old reduce 关
                ('full', self._cert_row(refs=(None, 0, 0), match=(1,),
                                        reduce_pos=(2,))),              # reduce ref 非 None
                ('full', self._cert_row(refs=(None, None, None),
                                        match=(1,))),                   # match ref 为 None
                ('full', self._cert_row(match=(1,), reduce_pos=(1,))),  # match/reduce 重叠
                ('full', self._cert_row(match=(0,), residual=(0,),
                                        reduce_pos=(2,))),              # 与 residual 重叠
                ('full', self._cert_row(coeffs=('1', '0', '2'),
                                        match=(1,), reduce_pos=(2,))),  # 非正系数
                ('full', self._cert_row(phase='transfer', match=(1,),
                                        reduce_pos=(2,))),              # reduce 非 discover
                ('full', self._cert_row(status='unknown', refs=(), coeffs=(),
                                        phase=None, tactic=None,
                                        match=(0,))),                   # 非 proved
                ('match', self._cert_row(phase='discover', match=(2, 1))),  # 非递增
            ]
            for arm, bad in bad_cases:
                with self.assertRaises(ValueError, msg=f'{arm}:{bad}'):
                    b18.audit(Q, arm, bad, bank, bank)

    def test_unknown_must_not_hide_worker_error(self):
        row = _run('unknown')
        row['error'] = 'worker failed'
        with self.assertRaisesRegex(ValueError, '运行错误'):
            b18.audit(Q, 'old', row, b18.LemmaBank())

    def test_match_cannot_claim_binomial(self):
        row = self._cert_row(match=(1,))
        proof = row['certificate']['proof']['lemma_proof']
        del proof['squares'][0]['poly']['c']
        key = phase14_benchmark.signature(proof)
        bank = SimpleNamespace(lookup=lambda poly: {key: 0})
        with patch.object(phase14_benchmark, 'verify', lambda **kw: None):
            with self.assertRaisesRegex(ValueError, '三至六项'):
                b18.audit(Q, 'match', row, bank)

    def test_clean_unknown_rows_pass(self):
        for arm in b18.ARMS:
            b18.audit(Q, arm, _run('unknown', residual_used=0,
                                   residual_positions=[]),
                      b18.LemmaBank(), b18.LemmaBank())


class RunOneAndSummaryTests(unittest.TestCase):
    def test_timeout_and_crash_preserved(self):
        with patch.object(b18.subprocess, 'run',
                          side_effect=subprocess.TimeoutExpired(cmd='w', timeout=6)):
            row = b18.run_one(Q, 'cold', Path('b.json'), Path('g.json'))
        self.assertEqual((row['status'], row['elapsed']), ('timeout', 6))
        error = subprocess.CalledProcessError(3, cmd='w', stderr='a\nboom')
        with patch.object(b18.subprocess, 'run', side_effect=error):
            row = b18.run_one(Q, 'old', Path('b.json'))
        self.assertEqual((row['status'], row['error']), ('error', 'boom'))

    def test_worker_command_carries_both_banks(self):
        seen = {}

        def fake_run(command, **kw):
            seen['command'] = command
            return SimpleNamespace(stdout=json.dumps(_run(
                'unknown', match_positions=[], reduce_positions=[0])))

        with patch.object(b18.subprocess, 'run', side_effect=fake_run):
            row = b18.run_one(Q, 'full', Path('bank.json'), Path('grown.json'))
        self.assertEqual(row['match_positions'], [])
        self.assertEqual(row['reduce_positions'], [0])
        self.assertIn('--worker', seen['command'])
        self.assertIn('full', seen['command'])
        self.assertIn('grown.json', seen['command'][-1])
        self.assertIn('bank.json', seen['command'])

    def test_summary_counts_and_vs_old(self):
        def runs(**overrides):
            base = {a: _run('unknown', 2.4) for a in b18.ARMS}
            base.update(overrides)
            return base

        rows = [
            {'runs': runs(old=_run('proved', 1.0),
                          cold=_run('unknown', 2.4),
                          full=_run('proved', 1.0, refs=[0],
                                    tactic='auxiliary', phase='transfer'))},
            {'runs': runs(old=_run('unknown', 2.4),
                          full=_run('proved', 1.0, tactic='auxiliary',
                                    phase='discover'))},
        ]
        result = b18.summary(rows)
        self.assertEqual(result['n'], 2)
        self.assertEqual(result['modes']['full']['proved'], 2)
        self.assertEqual(result['modes']['full']['transferred'], 1)
        delta = result['vs_old']['full']
        self.assertEqual((delta['gained'], delta['lost'], delta['net']),
                         (1, 0, 1))
        self.assertEqual(set(result['vs_old']), set(b18.ARMS[1:]))

    def test_correspondence_rejects_bad_rows(self):
        rows = [{'id': 'a', 'query': Q, 'runs': {a: _run('unknown')
                                                 for a in b18.ARMS}}]
        b18._check_correspondence(rows, ['a'], [Q])
        bad = copy.deepcopy(rows)
        del bad[0]['runs']['full']
        with self.assertRaises(ValueError):
            b18._check_correspondence(bad, ['a'], [Q])


class CliTests(unittest.TestCase):
    def _argv_fails(self, argv):
        with patch.object(sys, 'argv', argv):
            with self.assertRaises(SystemExit):
                b18.main()

    def test_cases_required_and_jobs_capped_at_four(self):
        self._argv_fails(['phase18_benchmark.py', 'out.json'])
        for jobs in ('0', '5'):
            self._argv_fails(['phase18_benchmark.py', 'out.json',
                              '--cases', 'c.json', '--jobs', jobs])


class SmokeTests(unittest.TestCase):
    def test_eval_replay_and_tamper_in_tempdir(self):
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory)
            case_path = tmp / 'cases.json'
            case_path.write_text(json.dumps([dict(Q, id='synthetic-1')]))
            out = tmp / 'out.json'
            base = [sys.executable, str(BENCH), str(out), '--cases',
                    str(case_path), '--jobs', '2']
            done = subprocess.run(base, cwd=ROOT, capture_output=True,
                                  text=True, timeout=300)
            self.assertEqual(done.returncode, 0, done.stderr[-3000:])
            payload = json.loads(out.read_text())
            self.assertEqual(payload['inputs']['cases_sha256'],
                             _sha(case_path))
            self.assertEqual(payload['inputs']['bank_sha256'],
                             _sha(b18.OLD_BANK_PATH))
            self.assertEqual(payload['inputs']['grown_records'], 65)
            row = payload['rows'][0]
            self.assertEqual(set(row['runs']), set(b18.ARMS))
            for run in row['runs'].values():
                self.assertIn(run['status'],
                              ('proved', 'disproved', 'unknown', 'timeout'))
                self.assertIsNotNone(run['certificate']
                                     if run['status'] == 'proved'
                                     else True)
            self.assertIn('vs_old', json.loads(done.stdout))

            replay = subprocess.run(base + ['--replay'], cwd=ROOT,
                                    capture_output=True, text=True,
                                    timeout=300)
            self.assertEqual(replay.returncode, 0, replay.stderr[-3000:])

            case_path.write_text(json.dumps([dict(Q, id='tampered')]))
            bad = subprocess.run(base + ['--replay'], cwd=ROOT,
                                 capture_output=True, text=True, timeout=60)
            self.assertNotEqual(bad.returncode, 0)


if __name__ == '__main__':
    unittest.main()
