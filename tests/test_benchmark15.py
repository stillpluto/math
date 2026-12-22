import copy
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
import phase15_benchmark as b15

Q = {'goal': 'a^2+b^2>=2*a*b', 'given': '', 'domain': 'real'}
BENCH = ROOT / 'phase15_benchmark.py'


def _run(status, elapsed=1.0, candidates=None, refs=(), tactic=None,
         phase=None, certificate=None, error=None):
    return {
        'status': status,
        'elapsed': elapsed,
        'tactic': tactic,
        'refs': list(refs),
        'candidates': candidates,
        'phase': phase,
        'certificate': certificate,
        'error': error,
    }


class QuerySaveTests(unittest.TestCase):
    def test_query_keeps_only_search_inputs(self):
        self.assertEqual(b15.query(dict(Q, expect='proved', id=1)), Q)
        self.assertEqual(
            b15.query({'goal': 'x>=0'}),
            {'goal': 'x>=0', 'given': '', 'domain': 'real'},
        )

    def test_save_refuses_overwrite(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'out.json'
            b15.save(path, [1])
            with self.assertRaises(FileExistsError):
                b15.save(path, [2])
            self.assertEqual(json.loads(path.read_text()), [1])

    def test_training_never_uses_phase14_blind_cases(self):
        holdout = json.loads(
            (ROOT / 'tests' / 'phase14_holdout.json').read_text()
        )
        blind = {case['goal'] for case in holdout}
        trained = {case['goal'] for case in b15._training_cases()}
        self.assertFalse(trained & blind)

    def test_train_propagates_learn_failure(self):
        # 核验错误必须直接失败，训练绝不吞错续训。
        with patch.object(b15, 'search',
                          return_value=(dict(rule='sos'), {})):
            with patch.object(b15.LemmaBank, 'learn',
                              side_effect=ValueError('核验失败')):
                with self.assertRaises(ValueError):
                    b15.train()


class TrialTests(unittest.TestCase):
    def test_trial_records_candidates_refs_and_phase(self):
        fake = {
            'status': 'proved',
            'certificate': {'proof': {}},
            'stats': {
                'tactic': 'auxiliary',
                'lemma_sources': [2, None],
                'lemma_candidates_tried': 17,
                'phase': 'discover',
            },
        }
        with patch.object(b15, 'prove_unified', return_value=fake) as prove:
            row = b15.trial(Q, 'hybrid', SimpleNamespace())
        self.assertEqual(
            (row['candidates'], row['refs'], row['tactic'], row['phase']),
            (17, [2, None], 'auxiliary', 'discover'),
        )
        self.assertEqual(prove.call_args.kwargs['time_budget'], b15.BUDGET)
        self.assertEqual(prove.call_args.kwargs['level'], 'C')

    def test_trial_baseline_ignores_bank(self):
        fake = {'status': 'unknown', 'certificate': None, 'stats': {}}
        with patch.object(b15, 'prove_unified', return_value=fake) as prove:
            b15.trial(Q, 'baseline', SimpleNamespace())
        self.assertNotIn('lemma_bank', prove.call_args.kwargs)

    def test_trial_unrecorded_candidates_stay_none(self):
        fake = {'status': 'unknown', 'certificate': None,
                'stats': {'tactic': 'phase5'}}
        with patch.object(b15, 'prove_unified', return_value=fake):
            row = b15.trial(Q, 'baseline', SimpleNamespace())
        self.assertIsNone(row['candidates'])
        self.assertIsNone(row['phase'])

    def test_trial_preserves_exception_as_error_row(self):
        with patch.object(b15, 'prove_unified',
                          side_effect=RuntimeError('boom')):
            row = b15.trial(Q, 'discover', SimpleNamespace())
        self.assertEqual(row['status'], 'error')
        self.assertIn('boom', row['error'])
        self.assertIsNone(row['certificate'])
        self.assertEqual(row['refs'], [])
        self.assertIsNone(row['candidates'])
        self.assertIsNone(row['phase'])


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.real = b15.trial(Q, 'baseline', b15.LemmaBank())

    def test_real_certificate_accepted_and_fallback_not_credited(self):
        self.assertEqual(self.real['status'], 'proved')
        b15.audit(Q, 'hybrid', copy.deepcopy(self.real), b15.LemmaBank())
        forged = copy.deepcopy(self.real)
        forged['refs'] = [0]
        with self.assertRaises(ValueError):  # 回退路径不得记为迁移
            b15.audit(Q, 'hybrid', forged, b15.LemmaBank())
        leaked = copy.deepcopy(self.real)
        leaked['phase'] = 'transfer'
        with self.assertRaises(ValueError):  # 回退行不得谎报搜索相位
            b15.audit(Q, 'hybrid', leaked, b15.LemmaBank())
        aux = copy.deepcopy(self.real)
        aux.update(tactic='auxiliary', refs=[0])
        with self.assertRaises(ValueError):  # 基线不得声称辅助引理
            b15.audit(Q, 'baseline', aux, b15.LemmaBank())

    def test_unresolved_rows_carry_no_certificate_refs_or_phase(self):
        for status in ('unknown', 'timeout', 'error'):
            b15.audit(Q, 'baseline', _run(status), b15.LemmaBank())
            with self.assertRaises(ValueError):
                b15.audit(Q, 'baseline', _run(status, refs=[0]),
                          b15.LemmaBank())
            with self.assertRaises(ValueError):
                b15.audit(Q, 'baseline',
                          _run(status, certificate={'proof': {}}),
                          b15.LemmaBank())
            with self.assertRaises(ValueError):
                b15.audit(Q, 'baseline', _run(status, phase='transfer'),
                          b15.LemmaBank())
        with self.assertRaises(ValueError):
            b15.audit(Q, 'baseline', _run('proved'), b15.LemmaBank())

    def test_auxiliary_audit_checks_exact_sources_and_phase(self):
        proof = {
            'rule': 'wamgm',
            'groups': [{'weights': ['1/2', '1/2']}],
            'remainder_poly': {},
            'multiplier': None,
        }
        key = phase14_benchmark.signature(proof)
        self.assertIsNotNone(key)
        bank = SimpleNamespace(lookup=lambda poly: {key: 0})

        def row(coeff='1', refs=(0,), phase='transfer'):
            combo = dict(rule='lemma_combo', ge_coeffs=[coeff])
            node = dict(rule='lemma', lemma_op='>=', lemma_poly={},
                        lemma_proof=proof, child=combo)
            return _run('proved', refs=refs, tactic='auxiliary',
                        phase=phase, certificate=dict(proof=node))

        # 证书重放归 phase14 审计，桩只替换其 verify 入口。
        with patch.object(phase14_benchmark, 'verify', lambda **kw: None):
            b15.audit(Q, 'hybrid', row(), bank)
            b15.audit(Q, 'transfer', row(), bank)
            b15.audit(Q, 'hybrid', row(phase='discover'), bank)
            b15.audit(Q, 'hybrid', row(phase='discover', refs=(None,)), bank)
            b15.audit(Q, 'discover',
                      row(phase='discover', refs=(None,)), bank)
            rejected = [
                ('transfer', row(refs=(None,))),
                ('transfer', row(phase='discover')),
                ('discover', row(phase='discover')),
                ('discover', row(phase='transfer', refs=(None,))),
                ('hybrid', row(coeff='0')),
                ('hybrid', row(refs=(True,))),
                ('hybrid', row(refs=(1,))),
                ('hybrid', row(phase=None)),
                ('hybrid', row(phase='transfer', refs=(None,))),
            ]
            for mode, bad in rejected:
                with self.assertRaises(ValueError, msg=mode):
                    b15.audit(Q, mode, bad, bank)
            bad_candidates = row()
            bad_candidates['candidates'] = -1
            with self.assertRaises(ValueError):
                b15.audit(Q, 'hybrid', bad_candidates, bank)


class RunOneTests(unittest.TestCase):
    def test_timeout_preserved(self):
        with patch.object(
            b15.subprocess, 'run',
            side_effect=subprocess.TimeoutExpired(cmd='w', timeout=6),
        ):
            row = b15.run_one(Q, 'hybrid', Path('bank.json'))
        self.assertEqual(row['status'], 'timeout')
        self.assertEqual(row['elapsed'], b15.PROCESS_TIMEOUT)

    def test_worker_failure_preserved(self):
        error = subprocess.CalledProcessError(
            3, cmd='w', output='', stderr='boom\nlast line'
        )
        with patch.object(b15.subprocess, 'run', side_effect=error):
            row = b15.run_one(Q, 'transfer', Path('bank.json'))
        self.assertEqual((row['status'], row['error']), ('error', 'last line'))

    def test_missing_bank_preserved_by_real_worker(self):
        with tempfile.TemporaryDirectory() as directory:
            row = b15.run_one(Q, 'transfer', Path(directory) / 'no-bank.json')
        self.assertEqual(row['status'], 'error')
        self.assertIn('No such file', row['error'])


class SummaryTests(unittest.TestCase):
    def test_net_new_loss_and_auxiliary_only_paired_means(self):
        aux_discover = dict(tactic='auxiliary', phase='discover', refs=[None])
        rows = [
            dict(runs=dict(
                baseline=_run('unknown', 2.0, 100),
                discover=_run('proved', 1.0, 5, **aux_discover),
                transfer=_run('unknown', 2.0, None),
                hybrid=_run('proved', 0.5, 5, refs=[0],
                            tactic='auxiliary', phase='discover'),
            )),
            dict(runs=dict(
                baseline=_run('proved', 1.0, 100, tactic='phase5'),
                discover=_run('unknown', 2.4, 60),
                transfer=_run('unknown', 2.4, None),
                hybrid=_run('unknown', 2.4, 80),
            )),
            dict(runs=dict(
                baseline=_run('unknown', 2.4, None),
                discover=_run('proved', 1.2, 7, **aux_discover),
                transfer=_run('unknown', 2.4, None),
                hybrid=_run('proved', 0.6, None, refs=[0],
                            tactic='auxiliary', phase='transfer'),
            )),
        ]
        result = b15.summary(rows, ['proved', 'proved', 'proved'])

        vs_base = result['vs_baseline']['discover']
        self.assertEqual(
            (vs_base['gained'], vs_base['lost'], vs_base['net'],
             vs_base['paired'], vs_base['aux_paired']),
            (2, 1, 1, 0, 0),
        )
        self.assertIsNone(vs_base['elapsed_delta_mean'])
        self.assertIsNone(vs_base['candidates_delta_mean'])

        hybrid = result['hybrid_vs_discover']
        self.assertEqual(
            (hybrid['gained'], hybrid['lost'], hybrid['paired'],
             hybrid['aux_paired'], hybrid['candidates_paired']),
            (0, 0, 2, 2, 1),
        )
        self.assertEqual(hybrid['elapsed_delta_mean'], -0.55)
        self.assertEqual(hybrid['candidates_delta_mean'], 0.0)

        self.assertEqual(result['modes']['hybrid']['transferred'], 2)
        self.assertEqual(result['modes']['hybrid']['candidates'], 85)
        self.assertEqual(result['modes']['hybrid']['candidates_recorded'], 2)
        self.assertEqual(result['modes']['hybrid']['phases'],
                         {'discover': 1, 'transfer': 1})
        self.assertIsNone(result['modes']['transfer']['candidates'])
        self.assertEqual(result['modes']['transfer']['candidates_recorded'], 0)
        self.assertEqual(
            result['expect_match'],
            {'baseline': 1, 'discover': 2, 'transfer': 0, 'hybrid': 2},
        )


class CliTests(unittest.TestCase):
    def _argv_fails(self, argv):
        with patch.object(sys, 'argv', argv):
            with self.assertRaises(SystemExit):
                b15.main()

    def test_bank_and_cases_required(self):
        self._argv_fails(['phase15_benchmark.py', 'out.json'])

    def test_jobs_capped_at_three(self):
        self._argv_fails(['phase15_benchmark.py', 'out.json', '--bank',
                          'b.json', '--cases', 'c.json', '--jobs', '4'])


class SmokeTests(unittest.TestCase):
    def test_eval_then_replay_in_tempdir(self):
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory)
            bank_path = tmp / 'bank.json'
            bank_path.write_text('[]')
            case_path = tmp / 'cases.json'
            case_path.write_text(json.dumps([dict(Q, expect='proved')]))
            out = tmp / 'out.json'
            base = [sys.executable, str(BENCH), str(out), '--bank',
                    str(bank_path), '--cases', str(case_path), '--jobs', '3']
            done = subprocess.run(base, cwd=ROOT, capture_output=True,
                                  text=True, timeout=120)
            self.assertEqual(done.returncode, 0, done.stderr[-2000:])
            rows = json.loads(out.read_text())
            self.assertEqual(len(rows), 1)
            self.assertEqual(set(rows[0]['runs']), set(b15.MODES))
            self.assertEqual(rows[0]['runs']['baseline']['status'], 'proved')
            self.assertIn('phase', rows[0]['runs']['baseline'])
            for run in rows[0]['runs'].values():
                self.assertIn(
                    run['status'],
                    ('proved', 'disproved', 'unknown', 'timeout', 'error'),
                )
            replay = subprocess.run(base + ['--replay'], cwd=ROOT,
                                    capture_output=True, text=True,
                                    timeout=120)
            self.assertEqual(replay.returncode, 0, replay.stderr[-2000:])
            self.assertIn('vs_baseline', replay.stdout)
            again = subprocess.run(base, cwd=ROOT, capture_output=True,
                                   text=True, timeout=120)
            self.assertNotEqual(again.returncode, 0)  # 输出不可覆盖


if __name__ == '__main__':
    unittest.main()
