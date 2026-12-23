"""qspec 容器适配与真实集成：API reset、CLI、独立进程、消融与旧证书兼容。"""
import copy
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

from descent import qcheck, qsearch, whitelist  # noqa: E402
from tests.witness_data import MAIN_PROBLEMS  # noqa: E402

ORIG = next(p for p in MAIN_PROBLEMS if p['id'] == 10)
ORIG_GOAL = ORIG['goal']
ORIG_GIVEN = '\n'.join(ORIG['given'])

# 主搜索无简单见证、须走 qspec 补救的原创题（权重全 1、次数 2）
SPEC_GOAL = 'forall n exists a b c d. a^2+b^2+c^2+d^2=n^2+n+1'
SPEC_INT_GOAL = 'forall n exists a b c d. a^2+b^2+c^2+d^2=n^2-4*n+5'


def _cert(tree, goal, domain):
    return {'goal': goal, 'given': '', 'domain': domain,
            'proof': {'kind': 'proved', 'tree': tree}}


class TestQspecApi(unittest.TestCase):
    def test_prove_natural_via_qspec_and_ablation(self):
        r = qsearch.prove(SPEC_GOAL, domain='natural', time_budget=15.0,
                          recurrence=False, invariants=False, qrep=True)
        self.assertEqual(r['status'], 'proved', r['stats'])
        self.assertEqual(r['stats']['qspec']['reason'], 'found')
        self.assertEqual(r['stats']['proof_source'], 'experimental_qspec')
        self.assertEqual(r['stats']['qspec']['discover']['shifts'], [0])
        tree = r['certificate']['proof']['tree']
        self.assertEqual(tree['rule'], 'qspec_goal')
        self.assertIs(qcheck.verify(SPEC_GOAL, r['certificate'],
                                    domain='natural'), True)
        # 核验端消融：qrep=False 必须拒绝 qspec_goal
        with self.assertRaises(ValueError):
            qcheck.verify(SPEC_GOAL, r['certificate'], domain='natural',
                          qrep=False)
        # 搜索端消融：不得证明，qspec 记 disabled
        r2 = qsearch.prove(SPEC_GOAL, domain='natural', time_budget=15.0,
                           recurrence=False, invariants=False, qrep=False)
        self.assertEqual(r2['status'], 'unknown', r2['stats'])
        self.assertEqual(r2['stats']['qspec']['reason'], 'disabled')

    def test_prove_integer_negative_half_required(self):
        from descent.qrep_experiment import discover_specialization as discover
        cert = discover([1, 1, 1, 1], goal=SPEC_INT_GOAL, domain='integer')
        self.assertIsNotNone(cert)
        wrapped = _cert({'rule': 'qspec_goal', 'cert': cert},
                        SPEC_INT_GOAL, 'integer')
        self.assertIs(qcheck.verify(SPEC_INT_GOAL, wrapped,
                                    domain='integer'), True)
        # 错域（natural）与 positive 域均拒绝同一证书
        with self.assertRaises(ValueError):
            qcheck.verify(SPEC_INT_GOAL, wrapped, domain='natural')
        with self.assertRaises(ValueError):
            qcheck.verify(SPEC_INT_GOAL,
                          _cert({'rule': 'qspec_goal', 'cert': cert},
                                SPEC_INT_GOAL, 'positive'),
                          domain='positive')

    def test_negative_cases_not_proved_via_spec(self):
        for goal, domain in (
                ('forall n exists a b c d. a^2+b^2+c^2+d^2=n^2-4*n+3',
                 'natural'),
                ('forall n exists a b c d. a^2+b^2+c^2+d^2=n^3+n',
                 'integer')):
            r = qsearch.prove(goal, domain=domain, time_budget=15.0,
                              recurrence=False, invariants=False, qrep=True)
            self.assertNotEqual(r['status'], 'proved', r['stats'])
            self.assertEqual(r['stats']['qspec']['reason'], 'not_found',
                             r['stats']['qspec'])
            self.assertIn('poly_nonneg_not_found',
                          r['stats']['qspec']['discover']['reason'])

    def test_positive_domain_qspec_inapplicable(self):
        r = qsearch.prove(SPEC_GOAL, domain='positive', time_budget=15.0,
                          recurrence=False, invariants=False, qrep=True)
        self.assertNotEqual(r['status'], 'proved', r['stats'])
        self.assertEqual(r['stats']['qspec']['reason'],
                         'inapplicable:domain', r['stats']['qspec'])

    def test_nested_qspec_goal_rejected(self):
        from descent.qrep_experiment import discover_specialization as discover
        cert = discover([1, 1, 1, 1], goal=SPEC_GOAL, domain='natural')
        self.assertIsNotNone(cert)
        nested = {'rule': 'forall_intro', 'eigen': 'z',
                  'proof': {'rule': 'qspec_goal', 'cert': cert}}
        with self.assertRaises(ValueError):
            qcheck.verify(SPEC_GOAL, _cert(nested, SPEC_GOAL, 'natural'),
                          domain='natural')

    def test_identity_qrep_called_once_and_shared_budget(self):
        # 恒等代换 P(n)=n：qrep 已实际规划未证后，qspec 补救入口不得
        # 以第二份满额切片重复同一搜索（qspec 模块直调仍可用恒等式，
        # 见 test_qspecialize 的 identity 用例）。
        import time
        from unittest import mock
        from descent import qrep_search as _qrep_search_mod
        calls = []

        def fake_discover(*args, **kwargs):
            calls.append(kwargs.get('time_budget_s'))
            time.sleep(0.5)
            return None

        start = time.monotonic()
        with mock.patch.object(_qrep_search_mod, 'discover', fake_discover):
            r = qsearch.prove('forall n exists a. a^2=n', domain='natural',
                              time_budget=10.0, recurrence=False,
                              invariants=False, qrep=True, qrep_budget=2.0)
        elapsed = time.monotonic() - start
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertEqual(len(calls), 1, calls)
        self.assertLessEqual(calls[0], 2.0)
        self.assertLess(elapsed, 1.0, elapsed)
        self.assertEqual(r['stats']['qspec']['reason'],
                         'duplicate_of_qrep_identity', r['stats']['qspec'])

    def test_qspec_slice_deducts_qrep_elapsed(self):
        # 共用时间池：qrep 段已耗约 0.5s 时，qspec 切片须按剩余扣减，
        # 不得重新获得满额 qrep_budget。
        import time
        from unittest import mock
        from descent import qrep_check as _qrep_check_mod
        from descent import qspec_search as _qspec_search_mod
        captured = {}

        def slow_parse(*args, **kwargs):
            time.sleep(0.5)
            raise ValueError('shape')

        def fake_spec_discover(*args, **kwargs):
            captured['budget'] = kwargs.get('time_budget_s')
            return None

        with mock.patch.object(_qrep_check_mod, 'parse_universal_goal_ast',
                               slow_parse), \
                mock.patch.object(_qspec_search_mod, 'discover',
                                  fake_spec_discover):
            r = qsearch.prove(SPEC_GOAL, domain='natural',
                              time_budget=10.0, recurrence=False,
                              invariants=False, qrep=True, qrep_budget=2.0)
        self.assertEqual(r['status'], 'unknown', r['stats'])
        self.assertIn('budget', captured)
        self.assertLess(captured['budget'], 1.8, captured)
        self.assertGreater(captured['budget'], 1.0, captured)

    def test_rules_used_poly_kind_per_domain_and_fake_rejected(self):
        from descent.qrep_experiment import discover_specialization as discover
        nat = discover([1, 1, 1, 1], goal=SPEC_GOAL, domain='natural')
        integer = discover([1, 1, 1, 1], goal=SPEC_INT_GOAL,
                           domain='integer')
        self.assertIsNotNone(nat)
        self.assertIsNotNone(integer)
        for cert, want, other in ((nat, 'poly_nonneg_nat', 'poly_nonneg_int'),
                                  (integer, 'poly_nonneg_int',
                                   'poly_nonneg_nat')):
            used = whitelist.rules_used({'rule': 'qspec_goal', 'cert': cert})
            self.assertIn(want, used)
            self.assertNotIn(other, used)
            self.assertEqual({x for x in used
                              if whitelist.class_of(x) == 'UNKNOWN'}, set(),
                             used)
        # 非法路径不得误收：伪 kind、域不匹配、非 qspec 容器、不可哈希域
        for tree in (
                {'rule': 'qspec_goal',
                 'cert': {'domain': 'natural',
                          'poly_cert': {'kind': 'evil_rule',
                                        'domain': 'natural'}}},
                {'rule': 'qspec_goal',
                 'cert': {'domain': 'integer',
                          'poly_cert': {'kind': 'poly_nonneg_nat',
                                        'domain': 'natural'}}},
                {'rule': 'other',
                 'cert': {'domain': 'natural',
                          'poly_cert': {'kind': 'poly_nonneg_nat',
                                        'domain': 'natural'}}},
                {'rule': 'qspec_goal',
                 'cert': {'domain': ['natural'],
                          'poly_cert': {'kind': 'poly_nonneg_nat',
                                        'domain': 'natural'}}}):
            used = whitelist.rules_used(tree)
            self.assertEqual(
                used & {'evil_rule', 'poly_nonneg_nat', 'poly_nonneg_int'},
                set(), tree)

    def test_whitelist_and_frozen_registration(self):
        self.assertEqual(whitelist.class_of('qspec_goal'), 'E2')
        self.assertEqual(whitelist.class_of('poly_nonneg_nat'), 'E1')
        self.assertEqual(whitelist.class_of('poly_nonneg_int'), 'E1')
        from descent import frozen
        self.assertIn('descent/qspec_check.py', frozen.KERNEL_FILES)
        self.assertEqual(frozen.verify_frozen(str(ROOT)), [])
        r = qsearch.prove(SPEC_GOAL, domain='natural', time_budget=15.0,
                          recurrence=False, invariants=False, qrep=True)
        self.assertEqual(r['status'], 'proved', r['stats'])
        used = whitelist.rules_used(r['certificate'])
        self.assertIn('qspec_goal', used)
        self.assertIn('prime_multiple_collision', used)
        self.assertEqual({x for x in used
                          if whitelist.class_of(x) == 'UNKNOWN'}, set(), used)


class TestOldQ10Unchanged(unittest.TestCase):
    def test_old_cert_byte_identical_to_snapshot(self):
        r = qsearch.prove(ORIG_GOAL, given=ORIG_GIVEN, domain='natural',
                          time_budget=20.0, recurrence=False,
                          invariants=False, qrep=True)
        self.assertEqual(r['status'], 'proved', r['stats'])
        self.assertEqual(r['certificate']['proof']['tree']['rule'],
                         'qrep_goal')
        saved = json.loads((ROOT / 'tests/fixtures'
                            / 'kernel-api.json').read_text(encoding='utf-8'))
        self.assertEqual(r['certificate'], saved)
        self.assertIs(qcheck.verify(ORIG_GOAL, r['certificate'],
                                    given=ORIG_GIVEN, domain='natural'),
                      True)


class TestQspecCliAndProcess(unittest.TestCase):
    def test_cli_prove_verify_and_tamper(self):
        # 整数域 CLI：recurrence/invariants 补救不适用该域，qspec 补救闭合
        with tempfile.TemporaryDirectory() as td:
            cert_path = Path(td) / 'cert.json'
            out = subprocess.run(
                [sys.executable, '-m', 'descent', 'candidate', SPEC_GOAL,
                 '--experimental-qrep',
                 '--domain', 'integer', '--proof', str(cert_path)],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            self.assertIn('预设表示法实验，不计入自主发现', out.stdout)
            self.assertIn('证明候选，未经 Lean 核验', out.stdout)
            out = subprocess.run(
                [sys.executable, '-m', 'descent', 'inspect', SPEC_GOAL,
                 str(cert_path), '--domain', 'integer'],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            bad = json.loads(cert_path.read_text(encoding='utf-8'))
            self.assertEqual(bad['proof']['tree']['rule'], 'qspec_goal')
            bad['proof']['tree']['cert']['poly'] = [9, 1, 1]
            bad_path = Path(td) / 'bad.json'
            bad_path.write_text(json.dumps(bad), encoding='utf-8')
            out = subprocess.run(
                [sys.executable, '-m', 'descent', 'inspect', SPEC_GOAL,
                 str(bad_path), '--domain', 'integer'],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            self.assertNotEqual(out.returncode, 0, out.stdout + out.stderr)

    def test_independent_process_verify_no_search_import(self):
        from descent.qrep_experiment import discover_specialization as discover
        cert = discover([1, 1, 1, 1], goal=SPEC_GOAL, domain='natural')
        self.assertIsNotNone(cert)
        wrapped = _cert({'rule': 'qspec_goal', 'cert': cert},
                        SPEC_GOAL, 'natural')
        with tempfile.TemporaryDirectory() as td:
            cert_path = Path(td) / 'cert.json'
            cert_path.write_text(json.dumps(wrapped), encoding='utf-8')
            code = (
                "import json, sys;"
                "from descent import qcheck;"
                "cert = json.load(open(sys.argv[1], encoding='utf-8'));"
                "assert qcheck.verify(sys.argv[2], cert, "
                "domain='natural') is True;"
                "assert 'descent.qsearch' not in sys.modules;"
                "assert 'descent.qspec_search' not in sys.modules;"
                "assert 'descent.qrep_search' not in sys.modules;"
                "print('ok')"
            )
            out = subprocess.run(
                [sys.executable, '-c', code, str(cert_path), SPEC_GOAL],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            self.assertIn('ok', out.stdout)


if __name__ == '__main__':
    unittest.main()
