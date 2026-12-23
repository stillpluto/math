"""默认搜索与预设实验隔离。历史证书仍可独立核验。"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import textwrap
import unittest

from benchmarks.witness_benchmark import MAIN_PROBLEMS
from descent import frozen, qcheck, qsearch, qspec_check, qspec_search, whitelist

ROOT = Path(__file__).resolve().parents[1]
ORIGINAL = next(p for p in MAIN_PROBLEMS if p['id'] == 10)
SPECIALIZED = 'forall n exists a b c d. a^2+b^2+c^2+d^2=n^2+n+1'


class SearchBoundaryTests(unittest.TestCase):
    def run_clean(self, code, *args):
        run = subprocess.run([sys.executable, '-B', '-c', textwrap.dedent(code), *args],
                             cwd=ROOT, capture_output=True, text=True, timeout=90)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    def test_default_search_and_unified_do_not_load_presets(self):
        # 将来若有自主证明，须在关闭实验规则的条件下通过独立重放。
        self.run_clean("""
            import sys
            from descent import qsearch, qcheck
            from descent.unified import prove_unified
            for search, goal, options in [(qsearch.prove, sys.argv[1], {}),
                                          (prove_unified, sys.argv[1], {}),
                                          (qsearch.prove, sys.argv[2], {'qrep_budget': 1})]:
                result = search(goal, domain='natural', **options)
                stats = result['stats']
                for route in ('qrep', 'qspec'):
                    assert not stats[route]['attempted'], stats
                    assert stats[route]['reason'] in ('disabled', 'not_started'), stats
                if result['status'] == 'unknown':
                    assert result['certificate'] is None
                    assert stats['qrep']['reason'] == stats['qspec']['reason'] == 'disabled'
                else:
                    assert result['status'] == 'proved'
                    assert qcheck.verify(goal, result['certificate'], domain='natural', qrep=False)
            forbidden = {'descent.qrep_experiment', 'descent.qrep_search', 'descent.qspec_search',
                         'descent.qcollision_search', 'descent.qbalance_search'}
            assert not forbidden.intersection(sys.modules), forbidden.intersection(sys.modules)
        """, ORIGINAL['goal'], SPECIALIZED)

    def test_archived_proofs_replay_without_search(self):
        self.run_clean("""
            import json, sys
            from pathlib import Path
            from descent import qcheck
            for filename in sys.argv[1:]:
                cert = json.loads(Path(filename).read_text(encoding='utf-8'))
                args = (cert['goal'], cert, cert['given'], cert['domain'])
                assert qcheck.verify(*args)
                try:
                    qcheck.verify(*args, qrep=False)
                except ValueError:
                    pass
                else:
                    raise AssertionError('禁用实验规则后仍接受了历史证书')
            modules = [m for m in sys.modules if m.startswith('descent.q') and
                       (m.endswith('search') or m.endswith('experiment'))]
            assert not modules, modules
        """, 'results/four/kernel-api.json',
             'results/four/structural/certs/final/rep-02.proof.json',
             'results/four/structural/certs/final/rep-09.proof.json')

    def test_specialization_needs_a_valid_source(self):
        path = ROOT / 'results/four/kernel-api.json'
        base = json.loads(path.read_text(encoding='utf-8'))['proof']['tree']['cert']
        stats = {}
        weights = [1] * 4
        self.assertIsNone(qspec_search.discover(weights, SPECIALIZED, stats=stats))
        self.assertEqual(stats['reason'], 'base_fact_missing')
        plan = qspec_search.discover(weights, SPECIALIZED, base_cert=base, stats=stats)
        self.assertEqual(stats['base_source'], 'supplied')
        self.assertTrue(qspec_check.verify(weights, plan))
        with self.assertRaises(ValueError):
            qspec_search.discover(weights, SPECIALIZED, base_cert=base, base_search=lambda: base)
        base['nodes'].pop()
        self.assertIsNone(qspec_search.discover(weights, SPECIALIZED, base_cert=base, stats=stats))
        self.assertEqual(stats['reason'], 'self_check_failed')


class NonnegativeTests(unittest.TestCase):
    goal = 'forall n. n^2-n>=0'

    def test_both_domains_without_representation_rules(self):
        self.assertIn('descent/qnonneg.py', frozen.KERNEL_FILES)
        for domain, rule in [('natural', 'poly_nonneg_nat'), ('integer', 'poly_nonneg_int')]:
            with self.subTest(domain=domain):
                result = qsearch.prove(self.goal, domain=domain)
                self.assertEqual(result['status'], 'proved', result['stats'])
                cert = result['certificate']
                self.assertIn(rule, whitelist.rules_used(cert))
                self.assertTrue(qcheck.verify(self.goal, cert, domain=domain, qrep=False))

    def test_goal_and_domain_come_from_caller(self):
        cert = qsearch.prove(self.goal, domain='natural')['certificate']
        for goal, domain in [('forall n. n^2-n-1>=0', 'natural'),
                             ('forall n. n^2-n=0', 'natural'),
                             (self.goal, 'integer'), (self.goal, 'real')]:
            with self.subTest(goal=goal, domain=domain), self.assertRaises(ValueError):
                qcheck.verify(goal, dict(cert, goal=goal, domain=domain), domain=domain)
        with self.assertRaises(ValueError):
            cert['proof']['tree']['proof']['rule'] = 'poly_nonneg_int'
            qcheck.verify(self.goal, cert, domain='natural')

    def test_missing_prefix_tail_or_negative_half_rejected(self):
        cert = qsearch.prove(self.goal, domain='integer')['certificate']
        for key in ('prefix', 'tail', 'sides'):
            bad = copy.deepcopy(cert)
            sides = bad['proof']['tree']['proof']['cert']['sides']
            (sides if key == 'sides' else sides[0][key]).pop()
            with self.subTest(key=key), self.assertRaises(ValueError):
                qcheck.verify(self.goal, bad, domain='integer')


class LemmaTests(unittest.TestCase):
    source = 'forall t. exists x. x=t+1'
    target = 'forall n. exists x. x=n^2-n+1'

    def test_explicit_reuse_with_domain_proof(self):
        lemma = qsearch.prove(self.source, domain='natural')['certificate']
        cert = qsearch.instantiate(lemma, self.target, [0, -1, 1], domain='natural')
        self.assertTrue(qcheck.verify(self.target, cert, domain='natural', qrep=False))
        self.assertTrue({'cut', 'forall_elim', 'poly_nonneg_nat'} <= whitelist.rules_used(cert))
        del cert['proof']['tree']['then']['proof']['domain_proof']
        with self.assertRaises(ValueError):
            qcheck.verify(self.target, cert, domain='natural')

    def test_bound_to_valid_lemma_substitution_and_target(self):
        lemma = qsearch.prove(self.source, domain='natural')['certificate']
        with self.assertRaises(ValueError):
            qsearch.instantiate(lemma, self.target, [1, -1, 1], domain='natural')
        with self.assertRaises(ValueError):
            qsearch.instantiate(lemma, 'forall n. exists x. x=1-n', [0, -1], domain='natural')
        lemma['proof']['tree']['proof']['witness'] = {}
        with self.assertRaises(ValueError):
            qsearch.instantiate(lemma, self.target, [0, -1, 1], domain='natural')
        integer = qsearch.prove(self.source, domain='integer')['certificate']
        target = 'forall n. exists x. x=1-n'
        cert = qsearch.instantiate(integer, target, [0, -1], domain='integer')
        self.assertTrue(qcheck.verify(target, cert, domain='integer', qrep=False))
