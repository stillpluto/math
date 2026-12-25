"""跨题经验仅用于搜索。覆盖跨域误用、半轴证据、去除提示与顺序练习。"""
import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from descent import qcheck, qformula as q, qpractice, qsearch, qtransfer
from descent.qexperience import Experience, Trainer, fit


def sample(text, domain='integer'):
    return dict(goal=text, domain=domain)


def plan(text, model, domain='integer', *, factor=False):
    prover = qsearch._Prover(domain, time.monotonic()+3, discovery=True, poly_factor=factor)
    report = {}
    goal = q.parse_formula(text)
    node = qtransfer.propose(prover, (), tuple(q.free_vars(goal)), goal, model, report)
    return node, report


class TrainingTests(unittest.TestCase):
    def test_repair_is_verified_on_both_half_lines(self):
        # 在 [−12,12] 非负并不蕴含整数上非负，区间外仍有负点。
        profile, timing = fit([sample('n^2-5*n>=0'), sample('n^2-35*n>=0')])
        self.assertIn((6, -5, 1), profile.integer)
        self.assertNotIn((276, -35, 1), profile.integer)
        self.assertGreater(timing['invalid'], 0)
        self.assertGreater(timing['repaired'], 0)
        self.assertFalse(profile.natural)

    def test_verified_refutation_only_teaches_the_corrected_bound(self):
        query = sample('forall t. t^2>=5*t')
        cert = dict(query, given='', proof=dict(kind='counterexample', env={'t':'1'}))
        model, info = fit([dict(query, certificate=cert)])
        self.assertEqual(model.integer, ((6,-5,1),))
        self.assertEqual(info['sources'], {'counterexample': 1})
        self.assertIsNone(plan('x^2+y^2>=5*x', model)[0])
        self.assertIsNotNone(plan('x^2+y^2+6>=5*x', model)[0])
        cert['proof']['env']['t'] = '0'
        with self.assertRaises(ValueError):
            fit([dict(query, certificate=cert)])

    def test_natural_cubic_cannot_transfer_to_integers(self):
        profile, _ = fit([sample('t^3>=t', 'natural')])
        self.assertIn((0,-1,0,1), profile.natural)
        self.assertIsNone(plan('x^3+y^3>=x+y', profile)[0])
        self.assertIsNotNone(plan('x^3+y^3>=x+y', profile, 'natural')[0])

    def test_immutable_snapshot_and_independence_of_input_order(self):
        data = [sample('t^2>=5*t'), sample('s^4>=s'), sample('x^4>=x')]
        trainer = Trainer()
        trainer.observe(data[0])
        old = trainer.profile()
        trainer.observe(data[1])
        trainer.observe(data[2])
        self.assertNotIn((0,-1,0,0,1), old.integer)
        self.assertEqual(trainer.profile().integer[0], (0,-1,0,0,1))
        self.assertEqual(trainer.profile(), fit(reversed(data))[0])

    def test_invalid_certificate_not_counted(self):
        learner = Trainer()
        bad = dict(goal='x^2>=x', domain='integer', given='',
                   proof=dict(kind='proved', tree=dict(rule='atom', evidence=dict(method='identity'))))
        with self.assertRaises(ValueError):
            learner.observe(bad)
        self.assertEqual(learner.profile(), Experience())

    def test_malformed_input_and_version(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'exp.json'
            for edit in [dict(version=True), dict(integer=[[0, False, 1]]),
                         dict(squares=[[0,1]]), dict(natural=[[0,-1,1]]*33),
                         dict(verified=True)]:
                path.write_text(json.dumps(dict(Experience().export(), **edit)))
                with self.assertRaises(ValueError):
                    Experience.load(path)


class TransferTests(unittest.TestCase):
    def test_false_learned_law_never_becomes_a_proof(self):
        bad = Experience(integer=((0, -3, 1),))
        result, stats = plan('x^2-3*x+y^2>=0', bad)
        self.assertIsNone(result)
        self.assertTrue(stats['invalid_hint'])

    def test_whole_goal_not_relabelled_as_lemma(self):
        result, _ = plan('x^2-5*x+6>=0', Experience(integer=((6,-5,1),)))
        self.assertIsNone(result)

    def test_transfer_requires_the_two_universal_proofs(self):
        text = 'x^4+y^6>=x+y'
        model, _ = fit([sample('a^4>=a'), sample('b^6>=b')])
        self.assertIsNone(plan(text, Experience())[0])
        proof, detail = plan(text, model)
        self.assertEqual(detail['cuts'], 2)
        verifier = qcheck._Verifier('integer', None, qrep=False)
        self.assertTrue(verifier.verify_node(proof, (), ('x','y'), q.parse_formula(text)))
        for i in range(2):
            bad = copy.deepcopy(proof)
            child = bad if i==0 else bad['then']
            child['proof']['proof']['proof']['cert']['sides'][0]['tail'][0] += 1
            with self.assertRaises(ValueError):
                verifier.verify_node(bad, (), ('x','y'), q.parse_formula(text))

    def test_real_square_proportions_from_proof(self):
        ev = dict(method='combination', terms=[], offset='0',
                  squares=[dict(poly={'a':'2','b':'-3'},coeff='1')])
        tree = dict(rule='forall_intro', eigen='a', proof=dict(
            rule='forall_intro', eigen='b', proof=dict(rule='atom', evidence=ev)))
        record = dict(goal='forall x,y. 4*x^2+9*y^2>=12*x*y', domain='real', given='',
                      proof=dict(kind='proved', tree=tree))
        profile, _ = fit([record])
        self.assertEqual(profile.squares, ((2,3),))
        text = '4*x^4+9*y^6+z^2>=12*x^2*y^3'
        self.assertIsNone(plan(text, Experience(), 'real')[0])
        self.assertIsNotNone(plan(text, profile, 'real')[0])

    def test_refuse_profile_without_switch(self):
        result = qsearch.prove('x^2>=0', discovery=True, experience=Experience())
        self.assertEqual(result['status'], 'unknown')
        self.assertIn('经验', result['stats']['reason'])

    def test_cross_completion_can_add_cancelling_columns(self):
        model = Experience(integer=((0,0,-1,0,0,0,1), (0,0,-1,0,0,0,0,0,1)),
                           squares=((1,1),))
        proof, stats = plan('x^6+y^8>=2*x*y', model)
        self.assertIsNotNone(proof)
        self.assertIn('xy', stats['missing'])
        self.assertEqual(stats['cuts'], 2)
        self.assertEqual(proof['then']['then']['evidence']['squares'][0]['poly'],
                         {'x':'1', 'y':'-1'})

    def test_lift_needs_valid_multiplier_and_factor_switch(self):
        model = Experience(natural=((0,-1,0,0,1),), integer=((0,-1,0,0,1),))
        text = 'x^4*y>=x*y'
        self.assertIsNone(plan(text, model, 'integer', factor=True)[0])
        self.assertIsNone(plan(text, model, 'natural')[0])
        proof, stats = plan(text, model, 'natural', factor=True)
        self.assertEqual(stats['multipliers'], [{'y':'1'}])
        self.assertEqual(proof['then']['rule'], 'poly_factor_order')
        proof['then']['factor_signs'][1]['evidence']['terms'][0]['domain'] = 'x'
        with self.assertRaises(ValueError):
            qcheck._Verifier('natural', None, False).verify_node(
                proof, (), ('x','y'), q.parse_formula(text))

    def test_many_multiplier_factors_stay_within_sign_depth(self):
        model = Experience(natural=((0,-1,0,0,1),))
        proof, _ = plan('x^4*a*b*c*d*e*f*g>=x*a*b*c*d*e*f*g',
                        model, 'natural', factor=True)
        self.assertIsNotNone(proof)

    def test_cli_rejects_overwriting_model_and_missing_flag(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'model.json'
            data = json.dumps(Experience().export())
            path.write_text(data)
            for extra in [[], ['--experimental-lemmas', '--proof', str(path)]]:
                cmd = [sys.executable, '-B', '-m', 'descent', 'candidate', 'x^2>=0',
                       '--experience', str(path), '--discover', *extra]
                checked = subprocess.run(cmd, capture_output=True, text=True)
                self.assertEqual(checked.returncode, 2, checked.stdout+checked.stderr)
                self.assertNotIn('Traceback', checked.stderr)
                self.assertEqual(path.read_text(), data)

    def test_load_untrusted_parameters_without_trusting_the_statement(self):
        with tempfile.TemporaryDirectory() as tmp:
            raw = Path(tmp)/'hints.json'
            raw.write_text(json.dumps(Experience(integer=((0, -3, 1),)).export()))
            model = Experience.load(raw)
            # 反例点 1 使整条不等式为假。不能靠载入参数得到证明。
            result = qsearch.prove('forall x,y. x^2-3*x+y^2>=0', domain='integer',
                                   discovery=True, lemma_discovery=True, experience=model)
            self.assertNotEqual(result['status'], 'proved')

    def test_practice_history_survives_another_round(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)/'second'
            first = [sample('x^2>=3*x')]
            qpractice.practice([], folder, history=first)
            with (folder/'records.jsonl').open() as fp:
                replayed = fit(map(json.loads, fp))[0]
            self.assertEqual(replayed, fit(first)[0])
            self.assertEqual(Experience.load(folder/'experience.json'), replayed)

    def test_practice_does_not_accept_failed_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp)/'out'
            with patch('lean_replay.check.check', return_value={'status':'rejected'}), \
                    self.assertRaises(RuntimeError):
                qpractice.practice([sample('x^2>=0')], dest)
            self.assertEqual((dest/'records.jsonl').read_text(), '')
            self.assertFalse((dest/'experience.json').exists())


@unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
class OnlineTests(unittest.TestCase):
    def test_next_problem_uses_only_past_verified_records(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'out'
            items = [sample('s^4>=s'), sample('t^6>=t'), sample('x^4+y^6>=x+y')]
            inp = Path(tmp)/'goals'
            inp.write_text(''.join(json.dumps(x)+'\n' for x in items))
            subprocess.run([sys.executable, '-B', '-m', 'descent.qpractice', str(inp),
                            '--out', str(out)], check=True, capture_output=True)
            self.assertEqual(Experience.load(out/'000001/before.json'), Experience())
            self.assertNotIn((0,-1,0,0,0,0,1), Experience.load(out/'000002/before.json').integer)
            last = out/'000003'
            self.assertEqual(json.loads((last/'audit.json').read_text())['verdict'], 'PROVED')
            result = json.loads((last/'search.json').read_text())
            self.assertEqual(result['stats']['lemma_discovery']['experience']['cuts'], 2)
            with (out/'records.jsonl').open() as fp:
                self.assertEqual(fit(map(json.loads, fp))[0], Experience.load(out/'experience.json'))
            # 独立重放进程不提供经验文件。
            cert = Path(tmp)/'proof.json'
            cert.write_text(json.dumps(result['certificate']))
            proc = subprocess.run([sys.executable, '-B', '-m', 'descent', 'verify',
                                   items[-1]['goal'], str(cert), '--domain', 'integer',
                                   '--discover'], capture_output=True, text=True)
            self.assertEqual(proc.returncode, 0, proc.stdout+proc.stderr)
            self.assertTrue(proc.stdout.startswith('PROVED'))
