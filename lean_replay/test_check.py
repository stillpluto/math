"""从真实搜索结果验收 Lean 入口，独立变异原题、步骤和工具链。"""
import json
import shutil
import subprocess
import sys
import unittest
from unittest.mock import patch

from descent.ntkernel import prove_fact
from descent.unified import prove_unified
from tests.ntdata import CASES
from tests.ntdata2 import ALLOC_CASES
from .check import check


def request(goal='6|n^3-n', given='', domain='integer'):
    query = dict(goal=goal, given=given, domain=domain)
    result = prove_unified(**query, time_budget=2)
    return dict(query, certificate=result['certificate'])


def nt_request(name='congruent_linear'):
    case = next(c for c in CASES + ALLOC_CASES if c['name'] == name)
    query = {k: case[k] for k in ('target', 'givens', 'domains')}
    result = prove_fact(**query, time_budget=2, mode='C')
    return json.loads(json.dumps(dict(query, certificate=result['certificate'])))


class CheckTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
    def test_real_candidates_compile(self):
        for query in [request(), request('x^2+y^2>=50', 'x+y=10', 'real'),
                      request('a^2+2*a*b+b^2=1', 'a+b=1'),
                      nt_request(), nt_request('congruent_add'),
                      nt_request('combo_congruent_weaken_divides'),
                      nt_request('contradiction_congruent_case')]:
            with self.subTest(query=query):
                outcome = check(query)
                self.assertEqual(outcome['status'], 'verified', outcome)

    def test_binding_and_missing_branch(self):
        query = request()
        for change in [dict(goal='3|n^3-n'), dict(domain='natural'), dict(given='n=0')]:
            self.assertEqual(check(dict(query, **change))['status'], 'rejected')
        query['certificate']['proof']['cases'].pop()
        self.assertEqual(check(query)['status'], 'rejected')

    def test_nt_mutations(self):
        for change in (dict(premises=[1]), dict(premises=[False]),
                       dict(fact=dict(nt_request()['target'], residue=0))):
            query = nt_request()
            query['certificate']['steps'][0].update(change)
            self.assertEqual(check(query)['status'], 'rejected')
        query = nt_request()
        query['certificate']['steps'][0]['aux']['variables'] = ['y']
        self.assertEqual(check(query)['status'], 'rejected')
        query = nt_request()
        query['target']['residue'] = True
        self.assertEqual(check(query)['status'], 'rejected')

    def test_separate_failure_modes(self):
        query = request()
        with patch('subprocess.run', side_effect=FileNotFoundError()):
            self.assertEqual(check(query)['status'], 'environment_error')
        with patch('subprocess.run', side_effect=subprocess.TimeoutExpired('lean', 1)):
            self.assertEqual(check(query)['status'], 'timeout')
        with patch('subprocess.run', return_value=subprocess.CompletedProcess(
                'lean', 0, "checked_candidate : True\n'checked_candidate' depends on axioms: [sorryAx]", '')):
            self.assertEqual(check(query)['stage'], 'audit')
        query = request('forall x. x=x', '', 'real')
        with patch('subprocess.run', side_effect=FileNotFoundError()):
            self.assertEqual(check(query)['status'], 'environment_error')

    @unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
    def test_counterexample_requires_domain_and_premises(self):
        for query, changes in [(request('x^2>=4', '', 'natural'), {'x': '-1'}),
                               (request('x^2>=y^2', 'x>=y', 'real'), {'x': '0', 'y': '1'})]:
            self.assertEqual(check(query).get('verdict'), 'DISPROVED')
            query['certificate']['proof']['values'].update(changes)
            self.assertEqual(check(query).get('stage'), 'lean')

    def test_text_replay_loads_no_search_or_python_kernel(self):
        program = """
import sys
from lean_replay.check import translate
cert = dict(goal='x=x', domain='real', given=[], proof={'rule': 'identity'})
translate(dict(goal='x=x', domain='real', given='', certificate=cert))
assert not any(m.startswith('descent.') for m in sys.modules)
"""
        subprocess.run([sys.executable, '-c', program], check=True)
