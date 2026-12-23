"""构造递降的原题绑定、拒绝路径和 Lean 编译。"""
from copy import deepcopy
import shutil
import unittest
from unittest.mock import patch

from benchmarks.diophantine_benchmark import PROBLEMS
from descent.gdcheck import CONSTRUCTIVE_RULES, GENERIC_RULES
from descent.qsearch import prove
from descent.unified import prove_unified
from .check import check


def query(goal, *, discovery=False, rules=CONSTRUCTIVE_RULES):
    args = dict(goal=goal, given='', domain='positive')
    if discovery:
        result = prove(**args, discovery=True, descent_rules=rules)
    else:
        result = prove_unified(**args, descent_rules=rules)
    return dict(args, certificate=deepcopy(result['certificate']))


class DescentTests(unittest.TestCase):
    def test_reject_bad_tree_before_compilation(self):
        original = query(PROBLEMS[3]['goal'])
        for fault in ('map', 'mirror', 'chain', 'roots'):
            with self.subTest(fault=fault), patch('lean_replay.check.run_lean') as lean:
                request = deepcopy(original)
                cert = request['certificate']['proof']['cert']
                split = cert['tree']['branches']
                cases = split['=1']['branches']
                if fault == 'map':
                    cert['map'].clear()
                elif fault == 'mirror':
                    cases['01']['mirror'] = '11'
                elif fault == 'chain':
                    split['>1']['branches']['next']['action'][2].clear()
                else:
                    cases['10']['action'][2]['coprime_pairs'].clear()
                self.assertEqual(check(request)['status'], 'rejected')
                lean.assert_not_called()

    def test_reject_preset_and_mixed_rules(self):
        for discovery in (False, True):
            request = query(PROBLEMS[3]['goal'], discovery=discovery, rules=GENERIC_RULES)
            self.assertEqual(check(request)['status'], 'rejected')
        request = query(PROBLEMS[3]['goal'], discovery=True)
        node = request['certificate']['proof']['tree']
        node['rules'].append('PY')
        node['certificate']['rules'].append('PY')
        self.assertEqual(check(request)['status'], 'rejected')

    def test_quantifier_and_scope_bound(self):
        request = query('not exists u,v,w: u^4+v^4=w^2', discovery=True)
        request['certificate']['proof']['tree']['positive'].pop()
        self.assertEqual(check(request)['status'], 'rejected')

    @unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
    def test_both_entry_points(self):
        for goal, discovery in [(PROBLEMS[3]['goal'], False),
                                ('not exists u,v,w: u^4+v^4=w^2', True)]:
            with self.subTest(goal=goal):
                result = check(query(goal, discovery=discovery))
                self.assertEqual(result.get('verdict'), 'PROVED', result)

    @unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
    def test_lean_requires_the_original_equation(self):
        request = query(PROBLEMS[3]['goal'])
        # 改成有正整数解 (1,1,1) 的命题。即使绕过预检，原式也推不出候选方程。
        request['goal'] = request['certificate']['goal'] = 'x^4+y^4!=2*z^4'
        with patch('descent.proofcheck.verify', return_value=True):
            result = check(request)
        self.assertEqual((result['status'], result.get('stage')), ('rejected', 'lean'), result)
