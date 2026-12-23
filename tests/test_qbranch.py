"""qbranch 轻量分类提议测试（自拟小题，不依赖外部路径或临时内核）。

单元层回调多为测试内桩 oracle（只 pin 门控/计数/形状）；端到端
层用真实 ``qsearch.prove(discovery=True)`` 构造并以
``qcheck.verify(..., qrep=False)`` 复验，不以桩成功冒充证明。
"""
import copy
import json
import os
import subprocess
import sys
import time
import unittest
from fractions import Fraction
from pathlib import Path

from descent import qbranch, qcheck, qsearch
from descent.qformula import Exists, atom, parse_formula, parse_given, poly_to_json
from descent.statement import add, mono, scale

FUTURE = lambda: time.monotonic() + 30.0


def _diff(a, b):
    return {a: Fraction(1), b: Fraction(-1)}


def _sign_oracle(diff, pos_w, neg_w, calls):
    """分支原子相对 diff 的符号决定哪个见证可闭合（桩）。"""
    def oracle(egamma, w):
        calls.append((tuple(egamma), dict(w)))
        branch = egamma[-1]
        m = next((k for k in diff if k in branch.p), None)
        if m is None or branch.p.get(m, Fraction(0)) == 0:
            return None
        ratio = branch.p[m] / diff[m]
        if ratio > 0 and w == pos_w:
            return {'rule': 'exists_intro', 'proof': {'rule': 'stub_pos'}}
        if ratio < 0 and w == neg_w:
            if branch.op == '=':
                return {'rule': 'exists_intro', 'proof': {'rule': 'stub_zero'}}
            return {'rule': 'exists_intro', 'proof': {'rule': 'stub_neg'}}
        return None
    return oracle


class LocalWitnessTests(unittest.TestCase):
    def test_bounds_order_and_contents(self):
        goal = parse_formula('exists y. y>a and y<b and 2*y=c')
        out = qbranch.local_witnesses((), ('a', 'b', 'c'), goal, 'real',
                                      deadline=FUTURE())
        self.assertLessEqual(len(out), qbranch.MAX_LOCAL_WITNESSES)
        self.assertEqual(out[0], {'c': Fraction(1, 2)})
        self.assertIn({'a': Fraction(1, 2), 'b': Fraction(1, 2)}, out)
        self.assertIn(mono('a'), out)
        self.assertIn(mono('b'), out)
        self.assertIn({'': Fraction(1), 'a': Fraction(1)}, out)
        self.assertIn({'': Fraction(-1), 'b': Fraction(1)}, out)
        self.assertEqual(len(out), len({tuple(sorted(w.items())) for w in out}))
        for w in out:
            self.assertTrue(set(w) <= {'', 'a', 'b', 'c'})
            self.assertNotIn('y', ''.join(w))

    def test_interior_and_imp_not_leaked(self):
        goal = parse_formula('exists y. (y>a and exists z. z>b) and y<b')
        out = qbranch.local_witnesses((), ('a', 'b'), goal, 'real',
                                      deadline=FUTURE())
        self.assertTrue(out)
        for w in out:
            self.assertNotIn('z', ''.join(w))
        goal2 = parse_formula('exists y. y>a -> y<b')
        self.assertEqual(qbranch.local_witnesses(
            (), ('a', 'b'), goal2, 'real', deadline=FUTURE()), [])

    def test_no_domain_probe_and_guards(self):
        goal = parse_formula('exists y. y>a and y<b')
        real = qbranch.local_witnesses((), ('a', 'b'), goal, 'real',
                                       deadline=FUTURE())
        nat = qbranch.local_witnesses((), ('a', 'b'), goal, 'natural',
                                      deadline=FUTURE())
        self.assertEqual(real, nat)
        self.assertEqual(qbranch.local_witnesses(
            (), ('a', 'b'), goal, 'real',
            deadline=time.monotonic() - 1), [])
        self.assertEqual(qbranch.local_witnesses(
            (), ('a', 'b'), parse_formula('y>a'), 'real',
            deadline=FUTURE()), [])
        self.assertEqual(qbranch.local_witnesses(
            (), ('a', 'b'), goal, 'bogus', deadline=FUTURE()), [])

    def test_scaled_bounds_same_set(self):
        g1 = parse_formula('exists y. y>a and y<b and 2*y=c')
        g2 = parse_formula('exists y. 2*y>2*a and -2*y+2*b>0 and 4*y=2*c')
        s1 = {tuple(sorted(w.items())) for w in qbranch.local_witnesses(
            (), ('a', 'b', 'c'), g1, 'real', deadline=FUTURE())}
        s2 = {tuple(sorted(w.items())) for w in qbranch.local_witnesses(
            (), ('a', 'b', 'c'), g2, 'real', deadline=FUTURE())}
        self.assertEqual(s1, s2)

    def test_bounded_many_bounds(self):
        atoms = ' and '.join([f'y>{v}' for v in 'abcdefgh']
                             + [f'y<{v}' for v in 'hgfedcba'])
        goal = parse_formula(f'exists y. {atoms}')
        out = qbranch.local_witnesses((), tuple('abcdefgh'), goal, 'real',
                                      deadline=FUTURE())
        self.assertLessEqual(len(out), qbranch.MAX_LOCAL_WITNESSES)


class ProveCasesDichotomyTests(unittest.TestCase):
    def _run(self, goal_text, params, tried, diff, pos_w, neg_w, gamma=()):
        goal = parse_formula(goal_text)
        calls, events = [], []
        oracle = _sign_oracle(diff, pos_w, neg_w, calls)

        def tick():
            events.append('tick')

        def wrapped(eg, w):
            events.append('call')
            return oracle(eg, w)

        node, info = qbranch.prove_cases(
            tuple(gamma), params, goal, 'real', tried,
            deadline=FUTURE(), tick=tick, try_witness=wrapped)
        return node, info, calls, events

    def test_dichotomy_complementary(self):
        node, info, calls, events = self._run(
            'exists y. y>=a and y>=b', ('a', 'b'), [mono('a'), mono('b')],
            _diff('a', 'b'), mono('a'), mono('b'))
        self.assertIsNotNone(node, info)
        self.assertEqual(node['rule'], 'or_elim')
        self.assertEqual(node['premise'], {'rule': 'order_cover'})
        self.assertEqual(set(node), {'rule', 'formula', 'premise',
                                     'left', 'right'})
        self.assertEqual(info['reason'], 'ok')
        self.assertEqual(info['checked'], 2)
        self.assertEqual(info['used']['condition'],
                         poly_to_json(_diff('a', 'b')))
        self.assertEqual(info['used']['witnesses']['ge'],
                         poly_to_json(mono('a')))
        self.assertEqual(info['used']['witnesses']['lt'],
                         poly_to_json(mono('b')))
        json.dumps(info)
        # 每支回调前必有 tick；扩展上下文恰为 gamma + 分支原子。
        for i, e in enumerate(events):
            if e == 'call':
                self.assertEqual(events[i - 1], 'tick')
        self.assertEqual(calls[0][0], (atom(_diff('a', 'b'), '>='),))
        self.assertEqual(calls[1][0],
                         (atom(scale(_diff('a', 'b'), -1), '>'),))

    def test_rename_and_negative_scaling(self):
        variants = [
            ('exists y. y>=v and y>=u', ('u', 'v'),
             [mono('v'), mono('u')], _diff('u', 'v'), mono('u'), mono('v')),
            ('exists y. -2*y+2*a<=0 and -2*y+2*b<=0', ('a', 'b'),
             [mono('a'), mono('b')], _diff('a', 'b'),
             mono('a'), mono('b')),
            ('exists y. y<=a and y<=b', ('a', 'b'),
             [mono('a'), mono('b')], _diff('a', 'b'),
             mono('b'), mono('a')),
        ]
        for goal_text, params, tried, diff, pos_w, neg_w in variants:
            with self.subTest(goal=goal_text):
                node, info, calls, _e = self._run(
                    goal_text, params, tried, diff, pos_w, neg_w)
                self.assertIsNotNone(node, info)
                self.assertEqual(info['used']['condition'],
                                 poly_to_json(diff))
                self.assertEqual(
                    [c[1] for c in calls][:2],
                    [pos_w, neg_w] if pos_w != tried[1] or neg_w != tried[0]
                    else [pos_w, neg_w])

    def test_branch_failure_falls_back(self):
        goal = parse_formula('exists y. y>=a and y>=b')
        calls = []

        def never(eg, w):
            calls.append(w)
            return None

        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
            deadline=FUTURE(), tick=lambda: None, try_witness=never)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'branch_not_closed')
        self.assertIsNone(info['used'])
        self.assertLessEqual(info['checked'],
                             qbranch.MAX_BRANCH_CALLBACKS)
        self.assertEqual(len(info['attempted']), 1)
        json.dumps(info)

    def test_invalid_callback_returns_fall_back(self):
        goal = parse_formula('exists y. y>=a and y>=b')
        for bad in ({'no_rule': 1}, 'proof', {'rule': ''}, 42):
            with self.subTest(bad=repr(bad)):
                node, info = qbranch.prove_cases(
                    (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
                    deadline=FUTURE(), tick=lambda: None,
                    try_witness=lambda eg, w, b=bad: b)
                self.assertIsNone(node)
                self.assertEqual(info['reason'], 'branch_not_closed')

    def test_trichotomy_with_contradictory_zero(self):
        gamma = tuple(parse_given('a!=0'))
        goal = parse_formula('exists y. y>0 and y*y=a*a')
        calls = []

        def oracle(eg, w):
            calls.append((tuple(eg), dict(w)))
            if any(g == atom(mono('a'), '=') for g in eg):
                return {'rule': 'false_elim', 'proof': {'rule': 'stub_clash'}}
            if eg[-1] == atom(mono('a'), '>') and w == mono('a'):
                return {'rule': 'exists_intro', 'proof': {'rule': 'stub_pos'}}
            if eg[-1] == atom(scale(mono('a'), -1), '>') \
                    and w == scale(mono('a'), -1):
                return {'rule': 'exists_intro', 'proof': {'rule': 'stub_neg'}}
            return None

        node, info = qbranch.prove_cases(
            gamma, ('a',), goal, 'real', [mono('a'), scale(mono('a'), -1)],
            deadline=FUTURE(), tick=lambda: None, try_witness=oracle)
        self.assertIsNotNone(node, info)
        self.assertEqual(info['used']['mode'], 'trichotomy')
        self.assertEqual(node['premise'], {'rule': 'order_cover'})
        self.assertEqual(node['left']['rule'], 'or_elim')
        self.assertEqual(node['left']['premise'],
                         {'rule': 'assumption', 'index': len(gamma)})
        self.assertEqual(info['checked'], 3)
        inner = node['formula']['left']
        self.assertEqual(calls[0][0], gamma + (parse_formula(
            'a>0 or a=0'), atom(mono('a'), '>')))
        self.assertEqual(calls[2][0],
                         gamma + (atom(scale(mono('a'), -1), '>'),))
        self.assertEqual(inner['kind'], 'or')
        json.dumps(info)


class ProveCasesGateTests(unittest.TestCase):
    def _call(self, goal, params, tried, gamma=(), domain='real',
              callback=None):
        calls = []
        cb = callback or (lambda eg, w: calls.append(dict(w)) or None)
        node, info = qbranch.prove_cases(
            tuple(gamma), params, goal, domain, tried,
            deadline=FUTURE(), tick=lambda: None, try_witness=cb)
        return node, info, calls

    def test_no_evidence_controls(self):
        goal = parse_formula('exists y. y>=a and y>=b')
        node, info, calls = self._call(goal, ('a', 'b'), [])
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'no_evidence')
        self.assertEqual(calls, [])

        node, info, calls = self._call(goal, ('a', 'b'), [{}])
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'no_evidence')
        self.assertEqual(calls, [])

        node, info, calls = self._call(goal, ('a', 'b'), [mono('a')])
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'no_complementary')
        self.assertEqual(calls, [])

    def test_dirty_obligations_skipped(self):
        goal = parse_formula('exists y. y>=a and not(y>=b)')
        node, info, calls = self._call(goal, ('a', 'b'),
                                       [mono('a'), mono('b')])
        self.assertEqual(info['reason'], 'no_evidence')
        self.assertEqual(calls, [])

        goal2 = parse_formula('exists y. y>0')
        node, info, calls = self._call(goal2, (), [{}])
        self.assertEqual(info['reason'], 'no_evidence')
        self.assertEqual(calls, [])

    def test_trivial_witness_skips_classification(self):
        gamma = tuple(parse_given('x>=0'))
        goal = parse_formula('exists y. y>=0 and y*y=x*x')
        node, info, calls = self._call(
            goal, ('x',), [mono('x'), scale(mono('x'), -1)], gamma=gamma)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'trivial_witness')
        self.assertEqual(calls, [])

    def test_capture_and_domain_controls(self):
        goal = parse_formula('exists y. y>=a and y>=b')
        calls = []
        oracle = _sign_oracle(_diff('a', 'b'), mono('a'), mono('b'), calls)
        tried = [{'y': Fraction(1)}, {'z': Fraction(1)},
                 mono('a'), mono('b')]
        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', tried, deadline=FUTURE(),
            tick=lambda: None, try_witness=oracle)
        self.assertIsNotNone(node, info)
        used_ws = [c[1] for c in calls]
        self.assertTrue(all(set(w) <= {'a', 'b'} for w in used_ws))

        shadow = Exists('y', Exists('y', atom(
            {'a': Fraction(-1), 'y': Fraction(1)}, '>')))
        node, info, calls2 = self._call(shadow, ('a',), [mono('a')])
        self.assertIsNone(node)
        self.assertEqual(calls2, [])

        node, info, _c = self._call(
            parse_formula('exists y. y>=0 and y*y=x*x'), ('x',),
            [{'x': Fraction(1, 2)}, {'x': Fraction(-1, 2)}],
            domain='integer')
        self.assertEqual(info['reason'], 'no_evidence')

        node, info, _c = self._call(
            parse_formula('exists y. y>=0'), (), [{}], domain='positive')
        self.assertEqual(info['reason'], 'no_evidence')

    def test_bad_inputs(self):
        goal = parse_formula('exists y. y>=a')
        node, info = qbranch.prove_cases(
            (), ('a',), goal, 'bogus', [mono('a')], deadline=FUTURE(),
            tick=lambda: None, try_witness=lambda eg, w: {'rule': 'x'})
        self.assertEqual((node, info['reason']), (None, 'bad_domain'))

        node, info = qbranch.prove_cases(
            (), ('a',), parse_formula('y>=a'), 'real', [mono('a')],
            deadline=FUTURE(), tick=lambda: None,
            try_witness=lambda eg, w: {'rule': 'x'})
        self.assertEqual((node, info['reason']), (None, 'not_exists'))

        node, info = qbranch.prove_cases(
            (), ('a',), goal, 'real', [mono('a')], deadline=FUTURE(),
            tick=lambda: None, try_witness=None)
        self.assertEqual((node, info['reason']), (None, 'bad_callback'))
        json.dumps(info)

    def test_only_tried_and_copies_and_caps(self):
        goal = parse_formula('exists y. y>=a and y>=b')
        tried = [mono('a'), mono('b'), {'a': Fraction(1), 'b': Fraction(1)},
                 {'a': Fraction(2)}, {'b': Fraction(2)},
                 {'a': Fraction(1), '': Fraction(1)}]
        seen = []

        def mutating(eg, w):
            seen.append(dict(w))
            w['z'] = Fraction(99)  # 调用方修改副本不得污染原 tried
            return None

        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', tried, deadline=FUTURE(),
            tick=lambda: None, try_witness=mutating)
        self.assertIsNone(node)
        self.assertLessEqual(info['checked'],
                             qbranch.MAX_BRANCH_CALLBACKS)
        self.assertLessEqual(len(seen), qbranch.MAX_BRANCH_CALLBACKS)
        tried_keys = {tuple(sorted(w.items())) for w in tried}
        for w in seen:
            self.assertIn(tuple(sorted(w.items())), tried_keys)
        self.assertEqual(tried[0], mono('a'))


class ProveCasesBudgetTests(unittest.TestCase):
    def test_past_deadline_no_callback(self):
        goal = parse_formula('exists y. y>=a and y>=b')
        calls = []
        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
            deadline=time.monotonic() - 1, tick=lambda: None,
            try_witness=lambda eg, w: calls.append(w) or {'rule': 'x'})
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'deadline')
        self.assertEqual(info['checked'], 0)
        self.assertEqual(calls, [])

    def test_tick_exception_propagates(self):
        goal = parse_formula('exists y. y>=a and y>=b')
        state = {'n': 0}

        def tick():
            state['n'] += 1
            if state['n'] >= 3:
                raise RuntimeError('budget_tick')

        with self.assertRaisesRegex(RuntimeError, 'budget_tick'):
            qbranch.prove_cases(
                (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
                deadline=FUTURE(), tick=tick,
                try_witness=lambda eg, w: {'rule': 'x'})

    def test_callback_exception_propagates(self):
        goal = parse_formula('exists y. y>=a and y>=b')

        def boom(eg, w):
            raise RuntimeError('budget_callback')

        with self.assertRaisesRegex(RuntimeError, 'budget_callback'):
            qbranch.prove_cases(
                (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
                deadline=FUTURE(), tick=lambda: None, try_witness=boom)

    def test_expiry_during_callbacks_returns_deadline(self):
        goal = parse_formula('exists y. y>=a and y>=b')

        def slow(eg, w):
            time.sleep(0.03)
            return None

        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
            deadline=time.monotonic() + 0.02, tick=lambda: None,
            try_witness=slow)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'deadline')


class ConstantObligationTests(unittest.TestCase):
    def test_constant_true_never_pollutes(self):
        variants = [
            'exists y. y>=a and y>=b and y+1>y',
            'exists y. y>=a and y>=b and y>=y',
            'exists y. y>=a and y>=b and y+2>=y',
            'exists y. y>=a and y>=b and 1>0',
        ]
        for text in variants:
            with self.subTest(goal=text):
                calls = []
                oracle = _sign_oracle(_diff('a', 'b'), mono('a'), mono('b'),
                                      calls)
                node, info = qbranch.prove_cases(
                    (), ('a', 'b'), parse_formula(text), 'real',
                    [mono('a'), mono('b')], deadline=FUTURE(),
                    tick=lambda: None, try_witness=oracle)
                self.assertIsNotNone(node, info)
                self.assertEqual(info['proposed'],
                                 [poly_to_json(_diff('a', 'b'))])
                self.assertEqual(info['checked'], 2)

    def test_strict_constant_true_not_a_candidate(self):
        calls = []
        oracle = _sign_oracle(_diff('a', 'b'), mono('a'), mono('b'), calls)
        tried = [{'a': Fraction(1), '': Fraction(1)},
                 {'b': Fraction(1), '': Fraction(1)}]
        node, info = qbranch.prove_cases(
            (), ('a', 'b'),
            parse_formula('exists y. y>a and y>b and y+1>y'), 'real', tried,
            deadline=FUTURE(), tick=lambda: None, try_witness=oracle)
        self.assertIsNone(node)
        self.assertNotIn(poly_to_json({'': Fraction(1)}), info['proposed'])
        self.assertEqual(info['checked'], 0)
        self.assertEqual(calls, [])

    def test_constant_true_trivial_and_false_dirty(self):
        calls = []
        node, info = qbranch.prove_cases(
            (), ('a',), parse_formula('exists y. y>=a and y+1>y'), 'real',
            [mono('a')], deadline=FUTURE(), tick=lambda: None,
            try_witness=lambda eg, w: calls.append(w) or {'rule': 'x'})
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'trivial_witness')
        self.assertEqual(calls, [])

        for text in ('exists y. y>=a and y>=b and y+1<y',
                     'exists y. y>=a and 0=1'):
            with self.subTest(goal=text):
                params = ('a', 'b') if 'b' in text else ('a',)
                tried = [mono('a'), mono('b')] if 'b' in text else [mono('a')]
                node, info = qbranch.prove_cases(
                    (), params, parse_formula(text), 'real', tried,
                    deadline=FUTURE(), tick=lambda: None,
                    try_witness=lambda eg, w: {'rule': 'x'})
                self.assertIsNone(node)
                self.assertEqual(info['reason'], 'no_evidence')

    def test_constant_domain_witness_dirty(self):
        calls = []
        oracle = _sign_oracle(_diff('a', 'b'), mono('a'), mono('b'), calls)
        node, info = qbranch.prove_cases(
            (), ('a', 'b'), parse_formula('exists y. y>=a and y>=b'),
            'natural', [{'' : Fraction(-1)}, mono('a'), mono('b')],
            deadline=FUTURE(), tick=lambda: None, try_witness=oracle)
        self.assertIsNotNone(node, info)
        self.assertTrue(all(w in (mono('a'), mono('b')) for _e, w in calls))


class GammaJunkTests(unittest.TestCase):
    def _junk(self, extra):
        chars = ([c for c in 'cdefghijklmnopqrstuvwxyz' if c != 'y']
                 + list('ABCDEFGHIJ'))[:32]
        junk = tuple(atom(add(mono(chars[i]), mono(chars[i + 1]), -1), '=')
                     for i in range(0, 32, 2))
        return junk + tuple(extra), ('a', 'b') + tuple(chars)

    def test_seventeenth_premise_trivial_found(self):
        gamma, params = self._junk(
            [atom(add(mono('a'), mono('b'), -1), '>=')])
        calls = []
        node, info = qbranch.prove_cases(
            gamma, params, parse_formula('exists y. y>=a and y>=b'), 'real',
            [mono('a'), mono('b')], deadline=FUTURE(), tick=lambda: None,
            try_witness=lambda eg, w: calls.append(w) or {'rule': 'x'})
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'trivial_witness')
        self.assertEqual(calls, [])

    def test_trichotomy_survives_junk_equalities(self):
        gamma, params = self._junk([atom(mono('a'), '!=')])

        def oracle(eg, w):
            br = eg[-1]
            if br == atom(mono('a'), '='):
                return {'rule': 'false_elim', 'proof': {'rule': 'stub_clash'}}
            if br == atom(mono('a'), '>') and w == mono('a'):
                return {'rule': 'exists_intro', 'proof': {'rule': 'stub_pos'}}
            if br == atom(scale(mono('a'), -1), '>') \
                    and w == scale(mono('a'), -1):
                return {'rule': 'exists_intro', 'proof': {'rule': 'stub_neg'}}
            return None

        node, info = qbranch.prove_cases(
            gamma, params, parse_formula('exists y. y>0 and y*y=a*a'),
            'real', [mono('a'), scale(mono('a'), -1)], deadline=FUTURE(),
            tick=lambda: None, try_witness=oracle)
        self.assertIsNotNone(node, info)
        self.assertEqual(info['used']['mode'], 'trichotomy')
        self.assertLessEqual(info['checks'], qbranch.MAX_ENTAIL_CHECKS)

    def test_checks_never_exceed_cap(self):
        gamma, params = self._junk([])
        node, info = qbranch.prove_cases(
            gamma, params, parse_formula('exists y. y>=a and y>=b'), 'real',
            [mono('a'), mono('b')], deadline=FUTURE(), tick=lambda: None,
            try_witness=lambda eg, w: None)
        self.assertIsNone(node)
        self.assertLessEqual(info['checks'], qbranch.MAX_ENTAIL_CHECKS)
        self.assertLessEqual(info['checked'],
                             qbranch.MAX_BRANCH_CALLBACKS)

    def test_scaled_duplicate_equalities_collapsed(self):
        # 69 条正比例重复等式不得按条数挤掉后置的 a>=b。
        gamma = tuple(
            atom(scale(add(mono('c'), mono('d'), -1), k), '=')
            for k in range(1, 70)) + (
            atom(add(mono('a'), mono('b'), -1), '>='),)
        forms, eqs, _atoms = qbranch._gamma_context(gamma)
        self.assertEqual(len(forms), 3)
        self.assertEqual(len(eqs), 1)
        calls = []
        node, info = qbranch.prove_cases(
            gamma, ('a', 'b', 'c', 'd'),
            parse_formula('exists y. y>=a and y>=b'), 'real',
            [mono('a'), mono('b')], deadline=FUTURE(), tick=lambda: None,
            try_witness=lambda eg, w: calls.append(w) or {'rule': 'x'})
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'trivial_witness')
        self.assertEqual(calls, [])


class LazyTriedTests(unittest.TestCase):
    def test_generator_not_exhausted(self):
        consumed = {'n': 0}

        def gen():
            for k in range(500):
                consumed['n'] += 1
                yield mono('a') if k % 2 == 0 else mono('b')

        node, info = qbranch.prove_cases(
            (), ('a', 'b'), parse_formula('exists y. y>=a and y>=b'),
            'real', gen(), deadline=FUTURE(), tick=lambda: None,
            try_witness=lambda eg, w: None)
        self.assertIsNone(node)
        self.assertEqual(consumed['n'], qbranch.MAX_TRIED_WITNESSES)
        self.assertLessEqual(info['checked'],
                             qbranch.MAX_BRANCH_CALLBACKS)


class FallbackSquareTests(unittest.TestCase):
    def test_square_obligation_fallback(self):
        variants = [
            ('exists y. y>=a and y>=b and (y-a)*(y-a)>=0', ('a', 'b'),
             [mono('a'), mono('b')], _diff('a', 'b'),
             mono('a'), mono('b')),
            ('exists y. y>=v and y>=u and (y-v)*(y-v)>=0', ('u', 'v'),
             [mono('v'), mono('u')], _diff('u', 'v'),
             mono('u'), mono('v')),
        ]
        for text, params, tried, diff, pos_w, neg_w in variants:
            with self.subTest(goal=text):
                calls = []
                oracle = _sign_oracle(diff, pos_w, neg_w, calls)
                node, info = qbranch.prove_cases(
                    (), params, parse_formula(text), 'real', tried,
                    deadline=FUTURE(), tick=lambda: None,
                    try_witness=oracle)
                self.assertIsNotNone(node, info)
                self.assertTrue(info['used'].get('fallback'))
                self.assertEqual(info['used']['mode'], 'dichotomy')
                self.assertEqual(info['checked'], 2)

    def test_negated_square_not_attempted(self):
        calls = []
        oracle = _sign_oracle(_diff('a', 'b'), mono('a'), mono('b'), calls)
        node, info = qbranch.prove_cases(
            (), ('a', 'b'),
            parse_formula('exists y. y>=a and y>=b and (y-a)*(y-a)<=0'),
            'real', [mono('a'), mono('b')], deadline=FUTURE(),
            tick=lambda: None, try_witness=oracle)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'no_complementary')
        self.assertEqual(info['checked'], 0)
        self.assertEqual(calls, [])

    def test_single_anchor_not_attempted(self):
        node, info = qbranch.prove_cases(
            (), ('a', 'b'),
            parse_formula('exists y. y>=a and y>=b and (y-a)*(y-a)>=0'),
            'real', [mono('a')], deadline=FUTURE(), tick=lambda: None,
            try_witness=lambda eg, w: {'rule': 'x'})
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'no_complementary')
        self.assertEqual(info['checked'], 0)

    def test_same_direction_witnesses_not_fallback(self):
        # 旧缺陷：同规范形义务曾被整条跳过方向核验，2a-b 与 a 同向
        # 也误触发回退并空耗回调；现须在补方向假设下核验后拒绝。
        calls = []
        oracle = _sign_oracle(_diff('a', 'b'), mono('a'), mono('b'), calls)
        tried = [mono('a'), {'a': Fraction(2), 'b': Fraction(-1)}]
        node, info = qbranch.prove_cases(
            (), ('a', 'b'),
            parse_formula('exists y. y>=a and y>=b and (y-a)*(y-a)>=0'),
            'real', tried, deadline=FUTURE(), tick=lambda: None,
            try_witness=oracle)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'no_complementary')
        self.assertEqual(info['checked'], 0)
        self.assertEqual(calls, [])

    def test_equality_conflict_not_fallback(self):
        # w=b 在负支留 b-a=0，与 -a+b>0 矛盾，须被方向核验拦截。
        calls = []
        oracle = _sign_oracle(_diff('a', 'b'), mono('a'), mono('b'), calls)
        node, info = qbranch.prove_cases(
            (), ('a', 'b'),
            parse_formula('exists y. y>=a and y>=b and y=a'),
            'real', [mono('a'), mono('b')], deadline=FUTURE(),
            tick=lambda: None, try_witness=oracle)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'no_complementary')
        self.assertEqual(info['checked'], 0)
        self.assertEqual(calls, [])

    def test_positive_multiple_square_fallback(self):
        calls = []
        oracle = _sign_oracle(_diff('a', 'b'), mono('a'), mono('b'), calls)
        node, info = qbranch.prove_cases(
            (), ('a', 'b'),
            parse_formula('exists y. y>=a and y>=b and 2*(y-a)*(y-a)>=0'),
            'real', [mono('a'), mono('b')], deadline=FUTURE(),
            tick=lambda: None, try_witness=oracle)
        self.assertIsNotNone(node, info)
        self.assertTrue(info['used'].get('fallback'))
        self.assertEqual(info['checked'], 2)

    def test_negative_multiple_square_not_attempted(self):
        calls = []
        oracle = _sign_oracle(_diff('a', 'b'), mono('a'), mono('b'), calls)
        node, info = qbranch.prove_cases(
            (), ('a', 'b'),
            parse_formula('exists y. y>=a and y>=b and -2*(y-a)*(y-a)>=0'),
            'real', [mono('a'), mono('b')], deadline=FUTURE(),
            tick=lambda: None, try_witness=oracle)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'no_complementary')
        self.assertEqual(info['checked'], 0)
        self.assertEqual(calls, [])


class ExploratoryRealTests(unittest.TestCase):
    """估计器未认出但真实分支搜索可闭合的自拟结构（端到端）。"""

    def _prove(self, goal, given='', discovery=True):
        return qsearch.prove(goal, given, 'real', 10.0,
                             discovery=discovery, qrep=False)

    def _assert_exploratory_proved(self, goal, given=''):
        off = self._prove(goal, given, discovery=False)
        self.assertNotEqual(off['status'], 'proved')
        r = self._prove(goal, given, discovery=True)
        self.assertEqual(r['status'], 'proved', r['stats'].get('reason'))
        self.assertIs(qcheck.verify(goal, r['certificate'], given=given,
                                    domain='real', qrep=False), True)
        disc = r['stats']['discovery']
        self.assertEqual(disc['status'], 'used_in_final')
        routes = [e.get('used', {}).get('route')
                  if isinstance(e.get('used'), dict) else None
                  for e in disc['final_used']]
        self.assertIn('exploratory', routes)
        self.assertLessEqual(disc['branch_callbacks'], 12)
        return r

    def test_strict_square_and_square_linear(self):
        self._assert_exploratory_proved(
            'exists y. y>=a and y>=b and (y-a)*(y-a)+1>0')
        self._assert_exploratory_proved(
            'exists y. y>=a and y>=b and (y-a)*(y-a)+(y-a)>=0')

    def test_renamed_and_scaled(self):
        self._assert_exploratory_proved(
            'exists y. y>=v and y>=u and (y-v)*(y-v)+1>0')
        self._assert_exploratory_proved(
            'exists y. 2*y>=2*a and 2*y>=2*b and 2*((y-a)*(y-a)+1)>0')

    def test_false_and_misjudged_not_proved(self):
        r = self._prove('exists y. y>=a and y<a', 'a>=0')
        self.assertNotEqual(r['status'], 'proved')
        self.assertEqual(r['stats']['discovery']['final_used'], [])
        # 乘积形超出原生分支搜索：探索尝试真实发生但有界失败，
        # 估计器的未知不得冒充成功。
        r = self._prove('exists y. y>=a and y>=b and (y-a)*(y+b)>=0',
                        'a>=0\nb>=0')
        self.assertNotEqual(r['status'], 'proved')
        self.assertEqual(r['stats']['discovery']['final_used'], [])
        self.assertGreaterEqual(
            r['stats']['discovery']['branch_callbacks'], 1)
        self.assertLessEqual(r['stats']['discovery']['branch_callbacks'], 12)

    def test_tampered_exploratory_certificate_rejected(self):
        goal = 'exists y. y>=a and y>=b and (y-a)*(y-a)+1>0'
        r = self._assert_exploratory_proved(goal)

        def find_cover(node):
            if isinstance(node, dict):
                if node.get('rule') == 'or_elim' \
                        and isinstance(node.get('premise'), dict) \
                        and node['premise'].get('rule') == 'order_cover':
                    return node
                for v in node.values():
                    hit = find_cover(v)
                    if hit is not None:
                        return hit
            elif isinstance(node, list):
                for v in node:
                    hit = find_cover(v)
                    if hit is not None:
                        return hit
            return None

        bad = copy.deepcopy(r['certificate'])
        cover = find_cover(bad)
        self.assertIsNotNone(cover)
        cover['premise'] = {'rule': 'order_cover', 'poly': {}}
        with self.assertRaises(ValueError):
            qcheck.verify(goal, bad, domain='real', qrep=False)
        bad2 = copy.deepcopy(r['certificate'])
        find_cover(bad2)['formula']['left']['op'] = '>'
        with self.assertRaises(ValueError):
            qcheck.verify(goal, bad2, domain='real', qrep=False)

    def test_exploratory_unit_route_and_counts(self):
        goal = parse_formula(
            'exists y. y>=a and y>=b and (y-a)*(y-a)+1>0')
        calls = []
        oracle = _sign_oracle(_diff('a', 'b'), mono('a'), mono('b'), calls)
        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
            deadline=FUTURE(), tick=lambda: None, try_witness=oracle)
        self.assertIsNotNone(node, info)
        self.assertEqual(info['used']['route'], 'exploratory')
        self.assertTrue(info['used']['exploratory'])
        self.assertEqual(info['checked'], 2)

        per_branch = {}
        seen = []

        def never(eg, w):
            per_branch[eg[-1].op] = per_branch.get(eg[-1].op, 0) + 1
            seen.append(dict(w))
            return None

        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
            deadline=FUTURE(), tick=lambda: None, try_witness=never)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'branch_not_closed')
        self.assertLessEqual(info['checked'],
                             qbranch.MAX_BRANCH_CALLBACKS)
        self.assertTrue(all(n <= qbranch.MAX_PER_BRANCH_CALLBACKS
                            for n in per_branch.values()))
        json.dumps(info)

    def test_fully_entailed_witnesses_outrank_partial_ones(self):
        # 回归：按已蕴含条数排序时，公开之外的扰动见证（部分蕴含、
        # 条数更高）会占满每支回调席位，挤掉全体义务已由分支蕴含
        # 的 a/b。全体已蕴含者须优先，其余顺序不变。
        goal = parse_formula(
            'exists y. y>=a and y>=b and (y-a)*(y-b)<=0')
        calls = []
        oracle = _sign_oracle(_diff('a', 'b'), mono('a'), mono('b'), calls)
        tried = [mono('a'), mono('b')] + [
            {'a': Fraction(1 + i), 'b': Fraction(-i)} for i in (1, 2, 3)]
        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', tried,
            deadline=FUTURE(), tick=lambda: None, try_witness=oracle)
        self.assertIsNotNone(node, info)
        self.assertEqual(info['checked'], 2)
        self.assertEqual([w for _g, w in calls], [mono('a'), mono('b')])

    def test_exploratory_tick_propagates(self):
        goal = parse_formula(
            'exists y. y>=a and y>=b and (y-a)*(y-a)+1>0')
        state = {'boom': False}

        def tick():
            if state['boom']:
                raise RuntimeError('budget_exploratory')

        def cb(eg, w):
            state['boom'] = True
            return None

        with self.assertRaisesRegex(RuntimeError, 'budget_exploratory'):
            qbranch.prove_cases(
                (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
                deadline=FUTURE(), tick=tick, try_witness=cb)


class AuditRegressionTests(unittest.TestCase):
    def test_hashseed_attempted_order_deterministic(self):
        script = (
            "import json,time\n"
            "from fractions import Fraction\n"
            "from descent import qbranch\n"
            "from descent.qformula import parse_formula\n"
            "g=parse_formula('exists y. (1-2*y)*x>=0 and (1-2*y)*z>=0')\n"
            "n,i=qbranch.prove_cases((),('x','z'),g,'real',"
            "[{},{'':Fraction(1)}],deadline=time.monotonic()+30,"
            "tick=lambda:None,try_witness=lambda e,w:None)\n"
            "print(json.dumps({'attempted':i['attempted'],"
            "'reason':i['reason'],'checked':i['checked']},sort_keys=True))\n"
        )
        root = str(Path(__file__).resolve().parents[1])
        outputs = []
        for seed in ('1', '4', '0', '42'):
            env = dict(os.environ, PYTHONHASHSEED=seed)
            cp = subprocess.run([sys.executable, '-B', '-c', script],
                                cwd=root, env=env, capture_output=True,
                                text=True, timeout=60)
            self.assertEqual(cp.returncode, 0, cp.stderr)
            outputs.append(cp.stdout.strip())
        self.assertEqual(len(set(outputs)), 1, outputs)
        data = json.loads(outputs[0])
        self.assertEqual(data['attempted'], [{'x': '1'}])

    def test_disjoint_variables_linked_by_premise(self):
        gamma = tuple(parse_given('x+z>=0'))
        goal = parse_formula('exists y. (1-y)*x+y*z>=0')

        def cb(eg, w):
            br = eg[-1]
            if br.p.get('x', Fraction(0)) > 0 and w == {}:
                return {'rule': 'stub_ge'}
            if br.p.get('x', Fraction(0)) < 0 and w == {'': Fraction(1)}:
                return {'rule': 'stub_lt'}
            return None

        node, info = qbranch.prove_cases(
            gamma, ('x', 'z'), goal, 'real', [{}, {'': Fraction(1)}],
            deadline=FUTURE(), tick=lambda: None, try_witness=cb)
        self.assertIsNotNone(node, info)
        self.assertEqual(info['checked'], 2)
        self.assertEqual(info['requested'], 2)
        # 端到端真实复验（不靠桩）。
        r = qsearch.prove('exists y. (1-y)*x+y*z>=0', 'x+z>=0', 'real',
                          10.0, discovery=True, qrep=False)
        self.assertEqual(r['status'], 'proved')
        self.assertIs(qcheck.verify(
            'exists y. (1-y)*x+y*z>=0', r['certificate'],
            given='x+z>=0', domain='real', qrep=False), True)

    def test_negative_square_zero_case_retained(self):
        ob = ('ge', {'xx': Fraction(-1)}, False)
        ge_forms = qbranch._forms_of_atom(atom(mono('x'), '>='))
        lt_forms = qbranch._forms_of_atom(atom(scale(mono('x'), -1), '>'))
        # x>=0 支：x=0 可满足 -x^2>=0，不判冲突。
        self.assertFalse(qbranch._refuted(ge_forms, [], ob, [0]))
        # -x>0 支：x^2>0 严格反证成立，判冲突。
        self.assertTrue(qbranch._refuted(lt_forms, [], ob, [0]))
        # 严格义务 -x^2>0 恒假（平方非负）。
        self.assertTrue(qbranch._refuted(
            [], [], ('ge', {'xx': Fraction(-1)}, True), [0]))

    def test_unknown_filler_tried_refuted_never_retried(self):
        goal = parse_formula('exists y. y>=a and y>=b')
        calls = []

        def cb(eg, w):
            calls.append((eg[-1].op, dict(w)))
            if eg[-1].op == '>=' and w == mono('b'):
                return {'rule': 'stub_ge_unknown'}
            if eg[-1].op == '>' and w == mono('b'):
                return {'rule': 'stub_lt'}
            return None

        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
            deadline=FUTURE(), tick=lambda: None, try_witness=cb)
        self.assertIsNotNone(node, info)
        self.assertEqual(info['checked'], 3)
        lt_calls = [w for op, w in calls if op == '>']
        self.assertEqual(lt_calls, [mono('b')])

    def test_deadline_after_callback_discards_proof(self):
        goal = parse_formula('exists y. y>=a and y>=b')

        def slow(eg, w):
            time.sleep(0.03)
            return {'rule': 'stub_late'}

        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
            deadline=time.monotonic() + 0.02, tick=lambda: None,
            try_witness=slow)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'deadline')
        self.assertEqual(info['checked'], 1)
        self.assertEqual(info['requested'], 1)

    def test_deadline_on_last_branch_discards(self):
        goal = parse_formula('exists y. y>=a and y>=b')
        state = {'n': 0}

        def cb(eg, w):
            state['n'] += 1
            if state['n'] == 2:
                time.sleep(0.03)
            return {'rule': 'stub_ok'}

        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
            deadline=time.monotonic() + 0.02, tick=lambda: None,
            try_witness=cb)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'deadline')
        self.assertEqual(info['checked'], 2)
        self.assertEqual(info['requested'], 2)

    def test_callback_limit_sentinel_stops_immediately(self):
        goal = parse_formula('exists y. y>=a and y>=b')
        calls = []

        def sent(eg, w):
            calls.append(dict(w))
            return NotImplemented

        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
            deadline=FUTURE(), tick=lambda: None, try_witness=sent)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'callback_limit')
        self.assertEqual(info['checked'], 1)
        self.assertEqual(info['requested'], 1)
        self.assertEqual(len(calls), 1)
        json.dumps(info)

    def test_callback_limit_on_second_branch(self):
        goal = parse_formula('exists y. y>=a and y>=b')
        state = {'n': 0}

        def cb(eg, w):
            state['n'] += 1
            if state['n'] == 1:
                return {'rule': 'stub_ge'}
            return NotImplemented

        node, info = qbranch.prove_cases(
            (), ('a', 'b'), goal, 'real', [mono('a'), mono('b')],
            deadline=FUTURE(), tick=lambda: None, try_witness=cb)
        self.assertIsNone(node)
        self.assertEqual(info['reason'], 'callback_limit')
        self.assertEqual(info['checked'], 2)
        self.assertEqual(state['n'], 2)


if __name__ == '__main__':
    unittest.main()
