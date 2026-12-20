import copy
import itertools
import unittest
from unittest.mock import patch

from descent.entry import EntryError
from descent.facts import InvalidProof
from descent.geometry import parse_draft, parse_math
from descent.logic import ALL_RULES, verify
from descent.prover import prove, prove_problem


class TriangleTests(unittest.TestCase):
    def test_input_roundtrip(self):
        for text in (
                '已知三角形 ABC，∠C = 90°，求证 AC² + BC² = AB²',
                '在直角三角形 ABC 中，C是直角，证明 AC 的平方加 BC 的平方等于 AB 的平方',
                '△ABC ∠ACB=90° ⇒ b² + a² = c²',
                'AC⊥BC => AC² + BC² = AB²',
                '已知 AC 垂直于 BC，求证 AC² + BC² = AB²',
                r'已知 $\triangle ABC$，$\angle ACB = 90^{\circ}$，求证 $AC^{2}+BC^{2}=AB^{2}$'):
            with self.subTest(text=text):
                problem = parse_draft({'text': text})
                h = problem.header()
                self.assertEqual(h['schema'], 'triangle/1')
                self.assertEqual(h['given'], ['△ABC', '∠C = 90°'])
                self.assertEqual(h['goal'].replace(' ', ''), 'AC^2+BC^2=AB^2')
                self.assertEqual(parse_math(h['goal'], h['given'], h['domain']), problem)

    def test_arbitrary_orientation_no_lookup(self):
        for vertices in ('ABC', 'DKT', 'PQR'):
            for a, b, c in itertools.permutations(vertices):
                given = f'△{vertices}，∠{a}{c}{b}=90°'
                goal = f'{a}{b}^2 - {c}{a}^2 = {b}{c}^2'
                with self.subTest(goal=goal):
                    result = prove(goal, given=given, reverse=a > b)
                    self.assertEqual(result['status'], 'proved')
                    diagram = result['diagram']
                    self.assertEqual(diagram['right'], c)
                    self.assertNotIn(diagram['foot'], vertices)
                    self.assertEqual(len(diagram['matches']), 2)
                    with patch('descent.geometry.proposals', side_effect=AssertionError('禁止重新搜索')):
                        self.assertEqual(verify(goal, result['certificate'], given=given), result['depth'])

    def test_failed_search_does_not_assume_independent_side_lengths(self):
        for given in ('△ABC', '△ABC, ∠A=90°', '△ABC, ∠B=90°'):
            result = prove('AC^2+BC^2=AB^2', given=given)
            self.assertEqual(result['status'], 'unknown')
            self.assertIsNone(result['counterexample'])
        goal = 'AC^2+BC^2=AB^2'
        problem = parse_math(goal, '△ABC，∠C=90°')
        forged = {**problem.header(), 'method': 'WITNESS', 'counterexample': dict.fromkeys(problem.names, '1')}
        with self.assertRaises(InvalidProof):
            verify(goal, forged, given=problem.header()['given'])

    def test_controls_limit_geometry_and_algebra(self):
        problem = parse_draft({'text': '三角形 ABC, ∠C=90° ⇒ AC²+BC²=AB²'})
        for op in ('ALTITUDE', 'SIMILAR', 'PRODUCT', 'COMBINE'):
            with self.subTest(disabled=op):
                r = prove_problem(problem, rules=ALL_RULES-{op})
                self.assertEqual(r['status'], 'unknown')
        self.assertEqual(prove_problem(problem, max_depth=2)['status'], 'unknown')
        self.assertEqual(prove_problem(problem, max_depth=3)['status'], 'proved')

    def test_tampering_cannot_supply_angle_correspondence_or_construction(self):
        goal, given = 'AC^2+BC^2=AB^2', '△ABC,∠C=90°'
        cert = prove(goal, given=given)['certificate']
        for op, field, forged in [('ALTITUDE', 'foot', 'B'), ('ALTITUDE', 'vertex', 'A'),
                                   ('SIMILAR', 'triangles', ['ABC', 'ADB']),
                                   ('SIMILAR', 'triangles', ['ABC', 'ADC']),
                                   ('SIMILAR', 'refs', [1]), ('SIMILAR', 'sides', [0, 0])]:
            record = copy.deepcopy(cert)
            next(s for s in record['steps'] if s['op'] == op)[field] = forged
            with self.subTest(field=field, value=forged), self.assertRaises(InvalidProof):
                verify(goal, record, given=given)
        with self.assertRaises(InvalidProof):
            verify(goal, cert, given='△ABC,∠A=90°')
        with self.assertRaises(InvalidProof):
            verify(goal, cert, given=given, rules=ALL_RULES-{'SIMILAR'})

    def test_additional_lengths_and_other_targets(self):
        for a, b, c in [(3, 4, 5), (5, 12, 13)]:
            given = f'△ABC,∠C=90°,AC={a},BC={b}'
            goal = f'AB={c}'
            result = prove(goal, given=given)
            self.assertEqual(result['status'], 'proved')
            verify(goal, result['certificate'], given=given)
            self.assertEqual(prove(f'AB=-{c}', given=given)['status'], 'unknown')
        self.assertEqual(prove('AB^2>AC^2', given='△ABC,∠C=90°')['status'], 'proved')
        self.assertEqual(prove('AB>AC', given='△ABC,∠C=90°')['status'], 'proved')
        self.assertEqual(prove('x=5', given='x^2=25')['status'], 'disproved')

    def test_reject_ambiguous_or_invalid_geometry(self):
        for given in ('直角三角形ABC', '△AAC,∠A=90°', '△ABC,∠C=90°,∠B=90°',
                      '△ABC,∠D=90°', '△ABC,∠C=60°', '△ABC,AC⊥AC', '△ABC,∠C=90°,额外条件'):
            with self.subTest(given=given), self.assertRaises(EntryError):
                parse_draft({'given': given, 'goal': 'AC^2+BC^2=AB^2'})
        for goal in ('AD^2=AC*AB', 'AA=0', 'x^2>0'):
            with self.assertRaises(EntryError):
                parse_draft({'given': '△ABC,∠C=90°', 'goal': goal})
