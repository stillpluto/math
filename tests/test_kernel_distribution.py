import json
import unittest
from copy import deepcopy
from dataclasses import replace
from pathlib import Path

from descent.algebra import parse
from descent.check import _check_distribute, _check_pdivide, _check_value, verify
from descent.binary import _legacy_applicable
from descent.distribution import DistributionEvidence, known_divisibility, plan_distribution, pseudo_division
from descent.facts import RULES, Coprime, InvalidProof, Record, State, saturate
from descent.forms import X, Y, Form, Multiple, PrimeTo, Value
from descent.rules import apply
from descent.search import proposals, search
from tests.test_descent import nodes

GOAL = 'x^3+y^3=z^3'


def state_with_value(form, scale, exponent, ref, coprime=True):
    state = State(parse(GOAL), RULES)
    if coprime:
        state.add(Coprime('a', 'b'), 'GCD', 1)
    ref_id = state.add(ref, 'MOD' if isinstance(ref, PrimeTo) else 'CASE', 1)
    value_id = state.add(Value(('a', 'b'), form, scale, 'R', exponent), 'EQ', 1)
    return state, value_id, ref_id


def added_facts(child, cls=None):
    facts = [r.fact for r in child.records[child.start:]]
    return [f for f in facts if cls is None or isinstance(f, cls)]


class PseudoDivisionTests(unittest.TestCase):
    def test_nonprimitive_line_uses_primitive_remainder_with_content_factor(self):
        # L=2X+2Y：界为 g0·|Q(-1,1)|=2·2，而不是误用非本原方向值 8 或假设 gcd=1。
        result = pseudo_division(Form((2, 2)), X**2 + Y**2)
        self.assertEqual(result.primitive, X + Y)
        self.assertEqual(result.remainder, 2)
        self.assertEqual(result.bound, 4)
        self.assertEqual(result.axis, 'Y')
        self.assertEqual(X**2 + Y**2,
                         result.primitive * result.quotient + 2 * Y**2)

    def test_swapped_axis_when_leading_coefficient_vanishes(self):
        result = pseudo_division(Y, X**2 + Y**2)
        self.assertEqual(result.axis, 'X')
        self.assertEqual(result.remainder, 1)
        self.assertEqual(result.quotient * Y + result.remainder * X**2, X**2 + Y**2)

    def test_shared_linear_factor_has_zero_remainder(self):
        result = pseudo_division(X + Y, (X + Y) * (X**2 + Y**2))
        self.assertEqual(result.remainder, 0)


class InitialReachabilityTests(unittest.TestCase):
    def test_odd_prime_power_sums_split_on_p_divisibility_both_ways(self):
        for n in (5, 7):
            with self.subTest(n=n):
                state = saturate(State(parse(f'x^{n}+y^{n}=z^{n}'), RULES))
                self.assertIn(('VALUE', 1), proposals(state))
                coprime = apply(state, ('GCD', 1))['=1']
                valued = apply(coprime, ('VALUE', 1))['next']
                _check_value(coprime, 1, valued)
                value_id, value = next(valued.facts(Value))
                self.assertEqual((value.form, value.scale, value.exponent),
                                 (X**n + Y**n, 1, n))
                self.assertIn(('PDIVIDE', value_id, n), proposals(valued))
                branches = apply(valued, ('PDIVIDE', value_id, n))
                _check_pdivide(valued, value_id, n, branches)
                self.assertEqual(set(branches), {f'{n}∤z', f'{n}|z'})
                for label, child in branches.items():
                    actions = [a for a in proposals(child) if a[0] == 'DISTRIBUTE']
                    self.assertEqual(len(actions), 1)
                    _, _, ref_id = actions[0]
                    out = apply(child, actions[0])['next']
                    _check_distribute(child, value_id, ref_id, out)
                    values = added_facts(out, Value)
                    self.assertEqual([v.form for v in values][0], X + Y)
                    self.assertEqual(values[0].form * values[1].form, X**n + Y**n)
                    if label.startswith(f'{n}|'):
                        self.assertEqual([v.scale for v in values], [n**(n - 1), n])
                    else:
                        self.assertEqual([v.scale for v in values], [1, 1])

    def test_value_uses_actual_variable_names(self):
        state = saturate(State(parse('A^5+B^5=C^5'), RULES))
        self.assertIn(('VALUE', 1), proposals(state))
        valued = apply(state, ('VALUE', 1))['next']
        _, value = next(valued.facts(Value))
        self.assertEqual((value.axes, value.root), (('A', 'B'), 'C'))


class GeneralizedDistributeTests(unittest.TestCase):
    def test_content_prime_dividing_scale_and_exponent(self):
        form = 2 * (X + Y) * (X**2 + Y**2)
        state, value_id, ref_id = state_with_value(form, 2, 2, Multiple('R', 2, 'R'))
        out = apply(state, ('DISTRIBUTE', value_id, ref_id))['next']
        _check_distribute(state, value_id, ref_id, out)
        evidence = added_facts(out, DistributionEvidence)
        self.assertEqual(len(evidence), 1)
        self.assertEqual((evidence[0].content, evidence[0].remainder, evidence[0].bound),
                         (2, 2, 2))
        values = added_facts(out, Value)
        self.assertEqual([(v.form, v.scale) for v in values],
                         [(X + Y, 2), (X**2 + Y**2, 2)])
        # 数值见证 (x,y)=(1,1)：2·2·2 = 2·2²，且两因子均为 2·1²。
        self.assertEqual((X + Y).value(1, 1), 2)
        self.assertEqual((X**2 + Y**2).value(1, 1), 2)
        self.assertEqual(form.value(1, 1), 2 * 2**2)

    def test_scale_with_prime_not_dividing_root(self):
        state, value_id, ref_id = state_with_value(
            X**3 + Y**3, 9, 2, PrimeTo('R', 3))
        out = apply(state, ('DISTRIBUTE', value_id, ref_id))['next']
        _check_distribute(state, value_id, ref_id, out)
        values = added_facts(out, Value)
        self.assertEqual([(v.form, v.scale) for v in values],
                         [(X + Y, 3), (X**2 - X * Y + Y**2, 3)])
        # 数值见证 (x,y)=(1,2)：1³+2³=9·1²，两因子均为 3·1²。
        self.assertEqual((X + Y).value(1, 2), 3)
        self.assertEqual((X**2 - X * Y + Y**2).value(1, 2), 3)

    def test_exponent_may_differ_from_form_degree(self):
        state, value_id, ref_id = state_with_value(
            X**5 + Y**5, 1, 3, PrimeTo('R', 5))
        out = apply(state, ('DISTRIBUTE', value_id, ref_id))['next']
        _check_distribute(state, value_id, ref_id, out)
        values = added_facts(out, Value)
        self.assertEqual([v.exponent for v in values], [3, 3])
        self.assertEqual([v.scale for v in values], [1, 1])

    def test_all_exceptional_primes_use_their_known_divisibility(self):
        # 界为 15：只知 3|R 时 5 处仍不均匀；同时知 5∤R 后分配才确定。
        state = State(parse(GOAL), RULES)
        state.add(Coprime('a', 'b'), 'GCD', 1)
        state.add(Multiple('R', 3, 'R'), 'CASE', 1)
        state.add(PrimeTo('R', 5), 'MOD', 1)
        value_id = state.add(Value(('a', 'b'), X**15 + Y**15, 1, 'R', 5), 'EQ', 1)
        ref_id = state.ref(Multiple('R', 3, 'R'))
        out = apply(state, ('DISTRIBUTE', value_id, ref_id))['next']
        _check_distribute(state, value_id, ref_id, out)
        values = added_facts(out, Value)
        self.assertEqual([v.scale for v in values], [81, 3])

    def test_repeated_linear_factor_is_rejected(self):
        state, value_id, ref_id = state_with_value(
            (X + Y)**2 * (X**2 + Y**2), 1, 2, Multiple('R', 2, 'R'))
        with self.assertRaisesRegex(InvalidProof, '一次因子分配'):
            apply(state, ('DISTRIBUTE', value_id, ref_id))

    def test_nonuniform_exceptional_residues_are_rejected(self):
        # 例外素数是余式界中的 3，但已知的是 5|R；三处的赋值在 (1,1) 与 (1,2) 不同。
        self.assertEqual((X + Y).value(1, 1), 2)
        self.assertEqual((X + Y).value(1, 2), 3)
        state, value_id, ref_id = state_with_value(
            X**3 + Y**3, 1, 3, Multiple('R', 5, 'R'))
        with self.assertRaisesRegex(InvalidProof, '一次因子分配'):
            apply(state, ('DISTRIBUTE', value_id, ref_id))

    def test_coprime_axes_are_a_premise_not_an_assumption(self):
        state, value_id, ref_id = state_with_value(
            X**3 + Y**3, 9, 2, PrimeTo('R', 3), coprime=False)
        with self.assertRaisesRegex(InvalidProof, '缺少前提'):
            apply(state, ('DISTRIBUTE', value_id, ref_id))

    def test_pdivide_requires_prime_and_undecided_root(self):
        state, value_id, _ = state_with_value(X**3 + Y**3, 1, 3, PrimeTo('R', 3))
        with self.assertRaisesRegex(InvalidProof, '素数'):
            apply(state, ('PDIVIDE', value_id, 4))
        child = apply(state, ('PDIVIDE', value_id, 5))[f'5|R']
        child_value_id = child.ref(Value(('a', 'b'), X**3 + Y**3, 1, 'R', 3))
        with self.assertRaisesRegex(InvalidProof, '已知'):
            apply(child, ('PDIVIDE', child_value_id, 5))


class CheckerTamperTests(unittest.TestCase):
    def setUp(self):
        self.state, self.value_id, self.ref_id = state_with_value(
            2 * (X + Y) * (X**2 + Y**2), 2, 2, Multiple('R', 2, 'R'))
        self.out = apply(self.state, ('DISTRIBUTE', self.value_id, self.ref_id))['next']

    def _tampered(self, offset, mutate):
        bad = deepcopy(self.out)
        record = bad.records[bad.start + offset]
        bad.records[bad.start + offset] = Record(mutate(record.fact), record.rule, record.refs)
        return bad

    def test_tampered_scale_is_rejected(self):
        bad = self._tampered(1, lambda f: replace(f, scale=99))
        with self.assertRaisesRegex(InvalidProof, '因子结论不符'):
            _check_distribute(self.state, self.value_id, self.ref_id, bad)

    def test_tampered_evidence_is_rejected(self):
        bad = self._tampered(0, lambda f: replace(f, remainder=99))
        with self.assertRaisesRegex(InvalidProof, '伪除恒等式不符'):
            _check_distribute(self.state, self.value_id, self.ref_id, bad)

    def test_deleted_evidence_cannot_pass_as_legacy(self):
        bad = deepcopy(self.out)
        del bad.records[bad.start]
        with self.assertRaises(InvalidProof):
            _check_distribute(self.state, self.value_id, self.ref_id, bad)


class CompositePrimeToTests(unittest.TestCase):
    def test_prime_to_six_expands_to_its_prime_factors(self):
        state, _, _ = state_with_value(X**3 + Y**3, 1, 3, PrimeTo('R', 6))
        self.assertEqual(known_divisibility(state, 'R'), ({2: False, 3: False}, False))

    def test_pdivide_rejects_primes_already_decided_by_composite_prime_to(self):
        state, value_id, _ = state_with_value(X**15 + Y**15, 1, 5, PrimeTo('R', 6))
        actions = [a for a in proposals(state) if a[0] == 'PDIVIDE']
        self.assertEqual(actions, [('PDIVIDE', value_id, 5)])
        for p in (2, 3):
            with self.subTest(p=p), self.assertRaisesRegex(InvalidProof, '已知'):
                apply(state, ('PDIVIDE', value_id, p))
        with self.assertRaisesRegex(InvalidProof, '已知'):
            _check_pdivide(state, value_id, 2, {})

    def test_composite_prime_to_supplies_known_facts_to_distribution(self):
        state = State(parse(GOAL), RULES)
        state.add(Coprime('a', 'b'), 'GCD', 1)
        state.add(PrimeTo('R', 6), 'MOD', 1)
        ref_id = state.add(Multiple('R', 5, 'R'), 'CASE', 1)
        value_id = state.add(Value(('a', 'b'), X**15 + Y**15, 1, 'R', 5), 'EQ', 1)
        out = apply(state, ('DISTRIBUTE', value_id, ref_id))['next']
        _check_distribute(state, value_id, ref_id, out)
        self.assertEqual([v.scale for v in added_facts(out, Value)], [625, 5])

    def test_composite_prime_to_can_be_the_distribution_reference(self):
        state, value_id, ref_id = state_with_value(X**3 + Y**3, 1, 3, PrimeTo('R', 6))
        out = apply(state, ('DISTRIBUTE', value_id, ref_id))['next']
        _check_distribute(state, value_id, ref_id, out)
        self.assertEqual([v.scale for v in added_facts(out, Value)], [1, 1])


class EnumerationGuardTests(unittest.TestCase):
    def test_large_exceptional_prime_is_rejected_without_unbounded_enumeration(self):
        form = (X + Y) * (X**2 + 10006 * Y**2)
        self.assertFalse(_legacy_applicable(Value(('a', 'b'), form, 1, 'R', 2), 10007))
        self.assertIsNone(plan_distribution(form, 1, 2, 10007, True))
        state, value_id, ref_id = state_with_value(form, 1, 2, Multiple('R', 10007, 'R'))
        with self.assertRaisesRegex(InvalidProof, '一次因子分配'):
            apply(state, ('DISTRIBUTE', value_id, ref_id))

    def test_odd_prime_power_sum_uses_algebraic_conclusion_both_branches(self):
        for ref, scales in [(Multiple('R', 101, 'R'), [101, 101]), (PrimeTo('R', 101), [1, 1])]:
            with self.subTest(ref=ref):
                state, value_id, ref_id = state_with_value(X**101 + Y**101, 1, 2, ref)
                out = apply(state, ('DISTRIBUTE', value_id, ref_id))['next']
                _check_distribute(state, value_id, ref_id, out)
                self.assertEqual([v.scale for v in added_facts(out, Value)], scales)


class CertificateReplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cert = json.loads(json.dumps(search(GOAL)['certificate']))

    def test_true_certificate_replays_through_new_checker(self):
        self.assertEqual(verify(GOAL, self.cert), 10)

    def test_stored_old_certificate_still_replays(self):
        path = Path(__file__).resolve().parents[1] / 'tests/fixtures' / 'flt3.json'
        cert = json.loads(path.read_text(encoding='utf-8'))
        self.assertEqual(verify(GOAL, cert), 10)

    def test_tampered_distribute_factor_is_rejected(self):
        cert = deepcopy(self.cert)
        node = next(n for n in nodes(cert['tree']) if n['action'][0] == 'DISTRIBUTE')
        fact = next(f for f in node['branches']['next']['facts'] if '= 9*' in f['fact'])
        fact['fact'] = fact['fact'].replace('9*', '27*')
        with self.assertRaises(InvalidProof):
            verify(GOAL, cert)

    def test_reverse_certificate_exercises_generalized_evidence(self):
        rules = RULES - {'SQ', 'PY'}
        result = search(GOAL, reverse=True, generalize=False, rules=rules)
        self.assertEqual(result['status'], 'proved')
        cert = json.loads(json.dumps(result['certificate']))
        self.assertEqual(verify(GOAL, cert, rules=rules), result['depth'])
        ops = [n['action'][0] for n in nodes(cert['tree'])]
        self.assertIn('VALUE', ops)
        self.assertIn('PDIVIDE', ops)
        node = next(n for n in nodes(cert['tree'])
                    if n['action'][0] == 'PDIVIDE' and '3∤A' in n['branches'])
        dist = node['branches']['3∤A']
        self.assertEqual(dist['action'][0], 'DISTRIBUTE')
        evidence = next(f for f in dist['branches']['next']['facts']
                        if f['fact'].startswith('伪除证据'))
        self.assertIn('R=3', evidence['fact'])
        bad = deepcopy(cert)
        bad_node = next(n for n in nodes(bad['tree'])
                        if n['action'][0] == 'PDIVIDE' and '3∤A' in n['branches'])
        fact = next(f for f in bad_node['branches']['3∤A']['branches']['next']['facts']
                    if f['fact'].startswith('伪除证据'))
        fact['fact'] = fact['fact'].replace('R=3', 'R=5')
        with self.assertRaises(InvalidProof):
            verify(GOAL, bad, rules=rules)

    def test_tampered_distribute_reference_is_rejected(self):
        cert = deepcopy(self.cert)
        node = next(n for n in nodes(cert['tree']) if n['action'][0] == 'DISTRIBUTE')
        node['action'][1] = 1
        with self.assertRaises(InvalidProof):
            verify(GOAL, cert)


if __name__ == '__main__':
    unittest.main()
