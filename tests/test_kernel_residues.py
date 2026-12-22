"""ntresidue 共用枚举接口：真证书重放、篡改与反例拒绝、分支剪枝/回流。"""
import copy
import inspect
import json
import time
import unittest
from fractions import Fraction

from descent import ntcheck, ntkernel, ntresidue, qcheck, qresidue, qsearch
from descent.qformula import FalseF, atom, mono, parse_formula, parse_given, predicate
from descent.statement import ONE
from descent.qformula import free_vars


def _gcd(a, b):
    return predicate('gcd', mono(a), mono(b), dict(ONE))


def _find(promotions, modulus, poly):
    want = {k: Fraction(v) for k, v in poly.items()}
    for goal, node in promotions:
        if goal.modulus == modulus and goal.p == want:
            return goal, node
    return None


def _walk(node, out):
    if isinstance(node, dict):
        out.append(node)
        for v in node.values():
            _walk(v, out)
    elif isinstance(node, list):
        for v in node:
            _walk(v, out)
    return out


class TestAnalyzePromotions(unittest.TestCase):
    def setUp(self):
        self.gamma = tuple(parse_given('a^2+b^2=c^2;2|b')) + (_gcd('a', 'b'),)
        self.clash, self.promos = ntresidue.analyze(self.gamma, 'positive')

    def test_promotions_all_replay(self):
        self.assertIsNone(self.clash)
        self.assertTrue(self.promos)
        for goal, node in self.promos:
            self.assertEqual(node['rule'], 'residue_fact')
            self.assertIs(qresidue.verify(node, self.gamma, 'positive', goal), True)
            params = tuple(sorted({v for f in self.gamma for v in free_vars(f)}))
            self.assertIsNot(qcheck._Verifier('positive').verify_node(
                node, self.gamma, params, goal), False)

    def test_parity_and_projection(self):
        found = _find(self.promos, 2, {'a': 1, '': -1})
        self.assertIsNotNone(found, self.promos)
        self.assertIsNotNone(_find(self.promos, 4, {'b': 1}))

    def test_no_redundant_weaker_promotion(self):
        # 4|b 已在回流集中时，2|b 不应再作为冗余 cut 出现；回流集也不得含 gamma 原子。
        if _find(self.promos, 4, {'b': 1}) is not None:
            self.assertIsNone(_find(self.promos, 2, {'b': 1}))
        for goal, _node in self.promos:
            self.assertNotIn(goal, self.gamma)

    def test_tampered_promotion_rejected(self):
        goal, node = _find(self.promos, 2, {'a': 1, '': -1})

        def expect(mutate):
            bad = copy.deepcopy(node)
            mutate(bad)
            with self.assertRaises(ValueError):
                qresidue.verify(bad, self.gamma, 'positive', goal)

        expect(lambda b: b.__setitem__('residue', 0))
        expect(lambda b: b.__setitem__('enum_modulus', 3))
        expect(lambda b: b.__setitem__('premises', [0]))
        expect(lambda b: b.__setitem__('vars', ['a', 'b']))
        expect(lambda b: b.__setitem__('rule', 'residue_clash'))

    def test_counterfactual_no_promotion(self):
        # 缺少 not(2|a) 时 a 可为偶数，不得晋升 2|(a-1)。
        gamma = tuple(parse_given('a>=0'))
        clash, promos = ntresidue.analyze(gamma, 'natural')
        self.assertIsNone(clash)
        self.assertIsNone(_find(promos, 2, {'a': 1, '': -1}))
        # 缺变量整除时 b 可为奇数，不得晋升 2|b。
        gamma2 = tuple(parse_given('2|a'))
        _c, promos2 = ntresidue.analyze(gamma2, 'integer')
        self.assertIsNone(_find(promos2, 2, {'b': 1}))

    def test_nondivides_promotion(self):
        gamma = tuple(parse_given('not (2|a)'))
        clash, promos = ntresidue.analyze(gamma, 'integer')
        self.assertIsNone(clash)
        found = _find(promos, 2, {'a': 1, '': -1})
        self.assertIsNotNone(found, promos)
        self.assertIs(qresidue.verify(found[1], gamma, 'integer', found[0]), True)

    def test_variable_divides_necessary(self):
        gamma = tuple(parse_given('2|a')) + (parse_formula('a|b'),)
        _clash, promos = ntresidue.analyze(gamma, 'integer')
        found = _find(promos, 2, {'b': 1})
        self.assertIsNotNone(found, promos)
        self.assertIs(qresidue.verify(found[1], gamma, 'integer', found[0]), True)

    def test_variable_gcd_value(self):
        gamma = tuple(parse_given('2|a;2|b')) + (parse_formula('gcd(a,b)=t'),)
        _clash, promos = ntresidue.analyze(gamma, 'integer')
        found = _find(promos, 2, {'t': 1})
        self.assertIsNotNone(found, promos)
        self.assertIs(qresidue.verify(found[1], gamma, 'integer', found[0]), True)

    def test_context_prime_powers_in_candidate_moduli(self):
        moduli = ntresidue.candidate_moduli([27, 12, 16])
        for expected in (2, 3, 4, 5, 7, 8, 9, 16, 25, 27, 12):
            self.assertIn(expected, moduli)
        for d in (27, 12, 16):
            self.assertTrue(any(m % d == 0 for m in moduli))

    def test_real_domain_and_deadline(self):
        self.assertEqual(ntresidue.analyze(self.gamma, 'real'), (None, ()))
        crashed = ntresidue.analyze(self.gamma, 'positive',
                                    deadline=time.monotonic() - 1)
        self.assertEqual(crashed, (None, ()))

    def test_budget_never_promotes_at_huge_enum(self):
        poly = {ch: Fraction(1) for ch in 'abcdefghij'}
        gamma = (atom(poly, '|', 8),)
        clash, promos = ntresidue.analyze(gamma, 'positive')
        self.assertIsNone(clash)
        self.assertIsNone(_find(promos, 8, {'a': 1}))


class TestResidueClash(unittest.TestCase):
    def setUp(self):
        self.gamma = tuple(parse_given('a^2+b^2=c^2;2|a;2|b')) + (_gcd('a', 'b'),)
        self.clash, self.promos = ntresidue.analyze(self.gamma, 'positive')
        self.params = ('a', 'b', 'c')

    def test_clash_replays_as_false(self):
        self.assertIsNotNone(self.clash)
        self.assertEqual(self.promos, ())
        self.assertIs(qresidue.verify_clash(self.clash, self.gamma, 'positive'), True)
        self.assertIsNot(qcheck._Verifier('positive').verify_node(
            self.clash, self.gamma, self.params, FalseF()), False)

    def test_tampered_clash_rejected(self):
        def expect(mutate):
            bad = copy.deepcopy(self.clash)
            mutate(bad)
            with self.assertRaises(ValueError):
                qcheck._Verifier('positive').verify_node(
                    bad, self.gamma, self.params, FalseF())

        expect(lambda b: b.__setitem__('enum_modulus', 3))
        expect(lambda b: b.__setitem__('vars', ['a', 'b']))
        expect(lambda b: b.__setitem__('premises', [0]))
        expect(lambda b: b.__setitem__('rule', 'residue_fact'))

    def test_clash_rejected_on_consistent_gamma(self):
        gamma = tuple(parse_given('a^2+b^2=c^2;2|b')) + (_gcd('a', 'b'),)
        with self.assertRaises(ValueError):
            qresidue.verify_clash(self.clash, gamma, 'positive')

    def test_nondivides_contradiction(self):
        gamma = tuple(parse_given('2|a;not (2|a)'))
        clash, promos = ntresidue.analyze(gamma, 'integer')
        self.assertIsNotNone(clash)
        self.assertEqual(promos, ())
        self.assertIs(qresidue.verify_clash(clash, gamma, 'integer'), True)


class TestQsearchBranchIntegration(unittest.TestCase):
    def assertProved(self, goal, given, domain='integer', needle=None):
        result = qsearch.prove(goal, given=given, domain=domain, time_budget=5)
        self.assertEqual(result['status'], 'proved', (goal, given, result['stats']))
        cert = json.loads(json.dumps(result['certificate']))
        self.assertTrue(qcheck.verify(goal, cert, given, domain))
        if needle is not None:
            self.assertIn(needle, json.dumps(cert))
        return cert

    def test_variable_divides_backflow_to_linear_witness(self):
        self.assertProved('exists k. b=2*k', '2|a;a|b', needle='residue_fact')

    def test_nondivides_backflow_to_linear_witness(self):
        self.assertProved('exists k. a=2*k+1', 'not (2|a)', needle='residue_fact')

    def test_clash_prunes_branch_and_tamper_rejected(self):
        given = 'a^2+b^2=c^2;2|a;2|b;gcd(a,b)=1'
        cert = self.assertProved('a>=0', given, needle='residue_clash')
        bad = copy.deepcopy(cert)
        nodes = _walk(bad['proof'], [])
        clash_nodes = [n for n in nodes if n.get('rule') == 'residue_clash']
        self.assertEqual(len(clash_nodes), 1)
        clash_nodes[0]['enum_modulus'] = 3
        with self.assertRaises(ValueError):
            qcheck.verify('a>=0', bad, given, 'integer')


class TestNTSharedEnumeration(unittest.TestCase):
    def test_ntkernel_actually_reuses_shared_interface(self):
        source = inspect.getsource(ntkernel._apply_mod_enum)
        self.assertIn('nt_legal_tuples', source)
        self.assertNotIn('_residue_tuples', source)

    def test_nt_tuples_match_ntcheck_filtering(self):
        from descent import ntcheck
        from descent.proofcheck import decode_poly, encode_poly
        eq = [{'aa': Fraction(1), 'bb': Fraction(1), 'cc': Fraction(-1)}]
        variables = ['a', 'b', 'c']
        modulus = 8
        facts = [
            {'kind': 'divides', 'divisor': encode_poly({'': Fraction(2)}),
             'expr': encode_poly({'b': Fraction(1)})},
            {'kind': 'coprime', 'a': encode_poly({'a': Fraction(1)}),
             'b': encode_poly({'b': Fraction(1)})},
            {'kind': 'congruent', 'expr': encode_poly({'a': Fraction(1)}),
             'modulus': 2, 'residue': 1},
        ]
        expected = [env for env in ntcheck._residue_tuples(eq, variables, modulus)
                    if ntcheck._env_ok_descriptors(
                        env, ntcheck._make_filter_descriptors(facts, modulus))]
        got = ntresidue.nt_legal_tuples(eq, variables, modulus, facts)
        key = lambda env: tuple(sorted(env.items()))
        self.assertEqual(sorted(map(key, got)), sorted(map(key, expected)))
        self.assertTrue(got)

    def test_nt_variable_divides_mirrors_ntcheck(self):
        # NT 层变量除数与 ntcheck 同口径弱化：divides(a,b) 不筛，2|a 仍筛。
        from descent.proofcheck import encode_poly
        facts = [
            {'kind': 'divides', 'divisor': encode_poly({'': Fraction(2)}),
             'expr': encode_poly({'a': Fraction(1)})},
            {'kind': 'divides', 'divisor': encode_poly({'a': Fraction(1)}),
             'expr': encode_poly({'b': Fraction(1)})},
        ]
        got = ntresidue.nt_legal_tuples([], ['a', 'b'], 2, facts)
        self.assertEqual(got, [{'a': 0, 'b': 0}, {'a': 0, 'b': 1}])

    def test_nt_divides_a1_mirrors_ntcheck(self):
        # divides(a,1) 在 NT 层与 ntcheck 一致弱化，不额外筛 a≡±1。
        from descent.proofcheck import encode_poly
        facts = [
            {'kind': 'divides', 'divisor': encode_poly({'a': Fraction(1)}),
             'expr': encode_poly({'': Fraction(1)})},
            {'kind': 'divides', 'divisor': encode_poly({'': Fraction(2)}),
             'expr': encode_poly({'a': Fraction(1)})},
        ]
        expected = [env for env in ntcheck._residue_tuples([], ['a'], 4)
                    if ntcheck._env_ok_descriptors(
                        env, ntcheck._make_filter_descriptors(facts, 4))]
        got = ntresidue.nt_legal_tuples([], ['a'], 4, facts)
        self.assertEqual(got, expected)
        self.assertEqual(got, [{'a': 0}, {'a': 2}])


class TestNTCheckDomainGuard(unittest.TestCase):
    def _cert(self, poly, domains, variables):
        from descent.proofcheck import encode_poly
        return {
            'givens': [{'kind': 'eq', 'poly': encode_poly(poly)}],
            'domains': domains,
            'steps': [{'rule': 'contradiction_mod_enum_empty',
                       'fact': {'kind': 'false'}, 'premises': [0],
                       'aux': {'enum_modulus': 2, 'variables': variables}}],
            'target': 1,
        }

    def test_real_domain_forged_contradiction_rejected(self):
        # 2x=1 在实数域有解 x=1/2，剩余类为空不得冒充矛盾。
        cert = self._cert({'x': Fraction(2), '': Fraction(-1)}, {'x': 'real'}, ['x'])
        with self.assertRaises(ValueError):
            ntcheck.verify(cert)

    def test_integer_domain_true_contradiction_accepted(self):
        cert = self._cert({'x': Fraction(2), '': Fraction(-1)}, {'x': 'int'}, ['x'])
        self.assertEqual(ntcheck.verify(cert), 1)

    def test_mixed_domain_forged_contradiction_rejected(self):
        # 2x+2y=1 在 y 为实数时有解，混合域枚举同样不得推出矛盾。
        cert = self._cert({'x': Fraction(2), 'y': Fraction(2), '': Fraction(-1)},
                          {'x': 'int', 'y': 'real'}, ['x', 'y'])
        with self.assertRaises(ValueError):
            ntcheck.verify(cert)

    def test_missing_domain_rejected(self):
        cert = self._cert({'x': Fraction(2), '': Fraction(-1)}, {}, ['x'])
        with self.assertRaises(ValueError):
            ntcheck.verify(cert)


class TestNTKernelMixedDomain(unittest.TestCase):
    def _state(self, givens, domains):
        return ntkernel._State(givens, domains)

    def test_real_only_eq_not_enumerated(self):
        from descent.proofcheck import encode_poly
        given = {'kind': 'eq',
                 'poly': encode_poly({'y': Fraction(2), '': Fraction(-1)})}
        state = self._state([given], {'y': 'real'})
        self.assertEqual(ntkernel._apply_mod_enum(state), 0)
        self.assertTrue(all(f.get('kind') != 'false' for f in state.facts))

    def test_mixed_eq_not_enumerated(self):
        from descent.proofcheck import encode_poly
        given = {'kind': 'eq',
                 'poly': encode_poly({'x': Fraction(2), 'y': Fraction(2),
                                      '': Fraction(-1)})}
        state = self._state([given], {'x': 'int', 'y': 'real'})
        self.assertEqual(ntkernel._apply_mod_enum(state), 0)
        self.assertTrue(all(f.get('kind') != 'false' for f in state.facts))

    def test_integer_eq_with_filter_still_contradicts(self):
        from descent.proofcheck import encode_poly
        givens = [
            {'kind': 'eq', 'poly': encode_poly({'x': Fraction(2), '': Fraction(-1)})},
            {'kind': 'congruent', 'expr': encode_poly({'x': Fraction(1)}),
             'modulus': 2, 'residue': 0},
        ]
        state = self._state(givens, {'x': 'int'})
        added = ntkernel._apply_mod_enum(state)
        self.assertGreaterEqual(added, 1)
        self.assertTrue(any(f.get('kind') == 'false' for f in state.facts))


class TestAnalyzeBudgetAndLargeConstants(unittest.TestCase):
    def setUp(self):
        self.gamma = tuple(parse_given('a^2+b^2=c^2;2|b')) + (_gcd('a', 'b'),)

    def test_small_budget_retains_cheap_promotions(self):
        clash, promos = ntresidue.analyze(self.gamma, 'positive', max_assignments=64)
        self.assertIsNone(clash)
        self.assertTrue(promos)
        for goal, node in promos:
            self.assertIs(qresidue.verify(node, self.gamma, 'positive', goal), True)

    def test_zero_budget_no_promotion_no_clash(self):
        self.assertEqual(
            ntresidue.analyze(self.gamma, 'positive', max_assignments=0), (None, ()))

    def test_invalid_budget_rejected(self):
        with self.assertRaises(ValueError):
            ntresidue.analyze(self.gamma, 'positive', max_assignments=-1)
        with self.assertRaises(ValueError):
            ntresidue.analyze(self.gamma, 'positive', max_assignments='64')

    def test_context_prime_and_square_selected(self):
        moduli = ntresidue.candidate_moduli([7, 11, 13 * 17])
        for expected in (7, 49, 11, 121, 13, 169, 17, 289):
            self.assertIn(expected, moduli)

    def test_huge_divisor_coefficient_bounded(self):
        huge = 10 ** 60 + 39
        gamma = (atom(mono('a'), '|', huge),)
        start = time.monotonic()
        result = ntresidue.analyze(gamma, 'integer')
        self.assertLess(time.monotonic() - start, 3)
        self.assertEqual(result, (None, ()))
        moduli = ntresidue.candidate_moduli([huge])
        self.assertTrue(all(m <= ntresidue.MAX_ENUM_MODULUS for m in moduli))

    def test_huge_vardiv_const_bounded_and_sound(self):
        huge = 10 ** 60 + 39
        gamma = (predicate('divides', mono('a'), {'': Fraction(huge)}),)
        start = time.monotonic()
        clash, promos = ntresidue.analyze(gamma, 'integer')
        self.assertLess(time.monotonic() - start, 3)
        self.assertIsNone(clash)
        for goal, node in promos:
            self.assertIs(qresidue.verify(node, gamma, 'integer', goal), True)

    def test_three_variable_analyze_speed(self):
        start = time.monotonic()
        clash, promos = ntresidue.analyze(self.gamma, 'positive')
        elapsed = time.monotonic() - start
        self.assertIsNone(clash)
        self.assertTrue(promos)
        self.assertLess(elapsed, 3)


class TestNTBudgetBoundary(unittest.TestCase):
    def _contradictory_state(self):
        from descent.proofcheck import encode_poly
        givens = [
            {'kind': 'eq', 'poly': encode_poly({'x': Fraction(2), '': Fraction(-1)})},
            {'kind': 'congruent', 'expr': encode_poly({'x': Fraction(1)}),
             'modulus': 2, 'residue': 0},
        ]
        return ntkernel._State(givens, {'x': 'int'})

    def test_expired_kernel_skips_without_contradiction(self):
        state = self._contradictory_state()
        state.deadline = time.monotonic() - 1
        self.assertEqual(ntkernel._apply_mod_enum(state), 0)
        self.assertTrue(all(f.get('kind') != 'false' for f in state.facts))

    def test_budget_exceeded_kernel_skips_without_contradiction(self):
        from unittest import mock
        state = self._contradictory_state()
        with mock.patch.object(ntresidue, 'nt_legal_tuples',
                               side_effect=ntresidue.BudgetExceeded('x')):
            self.assertEqual(ntkernel._apply_mod_enum(state), 0)
        self.assertTrue(all(f.get('kind') != 'false' for f in state.facts))

    def test_valuation_bad_prime_descriptors_skipped(self):
        from descent.proofcheck import encode_poly
        expr = encode_poly({'a': Fraction(1)})
        facts = [
            {'kind': 'valuation_ge', 'prime': 0, 'expr': expr, 'bound': 1},
            {'kind': 'valuation_eq', 'prime': -2, 'expr': expr, 'bound': 0},
            {'kind': 'valuation_eq', 'prime': 4, 'expr': expr, 'bound': 1},
            {'kind': 'valuation_ge', 'prime': True, 'expr': expr, 'bound': 1},
            {'kind': 'valuation_ge', 'prime': 2, 'expr': expr, 'bound': 1},
        ]
        descriptors = ntresidue.nt_descriptors(facts)
        self.assertEqual([(d[0], d[2]) for d in descriptors], [('vdiv', 2)])
        # ntcheck 同口径：坏素数不产描述符，合法素数保留。
        self.assertEqual(ntcheck._make_filter_descriptors(facts[:4], 2), [])
        self.assertEqual(len(ntcheck._make_filter_descriptors(facts[4:], 2)), 1)
        # 不因 prime=0 除零崩溃，弱化为全剩余类。
        got = ntresidue.nt_legal_tuples([], ['a'], 2, facts[:1])
        self.assertEqual(got, [{'a': 0}, {'a': 1}])

    def test_empty_variables_modulus_cap(self):
        with self.assertRaises(ntresidue.BudgetExceeded):
            ntresidue.nt_legal_tuples([], [], 4097, [])
        self.assertEqual(ntresidue.nt_legal_tuples([], [], 4096, []), [{}])
        with self.assertRaises(ntresidue.BudgetExceeded):
            ntresidue.nt_legal_tuples([{'a': Fraction(1)}], [], 5000, [])


if __name__ == '__main__':
    unittest.main()
