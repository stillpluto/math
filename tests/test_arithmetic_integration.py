"""从原题搜索，序列化后独立核验。覆盖跨模块推理与失败语义。"""
import json
import unittest
from fractions import Fraction

from descent import proofcheck, qcheck, qformula, qorder, qorder_search, qsearch
from descent import qshift, qshift_search, whitelist
from descent.unified import prove_unified


class ArithmeticIntegrationTests(unittest.TestCase):
    def replay(self, goal, given='', domain='integer'):
        result = prove_unified(goal, given, domain, time_budget=5)
        self.assertEqual(result['status'], 'proved', result['stats'])
        cert = json.loads(json.dumps(result['certificate']))
        self.assertTrue(proofcheck.verify(goal, cert, given, domain))
        used = whitelist.rules_used(cert['proof'])
        self.assertFalse(used - whitelist.RULES.keys())
        return cert, used

    def test_reject_identifier_alias(self):
        goal = 'forall quantity. exists copy. copy=quantity'
        cert, _ = self.replay(goal)
        with self.assertRaises(ValueError):
            qcheck.verify(goal.replace('quantity', 'other'), cert)
        self.assertEqual(prove_unified('undefined_func(x)=0', domain='integer')['status'],
                         'unknown')

    def test_prime_substitution_from_conjunction(self):
        _, used = self.replay(
            'is_prime(p) and p=u*v and u>1 and v>0 => p=u')
        self.assertTrue({'prime_split', 'or_elim', 'eq_combination'} <= used)

    def test_nontrivial_polynomial_factors(self):
        _, used = self.replay('not is_prime(value^4-1)', 'value>2')
        self.assertTrue({'prime_split', 'or_elim'} <= used)

    def test_promoted_quotient_both_residue_representatives(self):
        for rhs in ('4*k+3', '4*k-1'):
            _, used = self.replay('exists k. b=' + rhs, '8|b-7')
            self.assertTrue({'residue_fact', 'exists_intro'} <= used)

    def test_promote_combined_polynomial(self):
        _, used = self.replay('exists k. x+y=2*k', '2|x-1;2|y-1')
        self.assertIn('residue_fact', used)

    def test_construct_and_order_from_one_congruence(self):
        goal = ('exists big,small. leg=big^2-small^2 and even_leg=2*big*small '
                'and hyp=big^2+small^2 and big>small>0')
        given = 'leg^2+even_leg^2=hyp^2;gcd(leg,even_leg)=1;4|even_leg'
        cert, used = self.replay(goal, given, 'positive')
        self.assertTrue({'residue_fact', 'ROOTS'} <= used)
        del cert['proof']['order']
        with self.assertRaises(ValueError):
            qcheck.verify(goal, cert, given, 'positive')

    def test_bounds_with_renamed_terms(self):
        for bound in ('0<rest<large^2', '0<rest<=large*(large-1)'):
            _, used = self.replay('0<new_root<large', 'new_root*large=rest;large>0;' + bound)
            self.assertIn('product_order', used)

    def test_shift_and_obstruction(self):
        _, used = self.replay('y^2-7!=x^3', '4|x-1', 'positive')
        self.assertIn('residue_obstruction', used)
        _, used = self.replay('not (a | y^2+z^2)', '4|a-3;a>0;gcd(y,z)=1')
        self.assertIn('residue_obstruction', used)

    def test_fractional_gcd_rejected_even_at_verifier_boundary(self):
        # (a,b,y)=(2,1,2) 满足等式，3a/2 和 2 互素。把 3/2 截成 1 会误证。
        gamma = qformula.parse_given('(2*a+1)*b=y^2+1;gcd(a,2)=1')
        node = qshift_search.propose(gamma, qformula.FalseF(), 'positive')
        self.assertIsNotNone(node)
        gamma[1] = qformula.predicate('gcd', {'a': Fraction(3, 2)}, {'': 2}, {'': 1})
        with self.assertRaises(ValueError):
            qshift.verify(node, gamma, 'positive', qformula.FalseF())

    def test_negative_sign_and_malformed_comparison(self):
        gamma = qformula.parse_given('a*b=c;b>0;c>0')
        goal = qformula.parse_formula('a>=0')
        node = qorder_search.propose(gamma, goal, 'integer')
        self.assertIsNotNone(node)
        gamma[2] = qformula.atom({'c': 1}, '<')
        with self.assertRaises(ValueError):
            qorder.verify(node, gamma, 'integer', goal)
        self.assertEqual(qorder._mul_signs({'neg', 'zero'}, {'pos'}), {'neg', 'zero'})

    def test_no_binary_gcd_proposition(self):
        with self.assertRaises(ValueError):
            qformula.formula_from_json({'kind': 'predicate', 'name': 'gcd',
                                        'args': [{'a': '1'}, {'b': '1'}]})


class WitnessGuardTests(unittest.TestCase):
    def test_budget_limits_are_global(self):
        goal = 'forall x. exists y,z. y^3+z^3=x'
        for key, n, counter in (('witness_budget', 5, 'candidates'), ('node_budget', 2, 'nodes')):
            result = qsearch.prove(goal, **{key: n})
            self.assertEqual(result['status'], 'unknown')
            self.assertIsNone(result['certificate'])
            self.assertEqual(result['stats'][counter], n)
            self.assertEqual(result['stats']['reason'], key)

    def test_nonuniform_witness_is_not_a_disproof(self):
        # 隔离还原：未找到统一见证在主搜索内不判否；默认入口的证真
        # 已由 test_kernel_guards 对照覆盖，此处不重复默认用例。
        result = qsearch.prove('∀n. ∃k. k^2<=n and n<(k+1)^2', domain='natural',
                               invariants=False)
        self.assertEqual(result['status'], 'unknown')
        self.assertLessEqual(result['stats']['candidates'], 48)
        self.assertIsNone(result['certificate'])

    def test_identity_filter_and_direct_witness(self):
        result = qsearch.prove('∀n. ∃k. k^2=n', domain='natural')
        self.assertEqual(result['status'], 'unknown')
        self.assertEqual(result['stats']['nodes'], 2)
        goal = '∀n. ∃k. k=n^2+1'
        result = qsearch.prove(goal, witness_budget=1)
        self.assertEqual(result['status'], 'proved')
        self.assertTrue(qcheck.verify(goal, result['certificate']))
