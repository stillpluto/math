"""通用数论搜索 direct/facts：素数分解、整除、gcd 投影、定义展开与篡改拒绝。"""
import time
import unittest
from fractions import Fraction

from descent import qcheck, qformula as q, qprime_search as qp
from descent.qsearch import _Prover, _Timeout, prove as _qprove


def _prover(domain='integer', budget=20.0):
    return _Prover(domain, time.monotonic() + budget)


def _gamma(*texts):
    return tuple(q.parse_formula(t) for t in texts)


def _params(*formulas):
    out = []
    for f in formulas:
        for v in q.free_vars(f):
            if v not in out:
                out.append(v)
    return tuple(out)


def _verify_node(node, gamma, params, goal, domain='integer'):
    # qcheck handler 成功时可能隐式返回 None；以是否抛错为准
    qcheck._Verifier(domain).verify_node(node, gamma, params, goal)
    return True


class TestDirectPrime(unittest.TestCase):
    def test_prime_bound(self):
        gamma = _gamma('is_prime(p)')
        goal = q.parse_formula('p>1')
        node = qp.direct(_prover(), gamma, _params(*gamma, goal), goal)
        self.assertEqual(node, {'rule': 'prime_bound', 'ref': 0})
        self.assertTrue(_verify_node(node, gamma, _params(*gamma, goal), goal))

    def test_prime_split_from_equation(self):
        gamma = _gamma('is_prime(p)', 'p=a*b', 'a>0', 'b>0')
        goal = q.parse_formula('a=1 ∨ b=1')
        params = _params(*gamma, goal)
        node = qp.direct(_prover(), gamma, params, goal)
        self.assertIsNotNone(node)
        self.assertEqual(node['rule'], 'prime_split')
        self.assertEqual(node['ref'], 0)
        self.assertEqual(node['factors'], [{'a': '1'}, {'b': '1'}])
        self.assertEqual(set(node), {'rule', 'ref', 'factors', 'positive', 'equation'})
        self.assertEqual(len(node['positive']), 2)
        self.assertTrue(_verify_node(node, gamma, params, goal))

    def test_prime_split_reversed_equation_and_product_argument(self):
        goal = q.parse_formula('a=1 ∨ b=1')
        for texts in (('is_prime(p)', 'a*b=p', 'a>0', 'b>0'),
                      ('is_prime(a*b)', 'a>0', 'b>0')):
            gamma = _gamma(*texts)
            params = _params(*gamma, goal)
            node = qp.direct(_prover(), gamma, params, goal)
            self.assertIsNotNone(node, texts)
            self.assertEqual(node['rule'], 'prime_split')
            self.assertTrue(_verify_node(node, gamma, params, goal))

    def test_prime_split_swapped_goal_factors(self):
        gamma = _gamma('is_prime(p)', 'p=a*b', 'a>0', 'b>0')
        goal = q.parse_formula('b=1 ∨ a=1')
        params = _params(*gamma, goal)
        node = qp.direct(_prover(), gamma, params, goal)
        self.assertIsNotNone(node)
        self.assertEqual(node['factors'], [{'b': '1'}, {'a': '1'}])
        self.assertTrue(_verify_node(node, gamma, params, goal))

    def test_composite_contradiction(self):
        gamma = _gamma('is_prime(p)', 'p=a*b', 'a>1', 'b>1')
        params = _params(*gamma)
        node = qp.direct(_prover(), gamma, params, q.FalseF())
        self.assertIsNotNone(node)
        self.assertEqual(node['rule'], 'or_elim')
        self.assertEqual(node['premise']['rule'], 'prime_split')
        self.assertTrue(_verify_node(node, gamma, params, q.FalseF()))

    def test_prime_split_tamper_and_missing_positivity(self):
        gamma = _gamma('is_prime(p)', 'p=a*b', 'a>0', 'b>0')
        goal = q.parse_formula('a=1 ∨ b=1')
        params = _params(*gamma, goal)
        node = qp.direct(_prover(), gamma, params, goal)
        bad = dict(node)
        bad['factors'] = [{'a': '1'}, {'a': '1'}]
        with self.assertRaises(ValueError):
            _verify_node(bad, gamma, params, goal)
        # 缺正性前提则不能构造（正整数域中参数本身为正的情形除外）
        gamma2 = _gamma('is_prime(p)', 'p=a*b')
        self.assertIsNone(qp.direct(_prover(), gamma2, _params(*gamma2, goal), goal))

    def test_full_certificate_prime_split(self):
        goal_text = 'a=1 ∨ b=1'
        given = 'is_prime(p); p=a*b; a>0; b>0'
        gamma = q.parse_given(given)
        goal = q.parse_formula(goal_text)
        node = qp.direct(_prover(), gamma, _params(*gamma, goal), goal)
        cert = {'goal': goal_text, 'given': given, 'domain': 'integer',
                'proof': {'kind': 'proved', 'tree': node}}
        self.assertIs(qcheck.verify(goal_text, cert, given=given, domain='integer'), True)


class TestDirectDivides(unittest.TestCase):
    def test_variable_divides_intro(self):
        gamma = _gamma('c=d*q')
        goal = q.parse_formula('d|c')
        params = _params(*gamma, goal)
        node = qp.direct(_prover(), gamma, params, goal)
        self.assertIsNotNone(node)
        self.assertEqual(node['rule'], 'divides_intro')
        self.assertEqual(set(node), {'rule', 'quotient', 'equation'})
        self.assertTrue(_verify_node(node, gamma, params, goal))

    def test_constant_modulus_atom(self):
        gamma = _gamma('c=2*q')
        goal = q.parse_formula('2|c')
        self.assertIsInstance(goal, q.Atom)
        params = _params(*gamma, goal)
        node = qp.direct(_prover(), gamma, params, goal)
        self.assertIsNotNone(node)
        self.assertEqual(node['rule'], 'divides_intro')
        self.assertTrue(_verify_node(node, gamma, params, goal))

    def test_divides_exact_polynomial_quotient(self):
        gamma = _gamma('z>0')
        goal = q.parse_formula('a|(a*b)')
        params = _params(*gamma, goal)
        node = qp.direct(_prover(), gamma, params, goal)
        self.assertIsNotNone(node)
        self.assertTrue(_verify_node(node, gamma, params, goal))

    def test_divides_no_quotient_returns_none(self):
        gamma = _gamma('c=d*q+1')
        goal = q.parse_formula('d|c')
        self.assertIsNone(qp.direct(_prover(), gamma, _params(*gamma, goal), goal))

    def test_eq_combination_polynomial_multiplier(self):
        # atom_proof 的标量组合不够用，需 qcheck eq_combination 的多项式倍式
        gamma = _gamma('x=a')
        # 目标 (x-a)*b = 0，即 x*b-a*b=0
        goal = q.parse_formula('x*b=a*b')
        params = _params(*gamma, goal)
        node = qp.direct(_prover(), gamma, params, goal)
        self.assertIsNotNone(node)
        if node['rule'] == 'eq_combination':
            self.assertEqual(node['terms'][0]['multiplier'], {'b': '1'})
        self.assertTrue(_verify_node(node, gamma, params, goal))


class TestDirectGcdAndDefinition(unittest.TestCase):
    def test_gcd_projection_predicate(self):
        gamma = _gamma('gcd(a,b)=t')
        goal = q.parse_formula('t|a')
        params = _params(*gamma, goal)
        node = qp.direct(_prover(), gamma, params, goal)
        self.assertEqual(node, {'rule': 'gcd_divides', 'ref': 0, 'index': 0})
        self.assertTrue(_verify_node(node, gamma, params, goal))
        goal2 = q.parse_formula('t|b')
        self.assertEqual(qp.direct(_prover(), gamma, params, goal2),
                         {'rule': 'gcd_divides', 'ref': 0, 'index': 1})

    def test_gcd_projection_constant_atom(self):
        gamma = _gamma('gcd(a,b)=3')
        goal = q.parse_formula('3|a')
        node = qp.direct(_prover(), gamma, _params(*gamma, goal), goal)
        self.assertEqual(node, {'rule': 'gcd_divides', 'ref': 0, 'index': 0})
        self.assertTrue(_verify_node(node, gamma, _params(*gamma, goal), goal))

    def test_constant_predicate_value(self):
        for text in ('is_prime(7)', 'gcd(6,4)=2'):
            goal = q.parse_formula(text)
            node = qp.direct(_prover(), (), (), goal)
            self.assertEqual(node, {'rule': 'predicate_value'}, text)
            self.assertTrue(_verify_node(node, (), (), goal))
        goal = q.predicate('divides', {'': Fraction(2)}, {'': Fraction(6)})
        node = qp.direct(_prover(), (), (), goal)
        self.assertEqual(node, {'rule': 'predicate_value'})
        self.assertTrue(_verify_node(node, (), (), goal))
        # 假常值谓词不能证明
        self.assertIsNone(qp.direct(_prover(), (), (), q.parse_formula('is_prime(9)')))

    def test_definition_of_premise(self):
        gamma = _gamma('d|c')
        goal = q.expand_predicate(gamma[0], 'integer', ('d', 'c'))
        node = qp.direct(_prover(), gamma, ('d', 'c'), goal)
        self.assertEqual(node, {'rule': 'definition', 'ref': 0})
        self.assertTrue(_verify_node(node, gamma, ('d', 'c'), goal))

    def test_unfold_with_fake_prover_search(self):
        seen = []

        class Fake:
            domain = 'integer'
            deadline = time.monotonic() + 5

            def atom_proof(self, gamma, params, goal):
                return None

            def search(self, gamma, params, goal):
                seen.append(goal)
                # 重入时应被 unfold 保护挡下
                qp.direct(self, gamma, params, q.predicate('divides', {'d': Fraction(1)}, {}))
                yield {'rule': 'exists_intro', 'witness': {},
                       'proof': {'rule': 'atom', 'evidence': {'method': 'identity'}}}

        goal = q.predicate('divides', {'d': Fraction(1)}, {})
        node = qp.direct(Fake(), (), ('d',), goal)
        self.assertIsNotNone(node)
        self.assertEqual(node['rule'], 'unfold')
        self.assertTrue(_verify_node(node, (), ('d',), goal))
        self.assertEqual(len(seen), 1)

    def test_real_domain_and_expired_deadline_return_none(self):
        gamma = _gamma('is_prime(p)')
        goal = q.parse_formula('p>1')
        self.assertIsNone(qp.direct(_prover('real'), gamma, ('p',), goal))
        prov = _Prover('integer', time.monotonic() - 1)
        self.assertIsNone(qp.direct(prov, gamma, ('p',), goal))
        self.assertEqual(list(qp.facts(prov, gamma, ('p',), goal)), [])


class TestFacts(unittest.TestCase):
    def test_prime_split_fact_relevant(self):
        gamma = _gamma('is_prime(p)', 'p=a*b', 'a>0', 'b>0')
        goal = q.parse_formula('a=1')
        params = _params(*gamma, goal)
        got = list(qp.facts(_prover(), gamma, params, goal))
        splits = [(f, n) for f, n in got if n['rule'] == 'prime_split']
        self.assertEqual(len(splits), 1)
        self.assertEqual(splits[0][0], q.parse_formula('a=1 ∨ b=1'))
        self.assertTrue(_verify_node(splits[0][1], gamma, params, splits[0][0]))

    def test_facts_skip_goal_and_unrelated(self):
        gamma = _gamma('is_prime(p)', 'p=a*b', 'a>0', 'b>0', 'z>0')
        goal = q.parse_formula('z>0')
        params = _params(*gamma, goal)
        self.assertEqual(list(qp.facts(_prover(), gamma, params, goal)), [])
        goal2 = q.parse_formula('a=1 ∨ b=1')
        got = list(qp.facts(_prover(), gamma[:4], _params(*gamma[:4], goal2), goal2))
        self.assertTrue(all(f != goal2 for f, _n in got))

    def test_gcd_projection_facts(self):
        gamma = _gamma('gcd(a,b)=t')
        goal = q.parse_formula('a>0')
        params = _params(*gamma, goal)
        got = list(qp.facts(_prover(), gamma, params, goal))
        proj = [(f, n) for f, n in got if n['rule'] == 'gcd_divides']
        self.assertEqual(len(proj), 1)
        self.assertEqual(proj[0][1]['index'], 0)
        self.assertEqual(proj[0][0], q.parse_formula('t|a'))

    def test_facts_nodes_verify_and_no_duplicates(self):
        gamma = _gamma('is_prime(p)', 'p=a*b', 'a>0', 'b>0', 'gcd(a,b)=t')
        goal = q.parse_formula('a=1 ∨ t>0')
        params = _params(*gamma, goal)
        got = list(qp.facts(_prover(), gamma, params, goal))
        formulas = [f for f, _n in got]
        self.assertEqual(len(formulas), len(set(formulas)))
        for f, n in got:
            self.assertNotIn(f, gamma)
            self.assertNotEqual(f, goal)
            self.assertTrue(_verify_node(n, gamma, params, f), (f, n))


class TestEndToEndAndDiscipline(unittest.TestCase):
    def test_probe_exists_quotient_from_divides(self):
        r = _qprove('exists k. c=d*k', 'd | c', 'integer', time_budget=8.0)
        self.assertEqual(r['status'], 'proved', r)
        self.assertIs(qcheck.verify('exists k. c=d*k', r['certificate'],
                                     given='d | c', domain='integer'), True)

    def test_timeout_propagates_not_swallowed(self):
        class Fake:
            domain = 'integer'
            deadline = time.monotonic() + 5

            def atom_proof(self, gamma, params, goal):
                raise _Timeout()

        gamma = _gamma('x=a', 'x>0')
        with self.assertRaises(_Timeout):
            qp.direct(Fake(), gamma, _params(*gamma), q.FalseF())

    def test_no_unrelated_full_expansion_facts(self):
        # gcd/is_prime 前提与复合 goal 共享变量时，facts 不产 definition 全展开
        gamma = _gamma('gcd(a,b)=t', 'is_prime(p)')
        goal = q.parse_formula('a=1 ∨ p>1')
        params = _params(*gamma, goal)
        rules = [n['rule'] for _f, n in qp.facts(_prover(), gamma, params, goal)]
        self.assertNotIn('definition', rules)


if __name__ == '__main__':
    unittest.main()
