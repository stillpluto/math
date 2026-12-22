"""logicbound 修复回归：内部核验 API 域边界、_degree_reject 误剪、素数定义展开。

真证书均经 qcheck.verify 独立重放；伪同余/伪正性/篡改绑定一律拒绝。
"""
import copy
import unittest

from descent import kernel_route, qcheck, qprime_search, qsearch
from descent.qformula import (And, Atom, Exists, ForAll, Imp, Or, atom,
                              parse_formula, parse_given, prepare, predicate)
from descent.statement import ONE, add, mono, mul


def find_kernel(node):
    if isinstance(node, dict):
        if node.get('rule') == 'kernel_descent':
            return node
        for v in node.values():
            found = find_kernel(v)
            if found is not None:
                return found
    elif isinstance(node, list):
        for v in node:
            found = find_kernel(v)
            if found is not None:
                return found
    return None


def proved(goal, given='', domain='positive', **kw):
    result = qsearch.prove(goal, given, domain, time_budget=8.0, **kw)
    assert result['status'] == 'proved', result
    assert qcheck.verify(goal, result['certificate'], given, domain) is True
    return result['certificate']


class TestInternalApiBoundary(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cert = proved('x^4+y^4!=z^4', '', 'positive')
        cls.node = find_kernel(cls.cert['proof'])
        cls.node_false = find_kernel(
            proved('false', 'x^4+y^4=z^4', 'positive')['proof'])
        cls.cert_int = proved('x^4+y^4!=z^4', 'x>0\ny>0\nz>0', 'integer')
        cls.node_int = find_kernel(cls.cert_int['proof'])
        cls.eq_poly = parse_formula('x^4+y^4=z^4').poly

    def test_genuine_replay_both_entry_points(self):
        gamma, wrapped, params, _ = prepare(parse_formula('x^4+y^4!=z^4'), [])
        self.assertIs(kernel_route.verify(
            self.node, gamma, params, wrapped, 'positive'), True)
        self.assertIsNot(qcheck._Verifier('positive').verify_node(
            self.node, gamma, params, wrapped), False)

    def test_modulus_equality_is_not_a_branch(self):
        # 1^4+2^4=17≡1^4 (mod 16)：该“等式”在正整数下可满足，不得冒充分支等式。
        from descent.qformula import Not
        bad = Not(Atom(self.eq_poly, '=', 16))
        for check in (lambda: kernel_route.verify(
                        self.node_false, (), ('x', 'y', 'z'), bad, 'positive'),
                      lambda: qcheck._Verifier('positive').verify_node(
                        self.node_false, (), ('x', 'y', 'z'), bad)):
            with self.assertRaises(ValueError):
                check()
        self.assertIsNone(kernel_route.plan((), ('x', 'y', 'z'), bad, 'positive'))
        good = Not(Atom(self.eq_poly, '=', 0))
        self.assertIsNotNone(kernel_route.plan(
            (), ('x', 'y', 'z'), good, 'positive'))

    def test_modulus_positive_is_not_strict(self):
        gamma, wrapped, params, _ = prepare(
            parse_formula('x^4+y^4!=z^4'), parse_given('x>0\ny>0\nz>0'))
        bad_gamma = tuple(Atom(g.poly, '>', 5) if isinstance(g, Atom)
                          and g.op == '>' else g for g in gamma)
        for check in (lambda: kernel_route.verify(
                        self.node_int, bad_gamma, params, wrapped, 'integer'),
                      lambda: qcheck._Verifier('integer').verify_node(
                        self.node_int, bad_gamma, params, wrapped)):
            with self.assertRaises(ValueError):
                check()
        self.assertIsNone(kernel_route.plan(bad_gamma, params, wrapped, 'integer'))
        self.assertIsNotNone(kernel_route.plan(gamma, params, wrapped, 'integer'))

    def test_tampered_certificate_rejected(self):
        bad = copy.deepcopy(self.cert)
        find_kernel(bad['proof'])['flip'] = True
        with self.assertRaises(ValueError):
            qcheck.verify('x^4+y^4!=z^4', bad, '', 'positive')


class TestDegreeReject(unittest.TestCase):
    def test_pruning_disabled_by_hidden_premises(self):
        prover = qsearch._Prover('integer', None)
        body = parse_formula('k^2=n')
        w = mono('n')
        self.assertTrue(prover._degree_reject((), body, 'k', w))
        eq = atom(add(mul(mono('n'), mono('t')), ONE, -1), '=')
        self.assertFalse(prover._degree_reject(
            (parse_formula('n>=1'), parse_formula('n<=1')), body, 'k', w))
        hidden = [
            ForAll('t', eq),
            Imp(eq, eq),
            Or(eq, eq),
            Exists('t', eq),
            predicate('is_prime', mono('n')),
            And(atom(mono('n'), '>'), ForAll('t', eq)),
        ]
        for g in hidden:
            self.assertFalse(prover._degree_reject((g,), body, 'k', w), g)

    def test_quantified_premise_regressions(self):
        for goal, given, wb in (
                ('∃k. n*k=1', '∀t. n*t=1', 10),
                ('∀m. ∃k. k^2=n', '∀t. t^2=n', 1)):
            with self.subTest(goal=goal):
                cert = proved(goal, given, 'integer', witness_budget=wb)
                self.assertIsNotNone(cert)


class TestPrimeDefinition(unittest.TestCase):
    def test_def_parts_both_orientations_and_rejects(self):
        both = mono('p')
        for txt in ('∀u,v.((u>0∧v>0∧u*v=p)⇒(u=1∨v=1))',
                    '∀u,v.((u>0∧v>0∧p=u*v)⇒(u=1∨v=1))'):
            self.assertEqual(qprime_search._prime_def_parts(
                parse_given(txt)[0]), both)
        # u^2=u*v 不得冒充 p=u^2（p 含绑定变量）。
        self.assertIsNone(qprime_search._prime_def_parts(parse_given(
            '∀u,v.((u>0∧v>0∧u^2=u*v)⇒(u=1∨v=1))')[0]))
        # 正性/结论原子带模时不得识别为素数因子定义。
        def blocked(poss_mod, cons_mod):
            ante = And(And(atom(mono('u'), '>', poss_mod),
                           atom(mono('v'), '>')),
                       atom(add(mono('p'), mul(mono('u'), mono('v')), -1), '='))
            cons = Or(atom(add(mono('u'), ONE, -1), '=', cons_mod),
                      atom(add(mono('v'), ONE, -1), '='))
            return ForAll('u', ForAll('v', Imp(ante, cons)))
        self.assertIsNone(qprime_search._prime_def_parts(blocked(5, 0)))
        self.assertIsNone(qprime_search._prime_def_parts(blocked(0, 5)))

    def test_reversed_equation_false_branch(self):
        proved('false',
               'p=6\n∀u,v.((u>0∧v>0∧u*v=p)⇒(u=1∨v=1))', 'integer')

    def test_capture_avoidance_factor_names(self):
        # 因子含内层绑定变量名 v：α-改名后第二次代入不得用旧 v。
        proved('v=1∨a=1',
               'p=v*a\nv>0\na>0\n∀u,v.((u>0∧v>0∧p=u*v)⇒(u=1∨v=1))',
               'integer')

    def test_bogus_definition_does_not_prove_false(self):
        result = qsearch.prove(
            'false',
            'p=6\n∀u,v.((u>0∧v>0∧u^2=u*v)⇒(u=1∨v=1))',
            'integer', time_budget=8.0)
        self.assertNotEqual(result['status'], 'proved')


if __name__ == '__main__':
    unittest.main()
