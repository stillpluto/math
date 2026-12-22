"""product_order 通用乘积序推理：搜索-核验一致性、负测与篡改。"""
import ast
import copy
import json
import time
import unittest
from fractions import Fraction
from pathlib import Path

from descent.qformula import atom, parse_formula, predicate
from descent.qorder import sign_set, verify
from descent.qorder_search import find_sign_evidence, propose, prove_positive
from descent.statement import mono, mul


def gamma_of(*texts):
    return tuple(parse_formula(t) for t in texts)


def prove(texts, goal_text, domain='integer', gamma=None):
    gamma = gamma_of(*texts) if gamma is None else gamma
    goal = parse_formula(goal_text)
    node = propose(gamma, goal, domain)
    if node is not None:
        assert verify(node, gamma, domain, goal) is True
    return gamma, goal, node


class TestProductOrderPositive(unittest.TestCase):
    def test_direct_positive(self):
        _, _, node = prove(("a*b=c", "b>0", "c>0"), "a>0")
        self.assertIsNotNone(node)
        self.assertEqual(node['rule'], 'product_order')

    def test_flipped_and_coefficient_equality(self):
        _, _, node = prove(("c=2*a*b", "b>0", "c>0"), "a>0")
        self.assertIsNotNone(node)

    def test_coefficient_goal(self):
        _, _, node = prove(("a*b=c", "b>0", "c>0"), "2*a>0")
        self.assertIsNotNone(node)

    def test_bound_by_square(self):
        _, _, node = prove(("a*b=c", "b>0", "c<b^2"), "a<b")
        self.assertIsNotNone(node)

    def test_bound_by_b_times_b_minus_1_positive_domain(self):
        _, _, node = prove(("a*b=c", "c<=b*(b-1)"), "a<b", domain='positive')
        self.assertIsNotNone(node)

    def test_bound_by_b_times_b_minus_1_with_lower_bound(self):
        _, _, node = prove(("a*b=c", "c<=b*(b-1)", "b>=1"), "a<b")
        self.assertIsNotNone(node)

    def test_weak_goal(self):
        _, _, node = prove(("a*b=c", "b>0", "c>=0"), "a>=0")
        self.assertIsNotNone(node)

    def test_both_negative(self):
        _, _, node = prove(("a*b=c", "b<0", "c<0"), "a>0")
        self.assertIsNotNone(node)

    def test_equality_substitution_for_factor_sign(self):
        _, _, node = prove(("a*d=c", "d=b", "b>0", "c>0"), "a>0")
        self.assertIsNotNone(node)

    def test_product_same_sign_factor(self):
        _, _, node = prove(("a*(x*y)=c", "x>0", "y>0", "c>0"), "a>0")
        self.assertIsNotNone(node)

    def test_polynomial_factor_and_goal(self):
        _, _, node = prove(("(a+b)*c=d", "c>0", "d>0"), "a+b>0")
        self.assertIsNotNone(node)

    def test_predicate_in_gamma_does_not_block(self):
        base = gamma_of("a*b=c", "b>0", "c>0")
        gamma = base + (predicate('gcd', mono('a'), mono('b'), {'': Fraction(1)}),)
        _, _, node = prove((), "a>0", gamma=gamma)
        self.assertIsNotNone(node)

    def test_json_roundtrip(self):
        gamma, goal, node = prove(("a*b=c", "b>0", "c>0"), "a>0")
        node2 = json.loads(json.dumps(node))
        self.assertIs(verify(node2, gamma, 'integer', goal), True)

    def test_sign_evidence_helpers(self):
        gamma = gamma_of("x>0", "y>0")
        ev = find_sign_evidence(mul(mono('x'), mono('y')), gamma, 'integer')
        self.assertIsNotNone(ev)
        self.assertEqual(sign_set(ev, gamma, 'integer', params=('x', 'y')),
                         frozenset({'pos'}))
        gamma2 = gamma_of("x>=0")
        ev2 = find_sign_evidence({'xx': Fraction(1)}, gamma2, 'natural', strict=False)
        self.assertIsNotNone(ev2)
        self.assertEqual(sign_set(ev2, gamma2, 'natural', params=('x',)),
                         frozenset({'zero', 'pos'}))


class TestProductOrderNegative(unittest.TestCase):
    def _valid(self):
        return prove(("a*b=c", "b>0", "c>0"), "a>0")

    def test_missing_product_sign_returns_none(self):
        # 不得假定差多项式/积为正：没有 c 的符号就不能推出 a>0
        gamma, goal, node = prove(("a*b=c", "b>0"), "a>0")
        self.assertIsNone(node)

    def test_non_strict_factor_returns_none(self):
        _, _, node = prove(("a*b=c", "b>=0", "c>0"), "a>0")
        self.assertIsNone(node)

    def test_equality_goal_returns_none(self):
        _, _, node = prove(("a*b=c", "b>0", "c>0"), "a=b")
        self.assertIsNone(node)

    def test_wrong_direction_returns_none(self):
        _, _, node = prove(("a*b=c", "b>0", "c>0"), "a<0")
        self.assertIsNone(node)

    def test_weak_node_does_not_verify_strict_goal(self):
        gamma = gamma_of("a*b=c", "b>0", "c>=0")
        node = propose(gamma, parse_formula("a>=0"), 'integer')
        self.assertIsNotNone(node)
        with self.assertRaises(ValueError):
            verify(node, gamma, 'integer', parse_formula("a>0"))

    def test_tampered_y_rejected(self):
        gamma, goal, node = self._valid()
        bad = copy.deepcopy(node)
        bad['y'] = {'c': '1'}
        with self.assertRaises(ValueError):
            verify(bad, gamma, 'integer', goal)

    def test_tampered_product_coeff_rejected(self):
        gamma, goal, node = self._valid()
        if not node['product_terms']:
            # 直接恒等情形没有乘积项：改 z 的系数使恒等式失效
            bad = copy.deepcopy(node)
            bad['z'] = {'c': '1'}
        else:
            bad = copy.deepcopy(node)
            bad['product_terms'][0]['coeff'] = '2'
        with self.assertRaises(ValueError):
            verify(bad, gamma, 'integer', goal)

    def test_tampered_sign_ref_and_coeff_rejected(self):
        gamma, goal, node = self._valid()
        bad = copy.deepcopy(node)
        bad['z_sign']['evidence']['terms'][0]['coeff'] = '2'
        with self.assertRaises(ValueError):
            verify(bad, gamma, 'integer', goal)
        bad2 = copy.deepcopy(node)
        bad2['y_sign']['evidence']['terms'][0]['ref'] = 99
        with self.assertRaises(ValueError):
            verify(bad2, gamma, 'integer', goal)

    def test_noncanonical_coeff_and_extra_field_rejected(self):
        gamma, goal, node = self._valid()
        bad = copy.deepcopy(node)
        bad['y_sign']['evidence']['terms'][0]['coeff'] = '1/1'
        with self.assertRaises(ValueError):
            verify(bad, gamma, 'integer', goal)
        bad2 = copy.deepcopy(node)
        bad2['extra'] = 'tamper'
        with self.assertRaises(ValueError):
            verify(bad2, gamma, 'integer', goal)

    def test_wrong_goal_and_domain_rejected(self):
        gamma, goal, node = self._valid()
        with self.assertRaises(ValueError):
            verify(node, gamma, 'integer', parse_formula("b>0"))
        gamma2, goal2, node2 = prove(("a*b=c", "c<=b*(b-1)"), "a<b", domain='positive')
        self.assertIsNotNone(node2)
        with self.assertRaises(ValueError):
            verify(node2, gamma2, 'integer', goal2)

    def test_verifier_does_not_import_search(self):
        src = Path(__file__).resolve().parent.parent / 'descent' / 'qorder.py'
        tree = ast.parse(src.read_text(encoding='utf-8'))
        imported = set()
        for n in ast.walk(tree):
            if isinstance(n, ast.Import):
                imported.update(a.name.split('.')[0] for a in n.names)
            elif isinstance(n, ast.ImportFrom) and n.module:
                imported.add(n.module.split('.')[-1])
        self.assertNotIn('qorder_search', imported)
        self.assertNotIn('qsearch', imported)


class TestDeadlineAndPositive(unittest.TestCase):
    def test_future_deadline_finds_node(self):
        gamma, goal, _ = prove(("a*b=c", "b>0", "c>0"), "a>0")
        node = propose(gamma, goal, 'integer', deadline=time.monotonic() + 5)
        self.assertIsNotNone(node)
        self.assertIs(verify(node, gamma, 'integer', goal), True)

    def test_expired_and_invalid_deadline_return_none(self):
        gamma = gamma_of("a*b=c", "b>0", "c>0")
        goal = parse_formula("a>0")
        self.assertIsNone(propose(gamma, goal, 'integer', deadline=time.monotonic() - 1))
        self.assertIsNone(propose(gamma, goal, 'integer', deadline='soon'))
        self.assertIsNone(propose(gamma, goal, 'integer', deadline=float('inf')))
        self.assertIsNone(find_sign_evidence({'b': 1}, gamma, 'integer',
                                             deadline=time.monotonic() - 1))
        self.assertIsNone(prove_positive({'a': 1}, gamma, 'integer',
                                         deadline=time.monotonic() - 1))

    def test_tiny_deadline_returns_quickly(self):
        gamma = gamma_of("a*b=c", "b>0")  # 无符号依据，不可能题
        goal = parse_formula("a>0")
        start = time.monotonic()
        node = propose(gamma, goal, 'integer', deadline=start + 0.05)
        self.assertIsNone(node)
        self.assertLess(time.monotonic() - start, 1.0)

    def test_prove_positive_strict_atom(self):
        gamma = gamma_of("a*b=c", "b>0", "c>0")
        node = prove_positive({'a': Fraction(1)}, gamma, 'integer',
                              deadline=time.monotonic() + 5)
        self.assertIsNotNone(node)
        self.assertEqual(node['rule'], 'product_order')
        self.assertIs(verify(node, gamma, 'integer', atom({'a': Fraction(1)}, '>')), True)
        node2 = prove_positive(parse_formula("a>0"), gamma, 'integer')
        self.assertIsNotNone(node2)

    def test_prove_positive_rejects_weak_or_unprovable(self):
        gamma = gamma_of("a*b=c", "b>0", "c>0")
        self.assertIsNone(prove_positive(parse_formula("a>=0"), gamma, 'integer'))
        self.assertIsNone(prove_positive({'b': Fraction(1)}, gamma_of("b>=0"), 'integer'))
        self.assertIsNone(prove_positive({}, gamma, 'integer'))


if __name__ == '__main__':
    unittest.main()
