"""第十一阶段 11.5：数学核验器健全性专项回归测试。

每个已发现问题一条永久回归：域交集语义、反例域/整数性、NT 规则
适用条件（审计修复）、NT 子证书绑定、verify_tree 防伪造、
会话累计预算单调、跨策略缓存隔离；另有有界整数性质测试
（域推断对随机界的健全性、模枚举结论对全体剩余类的真值核对）。
"""
import copy
import random
import unittest
from fractions import Fraction

from descent import ntcheck
from descent.ntkernel import prove_fact
from descent.planner_interface import PlannerSession
from descent.proofcheck import domain_after_bound, verify as pc_verify
from descent.proofengine import _initial_domains
from descent.proofplan import prove_tree, verify_tree
from descent.statement import parse_problem
from descent.unified import _RESULT_CACHE, prove_unified
from tests.ntdata import CASES, P, congruent, coprime, divides, efactored, eq

POS3 = {'x': 'posint', 'y': 'posint', 'z': 'posint'}


def _hdr(given, dom='integer', goal='x>=0'):
    return parse_problem(goal, given, dom).header()['given']


def _member(kind, value):
    if kind == 'real':
        return True
    if kind == 'int':
        return value.denominator == 1
    if kind == 'nn':
        return value >= 0
    if kind == 'pos':
        return value > 0
    if kind == 'nnint':
        return value.denominator == 1 and value >= 0
    if kind == 'posint':
        return value.denominator == 1 and value >= 1
    raise AssertionError(kind)


class DomainIntersectionTests(unittest.TestCase):
    def test_negative_lower_bounds_do_not_raise_domain(self):
        cases = [
            ('x>=0', 'x>=-5', 'integer', 'int'),
            ('x>=0', 'x>-5', 'integer', 'int'),
            ('x>=0', 'x>=-5', 'real', 'real'),
            ('x>=0', 'x>=-5', 'natural', 'nnint'),
            ('x>=0', 'x>=0', 'integer', 'nnint'),
            ('x>=1', 'x>=1', 'integer', 'posint'),
            ('x>=0', 'x>=0', 'real', 'nn'),
            ('x>0', 'x>0', 'real', 'pos'),
        ]
        # 分数阈值在整数域下按 ceil/floor 取界（直接对辅助函数断言，
        # 解析器会把 x>=1/2 规范化为整系数形式 2x>=1 故不走此路径）
        self.assertEqual(domain_after_bound('int', '>=', Fraction(1, 2)), 'posint')
        self.assertEqual(domain_after_bound('int', '>', Fraction(-1, 2)), 'nnint')
        self.assertEqual(domain_after_bound('int', '>=', Fraction(-5)), 'int')
        for goal, given, dom, expected in cases:
            problem = parse_problem(goal, given, dom)
            self.assertEqual(_initial_domains(problem)['x'], expected,
                             (goal, given, dom))

    def test_multiple_bounds_intersect_not_overwrite(self):
        problem = parse_problem('x>=0', 'x>=-5, x>=2', 'integer')
        self.assertEqual(_initial_domains(problem)['x'], 'posint')
        problem = parse_problem('x>=0', 'x>=2, x>=-5', 'integer')
        self.assertEqual(_initial_domains(problem)['x'], 'posint')
        problem = parse_problem('x>=0', 'x>=0, x>=-5', 'integer')
        self.assertEqual(_initial_domains(problem)['x'], 'nnint')
        problem = parse_problem('x>=0', 'x>=-5, x>=-1', 'real')
        self.assertEqual(_initial_domains(problem)['x'], 'real')

    def test_domain_after_bound_property(self):
        # 性质: 任何满足下界且属于原域的样本值必须属于推断域
        rng = random.Random(20260222)
        samples = [Fraction(n, 2) for n in range(-12, 13)]
        for _ in range(300):
            kind = rng.choice(['real', 'int', 'nn', 'nnint', 'pos', 'posint'])
            op = rng.choice(['>=', '>'])
            threshold = Fraction(rng.randint(-8, 8), rng.choice([1, 1, 2]))
            inferred = domain_after_bound(kind, op, threshold)
            for value in samples:
                if not _member(kind, value):
                    continue
                if op == '>=' and not value >= threshold:
                    continue
                if op == '>' and not value > threshold:
                    continue
                self.assertTrue(_member(inferred, value),
                                (kind, op, threshold, inferred, value))

    def test_forged_certificate_negative_bound_rejected(self):
        result = prove_unified('x>=0', 'x>=0', 'integer', time_budget=10,
                               level='A')
        self.assertEqual(result['status'], 'proved')
        forged = dict(result['certificate'])
        forged['given'] = _hdr('x>=-5')
        with self.assertRaises(Exception):
            pc_verify('x>=0', forged, 'x>=-5', 'integer')


class CounterexampleDomainTests(unittest.TestCase):
    def _cert(self, goal, dom, values):
        return {'goal': goal, 'given': _hdr('', dom, goal), 'domain': dom,
                'proof': {'rule': 'counterexample', 'values': values}}

    def test_fractional_counterexample_for_integer_domain_rejected(self):
        cert = self._cert('x>=0', 'integer', {'x': '-1/2'})
        with self.assertRaises(Exception):
            pc_verify('x>=0', cert, '', 'integer')

    def test_negative_counterexample_for_positive_domain_rejected(self):
        cert = self._cert('x>0', 'positive', {'x': '-1'})
        with self.assertRaises(Exception):
            pc_verify('x>0', cert, '', 'positive')

    def test_zero_counterexample_for_positive_domain_rejected(self):
        # x=0 同时使目标 x>=1 为假，唯一拦截理由应是正整数域
        cert = self._cert('x>=1', 'positive', {'x': '0'})
        with self.assertRaises(Exception):
            pc_verify('x>=1', cert, '', 'positive')

    def test_legitimate_counterexamples_accepted(self):
        pc_verify('x>=0', self._cert('x>=0', 'integer', {'x': '-1'}),
                  '', 'integer')
        pc_verify('x>=2', self._cert('x>=2', 'positive', {'x': '1'}),
                  '', 'positive')


class NtAuditRuleTests(unittest.TestCase):
    DOM = {'x': 'posint', 'y': 'posint'}

    def test_coprime_dvd_constant_one_rejected(self):
        cp = coprime({'x': 1}, {'y': 1})
        self.assertIsNone(ntcheck.derive(
            'contradiction_coprime_dvd',
            [cp, divides({'': 1}, {'x': 1}), divides({'': 1}, {'y': 1})],
            {}, self.DOM))
        self.assertEqual(ntcheck.derive(
            'contradiction_coprime_dvd',
            [cp, divides({'': 2}, {'x': 1}), divides({'': 2}, {'y': 1})],
            {}, self.DOM), {'kind': 'false'})

    def test_unnormalized_congruent_contradiction_rejected(self):
        c1 = {'kind': 'congruent', 'expr': P({'x': 1}), 'modulus': 3, 'residue': 1}
        c4 = {'kind': 'congruent', 'expr': P({'x': 1}), 'modulus': 3, 'residue': 4}
        self.assertIsNone(ntcheck.derive('contradiction_congruent', [c1, c4],
                                         {}, self.DOM))

    def test_gcd_eq_of_bound_requires_exact_bound_and_exprs(self):
        gb = {'kind': 'gcd_dvd', 'a': P({'x': 1}), 'b': P({'y': 1}),
              'bound': P({'': 6})}
        self.assertIsNone(ntcheck.derive(
            'gcd_eq_of_bound',
            [gb, divides({'': 2}, {'x': 1}), divides({'': 2}, {'y': 1})],
            {'value': 2}, self.DOM))
        gb2 = dict(gb, bound=P({'': 2}))
        self.assertIsNone(ntcheck.derive(
            'gcd_eq_of_bound',
            [gb2, divides({'': 2}, {'x': 1}), divides({'': 2}, {'x': 1})],
            {'value': 2}, self.DOM))

    def test_composite_or_one_prime_parameter_rejected(self):
        fact = divides({'': 4}, {'x': 1})
        self.assertIsNone(ntcheck.derive(
            'valuation_ge_of_dvd', [fact], {'prime': 1, 'bound': 1}, self.DOM))
        self.assertIsNone(ntcheck.derive(
            'valuation_ge_of_dvd', [fact], {'prime': 4, 'bound': 1}, self.DOM))
        self.assertIsNotNone(ntcheck.derive(
            'valuation_ge_of_dvd', [fact], {'prime': 2, 'bound': 2}, self.DOM))

    def test_mod_enum_negative_modulus_rejected(self):
        aux = {'prime': 3, 'enum_modulus': -3, 'expr': P({'x': 1}),
               'variables': ['x', 'y']}
        self.assertIsNone(ntcheck.derive(
            'mod_enum_not_divides', [eq({'xx': 1, 'yy': -1})], aux,
            {'x': 'int', 'y': 'int'}))

    def test_even_power_extract_requires_sign_premise(self):
        factored = efactored([{'x': -1}, {'y': -1}], {'xy': 1})
        pp = {'kind': 'perfect_power', 'expr': P({'xy': 1}), 'power': 2}
        cneg = coprime({'x': -1}, {'y': -1})
        self.assertIsNone(ntcheck.derive(
            'perfect_power_extract', [factored, pp, cneg],
            {'factor_index': 0}, self.DOM))
        # int 域下该结论本身不可证（x=y=-1, z=1 满足前提但 x 非平方）
        self.assertIsNone(ntcheck.derive(
            'perfect_power_extract', [factored, pp, cneg], {'factor_index': 0},
            {'x': 'int', 'y': 'int', 'z': 'int'}))

    def test_dvd_of_pow_zero_power_rejected(self):
        fact = divides({'': 16}, {'xxxx': 1})
        self.assertIsNone(ntcheck.derive(
            'dvd_of_pow_dvd', [fact],
            {'power': 0, 'divisor': P({'': 2}), 'expr': P({'x': 1})}, self.DOM))

    def test_minimal_rules_reject_positive_real_domain(self):
        e3 = eq({'xxx': 1, 'yyy': 1, 'zzz': -1})
        mf = {'kind': 'minimal_solution', 'poly': P({'xxx': 1, 'yyy': 1, 'zzz': -1})}
        aux = {'a': 'x', 'b': 'y', 'c': 'z', 'exponent': 3}
        self.assertIsNone(ntcheck.derive(
            'coprime_of_minimal_solution', [e3, mf], aux,
            {'x': 'pos', 'y': 'pos', 'z': 'pos'}))


class NtCertificateMutationTests(unittest.TestCase):
    def _cert(self, name, mode='F'):
        case = next(c for c in CASES if c['name'] == name)
        result = prove_fact(case['target'], case['givens'], case['domains'],
                            time_budget=15, mode=mode)
        self.assertEqual(result['status'], 'proved', name)
        ntcheck.verify(result['certificate'])
        return case, result['certificate']

    def test_domain_downgrade_rejected(self):
        _case, cert = self._cert('divides_of_square_eq')
        bad = copy.deepcopy(cert)
        bad['domains']['x'] = 'int'  # 原域 posint；结论仍可能成立但绑定须一致
        with self.assertRaises(Exception):
            ntcheck.verify(bad, expected_domains=dict(cert['domains']))

    def test_step_fact_coefficient_tamper_rejected(self):
        _case, cert = self._cert('congruent_linear')
        bad = copy.deepcopy(cert)
        tampered = False
        for step in bad['steps']:
            fact = step['fact']
            for key in ('poly', 'expr'):
                if isinstance(fact.get(key), dict) and fact[key]:
                    term = sorted(fact[key])[0]
                    fact[key][term] = str(Fraction(fact[key][term]) + 1)
                    tampered = True
                    break
            if tampered:
                break
        self.assertTrue(tampered)
        with self.assertRaises(Exception):
            ntcheck.verify(bad)

    def test_premise_index_out_of_range_rejected(self):
        _case, cert = self._cert('valuation_product')
        bad = copy.deepcopy(cert)
        bad['steps'][0]['premises'] = [len(bad['givens']) + 100]
        with self.assertRaises(Exception):
            ntcheck.verify(bad)

    def test_aux_residue_tamper_rejected_when_present(self):
        _case, cert = self._cert('congruent_linear')
        bad = copy.deepcopy(cert)
        hits = 0
        for step in bad['steps']:
            aux = step.get('aux', {})
            if 'residue' in aux:
                aux['residue'] = int(aux['residue']) + 1
                hits += 1
        if hits:
            with self.assertRaises(Exception):
                ntcheck.verify(bad)

    def test_tampered_minimal_cert_domains_rejected(self):
        e3 = eq({'xxx': 1, 'yyy': 1, 'zzz': -1})
        mf = {'kind': 'minimal_solution', 'poly': P({'xxx': 1, 'yyy': 1, 'zzz': -1})}
        cp = {'kind': 'coprime', 'a': P({'x': 1}), 'b': P({'y': 1})}
        cert = {'givens': [e3, mf],
                'domains': {'x': 'posint', 'y': 'posint', 'z': 'posint'},
                'steps': [{'rule': 'coprime_of_minimal_solution', 'fact': cp,
                           'premises': [0, 1],
                           'aux': {'a': 'x', 'b': 'y', 'c': 'z', 'exponent': 3}}],
                'target': 2}
        ntcheck.verify(cert)  # 正控制
        with self.assertRaises(Exception):
            ntcheck.verify(cert, expected_domains={'x': 'int', 'y': 'int',
                                                    'z': 'int'})


class VerifyTreeForgeryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tree = prove_tree([eq({'xx': 1, 'yy': 1, 'zz': -3})],
                              {'kind': 'false'}, POS3, time_budget=20)

    def assertRejected(self, tree):
        ok, fully, errors = verify_tree(tree)
        self.assertFalse(fully)
        self.assertTrue(errors, '伪造变体必须产生结构错误')

    def test_genuine_tree_accepted(self):
        ok, fully, errors = verify_tree(copy.deepcopy(self.tree))
        self.assertTrue(ok and fully, errors)

    def test_leaf_certificate_removed_rejected(self):
        tree = copy.deepcopy(self.tree)
        leaf = next(n for n in tree['nodes'] if n.get('certificate'))
        leaf['certificate'] = None
        self.assertRejected(tree)

    def test_status_only_goal_rejected(self):
        tree = {'kind': 'root', 'givens': [eq({'xx': 1, 'yy': 1, 'zz': -3})],
                'target': {'kind': 'false'}, 'domains': dict(POS3), 'root': 0,
                'nodes': [{'id': 0, 'kind': 'goal', 'goal': {'kind': 'false'},
                           'context': [eq({'xx': 1, 'yy': 1, 'zz': -3})],
                           'domains': dict(POS3), 'status': 'proved',
                           'children': []}],
                'status': 'proved'}
        ok, fully, errors = verify_tree(tree)
        self.assertFalse(ok)
        self.assertFalse(fully)
        self.assertTrue(errors)

    def test_leaf_status_downgrade_rejected(self):
        tree = copy.deepcopy(self.tree)
        leaf = next(n for n in tree['nodes'] if n.get('certificate'))
        leaf['status'] = 'unknown'  # 根仍声称 proved，但依据不足
        self.assertRejected(tree)

    def test_context_fact_dropped_rejected(self):
        tree = copy.deepcopy(self.tree)
        leaf = next(n for n in tree['nodes'] if n.get('certificate'))
        leaf['context'] = leaf['context'][:-1]
        self.assertRejected(tree)

    def test_node_domains_tampered_rejected(self):
        tree = copy.deepcopy(self.tree)
        leaf = next(n for n in tree['nodes'] if n.get('certificate'))
        leaf['domains'] = dict(leaf['domains'], x='int')
        self.assertRejected(tree)

    def test_root_givens_tampered_rejected(self):
        tree = copy.deepcopy(self.tree)
        tree['givens'][0]['poly']['xx'] = '2'
        self.assertRejected(tree)

    def test_primitive_child_certificate_removed_rejected(self):
        tree = copy.deepcopy(self.tree)
        prim = next((n for n in tree['nodes']
                     if n['kind'] == 'primitive_reduction'), None)
        if prim is not None and prim['children']:
            child = tree['nodes'][prim['children'][0]]
            child['certificate'] = None
            self.assertRejected(tree)


class SessionBudgetMonotonicTests(unittest.TestCase):
    def test_counters_and_deadline_do_not_roll_back(self):
        session = PlannerSession([eq({'xx': 1, 'yy': 1, 'zz': -3})],
                                 {'kind': 'false'}, POS3, time_budget=20)
        session.step()
        session.step()
        snap = session.snapshot()
        session.step()
        session.step()
        before = session.stats()
        session.restore(snap)
        after = session.stats()
        self.assertGreaterEqual(after['leaf_calls'], before['leaf_calls'])
        self.assertGreaterEqual(after['formal_spent_s'],
                                before['formal_spent_s'])
        self.assertGreaterEqual(after['cumulative_steps'],
                                before['cumulative_steps'])
        self.assertLessEqual(session._planner.deadline,
                             session._hard_deadline + 1e-9)
        session.backtrack()
        later = session.stats()
        self.assertGreaterEqual(later['cumulative_steps'],
                                after['cumulative_steps'])


class CacheIsolationTests(unittest.TestCase):
    def test_no_cross_level_cache_pollution(self):
        _RESULT_CACHE.clear()
        rb = prove_unified('x^2!=2*y^2', '', 'positive', time_budget=25,
                           level='B')
        self.assertEqual(rb['status'], 'proved')
        ra = prove_unified('x^2!=2*y^2', '', 'positive', time_budget=15,
                           level='A')
        self.assertNotEqual(ra['status'], 'proved')
        self.assertFalse(ra['stats'].get('cache_hit'))


class ModEnumPropertyTests(unittest.TestCase):
    def test_mod_enum_conclusion_matches_brute_force(self):
        rng = random.Random(115)
        checked = 0
        for _trial in range(120):
            coeffs = [rng.randint(-2, 2) for _ in range(3)]
            eq_poly = {'xx': coeffs[0], 'yy': coeffs[1], '': coeffs[2]}
            eq_poly = {k: v for k, v in eq_poly.items() if v}
            if not eq_poly:
                continue
            premise = eq(eq_poly)
            expr = {'x': rng.randint(-2, 2), 'y': rng.randint(-2, 2)}
            expr = {k: v for k, v in expr.items() if v}
            if not expr:
                continue
            enum_modulus = rng.choice([4, 8, 9])
            claimed = rng.choice([d for d in (2, 3, 4)
                                  if enum_modulus % d == 0])
            # 先由枚举求真值残数集合，再以其中任意残数调用 derive
            residues = set()
            for xv in range(enum_modulus):
                for yv in range(enum_modulus):
                    env = {'x': xv, 'y': yv}
                    val = sum(c * (xv ** k.count('x')) * (yv ** k.count('y'))
                              for k, c in eq_poly.items())
                    if val % enum_modulus:
                        continue
                    eval_expr = sum(c * (xv ** k.count('x')) * (yv ** k.count('y'))
                                    for k, c in expr.items())
                    residues.add(eval_expr % claimed)
            if len(residues) != 1:
                continue
            residue = residues.pop()
            aux = {'enum_modulus': enum_modulus, 'modulus': claimed,
                   'residue': residue, 'expr': P(expr),
                   'variables': ['x', 'y']}
            derived = ntcheck.derive('mod_enum_congruent', [premise], aux,
                                     {'x': 'int', 'y': 'int'})
            self.assertEqual(derived, congruent(expr, claimed, residue))
            checked += 1
        self.assertGreaterEqual(checked, 20)


if __name__ == '__main__':
    unittest.main()
