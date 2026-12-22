"""第十九阶段：数论见证作用域回归。

四种引入规则（extract_root / substitute_mod / extract_alloc_root /
quotient_substitute）只能引入新的整数见证：aux['domain'] 与证书
预声明都不得把见证加强为 posint 等；见证不得冒充外层/givens/此前
步骤已有的变量；前提须为整数域、整系数与合法幂次。
"""
import copy
import unittest

from descent import ntcheck
from descent.ntkernel import prove_fact
from tests.ntdata import CASES, P, congruent, divides, eq, perfect_power


def _alloc(expr, power, const):
    return {'kind': 'alloc_power', 'expr': P(expr), 'power': power,
            'constant': P({'': const})}


def _cert(givens, domains, steps, target=None):
    return {'givens': givens, 'domains': domains, 'steps': steps,
            'target': len(givens) + len(steps) - 1 if target is None else target}


def _step(rule, fact, premises, aux):
    return {'rule': rule, 'fact': fact, 'premises': premises, 'aux': aux}


class IntroducingDomainTests(unittest.TestCase):
    def test_extract_root_forged_posint_rejected(self):
        # 原缺陷复现：perfect_power({},2) + new_var u domain posint
        fact = {'kind': 'eq', 'poly': {'uu': '-1'}}
        given = [{'kind': 'perfect_power', 'expr': {}, 'power': 2}]
        aux = {'new_var': 'u', 'domain': 'posint'}
        self.assertIsNone(ntcheck.derive('extract_root', given, aux, {}))
        cert = _cert(given, {}, [_step('extract_root', fact, [0], aux)])
        with self.assertRaises(ntcheck.InvalidProof):
            ntcheck.verify(cert)

    def test_four_rules_reject_domain_strengthening(self):
        cases = [
            ('extract_root', [perfect_power({'xx': 1}, 2)], {'x': 'int'},
             {'kind': 'eq', 'poly': P({'xx': 1, 'uu': -1})}),
            ('substitute_mod', [congruent({'x': 1}, 3, 1)], {'x': 'int'},
             {'kind': 'eq', 'poly': P({'x': 1, 't': -3, '': -1})}),
            ('extract_alloc_root', [_alloc({'x': 1}, 2, 1)], {'x': 'int'},
             {'kind': 'eq', 'poly': P({'x': 1, 'uu': -1})}),
            ('quotient_substitute', [divides({'': 2}, {'x': 1})], {'x': 'int'},
             {'kind': 'eq', 'poly': P({'x': 1, 't': -2})}),
        ]
        for rule, givens, domains, fact in cases:
            for forged in ('posint', 'nnint', 'nn', 'pos'):
                aux = {'new_var': 'u' if 'uu' in str(fact) else 't',
                       'domain': forged}
                with self.subTest(rule=rule, domain=forged):
                    self.assertIsNone(
                        ntcheck.derive(rule, givens, aux, domains))
        # 正控制：不带域（或显式 int）时四规则都只引入整数见证并可重放
        for rule, givens, domains, fact in cases:
            aux = {'new_var': 'u' if 'uu' in str(fact) else 't'}
            with self.subTest(rule=rule, control=True):
                self.assertEqual(
                    ntcheck.derive(rule, givens, aux, domains), fact)
                ntcheck.verify(_cert(givens, domains,
                                     [_step(rule, fact, [0], aux)]))

    def test_no_posint_downstream_from_introduced_root(self):
        steps = [
            _step('extract_root', eq({'xx': 1, 'uu': -1}), [0], {'new_var': 'u'}),
            _step('nonzero_of_posint_coeff',
                  {'kind': 'nonzero', 'poly': P({'u': 1})}, [],
                  {'poly': P({'u': 1})}),
        ]
        cert = _cert([perfect_power({'xx': 1}, 2)], {'x': 'int'}, steps)
        with self.assertRaises(ntcheck.InvalidProof):
            ntcheck.verify(cert)


class FreshnessScopeTests(unittest.TestCase):
    def _extract_cert(self, new_var, domains, aux=None):
        fact = {'kind': 'eq', 'poly': P({'xx': 1, new_var * 2: -1})}
        return _cert([perfect_power({'xx': 1}, 2)], domains,
                     [_step('extract_root', fact, [0],
                            aux or {'new_var': new_var})])

    def test_outer_variable_cannot_be_witness(self):
        cert = self._extract_cert('u', {'x': 'int'})
        # 外层作用域已有 u（哪怕局部 givens/声明里没有），不得冒充新见证
        with self.assertRaises(ntcheck.InvalidProof):
            ntcheck.verify(cert, expected_domains={'x': 'int', 'u': 'posint'})
        ntcheck.verify(cert, expected_domains={'x': 'int'})

    def test_given_and_premise_variables_cannot_be_witness(self):
        cert = self._extract_cert('x', {'x': 'int'})
        cert['steps'][0]['fact'] = {'kind': 'eq', 'poly': {}}
        with self.assertRaises(ntcheck.InvalidProof):
            ntcheck.verify(cert)
        self.assertIsNone(ntcheck.derive(
            'extract_root', [perfect_power({'xx': 1}, 2)], {'new_var': 'x'},
            {'x': 'int'}))

    def test_predeclared_strengthened_domain_rejected(self):
        cert = self._extract_cert('u', {'x': 'int', 'u': 'posint'})
        with self.assertRaises(ntcheck.InvalidProof):
            ntcheck.verify(cert)

    def test_predeclared_introduced_int_kept_for_extracted_certs(self):
        # bidir 提取证书把已引入见证写回 domains（int）：局部重放须兼容，
        # 但外层已有同名变量时仍拒绝（局部/外层显式区分）。
        cert = self._extract_cert('u', {'x': 'int', 'u': 'int'})
        ntcheck.verify(cert, expected_domains={'x': 'int'})
        with self.assertRaises(ntcheck.InvalidProof):
            ntcheck.verify(cert, expected_domains={'x': 'int', 'u': 'int'})

    def test_prior_step_use_blocks_later_introduction(self):
        steps = [
            _step('eq_multiply', eq({'xu': 1}), [0],
                  {'factor': P({'u': 1})}),
            _step('extract_root', eq({'xx': 1, 'uu': -1}), [1],
                  {'new_var': 'u'}),
        ]
        cert = _cert([eq({'x': 1}), perfect_power({'xx': 1}, 2)],
                     {'x': 'int', 'u': 'int'}, steps, target=3)
        with self.assertRaises(ntcheck.InvalidProof):
            ntcheck.verify(cert)

    def test_branch_cannot_introduce_outer_variable(self):
        nonzero_x = {'kind': 'nonzero', 'poly': P({'x': 1})}
        givens = [nonzero_x, perfect_power({'xx': 1}, 2),
                  congruent({'x': 1}, 3, 0), congruent({'x': 1}, 3, 1)]

        def branch(residue):
            vm = {'kind': 'valuation_mod', 'prime': 2, 'expr': P({'x': 1}),
                  'modulus': 2, 'residue': residue}
            steps = [
                _step('extract_root', eq({'xx': 1, 'uu': -1}), [1],
                      {'new_var': 'u'}),
                _step('contradiction_congruent', {'kind': 'false'}, [2, 3], {}),
            ]
            return _cert(givens + [vm], {'x': 'posint', 'u': 'int'}, steps,
                         target=6)

        step = _step('case_false', {'kind': 'false'}, [0],
                     {'prime': 2, 'expr': P({'x': 1}), 'modulus': 2,
                      'branches': {'0': branch(0), '1': branch(1)}})
        cert = _cert(givens, {'x': 'posint'}, [step])
        # u 是分支局部见证（外层只有 x）时合法
        ntcheck.verify(cert, expected_domains={'x': 'posint'})
        # u 已属外层作用域时分支不得借它冒充新变量
        with self.assertRaises(ntcheck.InvalidProof):
            ntcheck.verify(copy.deepcopy(cert),
                           expected_domains={'x': 'posint', 'u': 'posint'})


class PremiseLegalityTests(unittest.TestCase):
    def test_extract_root_power_and_domain(self):
        for bad_power in (1, 0, -2, '2', 2.0, True):
            fact = perfect_power({'x': 1}, bad_power)
            with self.subTest(power=bad_power):
                self.assertIsNone(ntcheck.derive(
                    'extract_root', [fact], {'new_var': 'u'}, {'x': 'int'}))
        # 实数域前提没有整数根见证
        self.assertIsNone(ntcheck.derive(
            'extract_root', [perfect_power({'x': 1}, 2)], {'new_var': 'u'},
            {'x': 'pos'}))
        # 分数系数不是整数多项式
        frac = {'kind': 'perfect_power', 'expr': {'x': '1/2'}, 'power': 2}
        self.assertIsNone(ntcheck.derive(
            'extract_root', [frac], {'new_var': 'u'}, {'x': 'int'}))

    def test_alloc_constant_and_power(self):
        for bad in (_alloc({'x': 1}, 1, 1), _alloc({'x': 1}, 2, 0),
                    _alloc({'x': 1}, 2, -2),
                    {'kind': 'alloc_power', 'expr': P({'x': 1}), 'power': 2,
                     'constant': P({'x': 1})}):
            with self.subTest(fact=bad):
                self.assertIsNone(ntcheck.derive(
                    'extract_alloc_root', [bad], {'new_var': 'u'},
                    {'x': 'int'}))

    def test_quotient_premise(self):
        zero_div = {'kind': 'divides', 'divisor': {}, 'expr': P({'x': 1})}
        self.assertIsNone(ntcheck.derive(
            'quotient_substitute', [zero_div], {'new_var': 't'}, {'x': 'int'}))
        frac_div = {'kind': 'divides', 'divisor': {'': '1/2'},
                    'expr': P({'x': 1})}
        self.assertIsNone(ntcheck.derive(
            'quotient_substitute', [frac_div], {'new_var': 't'}, {'x': 'int'}))
        self.assertIsNone(ntcheck.derive(
            'quotient_substitute', [divides({'': 2}, {'x': 1})],
            {'new_var': 't'}, {'x': 'real'}))

    def test_substitute_mod_premise(self):
        for bad in (congruent({'x': 1}, 0, 0), congruent({'x': 1}, -3, 1),
                    congruent({'x': 1}, '3', 1), congruent({'x': 1}, 3, '1')):
            with self.subTest(fact=bad):
                self.assertIsNone(ntcheck.derive(
                    'substitute_mod', [bad], {'new_var': 't'}, {'x': 'int'}))
        self.assertIsNone(ntcheck.derive(
            'substitute_mod', [congruent({'x': 1}, 3, 1)], {'new_var': 't'},
            {'x': 'real'}))


class KernelIntegrationTests(unittest.TestCase):
    def test_existing_introducing_cases_still_proved(self):
        for name in ('extract_root_eq', 'substitute_mod'):
            case = next(c for c in CASES if c['name'] == name)
            with self.subTest(name=name):
                result = prove_fact(case['target'], case['givens'],
                                    case['domains'], time_budget=10)
                self.assertEqual(result['status'], 'proved', name)
                ntcheck.verify(result['certificate'])


if __name__ == '__main__':
    unittest.main()
