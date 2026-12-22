"""11.7 独立变异回归。核对最小解度量与非负性规则的前提。"""
import unittest

from descent import gdcheck, gdescent
from descent.proofcheck import InvalidProof, verify


class CacheTests(unittest.TestCase):
    def test_returned_certificates_do_not_alias_cached_results(self):
        from descent.unified import prove_unified
        for goal, domain, status in [('6|t^3-t', 'integer', 'proved'),
                                     ('t^2=t^3', 'real', 'disproved')]:
            with self.subTest(goal=goal):
                result = prove_unified(goal, domain=domain)
                for _ in range(2):
                    self.assertEqual(result['status'], status)
                    result['certificate']['proof'].clear()
                    result['stats']['tactics'].clear()
                    result = prove_unified(goal, domain=domain)
                    self.assertTrue(result['stats']['cache_hit'])
                    self.assertTrue(result['stats']['tactics'])
                    self.assertEqual(result['status'], status)
                    verify(goal, result['certificate'], domain=domain)


class MeasureTests(unittest.TestCase):
    def test_minimum_fixed_across_branches(self):
        goal = 'u^4+v^4=w^4'
        result = gdescent.search(goal, measure_mode='all')
        cert = result['certificate']
        action = cert['tree']['branches']['>1']['branches']['next']['action']
        # 旧格式、显式变量及单项和表示同一度量。
        action.append({'kind': 'var', 'var': 'A'})
        self.assertEqual(gdcheck.verify(goal, cert), result['depth'])
        action[2:] = [{'A': action[2]}, {'kind': 'sum', 'vars': ['A']}]
        self.assertEqual(gdcheck.verify(goal, cert), result['depth'])
        # 公因子分支中 C < B*C = u 本身正确，但另一支按 A 递降。
        action[2:] = [[['C', '<', 'B*C', 2], ['B*C', '=', 'u', 3]],
                      {'kind': 'var', 'var': 'u'}]
        with self.assertRaisesRegex(gdcheck.InvalidProof, '度量不一致'):
            gdcheck.verify(goal, cert)


class ReplayTests(unittest.TestCase):
    def check(self, goal, proof, domain='real'):
        cert = dict(goal=goal, given=[], proof=proof, domain=domain)
        verify(goal, cert, '', domain)

    def test_empty_multiplier(self):
        node = dict(rule='coeff', multiplier=dict(kind='sum_power', vars=['x'], power=1))
        self.check('x>=0', node, 'natural')
        node['multiplier']['vars'] = []
        with self.assertRaises(InvalidProof):
            self.check('-x>=0', node, 'natural')

    def test_invalid_multiplier_power(self):
        for exponent in (-1, '1', '1/2'):
            proof = dict(rule='coeff', multiplier=dict(kind='sum_power', vars=['x'], power=exponent))
            with self.assertRaises(InvalidProof):
                self.check('x>=0', proof, 'natural')

    def test_shift_requires_one_fresh_variable(self):
        proof = dict(rule='shift', var='x', new_var='u', child=dict(rule='coeff'))
        self.check('x>=1', proof, 'positive')
        # 空串表示常数，误作变量会把 x=u+1 变成 x=2。
        proof['new_var'] = ''
        with self.assertRaises(InvalidProof):
            self.check('x>=2', proof, 'positive')

    def test_circuit_factor(self):
        node = dict(rule='circuit', circuits=[dict(a='y', b='', m='x', amount=1)])
        goal = 'x*(y-1)^2>=0'
        self.check(goal, node, 'natural')
        with self.assertRaises(InvalidProof):
            self.check(goal, node, 'integer')
        node['circuits'][0]['m'] = 'xx'
        self.check('x^2*(y-1)^2>=0', node, 'integer')

    def test_weight_count(self):
        group = dict(amount=2, weights=['1/2', '1/2'], monos=['xx', ''], target='x')
        node = dict(rule='wamgm', remainder_poly={}, groups=[group])
        self.check('x^2+1>=2*x', node)
        group.update(monos=[''], target='')
        with self.assertRaises(InvalidProof):
            self.check('-1>=0', node)

    def test_disequality_is_not_nonnegativity(self):
        poly = {'xx': -1, 'yy': 2}
        proof = dict(rule='scaling_descent', modulus=4, prime=2, equation=poly)
        self.check('2*y^2-x^2!=0', proof, 'positive')
        node = dict(rule='lemma', lemma_poly=poly, lemma_op='!=', lemma_proof=proof,
                    child=dict(rule='lemma_combo', ge_coeffs=[1], eq_coeffs=[],
                               remainder_poly={}, remainder_cert=dict(rule='coeff')))
        with self.assertRaises(InvalidProof):
            self.check('2*y^2-x^2>=0', node, 'positive')
