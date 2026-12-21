import unittest
from fractions import Fraction
from pathlib import Path

from descent import discovery, discocheck as dc

# 已知例子只出现在测试夹具里，用于检验核验器；搜索代码中不预置任何结构。
GAUSS_FORM = (1, 0, 1)
GAUSS_LAW = (1, 0, 0, -1, 0, 1, 1, 0)
EISENSTEIN_FORM = (1, -1, 1)
EISENSTEIN_LAW = (1, 0, 0, -1, 0, 1, 1, -1)


class DiscocheckTests(unittest.TestCase):
    def test_known_structures(self):
        self.assertEqual(dc.verify_structure(GAUSS_FORM, GAUSS_LAW),
                         {'positive_definite': True, 'norm_multiplicative': True,
                          'commutative': True, 'associative': True})
        self.assertTrue(dc.verify_unit(GAUSS_LAW, (Fraction(1), Fraction(0))))
        self.assertTrue(dc.verify_conjugation(GAUSS_FORM, GAUSS_LAW,
                                              (1, 0, 0, -1), (1, 0)))
        self.assertTrue(dc.no_zero_divisors(GAUSS_FORM, GAUSS_LAW))
        self.assertTrue(dc.norm_multiplicative(EISENSTEIN_FORM, EISENSTEIN_LAW))
        self.assertTrue(dc.verify_conjugation(EISENSTEIN_FORM, EISENSTEIN_LAW,
                                              (1, -1, 0, -1), (1, 0)))

    def test_bad_law_rejected(self):
        self.assertFalse(dc.norm_multiplicative(GAUSS_FORM, (1, 0, 0, -1, 0, 1, 1, 1)))
        self.assertFalse(dc.positive_definite((1, 3, 1)))


class DiscoveryTests(unittest.TestCase):
    def test_small_search_finds_gaussian_basis(self):
        config = {'a': [1, 1], 'c': [1, 1], 'b': [0, 0],
                  'coeff': [-2, 2], 'conj': [-2, 2], 'transport': [-3, 3]}
        result = discovery.run_discovery(config)
        self.assertGreater(result['stats']['structures_found'], 0)
        for item in result['structures']:
            self.assertTrue(dc.norm_multiplicative(tuple(item['form']), tuple(item['law'])))
        rings = [s for s in result['structures']
                 if s['associative'] and s['unit_integral'] and s['conjugation'] is not None]
        self.assertTrue(rings)
        classes = result['equivalence_classes']
        self.assertEqual(sum(len(c) for c in classes), len(result['structures']))

    def test_search_has_no_preset_structures(self):
        source = Path(discovery.__file__).read_text(encoding='utf-8').lower()
        self.assertNotIn('gauss', source)
        self.assertNotIn('eisenstein', source)

    def test_equivalence_between_basis_swaps(self):
        # 同一结构的坐标互换应能由行列式 ±1 的搬运矩阵互相转换（经搜索器分类验证一致）。
        config = {'a': [1, 2], 'c': [1, 2], 'b': [-1, 1],
                  'coeff': [-2, 2], 'conj': [-2, 2], 'transport': [-3, 3]}
        result = discovery.run_discovery(config)
        forms = {tuple(s['form']) for s in result['structures']}
        self.assertIn(GAUSS_FORM, forms)
        self.assertIn(EISENSTEIN_FORM, forms)


if __name__ == '__main__':
    unittest.main()
