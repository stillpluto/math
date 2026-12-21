import unittest
from fractions import Fraction
from pathlib import Path

import conjecture_benchmark as bench
from descent import discocheck as dc
from descent.invariant import (derived_features, find_transform, gen_transforms,
                               search_conditions, transform_form)


class InvariantTests(unittest.TestCase):
    def test_transform_preserves_discriminant_and_M(self):
        form = (2, 1, 3)
        base = dc.voronoi_upper_bound(form)[0]
        for transport in gen_transforms(2)[:12]:
            moved = transform_form(form, transport)
            self.assertEqual(moved[1] ** 2 - 4 * moved[0] * moved[2],
                             form[1] ** 2 - 4 * form[0] * form[2])
            self.assertEqual(dc.voronoi_upper_bound(moved)[0], base)

    def test_derived_features_minval(self):
        self.assertEqual(derived_features((1, 0, 3))['minval_box'], 1)
        self.assertEqual(derived_features((2, 0, 2))['minval_box'], 2)
        self.assertEqual(derived_features((3, 3, 1))['minval_box'], 1)

    def test_find_transform_to_slice(self):
        transport = find_transform((3, 3, 1), lambda nf: nf[0] == 1, bound=3)
        self.assertIsNotNone(transport)
        self.assertEqual(transform_form((3, 3, 1), transport)[0], 1)

    def test_search_conditions_synthetic(self):
        labeled = []
        for i in range(20):
            feats = {'minval_box': 1 if i % 2 == 0 else 2, 'A': 1 + i % 3}
            labeled.append({'form': [1, 0, 1], 'features': feats, 'label': i % 2 == 0})
        best = search_conditions(labeled)
        self.assertTrue(best)
        self.assertEqual(best[0]['condition'], [['minval_box', 'eq', 1]])
        self.assertEqual(best[0]['precision'], 1)

    def test_invariant_experiment_small_budget(self):
        result = bench.run_invariant_experiment(rounds=2, batch=10,
                                                query_budget=220, blind_count=40)
        self.assertIsNotNone(result['best_condition'])
        self.assertEqual(result['blind']['counterexamples'], 0)

    def test_engine_isolation(self):
        source = Path(__file__).parent.parent.joinpath('descent/invariant.py') \
            .read_text(encoding='utf-8')
        imports = [line for line in source.splitlines()
                   if line.startswith(('from ', 'import '))]
        self.assertFalse(any(word in line for line in imports
                             for word in ('familycheck', 'classification', 'euclid',
                                          'discovery', 'conjecture')), imports)


if __name__ == '__main__':
    unittest.main()
