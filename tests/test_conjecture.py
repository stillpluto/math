import unittest
from pathlib import Path

import conjecture_benchmark as bench
from descent import conjecture
from descent.conjecture import challenge, challenge_sequence, discover, discover_sequence


class ConjectureEngineTests(unittest.TestCase):
    def _check_function_dataset(self, name):
        dataset = bench.get_dataset(name)
        found = discover(dataset['samples'])
        self.assertTrue(found['candidates'], name)
        ok, _bad = challenge(found['candidates'][0], dataset['oracle'],
                             bench.challenge_points_for(dataset))
        self.assertTrue(ok, name)
        for candidate in found['candidates']:
            self.assertEqual(candidate['status'], 'CONJECTURED')

    def test_polynomial_and_rational(self):
        for name in ('poly_quad', 'poly_quartic_sparse', 'rat_inverse', 'birat_mixed'):
            with self.subTest(name=name):
                self._check_function_dataset(name)

    def test_piecewise(self):
        for name in ('piece_mod3', 'piece_sign', 'piece_bivariate_sign'):
            with self.subTest(name=name):
                self._check_function_dataset(name)

    def test_recurrence(self):
        dataset = bench.get_dataset('seq_fibonacci')
        found = discover_sequence(dataset['samples'])
        self.assertTrue(found['candidates'])
        ok, _bad = challenge_sequence(found['candidates'][0], dataset['oracle_values'])
        self.assertTrue(ok)

    def test_noise_rejected(self):
        for name in ('noise_pure', 'noise_outliers'):
            with self.subTest(name=name):
                dataset = bench.get_dataset(name)
                found = discover(dataset['samples'])
                self.assertEqual(found['candidates'], [])

    def test_split_covers_groups(self):
        dataset = bench.get_dataset('piece_mod3')
        train, valid = conjecture.split_samples(dataset['samples'])
        self.assertEqual(abs(len(train) - 2 * len(valid)) <= 1, True)
        self.assertEqual({int(x[0]) % 3 for x, _y in train}, {0, 1, 2})

    def test_real_phase2_data_no_false_conjecture(self):
        # 仅判别式/仅系数两组没有候选通过全部已知点；加上判别式特征后
        # 静态拟合可通过全部已知点（主动查询的推翻见增强版测试）。
        for dataset in bench.real_datasets():
            with self.subTest(name=dataset['name']):
                found = discover(dataset['samples'])
                points = [x for x, _y in dataset['samples']]
                oks = []
                for candidate in found['candidates']:
                    ok, _bad = challenge(candidate, dataset['oracle'], points)
                    oks.append(ok)
                if dataset['name'] == 'real_form_plus_disc':
                    self.assertTrue(any(oks))
                else:
                    self.assertFalse(any(oks))

    def test_engine_isolation(self):
        source = Path(conjecture.__file__).read_text(encoding='utf-8')
        imports = [line for line in source.splitlines()
                   if line.startswith(('from ', 'import '))]
        self.assertFalse(any(word in line for line in imports
                             for word in ('benchmark', 'familycheck', 'classification',
                                          'euclid', 'discovery')), imports)


if __name__ == '__main__':
    unittest.main()
