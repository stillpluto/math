import unittest

import conjecture_benchmark as bench
from descent.conjecture import (challenge, challenge_implicit, challenge_sequence,
                                discover, discover_implicit, discover_sequence)


class EnhancedConjectureTests(unittest.TestCase):
    def _check_function_dataset(self, name):
        dataset = bench.get_dataset(name)
        found = discover(dataset['samples'])
        self.assertTrue(found['candidates'], name)
        ok, _bad = challenge(found['candidates'][0], dataset['oracle'],
                             bench.challenge_points_for(dataset))
        self.assertTrue(ok, name)

    def test_rational_denominator_without_constant_term(self):
        for name in ('rat_denominator_no_constant_inv',
                     'rat_denominator_no_constant_shift',
                     'birat_denominator_no_constant'):
            with self.subTest(name=name):
                self._check_function_dataset(name)

    def test_piecewise_rational_and_compare(self):
        for name in ('piece_rational_groups', 'piece_bivariate_compare', 'floor_half'):
            with self.subTest(name=name):
                self._check_function_dataset(name)

    def test_implicit_relations(self):
        for name in ('implicit_circle', 'implicit_plane3'):
            with self.subTest(name=name):
                dataset = bench.get_dataset(name)
                found = discover_implicit(dataset['samples'])
                self.assertTrue(found['candidates'], name)
                ok, _bad = challenge_implicit(found['candidates'][0],
                                              dataset['oracle_points'])
                self.assertTrue(ok, name)

    def test_piecewise_recurrence(self):
        dataset = bench.get_dataset('seq_piecewise_recurrence')
        found = discover_sequence(dataset['samples'])
        self.assertTrue(found['candidates'])
        ok, _bad = challenge_sequence(found['candidates'][0], dataset['oracle_values'])
        self.assertTrue(ok)

    def test_pseudo_and_outside_rejected(self):
        for name in ('func_pseudo_break', 'exp_outside_family', 'noise_hash'):
            with self.subTest(name=name):
                dataset = bench.get_dataset(name)
                found = discover(dataset['samples'])
                points = bench.challenge_points_for(dataset)
                for candidate in found['candidates']:
                    ok, _bad = challenge(candidate, dataset['oracle'], points)
                    self.assertFalse(ok, name)
        dataset = bench.get_dataset('seq_pseudo_break')
        found = discover_sequence(dataset['samples'])
        for candidate in found['candidates']:
            ok, _bad = challenge_sequence(candidate, dataset['oracle_values'])
            self.assertFalse(ok)

    def test_active_real_experiment_stabilises_on_slice(self):
        result = bench.run_active_real(rounds_global=1, rounds_slice=3,
                                       batch=10, query_budget=80)
        self.assertTrue(result['stable'])
        self.assertGreater(result['queries'], 0)
        self.assertTrue(any(entry['phase'].startswith('slice')
                            for entry in result['trajectory']))


if __name__ == '__main__':
    unittest.main()
