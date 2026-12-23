"""有限计数/余数碰撞初始倍数引理的搜索与独立核验测试。

正例通过搜索得到证书后一律再走 ``qcollision_check.verify`` 并做 JSON
往返；有限素数例子另用测试内独立的暴力枚举复核（只作例子，不当证明）。
负例覆盖畸形字段、bool、阈值覆盖缺口、见证/常数/下标篡改、无正性、
严格上界失效，以及小素数处确无见证的有限排除。
"""
import copy
import itertools
import json
import time
import unittest
from math import isqrt

from descent.qcollision_check import _primes_upto, verify
from descent.qcollision_search import discover

PAIR_WEIGHTS = [1, 1, 1, 1]

# 旧 sumset 路线下曾可通过的完整证书（threshold=86，小见证齐全）。
# 该路线不在白名单内，现行核验器必须拒绝它（见伪造证书负测）。
FORGED_SUMSET_CERT = {
    'rule': 'prime_multiple_collision', 'family': 'sumset',
    'varying': [0, 1, 2, 3], 'fixed': [None, None, None, None],
    'distinguished': 0, 'threshold': 86,
    'small': [[2, [1, 0, 0, 0], 1], [3, [0, 1, 0, 0], 1],
              [5, [1, 1, 0, 0], 1], [7, [1, 2, 0, 0], 2],
              [11, [2, 1, 0, 0], 1], [13, [2, 0, 0, 1], 1],
              [17, [0, 2, 0, 1], 1], [19, [1, 2, 0, 1], 1],
              [23, [3, 0, 0, 1], 1], [29, [1, 3, 0, 0], 1],
              [31, [5, 2, 0, 0], 2], [37, [4, 0, 0, 1], 1],
              [41, [1, 5, 0, 1], 2], [43, [3, 8, 0, 1], 5],
              [47, [2, 11, 0, 1], 8], [53, [5, 1, 0, 0], 1],
              [59, [4, 3, 0, 0], 1], [61, [2, 4, 0, 1], 1],
              [67, [5, 2, 0, 1], 1], [71, [3, 4, 0, 1], 1],
              [73, [7, 4, 0, 0], 2], [79, [5, 6, 0, 0], 2],
              [83, [2, 5, 0, 0], 1]],
}
FORGED_SUMSET_WEIGHTS = [2, 3, 4, 5]


def _primes_upto(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def _brute_exists(weights, prime):
    ranges = [range(isqrt((prime * prime - 1) // a) + 1) for a in weights]
    for tup in itertools.product(*ranges):
        q = sum(a * x * x for a, x in zip(weights, tup))
        if 0 < q < prime * prime and q % prime == 0:
            return True
    return False


class _Base(unittest.TestCase):
    def assertVerified(self, weights, cert):
        self.assertIs(verify(weights, cert), True)
        roundtrip = json.loads(json.dumps(cert))
        self.assertIs(verify(list(weights), roundtrip), True)

    def assertFound(self, weights, family=None):
        stats = {}
        cert = discover(weights, stats=stats)
        self.assertIsNotNone(cert, stats)
        self.assertEqual(stats['reason'], 'found')
        self.assertGreaterEqual(stats['candidates_tried'], 1)
        self.assertGreater(stats['small_tuples_examined'], 0)
        if family is not None:
            self.assertEqual(cert['family'], family)
        self.assertVerified(weights, cert)
        return cert

    def assertNoneReason(self, weights, reason, **budgets):
        stats = {}
        cert = discover(weights, stats=stats, **budgets)
        self.assertIsNone(cert)
        self.assertEqual(stats['reason'], reason)
        return stats


class TestPrimeSieveBoundaries(unittest.TestCase):
    def test_integer_sieve_boundaries(self):
        # 纯整数 isqrt 边界：完全平方处须包含 d=isqrt(limit) 的标记步。
        self.assertEqual(_primes_upto(2), [2])
        self.assertEqual(_primes_upto(3), [2, 3])
        self.assertEqual(_primes_upto(4), [2, 3])
        self.assertEqual(_primes_upto(9), [2, 3, 5, 7])
        self.assertEqual(_primes_upto(25)[-1], 23)
        primes = _primes_upto(10000)
        self.assertEqual(len(primes), 1229)
        self.assertEqual(primes[-1], 9973)


class TestPositives(_Base):
    def test_pair_four_squares_local(self):
        cert = self.assertFound(PAIR_WEIGHTS, 'pair')
        self.assertEqual(cert['threshold'], 2)  # 仅小素数 2 靠直接见证

    def test_dimensions_and_reordering(self):
        self.assertFound([1, 1, 1], 'pair')
        self.assertFound([1, 1, 1, 1, 1, 1], 'pair')
        self.assertFound([6, 1, 1, 1], 'pair')   # 换序后自动选轻坐标
        self.assertFound([1, 3, 1, 1], 'pair')

    def test_weighted_pairs(self):
        self.assertFound([2, 2, 2, 2], 'pair')
        self.assertFound([1, 2, 3, 4], 'pair')
        self.assertFound([2, 2, 2], 'pair')
        self.assertFound([1, 1, 6, 6], 'pair')

    def test_pair_threshold_three(self):
        cert = self.assertFound([1, 2, 6], 'pair')
        self.assertEqual(cert['threshold'], 3)
        self.assertEqual(len(cert['varying']), 2)

    def test_weights_tuple_accepted(self):
        self.assertFound((1, 1, 1, 1), 'pair')

    def test_finite_examples_bruteforce(self):
        # 有限例子独立复核（不代替阈值以上计数证明）。
        for weights in (PAIR_WEIGHTS, [1, 2, 6], [1, 2, 3, 4]):
            with self.subTest(weights=weights):
                self.assertFound(weights)
                for prime in _primes_upto(13):
                    self.assertTrue(_brute_exists(weights, prime),
                                    (weights, prime))


class TestVerifyRejects(_Base):
    @classmethod
    def setUpClass(cls):
        cls.pair_cert = discover(PAIR_WEIGHTS)
        assert cls.pair_cert is not None

    def assertRejected(self, weights, cert):
        self.assertIs(verify(weights, copy.deepcopy(cert)), False)

    def test_malformed_cert_and_weights(self):
        for cert in (None, [], 'x', 1, {}):
            with self.subTest(cert=cert):
                self.assertRejected(PAIR_WEIGHTS, cert)
        for weights in (None, '1111', [], [0, 1, 1, 1], [-1, 1, 1, 1],
                        [True, 1, 1, 1], [1.0, 1, 1, 1], [1] * 7,
                        [1, 1, 1]):
            with self.subTest(weights=weights):
                self.assertRejected(weights, self.pair_cert)

    def test_field_tampering(self):
        mutations = []

        def mutated(fn):
            cert = copy.deepcopy(self.pair_cert)
            fn(cert)
            mutations.append(cert)

        mutated(lambda c: c.update(extra=1))
        mutated(lambda c: c.pop('fixed'))
        mutated(lambda c: c.update(rule='other'))
        mutated(lambda c: c.update(family='sumset'))
        mutated(lambda c: c.update(varying=[0, 0]))
        mutated(lambda c: c.update(varying=[0, 4]))
        mutated(lambda c: c.update(varying=[0, True]))
        mutated(lambda c: c.update(varying=[0]))
        mutated(lambda c: c.update(distinguished=0))
        mutated(lambda c: c.update(distinguished=True))
        mutated(lambda c: c['fixed'].__setitem__(0, 0))
        mutated(lambda c: c['fixed'].__setitem__(2, True))
        mutated(lambda c: c['fixed'].__setitem__(2, 1.0))
        mutated(lambda c: c.update(fixed=[None, None, 0, 0]))  # C0=0
        mutated(lambda c: c['fixed'].__setitem__(2, 100))     # 上界失效
        mutated(lambda c: c.update(threshold=True))
        mutated(lambda c: c.update(threshold=1))
        mutated(lambda c: c.update(threshold=3))   # small 缺素数 3
        mutated(lambda c: c.update(threshold=100))
        for cert in mutations:
            with self.subTest(cert=cert):
                self.assertRejected(PAIR_WEIGHTS, cert)

    def test_small_witness_tampering(self):
        mutations = []

        def mutated(fn):
            cert = copy.deepcopy(self.pair_cert)
            fn(cert)
            mutations.append(cert)

        mutated(lambda c: c.update(small=[]))
        mutated(lambda c: c['small'].append([3, [1, 1, 1, 0], 1]))
        mutated(lambda c: c['small'][0].__setitem__(1, [1, 0, 0, 0]))
        mutated(lambda c: c['small'][0].__setitem__(1, [0, 0, 0, 0]))
        mutated(lambda c: c['small'][0].__setitem__(2, 0))
        mutated(lambda c: c['small'][0].__setitem__(2, 2))  # k=p 不允许
        mutated(lambda c: c['small'][0].__setitem__(2, True))
        mutated(lambda c: c['small'][0].__setitem__(0, 3))
        mutated(lambda c: c['small'][0][1].__setitem__(0, 1.0))
        for cert in mutations:
            with self.subTest(cert=cert):
                self.assertRejected(PAIR_WEIGHTS, cert)

    def test_wrong_weights_for_cert(self):
        # 见证在新权重下 Q 不再合要求，且计数前提亦须独立重算。
        self.assertRejected([2, 2, 1, 1], self.pair_cert)
        self.assertRejected([5, 5, 5, 5], self.pair_cert)

    def test_forged_sumset_certificate_rejected(self):
        # 完整旧 sumset 证书（小见证齐全、阈值 86）也必须被拒：
        # 该路线不在白名单内，现行核验器只接受 pair 族。
        self.assertRejected(FORGED_SUMSET_WEIGHTS, FORGED_SUMSET_CERT)
        # 最小伪造 sumset 证书：小见证本身合法，仍因 family 不受支持被拒。
        forged = {'rule': 'prime_multiple_collision', 'family': 'sumset',
                  'varying': [0, 1, 2], 'fixed': [None, None, None, 0],
                  'distinguished': 0, 'threshold': 2,
                  'small': [[2, [1, 1, 0, 0], 1]]}
        self.assertRejected(PAIR_WEIGHTS, forged)
        # 把 pair 证书改标为 sumset 家族同样被拒。
        cert = copy.deepcopy(self.pair_cert)
        cert['family'] = 'sumset'
        self.assertRejected(PAIR_WEIGHTS, cert)


class TestSearchNegatives(_Base):
    def test_no_witness_small_primes(self):
        # 界内完备枚举：这些是小素数处的有限否定（命题本身在此为假）。
        self.assertNoneReason([1], 'no_witness_prime:2')
        self.assertNoneReason([3, 3, 3, 3], 'no_witness_prime:2')
        self.assertNoneReason([1, 1], 'no_witness_prime:3')
        self.assertNoneReason([1, 2], 'no_witness_prime:5')
        for weights, prime in (([1], 2), ([1, 1], 3), ([1, 2], 5)):
            self.assertFalse(_brute_exists(weights, prime))

    def test_no_template_candidate(self):
        stats = self.assertNoneReason([5, 6, 2], 'no_template_candidate')
        self.assertEqual(stats['candidates_tried'], 0)
        # 最小两权重之和大于 4 时 pair 严格上界不可能，本轮无其他模板。
        for weights in ([3, 3, 3, 2], [2, 3, 4, 5]):
            with self.subTest(weights=weights):
                self.assertNoneReason(weights, 'no_template_candidate')

    def test_invalid_weights(self):
        for weights in ([], [0, 1], [1, True], '111', None, [1] * 7):
            with self.subTest(weights=weights):
                stats = {}
                self.assertIsNone(discover(weights, stats=stats))
                self.assertEqual(stats['reason'], 'invalid_weights')

    def test_budgets(self):
        stats = {}
        cert = discover(PAIR_WEIGHTS, stats=stats,
                        deadline=time.monotonic() - 1)
        self.assertIsNone(cert)
        self.assertEqual(stats['reason'], 'deadline')

        self.assertNoneReason(PAIR_WEIGHTS, 'candidate_limit',
                              max_candidates=0)
        self.assertNoneReason(PAIR_WEIGHTS, 'small_tuple_limit',
                              max_small_tuples=1)
        self.assertNoneReason([1, 2, 6], 'threshold_limit',
                              max_threshold=2)

    def test_budget_aliases(self):
        cert = discover(PAIR_WEIGHTS, budgets={'max_attempts': 5,
                                                'timeout': 5})
        self.assertIsNotNone(cert)
        self.assertVerified(PAIR_WEIGHTS, cert)

    def test_budget_validation(self):
        with self.assertRaises(TypeError):
            discover(PAIR_WEIGHTS, unknown_budget=1)
        with self.assertRaises(ValueError):
            discover(PAIR_WEIGHTS, max_candidates=-1)
        with self.assertRaises(ValueError):
            discover(PAIR_WEIGHTS, max_candidates=True)
        with self.assertRaises(ValueError):
            discover(PAIR_WEIGHTS, time_limit=0)


if __name__ == '__main__':
    unittest.main()
