"""阶段14: lemma_weights 候选的实际 replay 与迁移/负例测试。"""
import time
import unittest
from fractions import Fraction

from descent.lemma_weights import discover, transfer
from descent.proofcheck import replay


def _deadline(seconds=5):
    return time.monotonic() + seconds


class CandidateMixin:
    def assert_replays(self, results):
        for poly, node in results:
            self.assertTrue(all(isinstance(c, Fraction) for c in poly.values()))
            self.assertEqual(sum(c for c in poly.values() if c > 0), 1)
            self.assertEqual([c for c in poly.values() if c < 0], [Fraction(-1)])
            self.assertEqual(node['rule'], 'wamgm')
            self.assertIsNone(node.get('multiplier'))
            self.assertEqual(node['remainder_poly'], {})
            self.assertEqual(len(node['groups']), 1)
            group = node['groups'][0]
            self.assertEqual(Fraction(group['amount']), 1)
            self.assertEqual(sum(Fraction(w) for w in group['weights']), 1)
            domains = {v: 'nn' for term in poly for v in term}
            replay(node, poly, domains, [], '>=')


class DiscoverTests(CandidateMixin, unittest.TestCase):
    def test_two_term(self):
        results = list(discover(['', 'xx', 'yy'], ['xy'], deadline=_deadline()))
        self.assertEqual([p for p, _n in results],
                         [{'xx': Fraction(1, 2), 'yy': Fraction(1, 2),
                           'xy': Fraction(-1)}])
        self.assert_replays(results)

    def test_four_and_five_term_not_missed(self):
        r4 = list(discover(['', 'aaaa', 'bbbb', 'cccc'], ['abc'],
                           deadline=_deadline()))
        self.assertTrue(any(len(n['groups'][0]['monos']) == 4
                            and all(Fraction(w) == Fraction(1, 4)
                                    for w in n['groups'][0]['weights'])
                            for _p, n in r4))
        r5 = list(discover(['', 'aaaaa', 'bbbbb', 'ccccc', 'ddddd'], ['abcd'],
                           deadline=_deadline()))
        self.assertTrue(any(len(n['groups'][0]['monos']) == 5
                            and all(Fraction(w) == Fraction(1, 5)
                                    for w in n['groups'][0]['weights'])
                            for _p, n in r5))
        self.assert_replays(r4 + r5)

    def test_negative_deadline_limit_determinism(self):
        self.assertEqual(list(discover(['', 'xx'], ['xy'], deadline=_deadline())), [])
        self.assertEqual(list(discover(['', 'xx', 'yy'], ['xy'],
                                       deadline=time.monotonic() - 1)), [])
        self.assertEqual(list(discover(['', 'xx', 'yy'], ['xy'],
                                       deadline=_deadline(), limit=0)), [])
        outer, inner = ['', 'xx', 'xxyy', 'yy'], ['xy']
        many = list(discover(outer, inner, deadline=_deadline()))
        self.assertEqual(len(many), 2)
        self.assertEqual(len(list(discover(outer, inner, deadline=_deadline(),
                                           limit=1))), 1)
        self.assertEqual(many, list(discover(outer, inner, deadline=_deadline())))
        self.assert_replays(many)


class TransferTests(CandidateMixin, unittest.TestCase):
    def test_cross_variable(self):
        results = list(transfer(['', 'zz'], ['z'],
                                [(Fraction(1, 2), Fraction(1, 2))],
                                deadline=_deadline()))
        self.assertEqual([p for p, _n in results],
                         [{'': Fraction(1, 2), 'zz': Fraction(1, 2),
                           'z': Fraction(-1)}])
        self.assert_replays(results)

    def test_common_monomial_and_changed_exponents(self):
        half = [(Fraction(1, 2), Fraction(1, 2))]
        common = list(transfer(['aa', 'aaxx'], ['aax'], half, deadline=_deadline()))
        self.assertEqual([p for p, _n in common],
                         [{'aa': Fraction(1, 2), 'aaxx': Fraction(1, 2),
                           'aax': Fraction(-1)}])
        changed = list(transfer(['', 'xxxx'], ['xxx'],
                                [(Fraction(1, 4), Fraction(3, 4))],
                                deadline=_deadline()))
        self.assertEqual([p for p, _n in changed],
                         [{'': Fraction(1, 4), 'xxxx': Fraction(3, 4),
                           'xxx': Fraction(-1)}])
        self.assert_replays(common + changed)

    def test_permutation_dedup_only_given_weights(self):
        half = (Fraction(1, 2), Fraction(1, 2))
        results = list(transfer(['', 'zz'], ['z'], [half, half[::-1]],
                                deadline=_deadline()))
        self.assertEqual(len(results), 1)
        # discover 会找到 1/2,1/2, 但只给 1/3 签名时迁移不得另求权重。
        self.assertEqual(list(transfer(['', 'xx', 'xxyy', 'yy'], ['xy'],
                                       [(Fraction(1, 3),) * 3],
                                       deadline=_deadline())), [])
        self.assert_replays(results)

    def test_negative_deadline_limit(self):
        half = [(Fraction(1, 2), Fraction(1, 2))]
        self.assertEqual(list(transfer(['', 'xx'], ['y'], half,
                                       deadline=_deadline())), [])
        self.assertEqual(list(transfer(['', 'xx'], ['x'],
                                       [(Fraction(1, 2), Fraction(1, 3))],
                                       deadline=_deadline())), [])
        self.assertEqual(list(transfer(['', 'zz'], ['z'], half,
                                       deadline=time.monotonic() - 1)), [])
        outer, inner = ['', 'xx', 'xxyy', 'yy'], ['xy']
        self.assertEqual(len(list(transfer(outer, inner, half,
                                           deadline=_deadline()))), 2)
        self.assertEqual(len(list(transfer(outer, inner, half, deadline=_deadline(),
                                           limit=1))), 1)
        self.assertEqual(list(transfer(outer, inner, half, deadline=_deadline(),
                                       limit=0)), [])


if __name__ == '__main__':
    unittest.main()
