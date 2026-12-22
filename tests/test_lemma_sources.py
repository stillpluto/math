"""签名真实贡献回归: 零权重/零量伪填充与正比例重复分拆不得当作结构来源。"""
import unittest
from fractions import Fraction

from descent.lemma_bank import LemmaBank, _extract, signature, signatures
from descent.proofcheck import InvalidProof
from descent.statement import add, mul_unchecked, parse_problem, show


def _sq(body):
    body = {k: Fraction(v) for k, v in body.items()}
    return mul_unchecked(body, body)


def _sos(squares):
    return {'rule': 'sos', 'multiplier': None,
            'squares': [{'weight': str(w),
                         'poly': {k: str(Fraction(v)) for k, v in body.items()}}
                        for w, body in squares]}


def _cert(goal, proof, given='', domain='real'):
    problem = parse_problem(goal, given, domain)
    return problem, dict(goal=problem.goal.source,
                         given=problem.header()['given'], domain=domain,
                         proof=proof)


def _goal_of(poly):
    return show(poly) + '>=0'


class ZeroContributionTests(unittest.TestCase):
    def test_zero_weight_square_is_not_a_signature(self):
        real = _sos([('1', {'x': 1, 'y': -1}), ('0', {'x': 1, 'z': -2})])
        self.assertEqual(signatures(real), (('sos', Fraction(-1)),))
        only_zero = _sos([('0', {'x': 1, 'y': -1})])
        self.assertEqual(signatures(only_zero), ())
        self.assertIsNone(signature(only_zero))
        self.assertEqual(signature(real), None)  # 两项节点旧契约不变

    def test_zero_amount_and_zero_net_groups_are_not_signatures(self):
        wamgm = {'rule': 'wamgm', 'multiplier': None, 'remainder_poly': {},
                 'groups': [{'monos': ['xx', 'yy'], 'weights': ['1/2', '1/2'],
                             'target': 'xy', 'amount': '0'}]}
        self.assertEqual(signatures(wamgm), ())
        self.assertIsNone(signature(wamgm))
        zero_net = {'rule': 'wamgm', 'multiplier': None, 'remainder_poly': {},
                    'groups': [{'monos': ['xy', 'xy'], 'weights': ['1/2', '1/2'],
                                'target': 'xy', 'amount': '1'}]}
        self.assertEqual(signatures(zero_net), ())
        circuit = {'rule': 'circuit', 'multiplier': None,
                   'circuits': [{'a': 'x', 'b': 'x', 'm': 'z', 'amount': '1'}]}
        self.assertEqual(signatures(circuit), ())
        self.assertIsNone(signature(circuit))

    def test_old_weight_only_wamgm_signature_contract_kept(self):
        stub = {'rule': 'wamgm', 'multiplier': None, 'remainder_poly': {},
                'groups': [{'weights': ['1/2', '1/2']}]}
        self.assertEqual(signature(stub),
                         ('wamgm', (Fraction(1, 2), Fraction(1, 2))))

    def test_malformed_values_raise_not_silently_skipped(self):
        bad_weight = _sos([('bad', {'x': 1, 'y': -1})])
        bad_weight['squares'][0]['weight'] = 'bad'
        with self.assertRaises(ValueError):
            signatures(bad_weight)
        with self.assertRaises(ValueError):
            signature(bad_weight)
        bad_weights = {'rule': 'wamgm', 'multiplier': None, 'remainder_poly': {},
                       'groups': [{'monos': ['xx', 'yy'], 'weights': ['bad', '1/2'],
                                   'target': 'xy', 'amount': '1'}]}
        with self.assertRaises(ValueError):
            signatures(bad_weights)


class DirectProofSourceTests(unittest.TestCase):
    def _learn(self, poly, squares):
        goal = _goal_of(poly)
        problem, cert = _cert(goal, _sos(squares))
        bank = LemmaBank()
        learned = bank.learn(goal=goal, given='', domain='real', certificate=cert)
        return bank, learned

    def test_single_real_square_plus_zero_filler_learns_nothing(self):
        poly = _sq({'x': 1, 'y': -1})
        bank, learned = self._learn(poly, [('1', {'x': 1, 'y': -1}),
                                           ('0', {'x': 1, 'z': -2})])
        self.assertEqual(learned, 0)
        self.assertEqual(bank.lookup({}), {})
        self.assertEqual(bank.records(), [])

    def test_proportional_split_is_one_source_not_many(self):
        # (x-y)^2 = 1/2*(x-y)^2 + 1/8*(2x-2y)^2: 同一规范型, 只算一件。
        poly = _sq({'x': 1, 'y': -1})
        bank, learned = self._learn(poly, [('1/2', {'x': 1, 'y': -1}),
                                           ('1/8', {'x': 2, 'y': -2})])
        self.assertEqual(learned, 0)
        self.assertEqual(bank.lookup({}), {})
        self.assertEqual(bank.records(), [])

    def test_two_distinct_contributing_squares_still_learned(self):
        body3 = {'x': 1, 'y': 1, 'z': -1}
        body2 = {'a': 1, 'b': -2}
        poly = add(_sq(body3), _sq(body2))
        bank, learned = self._learn(poly, [('1', body3), ('1', body2)])
        self.assertEqual(learned, 2)
        keys = bank.lookup({})
        self.assertEqual(keys[('sos3', (Fraction(-1), Fraction(-1), Fraction(1)))], 0)
        self.assertEqual(keys[('sos', Fraction(-2))], 0)
        self.assertEqual(len(bank.records()), 1)

    def test_direct_replay_failure_propagates(self):
        poly = _sq({'x': 1, 'y': -1})
        problem, _cert_ = _cert(_goal_of(poly), _sos([]))
        bad_top = _sos([('1', {'a': 1, 'b': -1}), ('1', {'c': 1, 'd': -2})])
        with self.assertRaises(InvalidProof):
            list(_extract(problem, bad_top))


class LemmaWrapperSourceTests(unittest.TestCase):
    def test_zero_filler_inside_lemma_proof_not_learned(self):
        lemma_poly = _sq({'x': 1, 'y': -1})
        goal_poly = add(lemma_poly, {'zzzz': Fraction(1)})
        goal = _goal_of(goal_poly)
        proof = dict(
            rule='lemma', lemma_op='>=',
            lemma_poly={k: str(v) for k, v in lemma_poly.items()},
            lemma_proof=_sos([('1', {'x': 1, 'y': -1}),
                              ('0', {'x': 1, 'z': -2})]),
            child=dict(rule='lemma_combo', ge_coeffs=['1'], eq_coeffs=[],
                       remainder_poly={'zzzz': '1'},
                       remainder_cert=_sos([('1', {'zz': 1})])))
        _problem, cert = _cert(goal, proof)
        bank = LemmaBank()
        learned = bank.learn(goal=goal, given='', domain='real', certificate=cert)
        self.assertEqual(learned, 1)
        keys = bank.lookup({})
        self.assertEqual(keys, {('sos', Fraction(-1)): 0})


if __name__ == '__main__':
    unittest.main()
