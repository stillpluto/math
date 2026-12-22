import copy
import json
import unittest
from pathlib import Path

from descent.facts import InvalidProof
from descent.valuation_proof import verify
from descent.valuation_search import build

# 一般加权例子：v_f0 + v_f1 - 4*v_x + 2*v_two = 0。
WEIGHTED_BALANCE = {'f0': 1, 'f1': 1, 'x': -4, 'two': 2}
WEIGHTED_COPRIME = [('f0', 'f1')]
WEIGHTED_GOALS = {'f0': (2, 'B'), 'f1': (2, 'C')}


class ValuationProofTests(unittest.TestCase):
    def build_verify(self, balance, coprime, goals):
        proof = build(balance, coprime, goals)
        self.assertIsNotNone(proof)
        # 证书必须是可 JSON 往返的纯字典结构。
        proof = json.loads(json.dumps(proof))
        self.assertTrue(verify(balance, coprime, goals, proof))
        return proof

    def test_weighted_example(self):
        self.build_verify(WEIGHTED_BALANCE, WEIGHTED_COPRIME, WEIGHTED_GOALS)

    def test_pythagorean_like_balance(self):
        self.build_verify({'f0': 1, 'f1': 1, 'B': -2}, [('f0', 'f1')],
                          {'f0': (2, 'M'), 'f1': (2, 'N')})

    def test_cube_balance(self):
        coprime = [('a', 'b'), ('a', 'c'), ('b', 'c')]
        self.build_verify({'a': 1, 'b': 1, 'c': 1, 'x': -3}, coprime,
                          {'a': (3, 'A1'), 'b': (3, 'B1'), 'c': (3, 'C1')})

    def test_partial_coprime_graph_single_goal(self):
        # 只证 f0：它与 f1、f2 的边足够消去二者，f1-f2 无边不影响。
        balance = {'f0': 1, 'f1': 1, 'f2': 1, 'x': -3}
        coprime = [('f0', 'f1'), ('f0', 'f2')]
        self.build_verify(balance, coprime, {'f0': (3, 'R')})
        # 同图下结论扩展到 f1 则不可证（p|f1 时 f2 无法消去）。
        self.assertIsNone(build(balance, coprime,
                            {'f0': (3, 'R'), 'f1': (3, 'S')}))

    def test_weighted_coefficients_bezout(self):
        # 2*v_g0 + 2*v_g1 - 6*v_x + 3*v_y = 0，p|g0 消去 g1，
        # 剩余 gcd(6,3)=3 与系数 2 互素，故商 3 给出 3|v_g0。
        balance = {'g0': 2, 'g1': 2, 'x': -6, 'y': 3}
        self.build_verify(balance, [('g0', 'g1')],
                          {'g0': (3, 'G0'), 'g1': (3, 'G1')})

    def test_empty_remaining(self):
        # p|f 消去唯一的另一符号后无剩余项，故 v_f=0。
        self.build_verify({'f': 2, 'g': 3}, [('f', 'g')], {'f': (5, 'R')})

    def test_k1_trivial(self):
        self.build_verify({'f': 1, 'x': -1}, [], {'f': (1, 'R')})

    def test_missing_coprime_edge_not_provable(self):
        self.assertIsNone(build(WEIGHTED_BALANCE, [], WEIGHTED_GOALS))

    def test_malformed_inputs_return_none(self):
        self.assertIsNone(build(WEIGHTED_BALANCE, WEIGHTED_COPRIME,
                                {'nope': (2, 'B')}))
        self.assertIsNone(build(WEIGHTED_BALANCE, WEIGHTED_COPRIME,
                                {'f0': (2, 'f1')}))
        self.assertIsNone(build({'f0': True}, [], {'f0': (2, 'B')}))

    def test_verify_rejects_tampering(self):
        proof = self.build_verify(WEIGHTED_BALANCE, WEIGHTED_COPRIME,
                                  WEIGHTED_GOALS)

        def reject(mutated, balance=None, coprime=None, goals=None):
            with self.assertRaises(InvalidProof):
                verify(balance or WEIGHTED_BALANCE,
                       WEIGHTED_COPRIME if coprime is None else coprime,
                       goals or WEIGHTED_GOALS, mutated)

        def tamper(fn):
            bad = copy.deepcopy(proof)
            fn(bad)
            reject(bad)

        # 互素边：删边、伪造消去边。
        reject(proof, coprime=[])
        tamper(lambda b: b['goals']['f0']['cases'][1]['eliminated'][0]
               .__setitem__('edge', ['f0', 'x']))
        tamper(lambda b: b['goals']['f0']['cases'][1]['eliminated'].append(
            {'symbol': 'x', 'edge': ['f0', 'x']}))
        # 系数：证明内系数、输入 balance 系数。
        tamper(lambda b: b['goals']['f0'].__setitem__('coefficient', 2))
        tamper(lambda b: b['goals']['f0']['cases'][1]['remaining'][0]
               .__setitem__('coefficient', -2))
        bad_balance = dict(WEIGHTED_BALANCE, x=-2)
        reject(proof, balance=bad_balance)
        # 根跨用：换根名、两目标共用同一根、根与 balance 符号重名。
        tamper(lambda b: b['goals']['f0'].__setitem__('root', 'C'))
        tamper(lambda b: b['goals']['f0']['construction'].__setitem__('root', 'Z'))
        reject(proof, goals={'f0': (2, 'C'), 'f1': (2, 'C')})
        reject(proof, goals={'f0': (2, 'x'), 'f1': (2, 'C')})
        # 指数与构造绑定。
        tamper(lambda b: b['goals']['f0'].__setitem__('k', 4))
        tamper(lambda b: b['goals']['f0']['construction']['exponent_rule']
               .__setitem__('denominator', 4))
        tamper(lambda b: b['goals']['f0']['construction']
               .__setitem__('empty_product', 0))
        # 模算复核量。
        tamper(lambda b: b['goals']['f0']['cases'][1].__setitem__('modulus', 4))
        tamper(lambda b: b['goals']['f0']['cases'][1].__setitem__('quotient', 4))
        tamper(lambda b: b['goals']['f0']['cases'][1]['remaining'][0]
               .__setitem__('known_multiple', 2))
        # 结构。
        tamper(lambda b: b.__setitem__('version', 2))
        tamper(lambda b: b['goals']['f0']['cases'][0].__setitem__('valuation', 1))
        tamper(lambda b: b['order'].append('f0'))

    def test_no_cross_import(self):
        root = Path(__file__).resolve().parent.parent / 'descent'
        self.assertNotIn('valuation_search',
                         (root / 'valuation_proof.py').read_text())
        self.assertNotIn('valuation_proof',
                         (root / 'valuation_search.py').read_text())


if __name__ == '__main__':
    unittest.main()
