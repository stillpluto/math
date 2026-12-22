import copy
import unittest
from pathlib import Path

from descent.algebra import Equation, Term, parse, var
from descent.facts import Coprime, InvalidProof, Parity, State, saturate
from descent.power_check import realize
from descent.power_witness import discover

RULES = frozenset('EQ DIV POW GCD COP MOD CASE ORD MIN'.split())
FORBIDDEN = {'PY', 'SQ', 'POWER', 'CONJ', 'NORM'}


def pythagoras_state(with_coprime=True):
    state = State(parse('A^2+B^2=C^2'), RULES)
    if with_coprime:
        state.add(Coprime('A', 'B'), 'COP', 1)
    state.add(Parity('A', 1), 'CASE', 1)
    state.add(Parity('B', 0), 'CASE', 1)
    saturate(state)
    return state


def product_state(power, coprime=True):
    if power == 2:
        eq = Equation((var('A') * var('B'),), var('C', 2))
        pair_texts = [('A', 'B')]
    else:
        eq = Equation((var('A') * var('B') * var('C'),), var('D', 3))
        pair_texts = [('A', 'B'), ('A', 'C'), ('B', 'C')]
    state, src = State(eq, RULES), 1
    if coprime:
        for a, b in pair_texts:
            state.add(Coprime(a, b), 'COP', src)
    return state, src


class PowerWitnessTests(unittest.TestCase):
    def test_pythagorean_half_sum_difference(self):
        state = pythagoras_state()
        before = (len(state.records), set(state.names), set(state.used))
        evidence = discover(state, 1)
        self.assertIsNotNone(evidence)
        self.assertEqual((len(state.records), set(state.names), set(state.used)), before)
        self.assertFalse({'PY', 'SQ', 'POWER', 'CONJ', 'NORM'} & set(state.rules))
        # 系数是已除以分母乘积的既约分数 R = 1/4，其根为 1/2。
        self.assertEqual(evidence['identity']['value'], [1, 4])

        child = realize(state, 1, evidence)
        self.assertEqual(len(state.records), before[0])
        self.assertEqual(child.used, state.used)
        new_records = child.records[len(state.records):]
        self.assertGreaterEqual(len(new_records), 6)
        self.assertTrue(all(record.rule not in FORBIDDEN for record in new_records))
        facts = [record.fact for record in new_records]
        self.assertTrue(any(isinstance(f, Coprime) for f in facts))
        roots = {name for name in child.names - state.names}
        self.assertEqual(roots, {entry['root'] for entry in evidence['factors']})
        root_list = sorted(roots)
        self.assertTrue(any(Equation((var('A'), var(x, 2)), var(y, 2)) in facts
                            for x in root_list for y in root_list if x != y))
        self.assertTrue(any(Equation((var(x, 2), var(y, 2)), var('C')) in facts
                            for x in root_list for y in root_list if x < y))
        # 乘积恢复：2*M*N = B（R=1/4 的根分母为 2）。
        self.assertTrue(any(isinstance(f, Equation) and f.rhs == var('B')
                            and f.lhs[0].coeff == 2 and set(f.lhs[0].names) == roots
                            for f in facts))
        for entry in evidence['factors']:
            root = entry['root']
            self.assertTrue(any(
                isinstance(f, Equation) and f.rhs == Term(((root, 2),), entry['denominator'])
                or (isinstance(f, Equation)
                    and any(t == Term(((root, 2),), entry['denominator']) for t in f.lhs))
                for f in facts))

    def test_product_equals_square_and_cube(self):
        for power in (2, 3):
            with self.subTest(power=power):
                state, src = product_state(power)
                evidence = discover(state, src)
                self.assertIsNotNone(evidence)
                self.assertEqual(evidence['exponent'], power)
                self.assertEqual(evidence['identity']['value'], [1, 1])
                child = realize(state, src, evidence)
                roots = [entry['root'] for entry in evidence['factors']]
                facts = [record.fact for record in child.records[len(state.records):]]
                for entry in evidence['factors']:
                    self.assertEqual(len(entry['coeffs']), 1)
                    name = entry['coeffs'][0][0]
                    self.assertIn(Equation((var(entry['root'], power),), var(name)), facts)
                rhs_name = 'C' if power == 2 else 'D'
                prod = Term((), 1)
                for root in roots:
                    prod = prod * var(root)
                self.assertIn(Equation((prod,), var(rhs_name)), facts)
                self.assertIn(Coprime(roots[0], roots[1]), facts)

    def test_ratio_after_dividing_by_denominator_product(self):
        # 8*A*B*C = D^2：取 P_j=A,B,C（搜索可取混合分母，如 2,1,1），则
        # prod(P_j) = (1/8)*D^2，故 L=1/8；R = L/prod(dens) = 1/16 是完全平方，
        # 但 L 与分母乘积单独都不是平方。必须用 R 而非 L 或分母乘积判断，
        # 并用 R 的根 1/4 作乘积恢复（根乘积乘 4 等于 D）。
        eq = Equation((Term((var('A') * var('B') * var('C')).factors, 8),), var('D', 2))
        state, src = State(eq, RULES), 1
        # A=2, B=9, C=25, D=60 是满足前提的一组正整数。
        parity = state.add(Parity('A', 0), 'CASE', src)
        for a, b in [('A', 'B'), ('A', 'C'), ('B', 'C')]:
            state.add(Coprime(a, b), 'COP', src)
        evidence = discover(state, src)
        self.assertIsNotNone(evidence)
        self.assertEqual(evidence['identity']['value'], [1, 16])
        self.assertEqual(sorted(entry['denominator'] for entry in evidence['factors']),
                         [1, 1, 2])
        child = realize(state, src, evidence)
        facts = [record.fact for record in child.records[len(state.records):]]
        roots = [entry['root'] for entry in evidence['factors']]
        for record in child.records[child.start:child.start+3]:
            self.assertIn(parity, record.refs)
        prod = Term((), 4)
        for root in roots:
            prod = prod * var(root)
        self.assertIn(Equation((prod,), var('D')), facts)

    def test_non_square_ratio_rejected(self):
        # 反例形态：数值上 2*8=4^2，但单独除以 2 后剩 8 不是平方。
        # 若把证据中的 R 篡改为 1/2（分母非完全平方），必须被拒，
        # 不能只看 prod(P_j) 的恒等式系数或某个分母是否为平方。
        state = pythagoras_state()
        evidence = discover(state, 1)
        self.assertIsNotNone(evidence)
        tampered = copy.deepcopy(evidence)
        tampered['identity']['value'] = [1, 2]
        with self.assertRaises(InvalidProof):
            realize(state, 1, tampered)
        # 篡改某个分母使 R 不再是完全幂（同时恒等式也不再成立）。
        tampered = copy.deepcopy(evidence)
        tampered['factors'][0]['denominator'] = 1
        tampered['integrality'][0]['divisor'] = 1
        tampered['integrality'][0]['refs'] = []
        with self.assertRaises(InvalidProof):
            realize(state, 1, tampered)

    def test_missing_coprime_premise_rejected(self):
        state, src = product_state(2, coprime=False)
        self.assertIsNone(discover(state, src))
        complete, complete_src = product_state(2)
        evidence = discover(complete, complete_src)
        with self.assertRaises(InvalidProof):
            realize(state, src, evidence)

    def test_missing_ord_rejected(self):
        state = pythagoras_state()
        evidence = discover(state, 1)
        self.assertIsNotNone(evidence)
        bare = State(state.goal, RULES - {'ORD'}, reserved=('D', 'E', 'F', 'G'))
        # 在无 ORD 的状态上重放同一证据应在规则检查阶段被拒（先于其它事实比较）。
        with self.assertRaises(InvalidProof):
            realize(bare, 1, evidence)
        self.assertIsNone(discover(bare, 1))

    def test_missing_parity_and_tampering_rejected(self):
        state = pythagoras_state()
        evidence = discover(state, 1)
        self.assertIsNotNone(evidence)

        def tamper(mutate):
            bad = copy.deepcopy(evidence)
            mutate(bad)
            with self.assertRaises(InvalidProof):
                realize(state, 1, bad)

        tamper(lambda b: b['factors'][0]['coeffs'][0].__setitem__(2, b['factors'][0]['coeffs'][0][2] + 1))
        tamper(lambda b: b['valuations'].clear())
        tamper(lambda b: b['factors'][0].__setitem__('root', 'Z'))
        tamper(lambda b: b['identity'].__setitem__('value', [2, 1]))
        tamper(lambda b: b['factors'][0].__setitem__('root', 'A'))
        tamper(lambda b: b.__setitem__('source', 999))
        tamper(lambda b: b['coprime_pairs'][0]['combinations'].__setitem__(0, [0, 0]))
        # 单项式编码中同一变量不得出现两次（即使指数不同）。
        tamper(lambda b: b['identity']['resultant_term'].__setitem__(
            'factors', [['B', 1], ['B', 2]]))
        if evidence['recoveries']:
            tamper(lambda b: b['recoveries'][0].__setitem__(
                'coeffs', [1] * len(evidence['factors'])))

    def test_implementation_files_do_not_reference_preset_rules(self):
        root = Path(__file__).resolve().parent.parent / 'descent'
        banned = ["'PY'", '"PY"', "'SQ'", '"SQ"', "'POWER'", '"POWER"',
                  "'CONJ'", '"CONJ"', "'NORM'", '"NORM"']
        for name in ('power_witness.py', 'power_check.py'):
            text = (root / name).read_text()
            self.assertFalse(any(token in text for token in banned), name)
        check_text = (root / 'power_check.py').read_text()
        self.assertNotIn('power_witness', check_text)
        self.assertNotIn('from .rules', check_text)
        self.assertNotIn('from .check', check_text)
        self.assertNotIn('from .gdcheck', check_text)

    def test_invalid_source_and_stale_evidence(self):
        state, src = product_state(2)
        evidence = discover(state, src)
        self.assertIsNotNone(evidence)
        with self.assertRaises(InvalidProof):
            realize(state, 999, evidence)
        self.assertIsNone(discover(state, 999))
        child = realize(state, src, evidence)
        with self.assertRaises(InvalidProof):
            realize(child, src, evidence)


if __name__ == '__main__':
    unittest.main()
