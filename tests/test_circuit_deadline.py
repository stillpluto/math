import copy
import unittest
from fractions import Fraction
from unittest import mock

import descent.proofengine as pe
from descent.proofcheck import InvalidProof, verify
from descent.proofengine import _Engine, _initial_domains, prove_proposition
from descent.statement import parse_problem


class _FakeTime:
    """可控单调时钟：now 可由测试在枚举中途翻转越过截止。"""

    def __init__(self, now=0.0):
        self.now = now
        self.calls = 0

    def monotonic(self):
        self.calls += 1
        return self.now


class CircuitDeadlineTests(unittest.TestCase):
    def test_between_multipliers_deadline_stops(self):
        # 第一个乘子失败且其间已越时：不得再推进生成器构造下一乘子。
        # 第一个乘子返回节点但构造期间已越时：迟到节点须丢弃。
        for returns_node in (False, True):
            with self.subTest(returns_node=returns_node):
                fake = _FakeTime(now=1000.0)
                engine = _Engine(1010.0)
                calls = []
                generations = []
                original_multipliers = engine._multipliers

                def counting_multipliers(poly_, domains_):
                    for item in original_multipliers(poly_, domains_):
                        generations.append(1)
                        yield item

                def stub(effective, variables, domains):
                    calls.append(1)
                    fake.now = 2000.0
                    return {'rule': 'circuit', 'circuits': [], 'multiplier': None} \
                        if returns_node else None

                engine._multipliers = counting_multipliers
                engine._circuit_on = stub
                poly = {'aa': Fraction(1), 'bb': Fraction(1), 'ab': Fraction(-2)}
                with mock.patch.object(pe, 'time', fake):
                    result = engine._try_circuit(poly, {'a': 'nn', 'b': 'nn'})
                self.assertIsNone(result)
                self.assertEqual(len(calls), 1)
                # 生成器每产出一个乘子即已构造其乘积；只应产出第一个。
                self.assertEqual(len(generations), 1)

    def test_deadline_inside_single_circuit_enumeration_stops_early(self):
        fake = _FakeTime(now=0.0)
        original_mono_of = pe._mono_of
        original_product = pe.product
        mono_calls = [0]
        product_yields = [0]

        def counting_mono_of(exp, variables):
            mono_calls[0] += 1
            if mono_calls[0] == 40:
                fake.now = 100.0  # 枚举中途翻转：此时刚进入内层枚举不久
            return original_mono_of(exp, variables)

        def counting_product(*args):
            for item in original_product(*args):
                product_yields[0] += 1
                yield item

        # 自拟通用多项式（nn 域不跳奇偶）：负项指数 (12,12) 的单个负项在
        # 一轮内有 (2*12+1)^2=625 个 beta 组合、169 个 alpha 组合，
        # 每 beta 作 2 次单项构造，完整枚举仅第一项即 1250 次构造。
        # 最内层每 64 个 beta 查截止，故翻转后应在约 63 个 beta（126 次
        # 构造、65 次 product 产出）处中止；若移除该检查，须跑完第一项
        # 的 1250 次构造才会被应用前检查截住，下方上界将明确失败。
        poly = {'a' * 24: Fraction(1), 'b' * 24: Fraction(1),
                'a' * 12 + 'b' * 12: Fraction(-2)}
        engine = _Engine(10.0)
        with mock.patch.object(pe, 'time', fake), \
                mock.patch.object(pe, '_mono_of', counting_mono_of), \
                mock.patch.object(pe, 'product', counting_product):
            result = engine._circuit_on(
                dict(poly), ['a', 'b'], {'a': 'nn', 'b': 'nn'})
        self.assertIsNone(result)
        self.assertGreaterEqual(mono_calls[0], 40)
        self.assertLess(mono_calls[0], 600)
        self.assertLess(product_yields[0], 300)

    def test_late_circuit_success_is_discarded(self):
        # 无负项且系数合格本应成功，但合格判定期间越时，迟到证据不得成功。
        fake = _FakeTime(now=0.0)
        original_coeff_ok = pe._coeff_ok

        def expiring_coeff_ok(poly, domains):
            fake.now = 100.0
            return original_coeff_ok(poly, domains)

        engine = _Engine(10.0)
        with mock.patch.object(pe, 'time', fake), \
                mock.patch.object(pe, '_coeff_ok', expiring_coeff_ok):
            result = engine._circuit_on({'aa': Fraction(1)}, ['a'], {'a': 'nn'})
        self.assertIsNone(result)

    def _leaf_circuit_cert(self, goal, domain):
        # 公开入口的解析/初始域 + 叶策略 _try_circuit 取得真实节点，
        # 再由独立核验器对原题重放（不手工构造证明节点）。
        problem = parse_problem(goal, '', domain)
        domains = _initial_domains(problem)
        engine = _Engine(float('inf'))
        node = engine._try_circuit(problem.goal.fact.p, domains)
        cert = {'goal': problem.goal.source,
                'given': problem.header()['given'],
                'domain': problem.domain, 'proof': node}
        return node, cert

    def test_nonempty_circuit_m1_fractional_verified(self):
        # m=1（空单项式因子）、正分数权重：单个负项由一条非空电路消去。
        node, cert = self._leaf_circuit_cert('a^2-a*b+b^2>=0', 'natural')
        self.assertIsNotNone(node)
        self.assertEqual(node['rule'], 'circuit')
        self.assertIsNone(node['multiplier'])
        self.assertEqual(len(node['circuits']), 1)
        circ = node['circuits'][0]
        self.assertEqual({circ['a'], circ['b']}, {'a', 'b'})
        self.assertEqual(circ['m'], '')
        self.assertEqual(Fraction(circ['amount']), Fraction(1, 2))
        verify('a^2-a*b+b^2>=0', cert, '', 'natural')

    def test_nonempty_circuit_monomial_factor_public_entry(self):
        # 公开入口实际可达：coeff/sos/贪心平方和未命中后 circuit 命中，
        # m=a 为自然域下合法的非负单项因子，权重为正整数 1。
        goal = 'a^3-2*a^2*b+a*b^2>=0'
        result = prove_proposition(goal, '', 'natural', time_budget=10)
        self.assertEqual(result['status'], 'proved')
        proof = result['certificate']['proof']
        self.assertEqual(proof['rule'], 'circuit')
        self.assertEqual(len(proof['circuits']), 1)
        circ = proof['circuits'][0]
        self.assertEqual({circ['a'], circ['b']}, {'a', 'b'})
        self.assertEqual(circ['m'], 'a')
        self.assertEqual(Fraction(circ['amount']), Fraction(1))
        verify(goal, result['certificate'], '', 'natural')

    def test_nonempty_circuit_multiple_negatives_and_repeated_rounds(self):
        # 多个负项同轮处理：三条 m=1、权重 1/2 的电路分别消去三个负项；
        # 候选正平方项只按当前正余量扣减，待处理负项不被误扣。
        node, cert = self._leaf_circuit_cert(
            'a^2+b^2+c^2-a*b-a*c-b*c>=0', 'natural')
        self.assertIsNotNone(node)
        self.assertEqual(node['rule'], 'circuit')
        self.assertEqual(len(node['circuits']), 3)
        pairs = {frozenset((c['a'], c['b'])) for c in node['circuits']}
        self.assertEqual(pairs, {frozenset('ab'), frozenset('ac'), frozenset('bc')})
        for circ in node['circuits']:
            self.assertEqual(circ['m'], '')
            self.assertEqual(Fraction(circ['amount']), Fraction(1, 2))
        verify('a^2+b^2+c^2-a*b-a*c-b*c>=0', cert, '', 'natural')

        # 同一负项跨两轮：每轮权重受当前端点余量限制，合计两条电路消去。
        node, cert = self._leaf_circuit_cert(
            'a^4*b^2+1+a^2*b^2+a^2>=4*a^2*b', 'natural')
        self.assertIsNotNone(node)
        self.assertEqual(len(node['circuits']), 2)
        self.assertEqual({c['m'] for c in node['circuits']}, {'', 'aa'})
        for circ in node['circuits']:
            self.assertEqual(Fraction(circ['amount']), Fraction(1))
        verify('a^4*b^2+1+a^2*b^2+a^2>=4*a^2*b', cert, '', 'natural')

    def test_circuit_rejects_unsolvable_and_tampered(self):
        engine = _Engine(float('inf'))
        unsat = {'aa': Fraction(1), 'bb': Fraction(1), 'ab': Fraction(-3)}
        self.assertIsNone(engine._circuit_on(
            dict(unsat), ['a', 'b'], {'a': 'nn', 'b': 'nn'}))
        unsat2 = {'aa': Fraction(1), 'ab': Fraction(-2)}
        self.assertIsNone(engine._circuit_on(
            dict(unsat2), ['a', 'b'], {'a': 'nn', 'b': 'nn'}))

        result = prove_proposition(
            'a^3-2*a^2*b+a*b^2>=0', '', 'natural', time_budget=10)
        self.assertEqual(result['certificate']['proof']['rule'], 'circuit')
        for bad_amount in ('2', '-1'):
            bad = copy.deepcopy(result['certificate'])
            bad['proof']['circuits'][0]['amount'] = bad_amount
            with self.subTest(bad_amount=bad_amount):
                with self.assertRaises(InvalidProof):
                    verify('a^3-2*a^2*b+a*b^2>=0', bad, '', 'natural')
        # m=a 在实数域非负依据不足：同一节点换实数域须被核验器拒绝。
        bad_domain = copy.deepcopy(result['certificate'])
        bad_domain['domain'] = 'real'
        with self.assertRaises(InvalidProof):
            verify('a^3-2*a^2*b+a*b^2>=0', bad_domain, '', 'real')

    def test_original_budget_paths_and_public_entry(self):
        fake = _FakeTime(now=0.0)
        with mock.patch.object(pe, 'time', fake):
            self.assertTrue(_Engine(float('inf'))._time_left())

        # 省略参数走原有缺省预算；显式合法有限预算与 inf 亦为原有支持路径。
        omitted = prove_proposition('a^2+b^2>=2*a*b', '', 'real')
        self.assertEqual(omitted['status'], 'proved')
        verify('a^2+b^2>=2*a*b', omitted['certificate'], '', 'real')
        for budget in (float('inf'), 10):
            with self.subTest(time_budget=budget):
                result = prove_proposition(
                    'a^2+b^2>=2*a*b', '', 'real', time_budget=budget)
                self.assertEqual(result['status'], 'proved')
                verify('a^2+b^2>=2*a*b', result['certificate'], '', 'real')

        # 截止即为起点时刻：单调时钟非减，后续检查恒已越时，回退 UNKNOWN。
        result = prove_proposition('a^2+b^2>=2*a*b', '', 'real', time_budget=0)
        self.assertEqual(result['status'], 'unknown')
        self.assertIsNone(result['certificate'])


if __name__ == '__main__':
    unittest.main()
