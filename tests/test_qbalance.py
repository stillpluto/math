"""qbalance_search/qbalance_check 测试：通用余数界、临界等号与篡改拒绝。"""
from __future__ import annotations

import copy
import json
import math
import unittest
from itertools import product

from descent.qbalance_check import instance_certificate, symmetric_residue, verify
from descent.qbalance_search import discover, evaluate_instance, find_counterexample


def _roundtrip(cert):
    return json.loads(json.dumps(cert))


# (weights, w, k, 期望 u, 期望 k')
INSTANCE_CASES = [
    # A=4, k 奇：u=[1,2,-1,2]，Q(u)=10，k'=2<5
    ([1, 1, 1, 1], [6, 2, -6, 12], 5, [1, 2, -1, 2], 2),
    # A=4, k 偶，某分量严格小于半模长：Q(u)=6，k'=1<6
    ([1, 1, 1, 1], [7, 1, -4, 6], 6, [1, 1, 2, 0], 1),
    # A=3 <4：Q(u)=8，k'=2<4
    ([1, 1, 1], [2, -2, 4], 4, [2, 2, 0], 2),
    # 带权 A=4：Q(u)=2*1+1=3，k'=1<3
    ([2, 1, 1], [4, 1, 3], 3, [1, 1, 0], 1),
    # A=5>4 但实际余数小：Q(u)=10，k'=2<5（仅直接验算，非通用界）
    ([1, 1, 1, 1, 1], [6, 2, -1, 2, 0], 5, [1, 2, -1, 2, 0], 2),
    # 带权 A=6：Q(u)=15，k'=3<5
    ([1, 2, 3], [2, 2, 6], 5, [2, 2, 1], 3),
]


class TestBoundCertificate(unittest.TestCase):
    def test_bound_ok_for_sum_le_4(self):
        for weights in ([1], [4], [1, 1, 1], [2, 1, 1], [1, 1, 1, 1], [3, 1]):
            cert = discover(weights)
            self.assertIsNotNone(cert, weights)
            self.assertEqual(cert["kind"], "qbalance_bound")
            self.assertEqual(cert["sum_weights"], sum(weights))
            self.assertTrue(verify(weights, cert))
            self.assertTrue(verify(weights, _roundtrip(cert)))
            self.assertTrue(verify(tuple(weights), _roundtrip(cert)))

    def test_bound_rejected_for_sum_gt_4(self):
        # A>4 的 discover 结果若存在只能是具体实例证书，不得是通用界证书。
        for weights in ([1, 1, 1, 1, 1], [2, 1, 1, 1], [5], [3, 3]):
            cert = discover(weights)
            if cert is not None:
                self.assertEqual(cert["kind"], "qbalance_instance")
                self.assertTrue(verify(weights, cert))
        # 以 A=4 界证书配 A>4 权重（或反之）必须拒绝。
        bound4 = discover([1, 1, 1, 1])
        self.assertFalse(verify([1, 1, 1, 1, 1], bound4))
        self.assertFalse(verify([2, 1, 1, 1], bound4))
        forged = copy.deepcopy(bound4)
        forged["weights"] = [1, 1, 1, 1, 1]
        forged["sum_weights"] = 5
        self.assertFalse(verify([1, 1, 1, 1, 1], forged))


class TestInstanceCertificate(unittest.TestCase):
    def test_instances_verify_and_match_expected(self):
        for weights, w, k, u, kp in INSTANCE_CASES:
            cert = discover(weights, w=w, k=k)
            self.assertIsNotNone(cert, (weights, w, k))
            self.assertEqual(cert["kind"], "qbalance_instance")
            self.assertEqual(cert["u"], u)
            self.assertEqual(cert["k_prime"], kp)
            self.assertEqual(cert["n"], sum(a * v * v for a, v in zip(weights, w)) // k)
            self.assertTrue(verify(weights, cert))
            self.assertTrue(verify(weights, _roundtrip(cert)))
            diag = evaluate_instance(weights, w, k)
            self.assertEqual(diag["status"], "descent")
            self.assertEqual(diag["u"], u)

    def test_tie_sign_flexible(self):
        # k=4 的半模分量 -2 与 +2 同余、绝对值与平方相同：以 -2 规范
        # 生成的证书合法，规范证书仅翻转该齐平分量符号仍是同一局部
        # 关系（bound 只依赖 |u|），故仍通过；非齐平分量翻号则被拒
        # （见 TestTamperingAndMalformed 中 u[1] 翻号用例）。
        weights, w, k = [1, 1, 1], [2, -2, 4], 4
        cert = instance_certificate(weights, w, k, u=[-2, 2, 0])
        self.assertTrue(verify(weights, cert))
        flipped = copy.deepcopy(discover(weights, w=w, k=k))
        flipped["u"][0] = -flipped["u"][0]
        self.assertTrue(verify(weights, flipped))

    def test_discover_modes_w_only_and_k_only(self):
        cert = discover([1, 1, 1, 1], w=[6, 2, -6, 12])  # k 由搜索在 2..64 内找到
        self.assertIsNotNone(cert)
        self.assertTrue(verify([1, 1, 1, 1], cert))
        cert = discover([1, 1, 1, 1], k=5)  # 以剩余向量为 w 搜索
        self.assertIsNotNone(cert)
        self.assertTrue(verify([1, 1, 1, 1], cert))
        cert = discover([1, 1, 1, 1], k=5, n=2)  # 固定 n=Q(w)/k 后搜索
        self.assertIsNotNone(cert)
        self.assertEqual(cert["n"], 2)
        self.assertTrue(verify([1, 1, 1, 1], cert))
        self.assertIsNone(discover([1, 1, 1, 1], k=5, n=999))
        # 候选预算=1：首个剩余向量不满足，返回 None 而非未验证书。
        self.assertIsNone(discover([1, 1, 1, 1], k=5, max_candidates=1))
        # 位置整数按 k 解释。
        cert = discover([1, 1, 1, 1], 5)
        self.assertIsNotNone(cert)
        self.assertEqual(cert["k"], 5)
        self.assertTrue(verify([1, 1, 1, 1], cert))
        # 别名形式（witness/modulus）。
        cert = discover([1, 1, 1, 1], witness=[6, 2, -6, 12], modulus=5)
        self.assertIsNotNone(cert)
        self.assertTrue(verify([1, 1, 1, 1], cert))


class TestPremiseFailuresAndCounterexamples(unittest.TestCase):
    def test_zero_u_excluded(self):
        weights, w, k = [1, 1, 1, 1], [3, 6, 0, -3], 3
        diag = evaluate_instance(weights, w, k)
        self.assertEqual(diag["status"], "u_zero_no_positive_kprime")
        self.assertEqual(diag["u"], [0, 0, 0, 0])
        self.assertIsNone(discover(weights, w=w, k=k))

    def test_all_half_equality_case_a4(self):
        # 临界等号：k=4 全半时 Q(u)=k^2 且 k^2|Q(w)；该例同时 k|n，前提失败。
        weights, w, k = [1, 1, 1, 1], [2, 2, 2, 2], 4
        diag = evaluate_instance(weights, w, k)
        self.assertEqual(diag["status"], "premise_k_dvd_n")
        self.assertTrue(diag["all_half"])
        self.assertEqual(diag["q_u"], k * k)
        q_w = sum(v * v for v in w)
        self.assertEqual(q_w % (k * k), 0)  # 有限同余结论直接重算
        self.assertIsNone(discover(weights, w=w, k=k))

    def test_all_half_finite_congruence_enumeration(self):
        # k=2m、每分量为 m*(奇数) 时 Q(w) ≡ A*m^2 (mod k^2)；A=4 时为 0，
        # 故 k^2|Q(w)=k*n 蕴含 k|n——前提 P4 下全半等号不可能（有限枚举佐证，
        # 一般证明见 qbalance_check 文档步骤 6 的恒等式）。
        weights = [1, 1, 1, 1]
        for k in (2, 4, 6, 8):
            m = k // 2
            for t in product((-1, 0, 1), repeat=4):
                w = [m * (2 * ti + 1) for ti in t]
                q_w = sum(v * v for v in w)
                self.assertEqual(q_w % (k * k), 0, (k, w))
                self.assertEqual(q_w % k, 0)
                self.assertEqual((q_w // k) % k, 0)  # k|n

    def test_no_descent_counterexamples(self):
        cases = [
            ([1, 1, 1, 1, 1], [2, 2, 2, 2, 2], 4),   # A=5，Q(u)=20>16
            ([2, 1, 1, 1], [2, 2, 2, 2], 4),          # 带权 A=5，Q(u)=20>16
            ([5], [2], 4),                            # 一维 A=5，Q(u)=20>16
        ]
        for weights, w, k in cases:
            diag = evaluate_instance(weights, w, k)
            self.assertEqual(diag["status"], "no_descent_q_u_gt_k2", diag)
            # 独立重算前提：真反例而非前提失败。
            q_w = sum(a * v * v for a, v in zip(weights, w))
            self.assertEqual(q_w % k, 0)
            self.assertNotEqual((q_w // k) % k, 0)
            self.assertIsNone(discover(weights, w=w, k=k))
            found = find_counterexample(weights, max_k=6, max_candidates=20000)
            self.assertIsNotNone(found, weights)
            self.assertTrue(found["status"].startswith("no_descent"), found)

    def test_no_counterexample_in_small_range_for_sum_le_4(self):
        # 仅在所枚举有限范围内（k<=max_k、w=r 剩余向量）无反例，不冒充全称证明。
        for weights in ([1, 1, 1, 1], [2, 1, 1], [1, 1, 1]):
            self.assertIsNone(
                find_counterexample(weights, max_k=5, max_candidates=20000))

    def test_other_premise_failures(self):
        self.assertEqual(evaluate_instance([1, 1, 1, 1], [1, 0, 0, 0], 5)["status"],
                         "premise_Qw_not_divisible_by_k")
        self.assertEqual(
            evaluate_instance([1, 1, 1, 1], [6, 2, -6, 12], 5, n=43)["status"],
            "premise_n_mismatch")
        self.assertEqual(evaluate_instance([1, 1, 1, 1], [0, 0, 0, 0], 5)["status"],
                         "premise_n_not_positive")
        self.assertEqual(evaluate_instance([1, 1, 1, 1], [6, 2, -6, 12], 1)["status"],
                         "invalid_input")
        self.assertEqual(evaluate_instance([0, 1], [1, 1], 5)["status"],
                         "invalid_weights")


class TestTamperingAndMalformed(unittest.TestCase):
    def setUp(self):
        self.weights, self.w, self.k = [1, 1, 1, 1], [6, 2, -6, 12], 5
        self.cert = discover(self.weights, w=self.w, k=self.k)
        self.assertTrue(verify(self.weights, self.cert))

    def test_each_field_tamper_rejected(self):
        mutations = []
        c = copy.deepcopy(self.cert); c["k_prime"] += 1; mutations.append(c)
        c = copy.deepcopy(self.cert); c["n"] += 1; mutations.append(c)
        c = copy.deepcopy(self.cert); c["k"] += 1; mutations.append(c)
        c = copy.deepcopy(self.cert); c["w"][0] += 1; mutations.append(c)
        c = copy.deepcopy(self.cert); c["u"][0] += self.k; mutations.append(c)
        c = copy.deepcopy(self.cert); c["u"][1] = -c["u"][1]; mutations.append(c)
        c = copy.deepcopy(self.cert); c["weights"] = [1, 1, 1, 2]; mutations.append(c)
        c = copy.deepcopy(self.cert); c["bound"]["four_q_u"] += 1; mutations.append(c)
        c = copy.deepcopy(self.cert); c["bound"]["sum_weights"] = 3; mutations.append(c)
        c = copy.deepcopy(self.cert)
        c["bound"]["equality_excluded_by"] = "sum_weights_lt_4"; mutations.append(c)
        c = copy.deepcopy(self.cert)
        c["bound"]["four_q_u"] = float(c["bound"]["four_q_u"]); mutations.append(c)
        c = copy.deepcopy(self.cert); c["bound"]["all_half"] = 0; mutations.append(c)
        c = copy.deepcopy(self.cert)
        c["bound"]["twice_abs_u"][0] = float(c["bound"]["twice_abs_u"][0])
        mutations.append(c)
        c = copy.deepcopy(self.cert); c["bound"]["k_even"] = 0; mutations.append(c)
        c = copy.deepcopy(self.cert); c["weights"][0] = 1.0; mutations.append(c)
        c = copy.deepcopy(self.cert); c["weights"][0] = True; mutations.append(c)
        c = copy.deepcopy(self.cert); c["extra"] = 1; mutations.append(c)
        c = copy.deepcopy(self.cert); del c["k_prime"]; mutations.append(c)
        c = copy.deepcopy(self.cert); c["k_prime"] = True; mutations.append(c)
        c = copy.deepcopy(self.cert); c["u"][0] = 1.0; mutations.append(c)
        c = copy.deepcopy(self.cert); c["u"] = c["u"][:3]; mutations.append(c)
        c = copy.deepcopy(self.cert); c["kind"] = "qbalance_bound"; mutations.append(c)
        for bad in mutations:
            self.assertFalse(verify(self.weights, bad), bad)

    def test_wrong_weights_and_malformed_cert_rejected(self):
        self.assertFalse(verify([1, 1, 1, 2], self.cert))
        self.assertFalse(verify([1, 1, 1], self.cert))
        for bad_weights in (None, "1111", [1, 1, 1, True], [1.0, 1, 1, 1],
                            [0, 1, 1, 1], [-1, 1, 1, 1], [], [1] * 7, 5):
            self.assertFalse(verify(bad_weights, self.cert), bad_weights)
            self.assertIsNone(discover(bad_weights, w=self.w, k=self.k), bad_weights)
        for bad_cert in (None, [], "x", 42, {}, {"kind": "unknown"}):
            self.assertFalse(verify(self.weights, bad_cert), bad_cert)

    def test_bound_certificate_tampering(self):
        cert = discover([1, 1, 1, 1])
        for mutate in (
                lambda c: c.update(sum_weights=3),
                lambda c: c.update(generic_condition="sum_weights<=5"),
                lambda c: c["proof"].update(odd_square_coeffs=[0, 4, 5]),
                lambda c: c["proof"].update(odd_square_coeffs=[0, 4.0, 4]),
                lambda c: c["proof"].update(odd_square_multiple=4),
                lambda c: c["proof"].update(all_half_residue_coeff=5),
                lambda c: c["proof"].update(four_q_bound_coeff=2),
                lambda c: c["proof"].pop("zero_u_factor_power"),
                lambda c: c["weights"].__setitem__(0, True),
                lambda c: c["weights"].__setitem__(0, 1.0)):
            bad = copy.deepcopy(cert)
            mutate(bad)
            self.assertFalse(verify([1, 1, 1, 1], bad), bad)
        # True==1 / 1.0==1 的严格类型拒绝（sum_weights=1 的权重表上验）。
        cert1 = discover([1])
        self.assertTrue(verify([1], cert1))
        for bad_value in (True, 1.0):
            bad = copy.deepcopy(cert1)
            bad["sum_weights"] = bad_value
            self.assertFalse(verify([1], bad), bad)
            bad = copy.deepcopy(cert1)
            bad["proof"]["all_half_residue_coeff"] = bad_value  # 正确值恰为 1
            self.assertFalse(verify([1], bad), bad)


class TestOddSquareExpansion(unittest.TestCase):
    def test_expansion_recomputed_not_copied(self):
        # (1+2t)^2-1 由卷积展开为 [0,4,4]，且恒等于 4t(t+1)、可被 8 整除。
        from descent.qbalance_check import (
            _odd_square_coeffs, _odd_square_factor8_ok, _poly_mul)
        self.assertEqual(_odd_square_coeffs(), [0, 4, 4])
        self.assertEqual([4 * c for c in _poly_mul([0, 1], [1, 1])], [0, 4, 4])
        self.assertTrue(_odd_square_factor8_ok())
        # 结构化证书中的系数与展开一致（discover 产物）。
        cert = discover([1, 1, 1, 1])
        self.assertEqual(cert["proof"]["odd_square_coeffs"], [0, 4, 4])
        self.assertEqual(cert["proof"]["odd_square_multiple"], 8)


class TestTimeBudgets(unittest.TestCase):
    """时限一经提供必须有限为正：非有限/非正/bool/字符串一律拒绝，
    不回退缺省、不形成无超时；完全不提供时缺省行为不变。"""

    BAD_LIMITS = (0, -1, -0.5, math.inf, -math.inf, math.nan, True, "5", 10 ** 400)

    def test_discover_rejects_bad_time_limits(self):
        # 以本应立即返回 bound 证书的权重验证：坏时限使整次搜索被拒，
        # 而非回退 5 秒后照常返回。deadline 别名同样拒绝。
        for bad in self.BAD_LIMITS:
            self.assertIsNone(discover([1, 1, 1, 1], time_limit_s=bad), bad)
            self.assertIsNone(discover([1, 1, 1, 1], timeout_s=bad), bad)
            self.assertIsNone(discover([1, 1, 1, 1], deadline=bad), bad)
            self.assertIsNone(
                discover([1, 1, 1, 1], w=[6, 2, -6, 12], k=5, time_limit_s=bad),
                bad)

    def test_find_counterexample_rejects_bad_time_limits(self):
        for bad in self.BAD_LIMITS:
            self.assertIsNone(
                find_counterexample([1, 1, 1, 1, 1], max_k=4, time_limit_s=bad),
                bad)

    def test_default_and_valid_time_limits_unchanged(self):
        # 不提供时限：缺省行为不变（bound 证书照常返回）。
        self.assertIsNotNone(discover([1, 1, 1, 1]))
        # 提供有限正时限：正常返回。
        cert = discover([1, 1, 1, 1], time_limit_s=5)
        self.assertIsNotNone(cert)
        self.assertTrue(verify([1, 1, 1, 1], cert))
        cert = discover([1, 1, 1, 1], time_limit_s=0.5)
        self.assertIsNotNone(cert)
        # find_counterexample 有限正时限照常工作（反例与无反例两路）。
        self.assertIsNotNone(
            find_counterexample([1, 1, 1, 1, 1], max_k=4, time_limit_s=5))
        self.assertIsNone(
            find_counterexample([1, 1, 1, 1], max_k=3, time_limit_s=5))


class TestSymmetricResidue(unittest.TestCase):
    def test_symmetric_residue_properties(self):
        for k in range(2, 13):
            for v in range(-30, 31):
                u = symmetric_residue(v, k)
                self.assertEqual((u - v) % k, 0)
                self.assertLessEqual(2 * abs(u), k)
                # 同类中无绝对值更小者（齐平情形另一符号等值）。
                for other in range(v - 3 * k, v + 3 * k + 1):
                    if (other - v) % k == 0:
                        self.assertLessEqual(abs(u), abs(other))


if __name__ == "__main__":
    unittest.main()
