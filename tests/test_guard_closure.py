"""有限仿射状态固定映射闭合检查的测试（合成最小例子 + 现有表实测归档）。

被测对象是 descent.qguard_closure：只复算“整个源仿射状态上的二次
恒等式 + 目标包含”与环复合，不搜索、不签发整题结论。
合成例子全部是人工给出的最小例子（报告中已标注来源），
程序只精确复算；变异测试把符号、偏移、倍率逐一改坏，
要求检查器以相应原因拒绝。
"""
import json
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from benchmarks import guarded_closure

from descent.qguard_closure import (affine_minimum, apply_signed_permutation,
                                    check_cycle, check_transition, cycle_totals,
                                    is_positive_definite, parametrize)

ROOT = Path(__file__).resolve().parents[1]
I2 = [[1, 0], [0, 1]]
I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
INDEF2 = [[1, 0], [0, -1]]

# 合成成功边（人工最小例子）：源状态 a=b，目标状态第二坐标=1，
# F(a,b,c,d)=(a+b, -a+b+1, c+d, d-c)，Q(F(w))=2Q(w)+1 在 a=b 上恒等。
EQ_AB = [((1, -1, 0, 0), 0)]
EQ_B1 = [((0, 1, 0, 0), 1)]
F_AB = [[1, 1, 0, 0], [-1, 1, 0, 0], [0, 0, 1, 1], [0, 0, -1, 1]]
T_AB = (0, 1, 0, 0)
# 无条件倍增环：(a+b, a-b, c+d, c-d)，Q(F)=2Q，r=0 自环。
F_DOUBLE = [[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 1, 1], [0, 0, 1, -1]]


class TestAffineMinimum(unittest.TestCase):
    def test_homogeneous_hyperplane_min_zero(self):
        info = affine_minimum(EQ_AB, 4, I4)
        self.assertEqual(info["dimension"], 3)
        self.assertEqual(info["minimum"], Fraction(0))
        self.assertTrue(info["is_minimum"])

    def test_offset_hyperplane_min_and_point(self):
        # 2a+c+d=1：最小点 (2,0,1,1)/6，最小值 1/6。
        info = affine_minimum([((2, 0, 1, 1), 1)], 4, I4)
        self.assertEqual(info["minimum"], Fraction(1, 6))
        self.assertEqual(info["stationary_point"],
                         (Fraction(1, 3), Fraction(0),
                          Fraction(1, 6), Fraction(1, 6)))

    def test_line_y1_min_one(self):
        info = affine_minimum([((0, 1), 1)], 2, I2)
        self.assertEqual(info["minimum"], Fraction(1))
        self.assertEqual(info["stationary_point"], (Fraction(0), Fraction(1)))

    def test_inconsistent_state(self):
        self.assertIsNone(parametrize([((1, 0), 0), ((1, 0), 1)], 2))
        info = affine_minimum([((1, 0), 0), ((1, 0), 1)], 2, I2)
        self.assertEqual(info["status"], "inconsistent")

    def test_indefinite_gram_not_positive_definite(self):
        self.assertFalse(is_positive_definite(INDEF2))
        self.assertTrue(is_positive_definite(I2))
        info = affine_minimum([((0, 1), 1)], 2, INDEF2)
        self.assertEqual(info["minimum"], Fraction(-1))


class TestTransitions(unittest.TestCase):
    def test_unconditional_double_self_loop(self):
        res = check_transition([], [], F_DOUBLE, (0, 0, 0, 0), 2, 0, I4)
        self.assertEqual(res["status"], "verified")
        cyc = check_cycle([{"source_equations": [], "target_equations": [],
                            "matrix": F_DOUBLE, "offset": (0, 0, 0, 0),
                            "k": 2, "r": 0}], I4)
        self.assertEqual(cyc["status"], "verified")
        self.assertEqual((cyc["total_k"], cyc["total_r"]), (2, 0))
        self.assertEqual(cyc["source_minimum"], Fraction(0))
        self.assertEqual(cyc["formula_residual"], Fraction(0))

    def test_guarded_edge_to_offset_target(self):
        res = check_transition(EQ_AB, EQ_B1, F_AB, T_AB, 2, 1, I4)
        self.assertEqual(res["status"], "verified")
        self.assertEqual(res["source_minimum"], Fraction(0))

    def test_sign_flip_breaks_target_only(self):
        bad = [F_AB[0], [1, -1, 0, 0], F_AB[2], F_AB[3]]
        res = check_transition(EQ_AB, EQ_B1, bad, (0, -1, 0, 0), 2, 1, I4)
        self.assertEqual(res["reason"], "target_not_reached")

    def test_remainder_mutation_breaks_identity(self):
        res = check_transition(EQ_AB, EQ_B1, F_AB, T_AB, 2, 0, I4)
        self.assertEqual(res["reason"], "identity_failure")
        self.assertEqual(res["residual"]["constant"], Fraction(1))

    def test_offset_mutation_breaks_identity(self):
        res = check_transition(EQ_AB, EQ_B1, F_AB, (0, 2, 0, 0), 2, 1, I4)
        self.assertEqual(res["reason"], "identity_failure")

    def test_multiplier_mutation_breaks_identity(self):
        res = check_transition(EQ_AB, EQ_B1, F_AB, T_AB, 3, 1, I4)
        self.assertEqual(res["reason"], "identity_failure")

    def test_invalid_steps_and_floats_rejected(self):
        self.assertEqual(
            check_transition([], [], F_DOUBLE, (0, 0, 0, 0), 1, 0, I4)["reason"],
            "invalid_step")
        self.assertEqual(
            check_transition([], [], F_DOUBLE, (0, 0, 0, 0), 2, 2, I4)["reason"],
            "invalid_step")
        bad = [[0.5, 0], [0, 1]]
        self.assertEqual(
            check_transition([], [], bad, (0, 0), 2, 0, I2)["reason"],
            "malformed")

    def test_minimal_cycle_obstruction_y1(self):
        # 线 y=1 上 F(x,y)=(2x,1)：二次与一次项与 K=4 匹配，
        # 常数项强制 R=-3=-(4-1)*min Q，故 R=1 的“环”在恒等式处失败，
        # 残差常数恰 -4。
        res = check_transition([((0, 1), 1)], [((0, 1), 1)],
                               [[2, 0], [0, 0]], (0, 1), 4, 1, I2)
        self.assertEqual(res["reason"], "identity_failure")
        self.assertEqual(res["residual"]["constant"], Fraction(-4))
        self.assertEqual(res["residual"]["linear"], (Fraction(0),))
        self.assertEqual(res["source_minimum"], Fraction(1))

    def test_two_step_cycle_attempt_fails_at_second_edge(self):
        # A0(a=b) -> A1(b=1) 是已验证边；回程取 2 倍坐标置换，
        # 恒等式 Q'=4Q 成立但像不落入 a=b，条件不传递。
        back = [[0, 2, 0, 0], [2, 0, 0, 0], [0, 0, 0, 2], [0, 0, 2, 0]]
        cyc = check_cycle([
            {"source_equations": EQ_AB, "target_equations": EQ_B1,
             "matrix": F_AB, "offset": T_AB, "k": 2, "r": 1},
            {"source_equations": EQ_B1, "target_equations": EQ_AB,
             "matrix": back, "offset": (0, 0, 0, 0), "k": 4, "r": 0},
        ], I4)
        self.assertEqual(cyc["status"], "rejected")
        self.assertEqual(cyc["first_failure"], "target_not_reached")

    def test_indefinite_counterexample_cycle(self):
        # 去掉正定假设后同一点有 R=3>0 的自环：Q=x^2-y^2，
        # y=1 上 F(x,y)=(2x,1) 给 Q(F)=4Q+3，min Q=-1，
        # 公式 R=-(K-1)*min 仍给出 3。说明正定（或 min>=0）不可缺。
        cyc = check_cycle([{"source_equations": [((0, 1), 1)],
                            "target_equations": [((0, 1), 1)],
                            "matrix": [[2, 0], [0, 0]], "offset": (0, 1),
                            "k": 4, "r": 3}], INDEF2)
        self.assertEqual(cyc["status"], "verified")
        self.assertFalse(cyc["gram_positive_definite"])
        self.assertEqual((cyc["total_k"], cyc["total_r"]), (4, 3))
        self.assertEqual(cyc["source_minimum"], Fraction(-1))
        self.assertEqual(cyc["formula_residual"], Fraction(0))

    def test_thin_point_state_is_not_a_cycle(self):
        # 单点 {(1,0)} 上 F(1,0)=(2,1) 满足 5=4*1+1（手工点验），
        # 但在整平面上恒等式失败；以该点为状态时像也不回到该点。
        res = check_transition([], [], [[2, 0], [0, 1]], (0, 1), 4, 1, I2)
        self.assertEqual(res["reason"], "identity_failure")
        point = [((1, 0), 1), ((0, 1), 0)]
        res2 = check_transition(point, point, [[2, 0], [0, 1]], (0, 1), 4, 1, I2)
        self.assertEqual(res2["reason"], "target_not_reached")
        self.assertEqual(res2["source_minimum"], Fraction(1))

    def test_cycle_totals_and_signed_permutation(self):
        self.assertEqual(cycle_totals([(2, 1), (4, 3)]), (8, 7))
        m, t = apply_signed_permutation(F_AB, T_AB, (1, 0, 3, 2), (-1, 1, 1, -1))
        self.assertEqual(m[0], (Fraction(1), Fraction(-1), Fraction(0), Fraction(0)))
        self.assertEqual(m[1], (Fraction(1), Fraction(1), Fraction(0), Fraction(0)))
        self.assertEqual(t, (Fraction(-1), Fraction(0), Fraction(0), Fraction(0)))
        with self.assertRaises(ValueError):
            apply_signed_permutation(F_AB, T_AB, (0, 0, 1, 2), (1, 1, 1, 1))


class TestAsymmetricGram(unittest.TestCase):
    # 非对称 Gram 不对应任何二次型的极化；入口须以 asymmetric_gram
    # 明确拒绝，不得继续计算后误报 identity_failure。
    ASYM = [[1, 1], [0, 1]]

    def test_check_transition_rejects_asymmetric_gram(self):
        res = check_transition([], [], [[2, 0], [0, 0]], (0, 1), 4, 1, self.ASYM)
        self.assertEqual(res["reason"], "asymmetric_gram")
        res2 = check_transition([], [], [[2, 0], [0, 2]], (0, 0), 4, 0, self.ASYM)
        self.assertEqual(res2["reason"], "asymmetric_gram")

    def test_affine_minimum_rejects_asymmetric_gram(self):
        info = affine_minimum([((0, 1), 1)], 2, self.ASYM)
        self.assertEqual(info["status"], "asymmetric_gram")
        self.assertIsNone(info["minimum"])

    def test_check_cycle_rejects_asymmetric_gram(self):
        cyc = check_cycle([{"source_equations": [], "target_equations": [],
                            "matrix": [[2, 0], [0, 2]], "offset": (0, 0),
                            "k": 4, "r": 0}], self.ASYM)
        self.assertEqual(cyc["status"], "rejected")
        self.assertEqual(cyc["first_failure"], "asymmetric_gram")


class TestMeasurePositiveEdge(unittest.TestCase):
    def test_measure_with_one_verified_edge(self):
        # 最小正边用例：分支0 的像恰为分支1 的守卫超平面 b=1。
        # 回归：图汇总曾用 list 作 dict 键，出现第一条边即 TypeError。
        def branch(condition_poly, display, f_polys, k, r):
            return {
                "condition_display": display,
                "k": k, "r": r,
                "certificate": {
                    "witnesses": ["a", "b", "c", "d"],
                    "condition": {"poly": condition_poly},
                    "F": f_polys, "k": k, "r": r,
                },
            }

        b0 = branch(
            {"a": "1", "b": "-1"}, "a - b = 0",
            [{"a": "1", "b": "1"},
             {"a": "-1", "b": "1", "": "1"},
             {"c": "1", "d": "1"},
             {"c": "-1", "d": "1"}],
            2, 1)
        b1 = branch(
            {"b": "1", "": "-1"}, "b - 1 = 0",
            [{"a": "1", "b": "1"},
             {"a": "1", "b": "-1"},
             {"c": "1", "d": "1"},
             {"c": "1", "d": "-1"}],
            2, 0)
        archive = {"problems": [{
            "case_id": "main-10",
            "problem": {
                "goal": "exists a: exists b: exists c: exists d: "
                        "a^2+b^2+c^2+d^2=n",
                "given": [], "domain": "natural"},
            "guarded_branches": [b0, b1],
        }]}
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "synthetic.json"
            path.write_text(json.dumps(archive), encoding="utf-8")
            result = guarded_closure.measure(str(path))
        self.assertEqual(result["unsigned_identity_verified"], 2)
        self.assertEqual(result["distinct_guard_states"], 2)
        self.assertGreaterEqual(result["candidate_edges_verified"], 1)
        self.assertEqual(result["distinct_state_pairs"], 1)
        self.assertEqual(result["discrepancies"], [])
        self.assertEqual(result["graph"]["outdegree_by_display"],
                         {"a - b = 0": 1})
        self.assertEqual(result["graph"]["indegree_by_display"],
                         {"b - 1 = 0": 1})
        self.assertEqual(result["graph"]["longest_path_edges"], 1)
        self.assertFalse(result["graph"]["has_directed_cycle"])


class TestMeasureArtifact(unittest.TestCase):
    def test_guarded_closure_artifact(self):
        path = ROOT / "results/four/closure.json"
        data = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual(data["branches_total"], 64)
        self.assertEqual(data["unsigned_identity_verified"], 64)
        self.assertEqual(data["distinct_guard_states"], 60)
        self.assertEqual(data["candidate_edges_verified"], 0)
        self.assertEqual(data["discrepancies"], [])
        self.assertEqual(data["minimum_Q_values"], ["0", "1/6"])
        self.assertEqual(data["guard_states_min_Q_zero"], 32)
        self.assertFalse(data["graph"]["has_directed_cycle"])
        self.assertEqual(data["graph"]["pairs"], [])

    def test_source_table_all_remainders_positive(self):
        # 现有 64 条分支全部 r>0：(k,r) 分布见断言；这正是环定理的适用面，
        # 单守卫图无边是实测结论，不由本断言推出。
        archive = json.loads(
            (ROOT / "results/invariants/guarded_lifts.json").read_text(
                encoding="utf-8"))
        entry = next(p for p in archive["problems"] if p["case_id"] == "main-10")
        counts = {}
        for b in entry["guarded_branches"]:
            counts[(b["k"], b["r"])] = counts.get((b["k"], b["r"]), 0) + 1
        self.assertEqual(counts, {(2, 1): 32, (4, 1): 4, (4, 2): 12, (4, 3): 16})


if __name__ == "__main__":
    unittest.main()
