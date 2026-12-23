"""invariant families 条件子族诊断测试。

搜索端候选一律再经独立 qfamily_check 重放；只有 verified 的
conditional_family 才计为命中，整题不作 PROVED。迁移样例使用与主组
不同的方程、变量名与排除多项式，算法本身不含样例特化信息。
"""
import copy
import json
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from benchmarks import invariant_families
from benchmarks.witness_benchmark import MAIN_PROBLEMS
from descent import qfamily_check, qfamily_search


def spec_of(case_id):
    case = next(c for c in MAIN_PROBLEMS if c["case_id"] == case_id)
    return case, {"goal": case["goal"], "given": list(case["given"]),
                  "domain": case["domain"]}


def pell_spec():
    _case, spec = spec_of("main-09")
    return spec


def pell_cert():
    spec = pell_spec()
    return {"kind": "conditional_family", "problem": dict(spec),
            "param": "D", "witnesses": ["x", "y"],
            "families": [{"index": [2, 5, 2], "rows": [[3, 5, 2], [2, 1]],
                          "guards": [{"boundary": [1, 1]}]}],
            "conclusion": "conditional_family"}


def discovered_verified(spec, **budgets):
    budgets.setdefault("time_budget_s", 15.0)
    budgets.setdefault("max_families", 1)
    result = qfamily_search.discover(spec, **budgets)
    cert = result.get("certificate")
    return result, (qfamily_check.verify(spec, cert) if cert else {"status": "unknown"})


class TestSelectedCases(unittest.TestCase):
    def test_benchmark_reads_original_9_and_10(self):
        cases = invariant_families.selected_cases()
        self.assertEqual([c["id"] for c in cases], [9, 10])
        for case, original in zip(cases, [c for c in MAIN_PROBLEMS if c["id"] in (9, 10)]):
            self.assertEqual(case["goal"], original["goal"])
            self.assertEqual(case["given"], original["given"])
            self.assertEqual(case["domain"], original["domain"])


class TestCheckerDirect(unittest.TestCase):
    def test_valid_sum_squares_and_pell(self):
        spec10 = {"goal": "exists a: exists b: exists c: exists d: "
                          "a^2+b^2+c^2+d^2=n", "given": [], "domain": "natural"}
        cert10 = {"kind": "conditional_family", "problem": dict(spec10),
                  "param": "n", "witnesses": ["a", "b", "c", "d"],
                  "families": [{"index": [0, 1, 2],
                                "rows": [[0, 1], [0], [0], [0]], "guards": []}],
                  "conclusion": "conditional_family"}
        self.assertEqual(qfamily_check.verify(spec10, cert10)["status"], "verified")
        self.assertEqual(qfamily_check.verify(pell_spec(), pell_cert())["status"],
                         "verified")
        # 排除原子反写（异号方向）：t^2!=D 与 D!=t^2 是同一排除条件
        spec_rev = dict(pell_spec(), given=["forall t: t^2!=D"])
        cert_rev = pell_cert()
        cert_rev["problem"] = dict(spec_rev)
        self.assertEqual(qfamily_check.verify(spec_rev, cert_rev)["status"],
                         "verified")

    def test_tampers_rejected(self):
        spec = pell_spec()

        def rejected(mutate):
            cert = pell_cert()
            mutate(cert)
            return qfamily_check.verify(spec, cert)["status"]

        self.assertEqual(rejected(lambda c: c["families"][0]["index"].__setitem__(0, True)),
                         "unknown")  # bool
        self.assertEqual(rejected(lambda c: c["families"][0]["rows"][0].__setitem__(1, 6)),
                         "unknown")  # 错见证轨道
        self.assertEqual(rejected(lambda c: c["families"][0].__setitem__("index", [2])),
                         "unknown")  # 常数族
        self.assertEqual(rejected(lambda c: c["families"][0]["guards"][0]
                                  .__setitem__("boundary", [0, 1])), "unknown")  # 错分界
        self.assertEqual(rejected(lambda c: c["families"][0]["guards"][0]
                                  .__setitem__("boundary", [2, 1])), "unknown")  # 分界错向一侧
        self.assertEqual(rejected(lambda c: c["families"][0].__setitem__("guards", [])),
                         "unknown")  # 漏 guard
        self.assertEqual(rejected(lambda c: c.__setitem__("param", "x")),
                         "unknown")  # 绑定混淆
        self.assertEqual(rejected(lambda c: c["problem"].__setitem__("given", [])),
                         "unknown")  # 丢给定
        self.assertEqual(rejected(lambda c: c["problem"].__setitem__("domain", "natural")),
                         "unknown")  # 改域
        self.assertEqual(rejected(lambda c: c["problem"].__setitem__("goal", "exists x: x=D")),
                         "unknown")  # 改目标

    def test_explicit_forall_same_name_free_given_rejected(self):
        # 显式 ForAll(n) 时给定再出现同名自由参数 n 有绑定歧义
        # （被绑定参数还是同名外部参数），须拒绝而非当作参数约束。
        fam = [{"index": [0, 1], "rows": [[0, 1]], "guards": []}]

        def cert_for(spec, param):
            return {"kind": "conditional_family", "problem": dict(spec),
                    "param": param, "witnesses": ["x"],
                    "families": copy.deepcopy(fam),
                    "conclusion": "conditional_family"}

        for spec, param in (
                ({"goal": "forall n: exists x: x>=n",
                  "given": ["n>=0"], "domain": "natural"}, "n"),
                ({"goal": "forall nn: exists x: x>=nn",
                  "given": ["nn>=0"], "domain": "natural"}, "nn"),
                # 排除给定中以同名自由参数出现同样拒绝。
                ({"goal": "forall n: exists x: x>=n",
                  "given": ["forall t: t*t!=n"], "domain": "natural"}, "n")):
            with self.subTest(spec=spec):
                result = qfamily_check.verify(spec, cert_for(spec, param))
                self.assertEqual(result["status"], "unknown")
                self.assertIn("歧义", result["reason"])
        # 隐式自由参数目标的同名给定是参数本身的约束，不在拒绝之列。
        spec = {"goal": "exists x: x>=n", "given": ["n>=0"],
                "domain": "natural"}
        self.assertEqual(
            qfamily_check.verify(spec, cert_for(spec, "n"))["status"],
            "verified")

    def test_verified_family_constructive_evaluation(self):
        # 已核验族在具体 t 处的构造求值：Pell 族 t=2 给出 D 与正整数
        # 解 (x,y)，且 D 非平方数（满足原排除给定）。
        from math import comb, isqrt

        def value(row, t):
            return sum(c * comb(t, j) for j, c in enumerate(row) if t >= j)

        spec = pell_spec()
        cert = pell_cert()
        self.assertEqual(qfamily_check.verify(spec, cert)["status"],
                         "verified")
        fam = cert["families"][0]
        for t in (0, 1, 2, 3):
            d = value(fam["index"], t)
            x = value(fam["rows"][0], t)
            y = value(fam["rows"][1], t)
            with self.subTest(t=t, D=d, x=x, y=y):
                self.assertGreaterEqual(d, 1)
                self.assertEqual(x * x - d * y * y, 1)
                self.assertNotEqual(isqrt(d) * isqrt(d), d)


class TestMonoAndStraddle(unittest.TestCase):
    def test_directions_and_straddle_signs(self):
        up = qfamily_check.mono_direction({"zz": Fraction(1)}, "z", 1, "S")
        down = qfamily_check.mono_direction(
            {"": Fraction(10), "z": Fraction(-1)}, "z", 0, "S")
        self.assertEqual(up, "up")
        self.assertEqual(down, "down")
        ex_up = {"z": "z", "u": {"zz": Fraction(1)}}
        self.assertTrue(qfamily_check.straddle_ok(
            ex_up, "up", [2, 5, 2], [1, 1], 1, "T"))
        # 同一分界错向：u(B) 已超过 P(t)，下侧严格不等式不成立
        self.assertFalse(qfamily_check.straddle_ok(
            ex_up, "up", [2, 5, 2], [2, 1], 1, "T"))
        # 递减方向异号两式：P(t)=t 无界增长，任何固定下界侧夹逼都不成立
        ex_down = {"z": "z", "u": {"": Fraction(10), "zz": Fraction(-1)}}
        self.assertFalse(qfamily_check.straddle_ok(
            ex_down, "down", [0, 1], [3], 0, "T"))


class TestSearchMigration(unittest.TestCase):
    def test_sumsquares_renamed(self):
        spec = {"goal": "exists p: exists q: exists r: exists s: "
                        "p^2+q^2+r^2+s^2=m", "given": [], "domain": "natural"}
        result, checker = discovered_verified(spec, time_budget_s=10.0)
        self.assertEqual(result["status"], "conditional_families", result["stats"])
        self.assertEqual(checker["status"], "verified", checker)
        self.assertEqual(checker["param"], "m")

    def test_pell_renamed_exclusion(self):
        spec = {"goal": "exists u: exists v: u^2-m*v^2=1",
                "given": ["forall q: q^2!=m"], "domain": "positive"}
        result, checker = discovered_verified(spec, time_budget_s=15.0)
        self.assertEqual(result["status"], "conditional_families", result["stats"])
        self.assertEqual(checker["status"], "verified", checker)
        self.assertEqual(checker["guards_count"], 1)
        self.assertTrue(result["certificate"]["families"][0]["guards"][0]["boundary"])

    def test_pell_reversed_exclusion_atom(self):
        spec = {"goal": "exists u: exists v: u^2-m*v^2=1",
                "given": ["forall q: m!=q^2"], "domain": "positive"}
        result, checker = discovered_verified(spec, time_budget_s=15.0)
        self.assertEqual(checker["status"], "verified", (result["stats"], checker))
        self.assertEqual(checker["guards_count"], 1)

    def test_other_exclusion_polynomial(self):
        spec = {"goal": "exists a: exists b: exists c: exists d: "
                        "a^2+b^2+c^2+d^2=n",
                "given": ["forall z: z^2+z!=n"], "domain": "natural"}
        result, checker = discovered_verified(spec, time_budget_s=15.0)
        self.assertEqual(checker["status"], "verified", (result["stats"], checker))
        self.assertEqual(checker["guards_count"], 1)

    def test_cube_identity(self):
        spec = {"goal": "exists a: exists b: a^3+b^3=n^3",
                "given": [], "domain": "natural"}
        result, checker = discovered_verified(spec, time_budget_s=10.0)
        self.assertEqual(checker["status"], "verified", (result["stats"], checker))

    def test_main_09_and_10_partial_only(self):
        for case_id in ("main-09", "main-10"):
            _case, spec = spec_of(case_id)
            result, checker = discovered_verified(spec, time_budget_s=15.0)
            self.assertNotEqual(result["status"], "PROVED")
            self.assertEqual(checker["status"], "verified", (case_id, result["stats"]))
            self.assertFalse(result["coverage"]["complete"])


class TestBenchmarkDriver(unittest.TestCase):
    def test_out_and_verify_roundtrip_and_tampers(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "result.json"
            code = invariant_families.main(
                ["--out", str(out), "--time-budget-s", "15"])
            self.assertEqual(code, 0)
            data = json.loads(out.read_text(encoding="utf-8"))
            self.assertNotEqual(data["problems"][0]["status"], "PROVED")
            self.assertEqual(invariant_families.verify_archive(str(out)), 0)

            def variant(mutate, name):
                mutated = copy.deepcopy(data)
                mutate(mutated)
                path = Path(td) / name
                path.write_text(json.dumps(mutated), encoding="utf-8")
                return invariant_families.verify_archive(str(path))

            self.assertNotEqual(variant(lambda d: d["problems"].pop(), "miss.json"), 0)

            def tamper_given(d):
                d["problems"][0]["problem"]["given"] = []

            self.assertNotEqual(variant(tamper_given, "given.json"), 0)

            def tamper_row(d):
                for entry in d["problems"]:
                    cert = entry.get("certificate") or {}
                    for fam in cert.get("families") or []:
                        fam["index"][0] = fam["index"][0] + 1
                        return

            self.assertNotEqual(variant(tamper_row, "row.json"), 0)
            # 覆盖已存在文件必须拒绝
            self.assertNotEqual(invariant_families.main(
                ["--out", str(out), "--time-budget-s", "1"]), 0)


if __name__ == "__main__":
    unittest.main()
