"""guarded_obstructions 通用性与拒绝测试。

合成归档使用与真实数据不同的变量名、系数、方程结构与 (K, r)，
仅满足结构一致性（证书的数学核验由生产模式的上游
verify_archive 负责）；障碍量一律另行朴素枚举对照，不预设
期待缺口。不对任何原命题作否证断言。
"""
import contextlib
import copy
import io
import itertools
import json
import tempfile
import unittest
from pathlib import Path

from benchmarks import guarded_obstructions as go
from descent.qformula import poly_from_json
from descent.qlift_check import _norm_problem, _parse_problem


def _branch(spec, k, r, g_original):
    """g_original: 原名->系数（"" 为常数项）；原始多项式按内部编码生成。"""
    parsed = _parse_problem(_norm_problem(spec))
    internal = {v: kk for kk, v in parsed["inverse"].items()}
    cond_raw = {}
    for name, coeff in g_original.items():
        mono = "" if name == "" else internal[name]
        cond_raw[mono] = str(int(coeff))
    nw = len(parsed["witnesses_int"])
    f_raw = [{w: "1"} for w in parsed["witnesses_int"]]
    example = {parsed["param"]: 0}
    example.update({w: 0 for w in parsed["witnesses"]})
    cert = {"k": k, "r": r, "F": copy.deepcopy(f_raw),
            "condition": {"poly": dict(cond_raw)},
            "example": dict(example), "perturbation": {"index": 0, "delta": 1}}
    return {"k": k, "r": r, "F": copy.deepcopy(f_raw),
            "F_display": ["dummy"] * nw,
            "condition": dict(cond_raw), "condition_display": "dummy = 0",
            "example": dict(example),
            "perturbation": {"index": 0, "delta": 1},
            "certificate": cert, "checker": {"status": "verified"}}


def _entry(case_id, spec, branches):
    parsed = _parse_problem(_norm_problem(spec))
    keys = sorted({(b["k"], b["r"]) for b in branches})
    return {"case_id": case_id, "problem": spec,
            "status": "guarded_lifts_found" if branches else "unknown",
            "external_premises_not_propagated": list(spec["given"]),
            "param": parsed["param"], "witnesses": list(parsed["witnesses"]),
            "guarded_branches": branches,
            "branch_keys_covered": [[a, b] for a, b in keys]}


def _archive(entries):
    return {"schema": "guarded-lifts/2", "problems": entries}


def _brute_unreachable(spec, branch_specs, M):
    """独立朴素枚举：对每条分支直接由原始等式多项式与 G 枚举全部余数组合。"""
    parsed = _parse_problem(_norm_problem(spec))

    def ev(poly, env, m):
        return sum(int(c) * _prod(mono, env, m)
                   for mono, c in poly.items()) % m

    def _prod(mono, env, m):
        out = 1
        for ch in set(mono):
            out = out * pow(env[ch], mono.count(ch), m) % m
        return out

    reachable = set()
    for k, r, g_raw in branch_specs:
        m = M // k
        g_poly = poly_from_json(g_raw)
        for a in range(m):
            for wt in itertools.product(range(m), repeat=len(parsed["witnesses_int"])):
                env = {parsed["param_int"]: a}
                env.update(zip(parsed["witnesses_int"], wt))
                if all(ev(eq, env, m) == 0 for eq in parsed["eq_polys"]) \
                        and ev(g_poly, env, m) == 0:
                    reachable.add((k * a + r) % M)
                    break
    return sorted(set(range(M)) - reachable)


def _ranges(vals):
    out = []
    for v in vals:
        if out and v == out[-1][1] + 1:
            out[-1][1] = v
        else:
            out.append([v, v])
    return out


SPEC_A = {"goal": "exists u: exists v: u^2+v^2=t", "given": [], "domain": "natural"}


class TestObstructionComputation(unittest.TestCase):
    def _archive_a(self):
        return _archive([_entry("syn-a", SPEC_A, [_branch(SPEC_A, 2, 1, {"u": 1})])])

    def test_known_gap_and_brute_agreement(self):
        result = go.analyze_archive(self._archive_a())
        prob = result["problems"][0]
        self.assertEqual(prob["status"], "obstruction_found")
        self.assertGreater(prob["brute_crosschecked_branch_moduli"], 0)
        by_m = {e["target_modulus"]: e["unreachable_ranges"]
                for e in prob["progression"]}
        # 手工可验：G=u=0 (mod 4) 时 t=w^2 (mod 4) 只能 0,1，
        # 故 N=2n+1 (mod 8) 只能 1,3，其余皆不可达。
        self.assertEqual(by_m[8], [[0, 0], [2, 2], [4, 7]])
        spec_list = [(2, 1, _branch(SPEC_A, 2, 1, {"u": 1})["condition"])]
        for e in prob["progression"]:
            self.assertEqual(e["unreachable_ranges"],
                             _ranges(_brute_unreachable(SPEC_A, spec_list,
                                                        e["target_modulus"])))

    def test_brute_agreement_other_structures(self):
        cases = [
            ({"goal": "exists u: exists v: 2*u^2+3*v^2=t", "given": [],
              "domain": "natural"}, 3, 1, {"v": 1, "": -1}),
            ({"goal": "exists u: exists v: u^2=t ∧ v^2=t", "given": [],
              "domain": "natural"}, 2, 1, {"u": 1, "v": -1}),
            ({"goal": "exists u: exists v: u^2+v^2+u=t", "given": [],
              "domain": "natural"}, 2, 1, {"u": -2, "v": 1}),
        ]
        for spec, k, r, g in cases:
            with self.subTest(goal=spec["goal"]):
                branch = _branch(spec, k, r, g)
                arch = _archive([_entry("syn-x", spec, [branch])])
                prob = go.analyze_archive(arch)["problems"][0]
                self.assertGreater(prob["brute_crosschecked_branch_moduli"], 0)
                for e in prob["progression"]:
                    self.assertEqual(
                        e["unreachable_ranges"],
                        _ranges(_brute_unreachable(spec, [(k, r, branch["condition"])],
                                                   e["target_modulus"])))

    def test_product_equation_rejected_wholesale(self):
        spec = {"goal": "exists u: exists v: u*v=t", "given": [], "domain": "natural"}
        arch = _archive([_entry("syn-prod", spec, [_branch(spec, 2, 1, {"u": 1})])])
        prob = go.analyze_archive(arch)["problems"][0]
        self.assertEqual(prob["status"], "skipped_unsupported_equations")
        self.assertEqual(prob["progression"], [])
        self.assertIsNone(prob["smallest_gap_modulus"])

    def test_empty_branch_table_no_exclusion(self):
        arch = _archive([_entry("syn-empty", SPEC_A, [])])
        prob = go.analyze_archive(arch)["problems"][0]
        self.assertEqual(prob["status"], "skipped_no_verified_branches")
        self.assertIsNone(prob["smallest_gap_modulus"])

    def test_resource_limit_branch_treated_as_all(self):
        result = go.analyze_archive(self._archive_a(), state_cap=1)
        prob = result["problems"][0]
        e8 = next(e for e in prob["progression"] if e["target_modulus"] == 8)
        self.assertEqual(e8["resource_limited_branches"], 1)
        # 分支按全可能：奇余数不得被排除，只剩 r=1 的偶数类缺口。
        self.assertEqual(e8["unreachable_ranges"], [[0, 0], [2, 2], [4, 4], [6, 6]])

    def test_non_affine_condition_treated_as_all(self):
        branch = _branch(SPEC_A, 2, 1, {"u": 1})
        raw = {"".join(sorted(["u", "v"])): "1"}
        branch["condition"] = dict(raw)
        branch["certificate"]["condition"]["poly"] = dict(raw)
        arch = _archive([_entry("syn-nonaffine", SPEC_A, [branch])])
        prob = go.analyze_archive(arch)["problems"][0]
        e8 = next(e for e in prob["progression"] if e["target_modulus"] == 8)
        self.assertEqual(e8["resource_limited_branches"], 1)
        self.assertEqual(e8["unreachable_ranges"], [[0, 0], [2, 2], [4, 4], [6, 6]])

    def test_old_modulus_cap_limits_candidates(self):
        prob = go.analyze_archive(self._archive_a(),
                                  old_cap=2)["problems"][0]
        self.assertEqual([e["target_modulus"] for e in prob["progression"]],
                         [2, 4])


class TestTamperRejection(unittest.TestCase):
    def setUp(self):
        self.arch = _archive([_entry("syn-a", SPEC_A,
                                     [_branch(SPEC_A, 2, 1, {"u": 1})])])

    def _mutated(self, fn):
        arch = copy.deepcopy(self.arch)
        fn(arch)
        with self.assertRaises(go.ArchiveError):
            go.analyze_archive(arch)

    def test_missing_branch_record(self):
        def f(a):
            a["problems"][0]["guarded_branches"] = []
        self._mutated(f)

    def test_cert_condition_mismatch(self):
        def f(a):
            b = a["problems"][0]["guarded_branches"][0]
            b["certificate"]["condition"]["poly"] = {"u": "2"}
        self._mutated(f)

    def test_duplicate_branch(self):
        def f(a):
            a["problems"][0]["guarded_branches"].append(
                copy.deepcopy(a["problems"][0]["guarded_branches"][0]))
        self._mutated(f)

    def test_checker_not_verified(self):
        def f(a):
            a["problems"][0]["guarded_branches"][0]["checker"] = {"status": "unknown"}
        self._mutated(f)

    def test_param_mismatch_and_bad_schema(self):
        self._mutated(lambda a: a["problems"][0].__setitem__("param", "zzz"))
        self._mutated(lambda a: a.__setitem__("schema", "bogus/9"))


class TestVerifyMode(unittest.TestCase):
    """纯函数小样本：只测重算比较逻辑；CLI 关口另见下方拒绝测试。"""

    def setUp(self):
        self.arch = _archive([_entry("syn-a", SPEC_A,
                                     [_branch(SPEC_A, 2, 1, {"u": 1})])])
        self.result = go.analyze_archive(self.arch,
                                         source_verified_by_upstream=True)

    def test_roundtrip_ok(self):
        self.assertTrue(go.verify_obstruction_archive(self.arch, self.result))

    def test_tampered_stored_result_rejected(self):
        bad = copy.deepcopy(self.result)
        bad["problems"][0]["progression"][0]["unreachable_count"] += 1
        with self.assertRaises(go.ArchiveError):
            go.verify_obstruction_archive(self.arch, bad)

    def test_tampered_source_rejected(self):
        bad = copy.deepcopy(self.arch)
        b = bad["problems"][0]["guarded_branches"][0]
        b["condition"] = {"u": "1", "v": "1"}
        b["certificate"]["condition"]["poly"] = {"u": "1", "v": "1"}
        with self.assertRaises(go.ArchiveError):
            go.verify_obstruction_archive(bad, self.result)

    def test_cli_rejects_unverified_synthetic_source(self):
        # 合成源不满足上游 verify_archive（模块缺失时导入亦失败）：
        # 生产与 --verify 都必须报错退出、不写输出，绝不只凭结构放行。
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / "src.json"
            out = Path(td) / "out.json"
            src.write_text(json.dumps(self.arch), encoding="utf-8")
            self.assertEqual(go.main(["--source", str(src), "--out", str(out)]), 2)
            self.assertFalse(out.exists())
            self.assertEqual(go.main(["--verify", str(out), "--source", str(src)]), 2)

    def test_removed_structural_only_flag(self):
        with contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as cm:
                go.main(["--source", "x.json", "--out", "y.json",
                         "--allow-structural-only"])
        self.assertEqual(cm.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
