"""真实递归可达性诊断（guarded_reach）测试。

核心口径：仅自然数零解作种子，父见证必须真实递归可达；与旧的
“任意前驱表示”单步口径只作对照分类，不作证明结论。篡改源分支、
存储见证或父指针都必须被独立重算/父链重放拒绝。
"""
import copy
import inspect
import itertools
import json
import tempfile
import unittest
from pathlib import Path

from benchmarks import guarded_reach as gr

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "results" / "invariants" / "guarded_lifts.json"


def load_source():
    return json.loads(SOURCE.read_text(encoding="utf-8"))


class TestUnitsAndApply(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = load_source()
        cls.ctx, cls.bases, cls.guarded = gr.extract_units(cls.data, "main-10")

    def test_extract_bases_and_guarded(self):
        self.assertEqual([(b["k"], b["r"]) for b in self.bases],
                         [(2, 0), (4, 0)])
        self.assertEqual(len(self.guarded), 64)
        keys = {(u["k"], u["r"], json.dumps(u["condition_json"], sort_keys=True))
                for u in self.guarded}
        self.assertEqual(len(keys), len(self.guarded))  # /2 每守卫至多一 F

    def test_apply_guarded_enforces_condition(self):
        unit = next(u for u in self.guarded
                    if u["k"] == 2 and u["r"] == 1
                    and u["condition_display"] == "a - b = 0")
        status, new_n, out = gr.apply_branch(unit, self.ctx, 2, (1, 1, 0, 0))
        self.assertEqual(status, "applied")
        self.assertEqual(new_n, 5)  # 2*2+1
        self.assertEqual(sum(v * v for v in out), 5)
        status, _, _ = gr.apply_branch(unit, self.ctx, 2, (1, 0, 1, 0))
        self.assertEqual(status, "guard_failed")

    def test_apply_base_unconditional_and_abs(self):
        base = self.bases[0]  # k=2: (a+b, |a-b|, c+d, |c-d|)
        self.assertEqual(base["abs_flags"], [False, True, False, True])
        # 原始第二分量为 -1，abs 标记须独立生效为 +1
        status, new_n, out = gr.apply_branch(base, self.ctx, 1, (0, 1, 0, 0))
        self.assertEqual((status, new_n, out), ("applied", 2, (1, 1, 0, 0)))
        # 基分支无守卫：任意父见证（满足旧等式）都可应用
        status, new_n, out = gr.apply_branch(base, self.ctx, 5, (0, 1, 2, 0))
        self.assertEqual((status, new_n), ("applied", 10))
        self.assertEqual(sum(v * v for v in out), 10)

    def test_apply_tampered_unit_rejected(self):
        unit = copy.deepcopy(next(
            u for u in self.guarded
            if u["k"] == 2 and u["r"] == 1
            and u["condition_display"] == "a - b = 0"))
        terms = list(unit["F_terms"][0])
        coeff, exps = terms[0]
        terms[0] = (coeff + 1, exps)
        unit["F_terms"][0] = tuple(terms)
        status, _, _ = gr.apply_branch(unit, self.ctx, 2, (1, 1, 0, 0))
        self.assertNotEqual(status, "applied")


class TestSymmetry(unittest.TestCase):
    def test_four_squares_signed_permutations(self):
        ctx = gr._Context({"goal": "exists a: exists b: exists c: exists d: "
                           "a^2+b^2+c^2+d^2=n", "given": [], "domain": "natural"})
        transforms = gr.symmetry_transforms(ctx)
        self.assertEqual(len(transforms), 24 * 16)  # 置换×符号全保持平方和
        orbit = gr._orbit((0, 1, 2, 3), transforms, 0)
        self.assertEqual(len(orbit), 24)
        self.assertEqual(set(orbit), set(itertools.permutations((0, 1, 2, 3))))

    def test_product_only_swap_and_same_sign_flips(self):
        ctx = gr._Context({"goal": "exists a: exists b: a*b=n", "given": [],
                           "domain": "natural"})
        transforms = gr.symmetry_transforms(ctx)
        self.assertEqual(len(transforms), 4)  # 置换×(++,--)
        orbit = gr._orbit((2, 3), transforms, 0)
        self.assertEqual(set(orbit), {(2, 3), (3, 2)})  # 负分量被域过滤


class TestReachabilitySmall(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = load_source()
        cls.evidence = gr.build_evidence(cls.data, bound=30,
                                         source_verified_by_upstream=True)

    def test_only_zero_seed_and_no_extra(self):
        self.assertEqual(self.evidence["status"], "finite_diagnostic_only")
        self.assertEqual(self.evidence["method"]["seeds"],
                         [{"n": 0, "w": [0, 0, 0, 0],
                           "origin": "natural_zero_all_zero"}])
        self.assertEqual(self.evidence["method"]["extra_seeds"], [])
        for n_key, recs in self.evidence["reachable"].items():
            for rec in recs:
                if rec["via"]["kind"] == "seed":
                    self.assertEqual((n_key, rec["w"], rec["depth"]),
                                     ("0", [0, 0, 0, 0], 0))

    def test_all_witnesses_kept_and_permutation_closed(self):
        summary = self.evidence["summary"]
        self.assertEqual(summary["recursive_reachable_count"], 31)
        self.assertGreater(summary["witness_stats"]["total_reachable_witnesses"],
                           summary["recursive_reachable_count"])
        self.assertGreater(summary["witness_stats"]["max_per_number"], 1)
        for n_key, recs in self.evidence["reachable"].items():
            wits = {tuple(r["w"]) for r in recs}
            for w in wits:  # 合法重排全在可达集内（对称已恒等核验）
                self.assertTrue(set(itertools.permutations(w)) <= wits,
                                (n_key, w))

    def test_one_from_seed_guarded_and_all_via_kinds_present(self):
        recs = self.evidence["reachable"]["1"]
        self.assertEqual({tuple(r["w"]) for r in recs},
                         set(itertools.permutations((1, 0, 0, 0))))
        for rec in recs:
            self.assertEqual(rec["depth"], 1)
            self.assertEqual(rec["via"]["kind"], "guarded")
            self.assertEqual(rec["via"]["parent_n"], 0)
            self.assertEqual(rec["via"]["parent_w"], [0, 0, 0, 0])
        kinds = {r["via"]["kind"] for recs2 in self.evidence["reachable"].values()
                 for r in recs2}
        self.assertTrue({"base", "guarded", "symmetry"} <= kinds)

    def test_verify_roundtrip(self):
        self.assertTrue(gr.verify_reach_archive(self.data, self.evidence))


class TestClassification300(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = load_source()
        cls.evidence = gr.build_evidence(cls.data, bound=300,
                                         source_verified_by_upstream=True)

    def test_first_breakpoints_and_parity(self):
        by_parity = self.evidence["summary"]["by_parity"]
        self.assertEqual(by_parity["odd"]["recursive_unreachable"],
                         [113, 241, 263, 269, 271, 281])
        self.assertEqual(by_parity["even"]["recursive_unreachable"], [226])
        self.assertEqual(by_parity["odd"]["old_single_step_unreachable"],
                         [113, 241])
        self.assertEqual(by_parity["odd"]["recursive_only_failures"],
                         [263, 269, 271, 281])
        self.assertEqual(by_parity["even"]["recursive_only_failures"], [226])
        gaps = self.evidence["first_gaps"]
        self.assertEqual(gaps["first_unreachable_overall"]["M"], 113)
        self.assertEqual(gaps["first_unreachable_overall"]["category"],
                         "single_step_failure")
        self.assertEqual(gaps["first_recursive_only_failure"]["M"], 226)
        self.assertEqual(gaps["first_recursive_only_failure"]["category"],
                         "recursive_failure_only")

    def test_real_reasons_in_details(self):
        # 113：前驱 28/56 的抽象表示都在，但无一满足任一适用守卫
        detail = self.evidence["first_gaps"]["first_unreachable_overall"]
        self.assertTrue(detail["predecessors"])
        for pred in detail["predecessors"]:
            self.assertGreater(pred["abstract_representations_for_predecessor"], 0)
            self.assertEqual(pred["abstract_satisfying_witnesses"], 0)
        # 226：基分支前驱 113 有抽象表示但无真实可达见证
        detail226 = self.evidence["first_gaps"]["first_recursive_only_failure"]
        base_pred = next(p for p in detail226["predecessors"]
                         if p["branch_id"] == "B0")
        self.assertEqual(base_pred["predecessor_n"], 113)
        self.assertGreater(base_pred["abstract_satisfying_witnesses"], 0)
        self.assertEqual(
            base_pred["recursive_reachable_witnesses_for_predecessor"], 0)


class TestTampering(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = load_source()
        cls.evidence = gr.build_evidence(cls.data, bound=30,
                                         source_verified_by_upstream=True)

    def assert_verify_fails(self, mutate):
        stored = copy.deepcopy(self.evidence)
        mutate(stored)
        with self.assertRaises(gr.ReachError):
            gr.verify_reach_archive(self.data, stored)

    def test_tamper_stored_witness(self):
        def mutate(s):
            s["reachable"]["1"][0]["w"][0] += 1
        self.assert_verify_fails(mutate)

    def test_tamper_parent_pointer(self):
        def mutate(s):
            for rec in s["reachable"]["2"]:
                if rec["via"].get("kind") == "guarded":
                    rec["via"]["parent_w"] = [5, 5, 5, 5]
                    return
            raise AssertionError("fixture 无 guarded 节点")
        self.assert_verify_fails(mutate)

    def test_tamper_depth_and_status(self):
        def mutate_depth(s):
            s["reachable"]["3"][0]["depth"] += 1
        self.assert_verify_fails(mutate_depth)

        def mutate_status(s):
            s["status"] = "PROVED"
        self.assert_verify_fails(mutate_status)

    def test_tamper_source_branch_and_display(self):
        data = copy.deepcopy(self.data)
        entry = next(p for p in data["problems"] if p["case_id"] == "main-10")
        branch = entry["guarded_branches"][0]
        branch["condition_display"] = "tampered = 0"
        with self.assertRaises(gr.ReachError):
            gr.build_evidence(data, bound=5)

        data2 = copy.deepcopy(self.data)
        entry2 = next(p for p in data2["problems"] if p["case_id"] == "main-10")
        cert = entry2["guarded_branches"][0]["certificate"]
        mono = next(iter(cert["F"][0]))
        cert["F"][0][mono] = "7"
        entry2["guarded_branches"][0]["F"][0][mono] = "7"
        with self.assertRaises(gr.ReachError):
            gr.build_evidence(data2, bound=5)

    def test_duplicate_guard_key_rejected(self):
        data = copy.deepcopy(self.data)
        entry = next(p for p in data["problems"] if p["case_id"] == "main-10")
        entry["guarded_branches"].append(copy.deepcopy(entry["guarded_branches"][0]))
        with self.assertRaises(gr.ReachError):
            gr.build_evidence(data, bound=5)

    def test_tamper_parent_pointer_cross_type(self):
        # 1==True、0==0.0、0==False 的跨类型相等不得放行
        for bad in (0.0, False):
            def mutate(s, bad=bad):
                s["reachable"]["1"][0]["via"]["parent_n"] = bad
            self.assert_verify_fails(mutate)

        def mutate_parent_w(s):
            s["reachable"]["1"][0]["via"]["parent_w"] = [False, 0, 0, 0]
        self.assert_verify_fails(mutate_parent_w)

    def test_tamper_symmetry_cross_type(self):
        def find_symmetry(s):
            for recs in s["reachable"].values():
                for rec in recs:
                    if rec["via"]["kind"] == "symmetry":
                        return rec
            raise AssertionError("fixture 无 symmetry 节点")

        def mutate_perm(s):
            rec = find_symmetry(s)
            rec["via"]["perm"][0] = float(rec["via"]["perm"][0])
        self.assert_verify_fails(mutate_perm)

        def mutate_signs(s):
            rec = find_symmetry(s)
            idx = rec["via"]["signs"].index(1)
            rec["via"]["signs"][idx] = True
        self.assert_verify_fails(mutate_signs)

    def test_malformed_numeric_keys_reach_error(self):
        for bad_key in ("abc", "01", "+1", " 1", "1.0", "-1", "9" * 5000):
            def mutate(s, bad_key=bad_key):
                s["reachable"][bad_key] = []
            self.assert_verify_fails(mutate)

        def mutate_int_key(s):
            s["reachable"][1] = []
        self.assert_verify_fails(mutate_int_key)

    def test_tamper_nonreplay_field_float_strict_compare(self):
        def mutate(s):
            s["summary"]["total_in_range"] = float(s["summary"]["total_in_range"])
        self.assert_verify_fails(mutate)

    def test_problem_binding_and_case_set(self):
        def mutate_problem(s):
            s["problem"]["goal"] = "exists a: a^2=n"
        self.assert_verify_fails(mutate_problem)

        # 条目集合不全：同步更新 sha/条目数后仍须被原始登记绑定拒绝，
        # 不能仅凭伪造的 verified 标记与自洽哈希放行
        data2 = copy.deepcopy(self.data)
        data2["problems"] = [p for p in data2["problems"]
                             if p["case_id"] != "main-09"]
        stored = copy.deepcopy(self.evidence)
        stored["source"]["sha256"] = gr._canonical_sha256(data2)
        stored["source"]["problem_count"] = len(data2["problems"])
        with self.assertRaises(gr.ReachError):
            gr.verify_reach_archive(data2, stored)

    def test_replay_formal_500_unchanged(self):
        formal = json.loads((ROOT / "results" / "four"
                             / "reach_base_500.json").read_text(
                                 encoding="utf-8"))
        self.assertTrue(gr.verify_reach_archive(self.data, formal))


class TestExpandedBaseMappings(unittest.TestCase):
    def test_same_k_different_base_mappings_not_merged(self):
        # 把一条 k=2 守卫分支的基映射与各分量互换，构造同 k 的第二种
        # 合法基础映射；提取不得按倍率 k 合并，应用须给出不同输出。
        from benchmarks.guarded_lifts import _f_display
        from descent import qguard_check
        from descent.qformula import compile_context

        data = copy.deepcopy(load_source())
        entry = next(p for p in data["problems"]
                     if p["case_id"] == "mig-guarded-two-squares")
        spec = entry["problem"]
        idx = next(i for i, b in enumerate(entry["guarded_branches"])
                   if b["certificate"]["k"] == 2)
        branch = copy.deepcopy(entry["guarded_branches"][idx])
        cert = branch["certificate"]
        cert["F"] = list(reversed(cert["F"]))
        cert["positivity"] = list(reversed(cert["positivity"]))
        cert["base"]["F"] = list(reversed(cert["base"]["F"]))
        cert["base"]["positivity"] = list(reversed(cert["base"]["positivity"]))
        pert = cert["perturbation"]
        if "support" in pert:
            pert["support"] = sorted([[1 - i, d] for i, d in pert["support"]])
        else:
            pert["index"] = 1 - pert["index"]
        fresh = qguard_check.verify(spec, cert)
        self.assertEqual(fresh["status"], "verified")
        _, _, mapping = compile_context(spec["goal"], list(spec["given"]))
        inverse = {internal: original for original, internal in mapping.items()}
        branch["F"] = cert["F"]
        branch["perturbation"] = copy.deepcopy(pert)
        branch["F_display"] = _f_display(cert, inverse)
        branch["checker"] = fresh
        entry["guarded_branches"][idx] = branch

        ctx, bases, _ = gr.extract_units(data, "mig-guarded-two-squares")
        k2_bases = [b for b in bases if b["k"] == 2]
        self.assertEqual(len(k2_bases), 2)
        self.assertEqual(len({json.dumps(b["F_json"], sort_keys=True)
                              for b in k2_bases}), 2)
        outputs = {gr.apply_branch(b, ctx, 5, (1, 2))[2] for b in k2_bases}
        self.assertEqual(outputs, {(1, 3), (3, 1)})


class TestCliAndSeparation(unittest.TestCase):
    def test_cli_produce_verify_and_no_overwrite(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "reach.json"
            rc = gr.main(["--source", str(SOURCE), "--bound", "20",
                          "--out", str(out)])
            self.assertEqual(rc, 0)
            content = out.read_text(encoding="utf-8")
            self.assertEqual(gr.main(["--source", str(SOURCE), "--bound", "20",
                                      "--out", str(out)]), 2)
            self.assertEqual(out.read_text(encoding="utf-8"), content)
            self.assertEqual(gr.main(["--source", str(SOURCE),
                                      "--verify", str(out)]), 0)

    def test_cli_verify_tampered_file(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "reach.json"
            self.assertEqual(gr.main(["--source", str(SOURCE), "--bound", "20",
                                      "--out", str(out)]), 0)
            data = json.loads(out.read_text(encoding="utf-8"))
            data["reachable"]["1"][0]["w"] = [9, 9, 9, 9]
            out.write_text(json.dumps(data), encoding="utf-8")
            self.assertEqual(gr.main(["--source", str(SOURCE),
                                      "--verify", str(out)]), 2)

    def test_cli_rejects_invalid_source(self):
        with tempfile.TemporaryDirectory() as td:
            bad = Path(td) / "bad.json"
            bad.write_text(json.dumps({"schema": "nope", "problems": []}),
                           encoding="utf-8")
            out = Path(td) / "reach.json"
            self.assertEqual(gr.main(["--source", str(bad), "--bound", "20",
                                      "--out", str(out)]), 2)
            self.assertFalse(out.exists())

    def test_generation_uses_no_abstract_enumeration_or_hardcoding(self):
        src = inspect.getsource(gr.compute_reachability)
        self.assertNotIn("unordered_solutions", src)
        self.assertNotIn("guarded_coverage", src)
        text = (ROOT / "benchmarks" / "guarded_reach.py").read_text(
            encoding="utf-8")
        self.assertNotIn("qguard_search", text)
        for forbidden in ("/Users/", "113", "226"):
            self.assertNotIn(forbidden, text)


if __name__ == "__main__":
    unittest.main()
