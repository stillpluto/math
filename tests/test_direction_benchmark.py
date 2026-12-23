"""direction_benchmark 测量器回归：接口转发、入口隔离、预算、失配与
证书重放负例。不读取任何封存题；开发集仅做结构/qformula 校验，
不进入搜索。"""
import copy
import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from benchmarks import direction_benchmark as db

REPO = Path(__file__).resolve().parent.parent
DEV_PATH = REPO / "benchmarks" / "dir_development.json"
DEV_SHA256 = "01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9"
TINY = {"case_id": "t-ge-chain", "goal": "a>=c",
        "given": ["a>=b", "b>=c"], "domain": "integer"}


def normal_problem(case):
    return db.normalise_case(dict(case), 0)


_QSEARCH_STUB = '''
import time


def prove(goal, given="", domain="integer", time_budget=10.0, *,
          qrep="__NOT_PASSED__", directions="__NOT_PASSED__",
          directions_compose="__NOT_PASSED__",
          order_splits="__NOT_PASSED__", split_guidance="__NOT_PASSED__",
          split_compose="__NOT_PASSED__",
          abstractions="__NOT_PASSED__",
          abstraction_guidance="__NOT_PASSED__", synthesis="__NOT_PASSED__",
          agenda="__NOT_PASSED__", agenda_feedback="__NOT_PASSED__",
          agenda_wamgm="__NOT_PASSED__",
          separation="__NOT_PASSED__", separation_feedback="__NOT_PASSED__",
          discovery="__NOT_PASSED__", discovery_compose="__NOT_PASSED__",
          constructive="__NOT_PASSED__", constructive_joint="__NOT_PASSED__",
          constructive_products="__NOT_PASSED__",
          conflict="__NOT_PASSED__", conflict_joint="__NOT_PASSED__",
          conflict_squares="__NOT_PASSED__",
          logic="__NOT_PASSED__", logic_cases="__NOT_PASSED__",
          logic_feedback="__NOT_PASSED__",
          vanish="__NOT_PASSED__", vanish_constraints="__NOT_PASSED__",
          vanish_prune="__NOT_PASSED__", discovery_omit="__NOT_PASSED__",
          node_budget=None,
          witness_budget=None, exists_budget=None, quantifier_budget=None):
    time.sleep(DELAY)
    return {"status": "unknown", "certificate": None,
            "stats": {"reason": "stub_unknown", "candidates": 7, "nodes": 3,
                      "time_budget": time_budget, "qrep": repr(qrep),
                      "node_budget": node_budget,
                      "witness_budget": witness_budget,
                      "exists_budget": exists_budget,
                      "quantifier_budget": quantifier_budget,
                      "directions": [{"directions": repr(directions),
                                      "directions_compose": repr(directions_compose),
                                      "order_splits": repr(order_splits),
                                      "split_guidance": repr(split_guidance),
                                      "split_compose": repr(split_compose),
                                      "abstractions": repr(abstractions),
                                      "abstraction_guidance": repr(abstraction_guidance),
                                      "synthesis": repr(synthesis),
                                      "agenda": repr(agenda),
                                      "agenda_feedback": repr(agenda_feedback),
                                      "agenda_wamgm": repr(agenda_wamgm),
                                      "separation": repr(separation),
                                      "separation_feedback": repr(separation_feedback),
                                      "discovery": repr(discovery),
                                      "discovery_compose": repr(discovery_compose),
                                      "constructive": repr(constructive),
                                      "constructive_joint": repr(constructive_joint),
                                      "constructive_products": repr(constructive_products),
                                      "conflict": repr(conflict),
                                      "conflict_joint": repr(conflict_joint),
                                      "conflict_squares": repr(conflict_squares),
                                      "logic": repr(logic),
                                      "logic_cases": repr(logic_cases),
                                      "logic_feedback": repr(logic_feedback),
                                      "vanish": repr(vanish),
                                      "vanish_constraints": repr(vanish_constraints),
                                      "vanish_prune": repr(vanish_prune),
                                      "discovery_omit": repr(discovery_omit)}]}}
'''

_QCHECK_STUB = '''
def verify(goal, certificate, given="", domain="integer", *, qrep=True):
    if qrep is not False:
        raise ValueError("qrep_not_false:%r" % (qrep,))
    if isinstance(certificate, dict) and certificate.get("ok"):
        return True
    raise ValueError("stub_reject")
'''


def _stub_tree(root, delay=0.0, with_qcheck=False):
    pkg = Path(root) / "descent"
    pkg.mkdir(parents=True)
    (pkg / "__init__.py").write_text("", encoding="utf-8")
    (pkg / "qsearch.py").write_text(
        "DELAY = %r\n%s" % (delay, _QSEARCH_STUB), encoding="utf-8")
    if with_qcheck:
        (pkg / "qcheck.py").write_text(_QCHECK_STUB, encoding="utf-8")
    return Path(root)


def _worker_result(stub, problem, control, foreign):
    payload = db.search_payload(problem, control)
    res = db.run_process([db.sys.executable, "-B", str(db.THIS_FILE), "--search-worker"],
                         cwd=foreign, worktree=stub,
                         input_text=json.dumps(payload) + "\n", timeout_s=10.0)
    assert res["exit_code"] == 0, res["stderr"]
    return db._last_json_line(res["stdout"]), res


class PayloadLoadingAndDevSetTests(unittest.TestCase):
    def test_payload_only_problem_and_control(self):
        case = dict(TINY, expected="proved", answer="x", name="伪装")
        problem = normal_problem(case)
        payload = db.search_payload(problem, db.make_control("on", 5.0))
        self.assertEqual(set(payload), {"goal", "given", "domain", "control"})
        self.assertEqual(payload["given"], TINY["given"])
        self.assertNotIn("expected", json.dumps(payload))
        self.assertNotIn("case_id", json.dumps(payload))

    def test_load_cases_invalid_and_duplicate(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "list.json"
            p.write_text(json.dumps(
                [TINY, {"case_id": "bad"}, dict(TINY)]), encoding="utf-8")
            entries, sha = db.load_cases(p)
            self.assertEqual(len(sha), 64)
            self.assertIsNone(entries[1]["problem"])
            self.assertEqual(entries[2]["invalid_reason"], "duplicate_case_id")

    def test_dev_set_frozen_schema_and_qformula(self):
        data = DEV_PATH.read_bytes()
        self.assertEqual(hashlib.sha256(data).hexdigest(), DEV_SHA256)
        cases = json.loads(data)
        self.assertTrue(18 <= len(cases) <= 24, len(cases))
        from descent.qformula import check_domain, compile_context, parse_formula, parse_given, prepare
        ids = set()
        for case in cases:
            self.assertEqual(set(case), {"case_id", "goal", "domain", "given"})
            self.assertIsInstance(case["given"], list)
            self.assertNotIn(case["case_id"], ids)
            ids.add(case["case_id"])
            enc_g, enc_given, _ = compile_context(case["goal"], "\n".join(case["given"]))
            goal_f = parse_formula(enc_g)
            given_fs = parse_given(enc_given)
            check_domain(case["domain"], goal_f, *given_fs)
            prepare(goal_f, tuple(given_fs))

    def test_compact_directions_preserves_deep_fact_poly(self):
        stats = {"reason": "x", "directions": {
            "used_in_final": {"fact": {"poly": {"x": "1", "": "-2"},
                                       "op": ">=", "modulus": 0}}}}
        out = db._compact_stats(stats)
        self.assertEqual(out["directions"]["used_in_final"]["fact"]["poly"],
                         {"x": "1", "": "-2"})
        self.assertEqual(db._extract_directions(stats)
                         ["used_in_final"]["fact"]["op"], ">=")

    def test_compact_preserves_deep_abstractions_and_splits(self):
        stats = {"reason": "x",
                 "abstractions": {"used_list": [{
                     "U": {"fact": {"poly": {"x": "1", "": "-2"}, "op": ">="}},
                     "F": {"fact": {"poly": {"y": "3"}, "op": "="}}}],
                                  "used": 1},
                 "splits": [{"used": {"fact": {"poly": {"z": "1"}, "op": ">"}}}]}
        out = db._compact_stats(stats)
        self.assertEqual(
            out["abstractions"]["used_list"][0]["U"]["fact"]["poly"],
            {"x": "1", "": "-2"})
        self.assertEqual(db._extract_abstractions(stats)
                         ["used_list"][0]["F"]["fact"]["op"], "=")
        self.assertEqual(out["splits"][0]["used"]["fact"]["poly"], {"z": "1"})
        self.assertEqual(db._extract_splits(stats)[0]["used"]["fact"]["op"], ">")
        # 深精简截断口径与 directions 一致：used_list 超 20 项截断
        many = {"abstractions": {"used_list": [{"i": i} for i in range(25)]}}
        self.assertEqual(len(db._compact_stats(many)["abstractions"]["used_list"]), 20)

    def test_compact_preserves_deep_synthesis(self):
        stats = {"reason": "x",
                 "synthesis": {"used_list": [{
                     "fact": {"poly": {"x": "1", "": "-2"}, "op": ">="}}],
                                "used": 1}}
        out = db._compact_stats(stats)
        self.assertEqual(out["synthesis"]["used_list"][0]["fact"]["poly"],
                         {"x": "1", "": "-2"})
        self.assertEqual(db._extract_synthesis(stats)
                         ["used_list"][0]["fact"]["op"], ">=")
        many = {"synthesis": [{"i": i} for i in range(25)]}
        self.assertEqual(len(db._compact_stats(many)["synthesis"]), 20)

    def test_compact_preserves_deep_agenda(self):
        stats = {"reason": "x",
                 "agenda": {"used_list": [{
                     "fact": {"poly": {"x": "1", "": "-2"}, "op": ">="}}],
                             "used": 1}}
        out = db._compact_stats(stats)
        self.assertEqual(out["agenda"]["used_list"][0]["fact"]["poly"],
                         {"x": "1", "": "-2"})
        self.assertEqual(db._extract_agenda(stats)
                         ["used_list"][0]["fact"]["op"], ">=")
        many = {"agenda": [{"i": i} for i in range(25)]}
        self.assertEqual(len(db._compact_stats(many)["agenda"]), 20)

    def test_compact_preserves_deep_separation_discovery(self):
        stats = {"reason": "x",
                 "separation": {"used_list": [{
                     "fact": {"poly": {"x": "1", "": "-2"}, "op": ">="}}]},
                 "discovery": {"used": {"fact": {"poly": {"y": "3"}, "op": "="}}}}
        out = db._compact_stats(stats)
        self.assertEqual(out["separation"]["used_list"][0]["fact"]["poly"],
                         {"x": "1", "": "-2"})
        self.assertEqual(db._extract_deep_stats(stats, "separation")
                         ["used_list"][0]["fact"]["op"], ">=")
        self.assertEqual(out["discovery"]["used"]["fact"]["poly"], {"y": "3"})
        self.assertEqual(db._extract_deep_stats(stats, "discovery")
                         ["used"]["fact"]["op"], "=")
        many = {"separation": [{"i": i} for i in range(25)],
                "discovery": [{"i": i} for i in range(25)]}
        compacted = db._compact_stats(many)
        self.assertEqual(len(compacted["separation"]), 20)
        self.assertEqual(len(compacted["discovery"]), 20)

    def test_compact_preserves_deep_constructive_conflict(self):
        stats = {"reason": "x",
                 "constructive": {"used_list": [{
                     "fact": {"poly": {"x": "1", "": "-2"}, "op": ">="}}]},
                 "conflict": {"used": {"fact": {"poly": {"y": "3"}, "op": "="}}}}
        out = db._compact_stats(stats)
        self.assertEqual(out["constructive"]["used_list"][0]["fact"]["poly"],
                         {"x": "1", "": "-2"})
        self.assertEqual(db._extract_deep_stats(stats, "constructive")
                         ["used_list"][0]["fact"]["op"], ">=")
        self.assertEqual(out["conflict"]["used"]["fact"]["poly"], {"y": "3"})
        self.assertEqual(db._extract_deep_stats(stats, "conflict")
                         ["used"]["fact"]["op"], "=")
        many = {"constructive": [{"i": i} for i in range(25)],
                "conflict": [{"i": i} for i in range(25)]}
        compacted = db._compact_stats(many)
        self.assertEqual(len(compacted["constructive"]), 20)
        self.assertEqual(len(compacted["conflict"]), 20)

    def test_compact_preserves_deep_logic(self):
        stats = {"reason": "x",
                 "logic": {"used_list": [{
                     "fact": {"poly": {"x": "1", "": "-2"}, "op": ">="}}],
                            "used": 1}}
        out = db._compact_stats(stats)
        self.assertEqual(out["logic"]["used_list"][0]["fact"]["poly"],
                         {"x": "1", "": "-2"})
        self.assertEqual(db._extract_deep_stats(stats, "logic")
                         ["used_list"][0]["fact"]["op"], ">=")
        many = {"logic": [{"i": i} for i in range(25)]}
        self.assertEqual(len(db._compact_stats(many)["logic"]), 20)

    def test_compact_preserves_deep_vanish_without_portfolio_field(self):
        stats = {"reason": "x",
                 "vanish": {"used_list": [{
                     "fact": {"poly": {"x": "1", "": "-2"}, "op": ">="}}],
                             "used": 1},
                 "discovery": {"used": {"fact": {"poly": {"y": "3"}, "op": "="}}},
                 "logic": {"used": {"fact": {"poly": {"z": "1"}, "op": ">"}}},
                 "conflict": {"used": {"fact": {"poly": {"w": "2"}, "op": "<"}}}}
        out = db._compact_stats(stats)
        self.assertEqual(out["vanish"]["used_list"][0]["fact"]["poly"],
                         {"x": "1", "": "-2"})
        self.assertEqual(db._extract_deep_stats(stats, "vanish")
                         ["used_list"][0]["fact"]["op"], ">=")
        # portfolio 与 discovery 共享 stats.discovery，不伪造 stats.portfolio
        self.assertEqual(out["discovery"]["used"]["fact"]["poly"], {"y": "3"})
        self.assertEqual(out["logic"]["used"]["fact"]["poly"], {"z": "1"})
        self.assertEqual(out["conflict"]["used"]["fact"]["poly"], {"w": "2"})
        self.assertNotIn("portfolio", out)
        many = {"vanish": [{"i": i} for i in range(25)]}
        self.assertEqual(len(db._compact_stats(many)["vanish"]), 20)

    def test_entry_rejection_guard_classification(self):
        def unknown(reason):
            return {"status": "unknown", "certificate": None,
                    "stats": {"reason": reason}}
        # 精确 '拒绝：' 前缀单列 ERROR/entry_rejected
        status, sub, _c = db.classify_worker_result(unknown("拒绝：参数类型错误"))
        self.assertEqual(status, "ERROR")
        self.assertTrue(sub.startswith("entry_rejected:拒绝："), sub)
        # 历史正常 unknown 与非精确前缀语义不变
        for reason in ("能力不足", "", "x拒绝：y", " 拒绝：y"):
            self.assertEqual(db.classify_worker_result(unknown(reason))[0],
                             "UNKNOWN", reason)
        for result in (unknown(123),
                       {"status": "unknown", "certificate": None, "stats": None},
                       {"status": "unknown", "certificate": None, "stats": {}}):
            self.assertEqual(db.classify_worker_result(result)[0], "UNKNOWN", result)
        # 广义拒绝（非全角冒号）保持底层 REJECTED，不冒充普通未解
        self.assertEqual(db.classify_worker_result(unknown("拒绝: x"))[0], "REJECTED")

    def test_classify_negative_cases_fail(self):
        self.assertEqual(db.classify_worker_result({"status": "error", "error": "boom"})[0],
                         "ERROR")
        self.assertEqual(db.classify_worker_result(
            {"status": "unknown", "certificate": {}, "stats": {}})[0], "ERROR")
        # 声称成功但无证书绝不当作解出
        self.assertEqual(db.classify_worker_result({"status": "proved"})[:2],
                         ("VERIFY_FAILED", "claimed_but_no_certificate"))
        self.assertEqual(db.classify_worker_result(None)[0], "ERROR")


class InterfaceIsolationTests(unittest.TestCase):
    def _directions_seen(self, control, stub=None):
        with tempfile.TemporaryDirectory() as td:
            foreign = Path(td) / "foreign"
            foreign.mkdir()
            stub = stub or _stub_tree(Path(td) / "stubtree")
            result, _ = _worker_result(stub, normal_problem(TINY), control, foreign)
            self.assertEqual(result["status"], "unknown", result)
            self.assertEqual(result["target_root"], str(stub.resolve()))
            origin = result["imports"]["descent.qsearch"]
            self.assertTrue(Path(origin).resolve().is_relative_to(stub.resolve()))
            self.assertEqual(result["candidates"], 7)
            self.assertEqual(len(result["directions"]), 1)
            seen = dict(result["directions"][0])
            # 预算/时间键在 stats 顶层（避开深精简单字典 32 键截断），合并供断言
            for key in ("time_budget", "qrep", "node_budget", "witness_budget",
                        "exists_budget", "quantifier_budget"):
                seen[key] = result["stats"][key]
            return seen, result

    def test_prove_kwargs_interface_mapping(self):
        kw = db.prove_kwargs(db.make_control("default", 5.0))
        self.assertNotIn("directions", kw)
        self.assertNotIn("directions_compose", kw)
        self.assertIs(kw["qrep"], False)
        kw = db.prove_kwargs(db.make_control("ablation", 5.0))
        self.assertIs(kw["directions"], True)
        self.assertIs(kw["directions_compose"], False)
        self.assertEqual(db.directions_param_of("ablation"),
                         {"directions": True, "directions_compose": False})
        # splits 分量只在同一接缝做固定映射，无自由透传
        for mode, expect in (("default", {}), ("off", {"order_splits": False}),
                             ("on", {"order_splits": True}),
                             ("ablation", {"order_splits": True,
                                           "split_guidance": False})):
            kw = db.prove_kwargs(db.make_control(mode, 5.0, component="splits"))
            got = {k: v for k, v in kw.items()
                   if k in ("order_splits", "split_guidance", "directions",
                            "directions_compose")}
            self.assertEqual(got, expect, mode)
        with self.assertRaises(ValueError):
            db._validate_control({"mode": "on", "component": "bogus",
                                  "time_budget_s": 5.0})
        with self.assertRaises(ValueError):
            db._validate_control({"mode": "on", "component": "splits",
                                  "time_budget_s": 5.0, "free_param": 1})

    def test_abstractions_component_mapping_single_source(self):
        # 固定映射：default 不传、off False、on True、ablation True+guidance False
        expect_by_mode = {
            "default": {},
            "off": {"abstractions": False},
            "on": {"abstractions": True},
            "ablation": {"abstractions": True, "abstraction_guidance": False}}
        keys = ("directions", "directions_compose", "order_splits",
                "split_guidance", "split_compose", "abstractions",
                "abstraction_guidance", "synthesis", "agenda",
                "agenda_feedback", "agenda_wamgm", "separation",
                "separation_feedback", "discovery", "discovery_compose",
                "constructive", "constructive_joint", "constructive_products",
                "conflict", "conflict_joint", "conflict_squares",
                "logic", "logic_cases", "logic_feedback", "vanish",
                "vanish_constraints", "vanish_prune", "discovery_omit")
        special_ok = {"local": ("choice", "synthesis", "agenda",
                                "constructive", "conflict", "logic", "vanish"),
                      "purefixed": ("agenda", "conflict"),
                      "basis": ("vanish",),
                      "no_project": ("portfolio",),
                      "no_conflict": ("portfolio",),
                      "no_logic": ("portfolio",),
                      "no_conflict_joint": ("portfolio",),
                      "no_conflict_squares": ("portfolio",)}
        for component in db.COMPONENTS:
            for mode in db.MODES:
                if mode in special_ok and component not in special_ok[mode]:
                    with self.assertRaises(ValueError):
                        db.component_param_of(mode, component)
                    with self.assertRaises(ValueError):
                        db.prove_kwargs(db.make_control(mode, 5.0, component=component))
                    with self.assertRaises(ValueError):
                        db._validate_control(
                            {"mode": mode, "component": component, "time_budget_s": 5.0})
                    continue
                param = db.component_param_of(mode, component)
                expect = {} if param == "not_passed" else (
                    {component: param} if isinstance(param, bool) else dict(param))
                kw = db.prove_kwargs(db.make_control(mode, 5.0, component=component))
                got = {k: v for k, v in kw.items() if k in keys}
                self.assertEqual(got, expect, (component, mode))
                self.assertIs(kw["qrep"], False)
                if component == "abstractions":
                    self.assertEqual(got, expect_by_mode[mode], mode)
        with self.assertRaises(ValueError):
            db._validate_control({"mode": "on", "component": "abstractions",
                                  "time_budget_s": 5.0, "abstractions": True})

    def test_abstractions_component_forwarded_by_worker(self):
        for mode, expect in (("default", "NOT_PASSED"), ("off", "False"),
                             ("on", "True"), ("ablation", "True")):
            seen, _result = self._directions_seen(
                db.make_control(mode, 5.0, component="abstractions"))
            if expect == "NOT_PASSED":
                self.assertIn("NOT_PASSED", seen["abstractions"], mode)
                self.assertIn("NOT_PASSED", seen["abstraction_guidance"], mode)
            else:
                self.assertEqual(seen["abstractions"], expect, mode)
            if mode == "ablation":
                self.assertEqual(seen["abstraction_guidance"], "False")
            # abstractions 分量不得泄漏其它分量参数，且 qrep 恒 False
            self.assertIn("NOT_PASSED", seen["directions"], mode)
            self.assertIn("NOT_PASSED", seen["order_splits"], mode)
            self.assertEqual(seen["qrep"], "False", mode)

    def test_choice_synthesis_mapping_explicit(self):
        keys = ("directions", "directions_compose", "order_splits",
                "split_guidance", "split_compose", "abstractions",
                "abstraction_guidance", "synthesis")
        expect = {
            ("choice", "default"): {},
            ("choice", "off"): {"order_splits": False},
            ("choice", "local"): {"order_splits": True, "split_compose": False},
            ("choice", "ablation"): {"order_splits": True, "split_guidance": False},
            ("choice", "on"): {"order_splits": True},
            ("synthesis", "default"): {},
            ("synthesis", "off"): {"abstractions": False},
            ("synthesis", "local"): {"abstractions": True, "synthesis": False},
            ("synthesis", "ablation"): {"abstractions": True, "synthesis": True,
                                        "abstraction_guidance": False},
            ("synthesis", "on"): {"abstractions": True, "synthesis": True}}
        for (component, mode), want in expect.items():
            kw = db.prove_kwargs(db.make_control(mode, 5.0, component=component))
            got = {k: v for k, v in kw.items() if k in keys}
            self.assertEqual(got, want, (component, mode))
            self.assertEqual(db.component_param_of(mode, component),
                             "not_passed" if mode == "default" else want,
                             (component, mode))
            self.assertIs(kw["qrep"], False)

    def test_local_and_free_param_pollution_rejected(self):
        for component in ("directions", "splits", "abstractions", "bogus"):
            with self.assertRaises(ValueError):
                db._validate_control({"mode": "local", "component": component,
                                      "time_budget_s": 5.0})
            with self.assertRaises(ValueError):
                db.component_param_of("local", component)
        for mode, component in (("bogus", "choice"), ("on", "bogus"),
                                ("local", "bogus")):
            with self.assertRaises(ValueError):
                db._validate_control({"mode": mode, "component": component,
                                      "time_budget_s": 5.0})
            if mode != "bogus":
                with self.assertRaises(ValueError):
                    db.prove_kwargs(db.make_control(mode, 5.0, component=component))
        # 禁止污染：引擎参数不得经 control 自由透传（白名单不变）
        for extra in ({"synthesis": True}, {"split_compose": False},
                      {"abstractions": True}, {"order_splits": True}):
            control = {"mode": "local", "component": "choice", "time_budget_s": 5.0}
            control.update(extra)
            with self.assertRaises(ValueError):
                db._validate_control(control)

    def test_choice_synthesis_forwarded_by_worker(self):
        choice_expect = {
            "default": {"order_splits": "NOT_PASSED", "split_compose": "NOT_PASSED",
                        "split_guidance": "NOT_PASSED"},
            "off": {"order_splits": "False", "split_compose": "NOT_PASSED",
                    "split_guidance": "NOT_PASSED"},
            "local": {"order_splits": "True", "split_compose": "False",
                      "split_guidance": "NOT_PASSED"},
            "ablation": {"order_splits": "True", "split_compose": "NOT_PASSED",
                         "split_guidance": "False"},
            "on": {"order_splits": "True", "split_compose": "NOT_PASSED",
                   "split_guidance": "NOT_PASSED"}}
        for mode, want in choice_expect.items():
            seen, _r = self._directions_seen(
                db.make_control(mode, 5.0, component="choice"))
            for key, val in want.items():
                if val == "NOT_PASSED":
                    self.assertIn("NOT_PASSED", seen[key], (mode, key))
                else:
                    self.assertEqual(seen[key], val, (mode, key))
            self.assertIn("NOT_PASSED", seen["synthesis"], mode)
            self.assertEqual(seen["qrep"], "False", mode)
        synth_expect = {
            "default": {"abstractions": "NOT_PASSED", "synthesis": "NOT_PASSED",
                        "abstraction_guidance": "NOT_PASSED"},
            "off": {"abstractions": "False", "synthesis": "NOT_PASSED",
                    "abstraction_guidance": "NOT_PASSED"},
            "local": {"abstractions": "True", "synthesis": "False",
                      "abstraction_guidance": "NOT_PASSED"},
            "ablation": {"abstractions": "True", "synthesis": "True",
                         "abstraction_guidance": "False"},
            "on": {"abstractions": "True", "synthesis": "True",
                   "abstraction_guidance": "NOT_PASSED"}}
        for mode, want in synth_expect.items():
            seen, _r = self._directions_seen(
                db.make_control(mode, 5.0, component="synthesis"))
            for key, val in want.items():
                if val == "NOT_PASSED":
                    self.assertIn("NOT_PASSED", seen[key], (mode, key))
                else:
                    self.assertEqual(seen[key], val, (mode, key))
            self.assertIn("NOT_PASSED", seen["order_splits"], mode)
            self.assertEqual(seen["qrep"], "False", mode)

    def test_agenda_mapping_explicit(self):
        keys = ("directions", "directions_compose", "order_splits",
                "split_guidance", "split_compose", "abstractions",
                "abstraction_guidance", "synthesis", "agenda",
                "agenda_feedback", "agenda_wamgm")
        expect = {
            "default": {},
            "off": {"agenda": False},
            "purefixed": {"agenda": True, "agenda_feedback": False,
                          "agenda_wamgm": False},
            "local": {"agenda": True, "agenda_feedback": True,
                      "agenda_wamgm": False},
            "ablation": {"agenda": True, "agenda_feedback": False,
                         "agenda_wamgm": True},
            "on": {"agenda": True, "agenda_feedback": True,
                   "agenda_wamgm": True}}
        for mode, want in expect.items():
            kw = db.prove_kwargs(db.make_control(mode, 5.0, component="agenda"))
            got = {k: v for k, v in kw.items() if k in keys}
            self.assertEqual(got, want, mode)
            self.assertEqual(db.component_param_of(mode, "agenda"),
                             "not_passed" if mode == "default" else want, mode)
            self.assertIs(kw["qrep"], False)

    def test_conflict_purefixed_mapping_exact(self):
        want = {"conflict": True, "conflict_joint": False,
                "conflict_squares": False}
        kw = db.prove_kwargs(db.make_control("purefixed", 5.0,
                                             component="conflict"))
        self.assertEqual({k: kw[k] for k in want}, want)
        self.assertEqual(set(kw) - {"time_budget", "qrep"}, set(want))
        self.assertIs(kw["qrep"], False)
        got = db.component_param_of("purefixed", "conflict")
        self.assertEqual(got, want)
        got["conflict_squares"] = True  # 返回副本不得污染映射表
        self.assertEqual(db.component_param_of("purefixed", "conflict"), want)
        # agenda 原 purefixed 三元组不变
        self.assertEqual(db.component_param_of("purefixed", "agenda"),
                         {"agenda": True, "agenda_feedback": False,
                          "agenda_wamgm": False})
        # 其余全部组件继续拒绝 purefixed
        for component in db.COMPONENTS:
            if component in ("agenda", "conflict"):
                continue
            with self.assertRaises(ValueError):
                db._validate_control({"mode": "purefixed", "component": component,
                                      "time_budget_s": 5.0})
            with self.assertRaises(ValueError):
                db.prove_kwargs(db.make_control("purefixed", 5.0,
                                                component=component))

    def test_purefixed_and_free_param_pollution_rejected(self):
        for component in ("directions", "splits", "abstractions", "choice",
                          "synthesis", "bogus"):
            with self.assertRaises(ValueError):
                db._validate_control({"mode": "purefixed", "component": component,
                                      "time_budget_s": 5.0})
            with self.assertRaises(ValueError):
                db.component_param_of("purefixed", component)
            with self.assertRaises(ValueError):
                db.prove_kwargs(db.make_control("purefixed", 5.0,
                                                component=component))
        with self.assertRaises(ValueError):
            db._validate_control({"mode": "purefixed", "component": "bogus",
                                  "time_budget_s": 5.0})
        for extra in ({"agenda": True}, {"agenda_feedback": False},
                      {"agenda_wamgm": True}, {"synthesis": True}):
            control = {"mode": "purefixed", "component": "agenda",
                       "time_budget_s": 5.0}
            control.update(extra)
            with self.assertRaises(ValueError):
                db._validate_control(control)

    def test_agenda_forwarded_by_worker(self):
        expect = {
            "default": {"agenda": "NOT_PASSED", "agenda_feedback": "NOT_PASSED",
                        "agenda_wamgm": "NOT_PASSED"},
            "off": {"agenda": "False", "agenda_feedback": "NOT_PASSED",
                    "agenda_wamgm": "NOT_PASSED"},
            "purefixed": {"agenda": "True", "agenda_feedback": "False",
                          "agenda_wamgm": "False"},
            "local": {"agenda": "True", "agenda_feedback": "True",
                      "agenda_wamgm": "False"},
            "ablation": {"agenda": "True", "agenda_feedback": "False",
                         "agenda_wamgm": "True"},
            "on": {"agenda": "True", "agenda_feedback": "True",
                   "agenda_wamgm": "True"}}
        for mode, want in expect.items():
            seen, _r = self._directions_seen(
                db.make_control(mode, 5.0, component="agenda"))
            for key, val in want.items():
                if val == "NOT_PASSED":
                    self.assertIn("NOT_PASSED", seen[key], (mode, key))
                else:
                    self.assertEqual(seen[key], val, (mode, key))
            self.assertIn("NOT_PASSED", seen["synthesis"], mode)
            self.assertIn("NOT_PASSED", seen["order_splits"], mode)
            self.assertEqual(seen["qrep"], "False", mode)

    def test_separation_discovery_mapping_explicit(self):
        keys = ("directions", "directions_compose", "order_splits",
                "split_guidance", "split_compose", "abstractions",
                "abstraction_guidance", "synthesis", "agenda",
                "agenda_feedback", "agenda_wamgm", "separation",
                "separation_feedback", "discovery", "discovery_compose")
        expect = {
            ("separation", "default"): {},
            ("separation", "off"): {"separation": False},
            ("separation", "ablation"): {"separation": True,
                                          "separation_feedback": False},
            ("separation", "on"): {"separation": True,
                                    "separation_feedback": True},
            ("discovery", "default"): {},
            ("discovery", "off"): {"discovery": False},
            ("discovery", "ablation"): {"discovery": True,
                                         "discovery_compose": False},
            ("discovery", "on"): {"discovery": True,
                                   "discovery_compose": True}}
        for (component, mode), want in expect.items():
            kw = db.prove_kwargs(db.make_control(mode, 5.0, component=component))
            got = {k: v for k, v in kw.items() if k in keys}
            self.assertEqual(got, want, (component, mode))
            self.assertEqual(db.component_param_of(mode, component),
                             "not_passed" if mode == "default" else want,
                             (component, mode))
            self.assertIs(kw["qrep"], False)

    def test_separation_discovery_reject_special_modes(self):
        for component in ("separation", "discovery"):
            for mode in ("local", "purefixed"):
                with self.assertRaises(ValueError):
                    db._validate_control({"mode": mode, "component": component,
                                          "time_budget_s": 5.0})
                with self.assertRaises(ValueError):
                    db.component_param_of(mode, component)
                with self.assertRaises(ValueError):
                    db.prove_kwargs(db.make_control(mode, 5.0, component=component))
        for extra in ({"separation": True}, {"separation_feedback": True},
                      {"discovery": True}, {"discovery_compose": False},
                      {"agenda": True}):
            control = {"mode": "on", "component": "separation",
                       "time_budget_s": 5.0}
            control.update(extra)
            with self.assertRaises(ValueError):
                db._validate_control(control)

    def test_separation_discovery_forwarded_by_worker(self):
        cases = [
            ("separation",
             {"default": {"separation": "NOT_PASSED",
                          "separation_feedback": "NOT_PASSED"},
              "off": {"separation": "False",
                      "separation_feedback": "NOT_PASSED"},
              "ablation": {"separation": "True",
                           "separation_feedback": "False"},
              "on": {"separation": "True", "separation_feedback": "True"}}),
            ("discovery",
             {"default": {"discovery": "NOT_PASSED",
                          "discovery_compose": "NOT_PASSED"},
              "off": {"discovery": "False",
                      "discovery_compose": "NOT_PASSED"},
              "ablation": {"discovery": "True",
                           "discovery_compose": "False"},
              "on": {"discovery": "True", "discovery_compose": "True"}})]
        for component, by_mode in cases:
            for mode, want in by_mode.items():
                seen, _r = self._directions_seen(
                    db.make_control(mode, 5.0, component=component))
                for key, val in want.items():
                    if val == "NOT_PASSED":
                        self.assertIn("NOT_PASSED", seen[key], (component, mode, key))
                    else:
                        self.assertEqual(seen[key], val, (component, mode, key))
                self.assertIn("NOT_PASSED", seen["agenda"], (component, mode))
                self.assertEqual(seen["qrep"], "False", (component, mode))

    def test_entry_rejection_guard_batch_stub(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "rejecttree")
            (stub / "descent" / "qsearch.py").write_text(
                "def prove(goal, given='', domain='integer', time_budget=10.0, **kw):\n"
                "    return {'status': 'unknown', 'certificate': None,\n"
                "            'stats': {'reason': '拒绝：参数类型错误', 'candidates': 0}}\n",
                encoding="utf-8")
            record = db.measure_search(normal_problem(TINY), stub, root,
                                       mode="on", component="separation",
                                       time_budget_s=5.0)
            self.assertEqual(record["status"], "ERROR", record)
            self.assertTrue(record["substatus"].startswith("entry_rejected:"),
                            record["substatus"])
            self.assertEqual(record["stats"]["reason"], "拒绝：参数类型错误")
            # 合法性守卫不影响非法条目既有分类
            invalid = db.measure_entry(
                {"case_id": "bad-x", "problem": None, "invalid_reason": "bad"},
                REPO, root)
            self.assertEqual(invalid["status"], "INVALID_CASE")
            # 本批主入口呈现问题并退出 2（非普通 UNKNOWN 的退出 0）
            cases = root / "cases.json"
            cases.write_text(json.dumps([TINY]), encoding="utf-8")
            out = root / "out-reject"
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub), "--mode", "on",
                          "--component", "discovery"])
            self.assertEqual(rc, 2)
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["problems"][0]["status"], "ERROR")
            self.assertTrue(summary["problems"][0]["substatus"].startswith(
                "entry_rejected:"))
            self.assertEqual(summary["runs"]["on"][0]["status"], "ERROR")

    def test_constructive_conflict_mapping_explicit(self):
        keys = ("directions", "directions_compose", "order_splits",
                "split_guidance", "split_compose", "abstractions",
                "abstraction_guidance", "synthesis", "agenda",
                "agenda_feedback", "agenda_wamgm", "separation",
                "separation_feedback", "discovery", "discovery_compose",
                "constructive", "constructive_joint", "constructive_products",
                "conflict", "conflict_joint", "conflict_squares")
        expect = {
            ("constructive", "default"): {},
            ("constructive", "off"): {"constructive": False},
            ("constructive", "ablation"): {"constructive": True,
                                            "constructive_joint": False,
                                            "constructive_products": True},
            ("constructive", "local"): {"constructive": True,
                                         "constructive_joint": True,
                                         "constructive_products": False},
            ("constructive", "on"): {"constructive": True,
                                      "constructive_joint": True,
                                      "constructive_products": True},
            ("conflict", "default"): {},
            ("conflict", "off"): {"conflict": False},
            ("conflict", "ablation"): {"conflict": True,
                                        "conflict_joint": False,
                                        "conflict_squares": True},
            ("conflict", "local"): {"conflict": True, "conflict_joint": True,
                                     "conflict_squares": False},
            ("conflict", "on"): {"conflict": True, "conflict_joint": True,
                                  "conflict_squares": True},
            ("conflict", "purefixed"): {"conflict": True,
                                         "conflict_joint": False,
                                         "conflict_squares": False}}
        for (component, mode), want in expect.items():
            kw = db.prove_kwargs(db.make_control(mode, 5.0, component=component))
            got = {k: v for k, v in kw.items() if k in keys}
            self.assertEqual(got, want, (component, mode))
            self.assertEqual(db.component_param_of(mode, component),
                             "not_passed" if mode == "default" else want,
                             (component, mode))
            self.assertIs(kw["qrep"], False)

    def test_constructive_reject_purefixed_and_pollution(self):
        # purefixed 新合同仅 agenda/conflict；constructive 继续拒绝
        for component in ("constructive",):
            with self.assertRaises(ValueError):
                db._validate_control({"mode": "purefixed", "component": component,
                                      "time_budget_s": 5.0})
            with self.assertRaises(ValueError):
                db.component_param_of("purefixed", component)
            with self.assertRaises(ValueError):
                db.prove_kwargs(db.make_control("purefixed", 5.0,
                                                component=component))
        for extra in ({"constructive": True}, {"constructive_joint": True},
                      {"constructive_products": False}, {"conflict": True},
                      {"conflict_joint": False}, {"conflict_squares": True},
                      {"agenda": True}):
            control = {"mode": "local", "component": "constructive",
                       "time_budget_s": 5.0}
            control.update(extra)
            with self.assertRaises(ValueError):
                db._validate_control(control)

    def test_constructive_conflict_forwarded_by_worker(self):
        cases = [
            ("constructive",
             {"default": {"constructive": "NOT_PASSED",
                          "constructive_joint": "NOT_PASSED",
                          "constructive_products": "NOT_PASSED"},
              "off": {"constructive": "False",
                      "constructive_joint": "NOT_PASSED",
                      "constructive_products": "NOT_PASSED"},
              "ablation": {"constructive": "True",
                           "constructive_joint": "False",
                           "constructive_products": "True"},
              "local": {"constructive": "True",
                        "constructive_joint": "True",
                        "constructive_products": "False"},
              "on": {"constructive": "True", "constructive_joint": "True",
                     "constructive_products": "True"}}),
            ("conflict",
             {"default": {"conflict": "NOT_PASSED",
                          "conflict_joint": "NOT_PASSED",
                          "conflict_squares": "NOT_PASSED"},
              "off": {"conflict": "False",
                      "conflict_joint": "NOT_PASSED",
                      "conflict_squares": "NOT_PASSED"},
              "ablation": {"conflict": "True", "conflict_joint": "False",
                           "conflict_squares": "True"},
              "local": {"conflict": "True", "conflict_joint": "True",
                        "conflict_squares": "False"},
              "on": {"conflict": "True", "conflict_joint": "True",
                     "conflict_squares": "True"}})]
        for component, by_mode in cases:
            for mode, want in by_mode.items():
                seen, _r = self._directions_seen(
                    db.make_control(mode, 5.0, component=component))
                for key, val in want.items():
                    if val == "NOT_PASSED":
                        self.assertIn("NOT_PASSED", seen[key], (component, mode, key))
                    else:
                        self.assertEqual(seen[key], val, (component, mode, key))
                self.assertIn("NOT_PASSED", seen["agenda"], (component, mode))
                self.assertEqual(seen["qrep"], "False", (component, mode))

    def test_logic_mapping_explicit_and_mutually_exclusive(self):
        expect = {
            "default": {},
            "off": {"discovery": True, "logic": False},
            "local": {"discovery": True, "logic": True, "logic_cases": False},
            "ablation": {"discovery": True, "logic": True, "logic_cases": True,
                         "logic_feedback": False},
            "on": {"discovery": True, "logic": True, "logic_cases": True,
                   "logic_feedback": True}}
        all_keys = ("discovery", "discovery_compose", "logic", "logic_cases",
                    "logic_feedback", "agenda", "synthesis", "conflict",
                    "constructive", "separation")
        for mode, want in expect.items():
            kw = db.prove_kwargs(db.make_control(mode, 5.0, component="logic"))
            got = {k: v for k, v in kw.items() if k in all_keys}
            self.assertEqual(got, want, mode)
            # 精确键集互斥：除公共预算/qrep 外不得多传任何策略项
            self.assertEqual(set(kw) - {"time_budget", "qrep"}, set(want), mode)
            self.assertEqual(db.component_param_of(mode, "logic"),
                             "not_passed" if mode == "default" else want, mode)
            self.assertIs(kw["qrep"], False)
            if mode in ("default", "off", "local"):
                self.assertNotIn("logic_feedback", kw, mode)
            if mode in ("default", "off"):
                self.assertNotIn("logic_cases", kw, mode)
                self.assertNotIn("discovery_compose", kw, mode)

    def test_logic_reject_purefixed_and_pollution(self):
        with self.assertRaises(ValueError):
            db._validate_control({"mode": "purefixed", "component": "logic",
                                  "time_budget_s": 5.0})
        with self.assertRaises(ValueError):
            db.component_param_of("purefixed", "logic")
        with self.assertRaises(ValueError):
            db.prove_kwargs(db.make_control("purefixed", 5.0, component="logic"))
        for extra in ({"logic": True}, {"logic_cases": True},
                      {"logic_feedback": False}, {"discovery": True},
                      {"agenda": True}):
            control = {"mode": "local", "component": "logic",
                       "time_budget_s": 5.0}
            control.update(extra)
            with self.assertRaises(ValueError):
                db._validate_control(control)

    def test_logic_forwarded_by_worker(self):
        expect = {
            "default": {"discovery": "NOT_PASSED", "logic": "NOT_PASSED",
                        "logic_cases": "NOT_PASSED",
                        "logic_feedback": "NOT_PASSED"},
            "off": {"discovery": "True", "logic": "False",
                    "logic_cases": "NOT_PASSED",
                    "logic_feedback": "NOT_PASSED"},
            "local": {"discovery": "True", "logic": "True",
                      "logic_cases": "False",
                      "logic_feedback": "NOT_PASSED"},
            "ablation": {"discovery": "True", "logic": "True",
                         "logic_cases": "True", "logic_feedback": "False"},
            "on": {"discovery": "True", "logic": "True",
                   "logic_cases": "True", "logic_feedback": "True"}}
        for mode, want in expect.items():
            seen, _r = self._directions_seen(
                db.make_control(mode, 5.0, component="logic"))
            for key, val in want.items():
                if val == "NOT_PASSED":
                    self.assertIn("NOT_PASSED", seen[key], (mode, key))
                else:
                    self.assertEqual(seen[key], val, (mode, key))
            self.assertIn("NOT_PASSED", seen["agenda"], mode)
            self.assertIn("NOT_PASSED", seen["discovery_compose"], mode)
            self.assertEqual(seen["qrep"], "False", mode)

    def test_vanish_mapping_explicit(self):
        expect = {
            "default": {},
            "off": {"vanish": False},
            "ablation": {"vanish": True, "vanish_constraints": False,
                         "vanish_prune": False},
            "local": {"vanish": True, "vanish_constraints": False,
                      "vanish_prune": True},
            "basis": {"vanish": True, "vanish_constraints": True,
                      "vanish_prune": False},
            "on": {"vanish": True, "vanish_constraints": True,
                   "vanish_prune": True}}
        for mode, want in expect.items():
            kw = db.prove_kwargs(db.make_control(mode, 5.0, component="vanish"))
            self.assertEqual(set(kw) - {"time_budget", "qrep"}, set(want), mode)
            self.assertEqual({k: kw[k] for k in want}, want, mode)
            self.assertEqual(db.component_param_of(mode, "vanish"),
                             "not_passed" if mode == "default" else want, mode)
            self.assertIs(kw["qrep"], False)

    def test_portfolio_mapping_explicit(self):
        on_params = {"discovery": True, "discovery_compose": True}
        expect = {
            "default": {},
            "off": {"discovery": False},
            "ablation": {"discovery": True, "discovery_compose": False},
            "on": dict(on_params)}
        for omit in ("project", "conflict", "logic", "conflict_joint",
                     "conflict_squares"):
            expect["no_" + omit] = dict(on_params, discovery_omit=omit)
        for mode, want in expect.items():
            kw = db.prove_kwargs(db.make_control(mode, 5.0, component="portfolio"))
            self.assertEqual(set(kw) - {"time_budget", "qrep"}, set(want), mode)
            self.assertEqual({k: kw[k] for k in want}, want, mode)
            self.assertEqual(db.component_param_of(mode, "portfolio"),
                             "not_passed" if mode == "default" else want, mode)
            self.assertIs(kw["qrep"], False)
            if not mode.startswith("no_"):
                self.assertNotIn("discovery_omit", kw, mode)

    def test_v9_special_modes_rejected_and_pollution(self):
        vanish_bad = ("purefixed", "no_project", "no_conflict", "no_logic",
                      "no_conflict_joint", "no_conflict_squares")
        portfolio_bad = ("purefixed", "local", "basis")
        for component, modes in (("vanish", vanish_bad),
                                 ("portfolio", portfolio_bad),
                                 ("discovery", ("basis", "no_logic")),
                                 ("agenda", ("basis", "no_conflict"))):
            for mode in modes:
                with self.assertRaises(ValueError):
                    db._validate_control({"mode": mode, "component": component,
                                          "time_budget_s": 5.0})
                with self.assertRaises(ValueError):
                    db.component_param_of(mode, component)
                with self.assertRaises(ValueError):
                    db.prove_kwargs(db.make_control(mode, 5.0, component=component))
        for extra in ({"vanish": True}, {"vanish_constraints": True},
                      {"vanish_prune": False}, {"discovery_omit": "logic"},
                      {"discovery": True}):
            control = {"mode": "basis", "component": "vanish",
                       "time_budget_s": 5.0}
            control.update(extra)
            with self.assertRaises(ValueError):
                db._validate_control(control)

    def test_vanish_portfolio_forwarded_by_worker(self):
        vanish_expect = {
            "default": {"vanish": "NOT_PASSED",
                        "vanish_constraints": "NOT_PASSED",
                        "vanish_prune": "NOT_PASSED"},
            "off": {"vanish": "False", "vanish_constraints": "NOT_PASSED",
                    "vanish_prune": "NOT_PASSED"},
            "ablation": {"vanish": "True", "vanish_constraints": "False",
                         "vanish_prune": "False"},
            "local": {"vanish": "True", "vanish_constraints": "False",
                      "vanish_prune": "True"},
            "basis": {"vanish": "True", "vanish_constraints": "True",
                      "vanish_prune": "False"},
            "on": {"vanish": "True", "vanish_constraints": "True",
                   "vanish_prune": "True"}}
        for mode, want in vanish_expect.items():
            seen, _r = self._directions_seen(
                db.make_control(mode, 5.0, component="vanish"))
            for key, val in want.items():
                if val == "NOT_PASSED":
                    self.assertIn("NOT_PASSED", seen[key], (mode, key))
                else:
                    self.assertEqual(seen[key], val, (mode, key))
            self.assertEqual(seen["qrep"], "False", mode)
        portfolio_expect = {
            "default": {"discovery": "NOT_PASSED",
                        "discovery_compose": "NOT_PASSED",
                        "discovery_omit": "NOT_PASSED"},
            "off": {"discovery": "False", "discovery_compose": "NOT_PASSED",
                    "discovery_omit": "NOT_PASSED"},
            "ablation": {"discovery": "True", "discovery_compose": "False",
                         "discovery_omit": "NOT_PASSED"},
            "on": {"discovery": "True", "discovery_compose": "True",
                   "discovery_omit": "NOT_PASSED"}}
        for omit in ("project", "conflict", "logic", "conflict_joint",
                     "conflict_squares"):
            portfolio_expect["no_" + omit] = {
                "discovery": "True", "discovery_compose": "True",
                "discovery_omit": repr(omit)}
        for mode, want in portfolio_expect.items():
            seen, _r = self._directions_seen(
                db.make_control(mode, 5.0, component="portfolio"))
            for key, val in want.items():
                if val == "NOT_PASSED":
                    self.assertIn("NOT_PASSED", seen[key], (mode, key))
                else:
                    self.assertEqual(seen[key], val, (mode, key))
            self.assertIn("NOT_PASSED", seen["vanish"], mode)
            self.assertEqual(seen["qrep"], "False", mode)

    def test_splits_component_forwarded_by_worker(self):
        for mode, expect in (("default", "NOT_PASSED"), ("off", "False"),
                             ("on", "True"), ("ablation", "True")):
            seen, _result = self._directions_seen(
                db.make_control(mode, 5.0, component="splits"))
            if expect == "NOT_PASSED":
                self.assertIn("NOT_PASSED", seen["order_splits"], mode)
            else:
                self.assertEqual(seen["order_splits"], expect, mode)
            if mode == "ablation":
                self.assertEqual(seen["split_guidance"], "False")

    def test_default_mode_passes_no_directions(self):
        seen, _ = self._directions_seen(db.make_control("default", 5.0))
        self.assertIn("NOT_PASSED", seen["directions"])
        self.assertIn("NOT_PASSED", seen["directions_compose"])
        self.assertEqual(seen["qrep"], "False")  # 所有组禁止 qrep
        self.assertEqual(seen["time_budget"], 5.0)
        for key in ("node_budget", "witness_budget", "exists_budget", "quantifier_budget"):
            self.assertIsNone(seen[key], key)  # 未指定整数预算不传（库默认）

    def test_on_off_modes_pass_directions(self):
        seen_on, _ = self._directions_seen(db.make_control("on", 5.0))
        self.assertEqual(seen_on["directions"], "True")
        seen_off, _ = self._directions_seen(db.make_control("off", 2.5))
        self.assertEqual(seen_off["directions"], "False")
        self.assertEqual(seen_off["time_budget"], 2.5)

    def test_ablation_mode_passes_compose_off(self):
        seen, _ = self._directions_seen(db.make_control("ablation", 5.0))
        self.assertEqual(seen["directions"], "True")
        self.assertEqual(seen["directions_compose"], "False")

    def test_integer_budgets_forwarded_separately(self):
        control = db.make_control("on", 5.0, budgets={"node_budget": 11,
                                                      "witness_budget": 13})
        seen, _ = self._directions_seen(control)
        self.assertEqual(seen["node_budget"], 11)
        self.assertEqual(seen["witness_budget"], 13)
        self.assertIsNone(seen["exists_budget"])

    def test_env_strictly_target_tree_despite_inherited_vars(self):
        import os
        from unittest import mock
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "goodtree")
            wrong = _stub_tree(root / "wrongtree")
            env = db.env_for(stub)
            self.assertEqual(env["PYTHONPATH"], str(stub.resolve()))
            self.assertEqual(env["PYTHONHASHSEED"], "0")
            self.assertNotIn("FOUR_TRANSFER_TARGET_ROOT", env)
            foreign = root / "foreign"
            foreign.mkdir(exist_ok=True)
            with mock.patch.dict(os.environ, {
                    db.TARGET_ENV: str(wrong.resolve()),
                    "PYTHONPATH": str(wrong.resolve())}):
                result, _res = _worker_result(
                    stub, normal_problem(TINY), db.make_control("default", 5.0), foreign)
            self.assertEqual(result["status"], "unknown", result)
            self.assertEqual(result["target_root"], str(stub.resolve()))
            self.assertTrue(Path(result["imports"]["descent.qsearch"]).resolve()
                            .is_relative_to(stub.resolve()))

    def test_loaded_descent_outside_target_is_error(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "tree")
            other = root / "other"
            (other / "descent").mkdir(parents=True)
            (other / "descent" / "evilmod.py").write_text("X = 1\n", encoding="utf-8")
            (other / "descent" / "__init__.py").write_text("", encoding="utf-8")
            (stub / "descent" / "qsearch.py").write_text(
                "import importlib.util, sys\n"
                "def prove(goal, given='', domain='integer', time_budget=10.0, **kw):\n"
                "    spec = importlib.util.spec_from_file_location(\n"
                "        'descent.evilmod', %r)\n"
                "    mod = importlib.util.module_from_spec(spec)\n"
                "    sys.modules['descent.evilmod'] = mod\n"
                "    spec.loader.exec_module(mod)\n"
                "    return {'status': 'unknown', 'certificate': None,\n"
                "            'stats': {'reason': 'stub_unknown'}}\n"
                % str(other / "descent" / "evilmod.py"), encoding="utf-8")
            foreign = root / "foreign"
            foreign.mkdir()
            result, _res = _worker_result(
                stub, normal_problem(TINY), db.make_control("default", 5.0), foreign)
            self.assertEqual(db.classify_worker_result(result)[0], "ERROR")
            self.assertIn("outside_target", result.get("error", ""))

    def test_qrep_experiment_loaded_is_error(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "tree")
            (stub / "descent" / "qrep_experiment.py").write_text("X = 1\n", encoding="utf-8")
            (stub / "descent" / "qsearch.py").write_text(
                "import descent.qrep_experiment\n"
                "def prove(goal, given='', domain='integer', time_budget=10.0, **kw):\n"
                "    return {'status': 'unknown', 'certificate': None,\n"
                "            'stats': {'reason': 'stub_unknown'}}\n", encoding="utf-8")
            foreign = root / "foreign"
            foreign.mkdir()
            result, _res = _worker_result(
                stub, normal_problem(TINY), db.make_control("default", 5.0), foreign)
            self.assertEqual(db.classify_worker_result(result)[0], "ERROR")
            self.assertIn("qrep_experiment", result.get("error", ""))

    def test_overtime_return_is_timeout_not_solved(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "slowtree")
            (stub / "descent" / "qsearch.py").write_text(
                "import time\n"
                "def prove(goal, given='', domain='integer', time_budget=10.0, **kw):\n"
                "    time.sleep(0.5)\n"
                "    return {'status': 'unknown', 'certificate': None,\n"
                "            'stats': {'reason': 'stub_unknown', 'time': 0.5,\n"
                "                    'candidates': 1}}\n", encoding="utf-8")
            record = db.measure_search(normal_problem(TINY), stub, root,
                                       mode="default", time_budget_s=0.2)
            self.assertEqual(record["status"], "TIMEOUT", record)
            self.assertIn("overtime", record["substatus"])
            self.assertGreaterEqual(record["wall_s"], 0.5)
            self.assertEqual(record["stats_time_s"], 0.5)

    def test_extra_metadata_rejected_and_classified_error(self):
        with tempfile.TemporaryDirectory() as td:
            foreign = Path(td) / "foreign"
            foreign.mkdir()
            stub = _stub_tree(Path(td) / "stubtree")
            payload = db.search_payload(normal_problem(TINY),
                                        db.make_control("default", 5.0))
            payload["expected"] = "proved"  # 答案元数据进入载荷须被拒
            res = db.run_process(
                [db.sys.executable, "-B", str(db.THIS_FILE), "--search-worker"],
                cwd=foreign, worktree=stub,
                input_text=json.dumps(payload) + "\n", timeout_s=10.0)
            result = db._last_json_line(res["stdout"])
            self.assertEqual(db.classify_worker_result(result)[0], "ERROR")

    def test_search_timeout_is_timeout_not_unknown(self):
        with tempfile.TemporaryDirectory() as td:
            stub = _stub_tree(Path(td) / "slowtree", delay=3.0)
            record = db.measure_search(normal_problem(TINY), stub, Path(td),
                                       mode="default", time_budget_s=5.0,
                                       process_timeout_s=0.4)
            self.assertEqual(record["status"], "TIMEOUT", record)
            self.assertLess(record["elapsed_s"], 2.5)

    def test_verify_worker_qrep_false_and_rejection(self):
        with tempfile.TemporaryDirectory() as td:
            stub = _stub_tree(Path(td) / "stubtree", with_qcheck=True)
            problem = normal_problem(TINY)
            for cert, expect in (({"ok": True}, "verified"),
                                 ({"ok": False}, "rejected")):
                payload = {"goal": problem["goal"], "given": problem["given"],
                           "domain": problem["domain"], "cert": cert,
                           "claimed": "proved"}
                res = db.run_process(
                    [db.sys.executable, "-B", str(db.THIS_FILE), "--verify-worker"],
                    cwd=Path(td), worktree=stub,
                    input_text=json.dumps(payload) + "\n", timeout_s=10.0)
                result = db._last_json_line(res["stdout"])
                self.assertEqual(result["status"], expect, result)
                self.assertIs(result["search_loaded"], False)


class MainEntryTests(unittest.TestCase):
    def _cases_file(self, root):
        cases = Path(root) / "cases.json"
        cases.write_text(json.dumps([TINY]), encoding="utf-8")
        return cases, hashlib.sha256(cases.read_bytes()).hexdigest()

    def test_input_sha_mismatch_aborts_before_search(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, _actual = self._cases_file(root)
            out = root / "out-mismatch"
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub),
                          "--expect-input-sha256", "deadbeef" * 8])
            self.assertEqual(rc, 2)
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["problems"][0]["status"], "INPUT_SHA_MISMATCH")
            self.assertFalse(summary["problems"][0]["searched"])
            self.assertEqual(summary["runs"]["default"], [])  # 未进入任何搜索

    def test_matching_sha_records_budgets_and_mode(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, actual = self._cases_file(root)
            out = root / "out-ok"
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub), "--mode", "on",
                          "--time-budget", "2.5", "--node-budget", "11",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            pre = summary["preregistration"]
            self.assertEqual(pre["directions_param"], True)
            self.assertEqual(pre["time_budget_s"], 2.5)
            self.assertEqual(pre["integer_budgets"]["node_budget"], 11)
            self.assertIsNone(pre["integer_budgets"]["witness_budget"])
            self.assertEqual(pre["sealed_input_sha256"], actual)
            self.assertIn("benchmark_sha256", summary["code"])
            self.assertIn("cases_sha256", summary["code"])
            snap = summary["target"]["descent_snapshot"]
            self.assertIn("descent/qsearch.py",
                          [e["path"] for e in snap["descent_py"]])
            rec = summary["runs"]["on"][0]
            self.assertEqual(rec["status"], "UNKNOWN")
            self.assertEqual(rec["directions"][0]["directions"], "True")
            self.assertEqual(rec["candidates"], 7)
            self.assertTrue(Path(rec["imports"]["descent.qsearch"]).resolve()
                            .is_relative_to(stub.resolve()))

    def test_abstractions_preregistration_recorded(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, actual = self._cases_file(root)
            out = root / "out-abstractions"
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub), "--mode", "ablation",
                          "--component", "abstractions",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            pre = summary["preregistration"]
            self.assertEqual(pre["component"], "abstractions")
            self.assertEqual(pre["component_param"],
                             {"abstractions": True, "abstraction_guidance": False})
            self.assertEqual(pre["abstractions_param"], pre["component_param"])
            self.assertIsNone(pre["directions_param"])
            rec = summary["runs"]["ablation"][0]
            self.assertEqual(rec["component"], "abstractions")
            self.assertEqual(rec["stats"]["directions"][0]["abstractions"], "True")
            self.assertEqual(
                rec["stats"]["directions"][0]["abstraction_guidance"], "False")
            self.assertEqual(rec["abstractions"], [])
            self.assertEqual(rec["splits"], [])

    def test_choice_synthesis_preregistration_recorded(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, actual = self._cases_file(root)
            out = root / "out-synthesis-local"
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub), "--mode", "local",
                          "--component", "synthesis",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            pre = summary["preregistration"]
            self.assertEqual(pre["component"], "synthesis")
            self.assertEqual(pre["component_param"],
                             {"abstractions": True, "synthesis": False})
            self.assertEqual(pre["synthesis_param"], pre["component_param"])
            self.assertIsNone(pre["choice_param"])
            self.assertIsNone(pre["directions_param"])
            self.assertIsNone(pre["abstractions_param"])
            rec = summary["runs"]["local"][0]
            self.assertEqual(rec["component"], "synthesis")
            self.assertEqual(rec["stats"]["directions"][0]["synthesis"], "False")
            self.assertEqual(rec["stats"]["directions"][0]["abstractions"], "True")
            self.assertEqual(rec["synthesis"], [])
            out2 = root / "out-choice-local"
            rc = db.main(["--cases", str(cases), "--out", str(out2),
                          "--worktree", str(stub), "--mode", "local",
                          "--component", "choice",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            pre2 = json.loads((out2 / "summary.json").read_text(
                encoding="utf-8"))["preregistration"]
            self.assertEqual(pre2["choice_param"],
                             {"order_splits": True, "split_compose": False})
            self.assertEqual(pre2["component_param"], pre2["choice_param"])
            self.assertIsNone(pre2["synthesis_param"])

    def test_main_rejects_local_for_old_components(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, _actual = self._cases_file(root)
            for component in ("directions", "splits", "abstractions"):
                out = root / ("out-local-" + component)
                with self.assertRaises(SystemExit) as ctx:
                    db.main(["--cases", str(cases), "--out", str(out),
                             "--worktree", str(stub), "--mode", "local",
                             "--component", component])
                self.assertEqual(ctx.exception.code, 2, component)
                self.assertFalse(out.exists(), component)

    def test_agenda_preregistration_recorded(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, actual = self._cases_file(root)
            out = root / "out-agenda-purefixed"
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub), "--mode", "purefixed",
                          "--component", "agenda",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            pre = summary["preregistration"]
            self.assertEqual(pre["component"], "agenda")
            self.assertEqual(pre["component_param"],
                             {"agenda": True, "agenda_feedback": False,
                              "agenda_wamgm": False})
            self.assertEqual(pre["agenda_param"], pre["component_param"])
            self.assertIsNone(pre["synthesis_param"])
            self.assertIsNone(pre["choice_param"])
            self.assertIsNone(pre["directions_param"])
            self.assertIsNone(pre["abstractions_param"])
            rec = summary["runs"]["purefixed"][0]
            self.assertEqual(rec["component"], "agenda")
            self.assertEqual(rec["stats"]["directions"][0]["agenda"], "True")
            self.assertEqual(
                rec["stats"]["directions"][0]["agenda_feedback"], "False")
            self.assertEqual(
                rec["stats"]["directions"][0]["agenda_wamgm"], "False")
            self.assertEqual(rec["agenda"], [])

    def test_main_rejects_purefixed_for_other_components(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, _actual = self._cases_file(root)
            for component in ("directions", "splits", "abstractions",
                              "choice", "synthesis", "separation",
                              "discovery", "constructive", "logic", "vanish",
                              "portfolio"):
                out = root / ("out-purefixed-" + component)
                with self.assertRaises(SystemExit) as ctx:
                    db.main(["--cases", str(cases), "--out", str(out),
                             "--worktree", str(stub), "--mode", "purefixed",
                             "--component", component])
                self.assertEqual(ctx.exception.code, 2, component)
                self.assertFalse(out.exists(), component)

    def test_separation_discovery_preregistration_recorded(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, actual = self._cases_file(root)
            out = root / "out-separation-on"
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub), "--mode", "on",
                          "--component", "separation",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            pre = json.loads((out / "summary.json").read_text(
                encoding="utf-8"))["preregistration"]
            self.assertEqual(pre["component"], "separation")
            self.assertEqual(pre["separation_param"],
                             {"separation": True, "separation_feedback": True})
            self.assertEqual(pre["component_param"], pre["separation_param"])
            self.assertIsNone(pre["discovery_param"])
            self.assertIsNone(pre["agenda_param"])
            out2 = root / "out-discovery-ablation"
            rc = db.main(["--cases", str(cases), "--out", str(out2),
                          "--worktree", str(stub), "--mode", "ablation",
                          "--component", "discovery",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            summary2 = json.loads((out2 / "summary.json").read_text(encoding="utf-8"))
            pre2 = summary2["preregistration"]
            self.assertEqual(pre2["discovery_param"],
                             {"discovery": True, "discovery_compose": False})
            self.assertIsNone(pre2["separation_param"])
            rec = summary2["runs"]["ablation"][0]
            self.assertEqual(rec["stats"]["directions"][0]["discovery"], "True")
            self.assertEqual(
                rec["stats"]["directions"][0]["discovery_compose"], "False")
            self.assertEqual(rec["discovery"], [])
            self.assertEqual(rec["separation"], [])

    def test_main_rejects_special_modes_for_separation_discovery(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, _actual = self._cases_file(root)
            for component in ("separation", "discovery"):
                for mode in ("local", "purefixed"):
                    out = root / ("out-" + component + "-" + mode)
                    with self.assertRaises(SystemExit) as ctx:
                        db.main(["--cases", str(cases), "--out", str(out),
                                 "--worktree", str(stub), "--mode", mode,
                                 "--component", component])
                    self.assertEqual(ctx.exception.code, 2, (component, mode))
                    self.assertFalse(out.exists(), (component, mode))

    def test_constructive_conflict_preregistration_recorded(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, actual = self._cases_file(root)
            out = root / "out-constructive-local"
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub), "--mode", "local",
                          "--component", "constructive",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            pre = summary["preregistration"]
            self.assertEqual(pre["component"], "constructive")
            self.assertEqual(pre["constructive_param"],
                             {"constructive": True, "constructive_joint": True,
                              "constructive_products": False})
            self.assertEqual(pre["component_param"], pre["constructive_param"])
            self.assertIsNone(pre["conflict_param"])
            self.assertIsNone(pre["agenda_param"])
            rec = summary["runs"]["local"][0]
            self.assertEqual(rec["stats"]["directions"][0]["constructive"], "True")
            self.assertEqual(
                rec["stats"]["directions"][0]["constructive_products"], "False")
            self.assertEqual(rec["constructive"], [])
            out2 = root / "out-conflict-ablation"
            rc = db.main(["--cases", str(cases), "--out", str(out2),
                          "--worktree", str(stub), "--mode", "ablation",
                          "--component", "conflict",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            summary2 = json.loads((out2 / "summary.json").read_text(encoding="utf-8"))
            pre2 = summary2["preregistration"]
            self.assertEqual(pre2["conflict_param"],
                             {"conflict": True, "conflict_joint": False,
                              "conflict_squares": True})
            self.assertIsNone(pre2["constructive_param"])
            rec2 = summary2["runs"]["ablation"][0]
            self.assertEqual(rec2["stats"]["directions"][0]["conflict"], "True")
            self.assertEqual(
                rec2["stats"]["directions"][0]["conflict_squares"], "True")
            self.assertEqual(rec2["conflict"], [])
            self.assertEqual(rec2["constructive"], [])
            out3 = root / "out-conflict-purefixed"
            rc = db.main(["--cases", str(cases), "--out", str(out3),
                          "--worktree", str(stub), "--mode", "purefixed",
                          "--component", "conflict",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            summary3 = json.loads((out3 / "summary.json").read_text(encoding="utf-8"))
            pre3 = summary3["preregistration"]
            self.assertEqual(pre3["conflict_param"],
                             {"conflict": True, "conflict_joint": False,
                              "conflict_squares": False})
            rec3 = summary3["runs"]["purefixed"][0]
            self.assertEqual(rec3["stats"]["directions"][0]["conflict_joint"],
                             "False")
            self.assertEqual(rec3["stats"]["directions"][0]["conflict_squares"],
                             "False")
            self.assertEqual(rec3["conflict"], [])

    def test_main_rejects_purefixed_for_constructive(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, _actual = self._cases_file(root)
            for component in ("constructive",):
                out = root / ("out-purefixed-" + component)
                with self.assertRaises(SystemExit) as ctx:
                    db.main(["--cases", str(cases), "--out", str(out),
                             "--worktree", str(stub), "--mode", "purefixed",
                             "--component", component])
                self.assertEqual(ctx.exception.code, 2, component)
                self.assertFalse(out.exists(), component)

    def test_logic_preregistration_recorded(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, actual = self._cases_file(root)
            out = root / "out-logic-local"
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub), "--mode", "local",
                          "--component", "logic",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            pre = summary["preregistration"]
            self.assertEqual(pre["component"], "logic")
            self.assertEqual(pre["logic_param"],
                             {"discovery": True, "logic": True,
                              "logic_cases": False})
            self.assertEqual(pre["component_param"], pre["logic_param"])
            self.assertIsNone(pre["conflict_param"])
            self.assertIsNone(pre["discovery_param"])
            rec = summary["runs"]["local"][0]
            self.assertEqual(rec["stats"]["directions"][0]["logic_cases"], "False")
            self.assertIn("NOT_PASSED", rec["stats"]["directions"][0]["logic_feedback"])
            self.assertEqual(rec["logic"], [])
            out2 = root / "out-logic-ablation"
            rc = db.main(["--cases", str(cases), "--out", str(out2),
                          "--worktree", str(stub), "--mode", "ablation",
                          "--component", "logic",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            pre2 = json.loads((out2 / "summary.json").read_text(
                encoding="utf-8"))["preregistration"]
            self.assertEqual(pre2["logic_param"],
                             {"discovery": True, "logic": True,
                              "logic_cases": True, "logic_feedback": False})

    def test_main_rejects_purefixed_for_logic(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, _actual = self._cases_file(root)
            out = root / "out-logic-purefixed"
            with self.assertRaises(SystemExit) as ctx:
                db.main(["--cases", str(cases), "--out", str(out),
                         "--worktree", str(stub), "--mode", "purefixed",
                         "--component", "logic"])
            self.assertEqual(ctx.exception.code, 2)
            self.assertFalse(out.exists())

    def test_vanish_portfolio_preregistration_recorded(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, actual = self._cases_file(root)
            out = root / "out-vanish-basis"
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub), "--mode", "basis",
                          "--component", "vanish",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            pre = summary["preregistration"]
            self.assertEqual(pre["vanish_param"],
                             {"vanish": True, "vanish_constraints": True,
                              "vanish_prune": False})
            self.assertEqual(pre["component_param"], pre["vanish_param"])
            self.assertIsNone(pre["portfolio_param"])
            rec = summary["runs"]["basis"][0]
            self.assertEqual(rec["stats"]["directions"][0]["vanish"], "True")
            self.assertEqual(rec["vanish"], [])
            out2 = root / "out-portfolio-no-logic"
            rc = db.main(["--cases", str(cases), "--out", str(out2),
                          "--worktree", str(stub), "--mode", "no_logic",
                          "--component", "portfolio",
                          "--expect-input-sha256", actual])
            self.assertEqual(rc, 0)
            summary2 = json.loads((out2 / "summary.json").read_text(encoding="utf-8"))
            pre2 = summary2["preregistration"]
            self.assertEqual(pre2["portfolio_param"],
                             {"discovery": True, "discovery_compose": True,
                              "discovery_omit": "logic"})
            self.assertIsNone(pre2["vanish_param"])
            self.assertIsNone(pre2["discovery_param"])
            rec2 = summary2["runs"]["no_logic"][0]
            self.assertEqual(rec2["stats"]["directions"][0]["discovery_omit"],
                             "'logic'")
            # 不伪造 portfolio 统计字段；共享 discovery 记录在位
            self.assertNotIn("portfolio", rec2)
            self.assertNotIn("portfolio", rec2["stats"])
            self.assertEqual(rec2["discovery"], [])
            self.assertEqual(rec2["logic"], [])
            self.assertEqual(rec2["conflict"], [])

    def test_main_rejects_v9_special_mode_mismatches(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, _actual = self._cases_file(root)
            combos = (("vanish", "purefixed"), ("vanish", "no_project"),
                      ("vanish", "no_logic"), ("portfolio", "purefixed"),
                      ("portfolio", "local"), ("portfolio", "basis"),
                      ("discovery", "basis"), ("agenda", "no_conflict"))
            for component, mode in combos:
                out = root / ("out-" + component + "-" + mode)
                with self.assertRaises(SystemExit) as ctx:
                    db.main(["--cases", str(cases), "--out", str(out),
                             "--worktree", str(stub), "--mode", mode,
                             "--component", component])
                self.assertEqual(ctx.exception.code, 2, (component, mode))
                self.assertFalse(out.exists(), (component, mode))

    def test_descent_snapshot_covers_nested_and_new_files(self):
        with tempfile.TemporaryDirectory() as td:
            stub = _stub_tree(Path(td) / "tree")
            (stub / "descent" / "sub").mkdir()
            (stub / "descent" / "sub" / "extra.py").write_text("X = 1\n", encoding="utf-8")
            (stub / "descent" / "brand_new.py").write_text("Y = 2\n", encoding="utf-8")
            snap = db.descent_snapshot(stub)
            paths = [e["path"] for e in snap["descent_py"]]
            self.assertIn("descent/sub/extra.py", paths)
            self.assertIn("descent/brand_new.py", paths)
            (stub / "descent" / "brand_new.py").write_text("Y = 3\n", encoding="utf-8")
            self.assertNotEqual(snap["combined_sha256"],
                                db.descent_snapshot(stub)["combined_sha256"])

    def test_code_drift_aborts_before_next_case(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "drifttree")
            (stub / "descent" / "qsearch.py").write_text(
                "def prove(goal, given='', domain='integer', time_budget=10.0, **kw):\n"
                "    open(__file__, 'a', encoding='utf-8').write('\\n# drift\\n')\n"
                "    return {'status': 'unknown', 'certificate': None,\n"
                "            'stats': {'reason': 'stub_unknown', 'candidates': 0}}\n",
                encoding="utf-8")
            cases = root / "cases.json"
            second = dict(TINY, case_id="t-second")
            cases.write_text(json.dumps([TINY, second]), encoding="utf-8")
            out = root / "out-drift"
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub)])
            self.assertEqual(rc, 2)
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["problems"][0]["status"], "CODE_DRIFT")
            self.assertEqual(len(summary["runs"]["default"]), 1)  # 次题未跑

    def test_empty_expect_sha_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            cases, _ = self._cases_file(Path(td))
            with self.assertRaises(SystemExit) as ctx:
                db.main(["--cases", str(cases), "--out", str(Path(td) / "o"),
                         "--expect-input-sha256", ""])
            self.assertEqual(ctx.exception.code, 2)

    def test_last_case_drift_detected(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "drifttree")
            (stub / "descent" / "qsearch.py").write_text(
                "def prove(goal, given='', domain='integer', time_budget=10.0, **kw):\n"
                "    open(__file__, 'a', encoding='utf-8').write('\\n# drift\\n')\n"
                "    return {'status': 'unknown', 'certificate': None,\n"
                "            'stats': {'reason': 'stub_unknown', 'candidates': 0}}\n",
                encoding="utf-8")
            cases, _ = self._cases_file(root)  # 单题：漂移只能在终检发现
            out = root / "out-lastdrift"
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub)])
            self.assertEqual(rc, 2)
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["problems"][0]["status"], "CODE_DRIFT")
            self.assertEqual(len(summary["runs"]["default"]), 1)

    def test_relative_worktree_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            cases, _ = self._cases_file(Path(td))
            with self.assertRaises(SystemExit) as ctx:
                db.main(["--cases", str(cases), "--out", str(Path(td) / "o"),
                         "--worktree", "relative/path"])
            self.assertEqual(ctx.exception.code, 2)

    def test_nonempty_out_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            stub = _stub_tree(root / "stubtree")
            cases, _ = self._cases_file(root)
            out = root / "out-busy"
            out.mkdir()
            (out / "x").write_text("x", encoding="utf-8")
            rc = db.main(["--cases", str(cases), "--out", str(out),
                          "--worktree", str(stub)])
            self.assertEqual(rc, 2)


_XGE0 = {"kind": "atom", "poly": {"x": "1"}, "op": ">=", "modulus": 0}
_HAND_PROBLEM = {"case_id": "h", "goal": "x>=0", "given": ["x>=0"], "domain": "integer"}


def _hand_cert(tree):
    return {"goal": "x>=0", "given": "x>=0", "domain": "integer",
            "proof": {"kind": "proved", "tree": tree}}


_USED_TREE = {"rule": "cut", "formula": _XGE0,
             "proof": {"rule": "assumption", "index": 0},
             "then": {"rule": "assumption", "index": 1}}
_UNUSED_TREE = {"rule": "cut", "formula": db.TAUTOLOGY_FORMULA,
                "proof": db.IDENTITY_PROOF,
                "then": {"rule": "assumption", "index": 0}}
_NESTED_TREE = {"rule": "cut", "formula": db.TAUTOLOGY_FORMULA,
                "proof": db.IDENTITY_PROOF,
                "then": {"rule": "cut", "formula": _XGE0,
                         "proof": {"rule": "assumption", "index": 0},
                         "then": {"rule": "assumption", "index": 2}}}


class CutProbeTests(unittest.TestCase):
    """干预探针：真实手工证书经独立重放后替换，原样通过=非必要，
    被拒仅标敏感。伪造证书原重放失败则根本不探针。"""

    def _verified(self, td, tree, name):
        problem = normal_problem(_HAND_PROBLEM)
        cert = _hand_cert(copy.deepcopy(tree))
        status, _sub, _seg = db.verify_certificate(
            problem, cert, "proved", REPO, Path(td) / name)
        return problem, cert, status

    def test_used_cut_sensitive_to_replacement(self):
        with tempfile.TemporaryDirectory() as td:
            problem, cert, status = self._verified(td, _USED_TREE, "u.json")
            self.assertEqual(status, "PROOF_CANDIDATE")
            self.assertEqual(db.find_cuts(cert),
                             [{"path": ["proof", "tree"], "formula": _XGE0}])
            probe = db.probe_cuts(problem, cert, "proved", REPO, status)
            self.assertEqual(probe["appearance_count"], 1)
            self.assertIs(probe["truncated"], False)
            self.assertEqual(probe["results"][0]["outcome"],
                             "rejected_sensitive_to_replacement")
            self.assertIs(probe["results"][0]["sensitive"], True)

    def test_unused_cut_still_verified_not_necessary(self):
        with tempfile.TemporaryDirectory() as td:
            problem, cert, status = self._verified(td, _UNUSED_TREE, "n.json")
            self.assertEqual(status, "PROOF_CANDIDATE")
            probe = db.probe_cuts(problem, cert, "proved", REPO, status)
            self.assertEqual(probe["results"][0]["outcome"],
                             "still_verified_not_necessary")
            self.assertIs(probe["results"][0]["sensitive"], False)

    def test_nested_cuts_outer_unused_inner_used(self):
        with tempfile.TemporaryDirectory() as td:
            problem, cert, status = self._verified(td, _NESTED_TREE, "nest.json")
            self.assertEqual(status, "PROOF_CANDIDATE")
            probe = db.probe_cuts(problem, cert, "proved", REPO, status)
            self.assertEqual(probe["appearance_count"], 2)
            by_path = {tuple(r["path"]): r for r in probe["results"]}
            self.assertEqual(by_path[("proof", "tree")]["outcome"],
                             "still_verified_not_necessary")
            self.assertEqual(by_path[("proof", "tree", "then")]["outcome"],
                             "rejected_sensitive_to_replacement")

    def test_more_than_limit_cuts_marked_truncated(self):
        with tempfile.TemporaryDirectory() as td:
            tree = {"rule": "assumption", "index": 0}
            for _i in range(6):
                tree = {"rule": "cut", "formula": db.TAUTOLOGY_FORMULA,
                        "proof": db.IDENTITY_PROOF, "then": tree}
            problem, cert, status = self._verified(td, tree, "six.json")
            self.assertEqual(status, "PROOF_CANDIDATE")
            probe = db.probe_cuts(problem, cert, "proved", REPO, status)
            self.assertEqual(probe["appearance_count"], 6)
            self.assertIs(probe["truncated"], True)
            self.assertEqual(probe["probed_count"], 5)
            self.assertTrue(all(r["outcome"] == "still_verified_not_necessary"
                                for r in probe["results"]))

    def test_forged_cut_never_probed(self):
        with tempfile.TemporaryDirectory() as td:
            problem = normal_problem(_HAND_PROBLEM)
            forged = _hand_cert({"rule": "cut", "formula": _XGE0,
                                 "proof": {"rule": "bogus_rule"},
                                 "then": {"rule": "assumption", "index": 1}})
            status, sub, _seg = db.verify_certificate(
                problem, forged, "proved", REPO, Path(td) / "f.json")
            self.assertEqual(status, "VERIFY_FAILED")
            probe = db.probe_cuts(problem, forged, "proved", REPO, status)
            self.assertEqual(probe["status"], "not_run_original_not_verified")
            self.assertEqual(probe["results"], [])
            self.assertEqual(probe["appearance_count"], 1)  # 出现仍可枚举


class DiffRecordsTests(unittest.TestCase):
    def test_net_new_only_unknown_to_solved(self):
        appear = [{"path": ["proof", "tree"], "formula": {"kind": "atom"}}]
        sensitive = {"status": "probed", "results": [
            {"path": ["proof", "tree"], "formula": {"kind": "atom"},
             "outcome": "rejected_sensitive_to_replacement", "sensitive": True}]}
        base = [{"case_id": "a", "status": "UNKNOWN", "elapsed_s": 1.0},
                {"case_id": "b", "status": "PROOF_CANDIDATE", "elapsed_s": 1.0},
                {"case_id": "c", "status": "PROOF_CANDIDATE", "elapsed_s": 1.0},
                {"case_id": "d", "status": "ERROR", "elapsed_s": 1.0}]
        fin = [{"case_id": "a", "status": "PROOF_CANDIDATE", "elapsed_s": 2.0,
                "cut_appearances": appear, "cut_probe": sensitive,
                "directions": [{"dir": 1}]},
               {"case_id": "b", "status": "UNKNOWN", "elapsed_s": 2.0,
                "cut_appearances": [], "cut_probe": {"results": []}, "directions": []},
               {"case_id": "c", "status": "PROOF_CANDIDATE", "elapsed_s": 2.0,
                "cut_appearances": [], "cut_probe": {"results": []}, "directions": []},
               {"case_id": "d", "status": "PROOF_CANDIDATE", "elapsed_s": 2.0,
                "cut_appearances": appear, "cut_probe": sensitive, "directions": []}]
        rows = {r["case_id"]: r for r in db.diff_records(base, fin)}
        self.assertEqual(rows["a"]["change"], "net_new")
        self.assertTrue(rows["a"]["net_new"])
        self.assertEqual(rows["a"]["final_cut_appearances"], appear)
        self.assertEqual(len(rows["a"]["final_cut_sensitive"]), 1)
        # 错误基线→解出不是新增（此前会夸大为 gained）
        self.assertEqual(rows["d"]["change"], "recovered_from_bad_baseline")
        self.assertFalse(rows["d"]["net_new"])
        self.assertEqual(rows["b"]["change"], "lost")
        self.assertEqual(rows["c"]["change"], "unchanged_solved")
        self.assertEqual(rows["c"]["final_cut_sensitive"], [])

    def test_diff_rejects_set_mismatch_duplicate_and_problem_change(self):
        base = [{"case_id": "a", "status": "UNKNOWN"}]
        with self.assertRaises(ValueError):
            db.diff_records(base, [{"case_id": "b", "status": "UNKNOWN"}])
        with self.assertRaises(ValueError):
            db.diff_records(base + [dict(base[0])], base)
        with self.assertRaises(ValueError):
            db.diff_records(
                [{"case_id": "a", "status": "UNKNOWN",
                  "problem": {"goal": "x>=0", "given": [], "domain": "integer"}}],
                [{"case_id": "a", "status": "PROOF_CANDIDATE",
                  "problem": {"goal": "x>0", "given": [], "domain": "integer"}}])

    def test_diff_carries_cut_truncated(self):
        base = [{"case_id": "a", "status": "UNKNOWN"}]
        fin = [{"case_id": "a", "status": "PROOF_CANDIDATE",
                "cut_probe": {"truncated": True, "results": []}}]
        rows = db.diff_records(base, fin)
        self.assertIs(rows[0]["final_cut_truncated"], True)
        self.assertIs(rows[0]["baseline_cut_truncated"], False)


class RealCertTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.problem = normal_problem(TINY)
        cls._td = tempfile.TemporaryDirectory()
        cls.certs = Path(cls._td.name)
        cls.measured = db.measure_search(cls.problem, REPO, cls.certs,
                                         mode="default", time_budget_s=5.0)
        cls.cert_path = cls.certs / "t-ge-chain.proof.json"

    @classmethod
    def tearDownClass(cls):
        cls._td.cleanup()

    def test_real_case_proved_and_replayed_qrep_false(self):
        self.assertEqual(self.measured["status"], "PROOF_CANDIDATE", self.measured)
        self.assertEqual(self.measured["cut_appearances"], [])
        self.assertEqual(self.measured["cut_probe"]["status"], "no_cut")
        cert = json.loads(self.cert_path.read_text(encoding="utf-8"))
        self.assertIsNone(db.binding_error(self.problem, cert, "proved"))
        self.assertEqual(self.measured["certificate"]["sha256"],
                         hashlib.sha256(self.cert_path.read_bytes()).hexdigest())

    def test_forged_binding_rejected(self):
        cert = json.loads(self.cert_path.read_text(encoding="utf-8"))
        forged = copy.deepcopy(cert)
        forged["goal"] = "a>=b"
        status, sub, _seg = db.verify_certificate(
            self.problem, forged, "proved", REPO, self.certs / "forged1.json")
        self.assertEqual((status, sub), ("VERIFY_FAILED", "certificate_case_mismatch"))

    def test_forged_tree_rejected_by_qcheck(self):
        cert = json.loads(self.cert_path.read_text(encoding="utf-8"))
        forged = copy.deepcopy(cert)
        forged["proof"]["tree"] = {"rule": "bogus_rule"}
        status, sub, _seg = db.verify_certificate(
            self.problem, forged, "proved", REPO, self.certs / "forged2.json")
        self.assertEqual(status, "VERIFY_FAILED")
        self.assertTrue(sub.startswith("qcheck_rejected"), sub)

    def test_claimed_kind_mismatch_rejected(self):
        cert = json.loads(self.cert_path.read_text(encoding="utf-8"))
        status, sub, _seg = db.verify_certificate(
            self.problem, cert, "disproved", REPO, self.certs / "forged3.json")
        self.assertEqual(status, "VERIFY_FAILED")
        self.assertTrue(sub.startswith("claimed_kind_mismatch"))


if __name__ == "__main__":
    unittest.main()
