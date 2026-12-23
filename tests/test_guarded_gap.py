"""qguard_gap 生成器/独立核验器通用性、变异与边界测试。

合成表使用与真实数据不同的变量名、系数与 (K, r) 组合；机制一律
经 descent.qguard_gap_check.verify 独立重放，不在测试中预设
生成器内部参数（期望余数类只用于断言已由独立枚举核过的输出）。
不针对第10题作任何真值断言。
"""
import copy
import itertools
import unittest
from math import isqrt

from benchmarks.guarded_gap import build_old_table, build_result, verify_result
from descent.qguard_gap_check import (_exists_residue, canonical_sha256,
                                      parse_table, verify)
from descent.qguard_gap_search import (finite_certificate_for, search_descent,
                                       search_finite, search_v_descent)

A2 = [[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 1, 1], [0, 0, 1, -1]]
I4X2 = [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]]


def _step(K, r, A, c, **extra):
    out = {"K": K, "r": r, "A": A, "c": c}
    out.update(extra)
    return out


def _table(goal, steps, domain="natural"):
    return {"schema": "guarded-gap-table/1",
            "problem": {"goal": goal, "given": [], "domain": domain},
            "steps": steps}


FOUR_GOAL = "exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n"
FOUR_TABLE = _table(FOUR_GOAL, [
    _step(2, 0, A2, [0, 0, 0, 0]),
    _step(4, 0, I4X2, [0, 0, 0, 0]),
    _step(2, 1, A2, [-1, -1, -1, 0]),
    _step(4, 1, I4X2, [-1, 0, 0, 0]),
])


def _reps4(n):
    out = []
    for a in range(isqrt(n) + 1):
        for b in range(isqrt(n - a * a) + 1):
            for c in range(isqrt(n - a * a - b * b) + 1):
                rem = n - a * a - b * b - c * c
                d = isqrt(rem)
                if d * d == rem:
                    out.append((a, b, c, d))
    return out


class TestCrossFormDescent(unittest.TestCase):
    def _assert_found(self, table):
        cert, diag = search_descent(table)
        self.assertEqual(diag["status"], "found", diag)
        res = verify(table, cert)
        self.assertEqual(res["status"], "verified", res)
        return cert, res

    def test_four_squares(self):
        cert, res = self._assert_found(FOUR_TABLE)
        self.assertEqual(res["coeffs"], [1, 1, 1, 1])
        self.assertEqual(res["detail"]["prime"], 2)

    def test_three_and_two_squares(self):
        three = _table("exists x: exists y: exists z: x^2+y^2+z^2=n", [
            _step(4, 0, [[2, 0, 0], [0, 2, 0], [0, 0, 2]], [0, 0, 0]),
            _step(4, 1, [[2, 0, 0], [0, 2, 0], [0, 0, 2]], [-1, 0, 0]),
        ])
        _c, res = self._assert_found(three)
        self.assertEqual(res["coeffs"], [1, 1, 1])
        two = _table("exists x: exists y: x^2+y^2=n", [
            _step(4, 0, [[2, 0], [0, 2]], [0, 0]),
            _step(4, 1, [[2, 0], [0, 2]], [-1, 0]),
        ])
        _c, res = self._assert_found(two)
        self.assertEqual(res["coeffs"], [1, 1])

    def test_weighted_diagonal(self):
        weighted = _table("exists x: exists y: exists z: 2*x^2+y^2+z^2=n", [
            _step(4, 0, [[2, 0, 0], [0, 2, 0], [0, 0, 2]], [0, 0, 0]),
            _step(4, 1, [[2, 0, 0], [0, 2, 0], [0, 0, 2]], [0, -1, 0]),
        ])
        _c, res = self._assert_found(weighted)
        self.assertEqual(res["coeffs"], [2, 1, 1])

    def test_domains_integer_and_positive(self):
        for domain in ("integer", "positive"):
            with self.subTest(domain=domain):
                table = _table(FOUR_GOAL, FOUR_TABLE["steps"], domain)
                _c, res = self._assert_found(table)
                self.assertEqual(res["domain"], domain)

    def test_output_permutation_and_signs_absorbed(self):
        steps = copy.deepcopy(FOUR_TABLE["steps"])
        steps[3] = _step(4, 1, I4X2, [-1, 0, 0, 0],
                         output_permutation=[1, 0, 2, 3],
                         output_signs=[-1, 1, 1, 1])
        parsed = parse_table(_table(FOUR_GOAL, steps))
        # 重排+符号后有效平移落在第二个分量（符号不改变 u 的零点集）
        self.assertEqual(parsed["steps"][3]["c"], [0, -1, 0, 0])
        self._assert_found(_table(FOUR_GOAL, steps))


class TestFiniteLayer(unittest.TestCase):
    def test_finite_gap_and_targeted(self):
        cert, diag = search_finite(FOUR_TABLE)
        self.assertEqual(diag["status"], "found", diag)
        self.assertEqual(verify(FOUR_TABLE, cert)["status"], "verified")
        # 由下降参数导出 t=t_min+1 的首元素模类，定向有限模应成立
        dcert, _ = search_descent(FOUR_TABLE)
        prm = dcert["params"]
        t = prm["t_min"] + 1
        span = prm["base_factor"] * prm["prime"] ** (2 * t) * prm["unit_modulus"]
        a = (prm["alpha"] + prm["base_factor"] * prm["prime"] ** (2 * t)
             * prm["unit_residue"]) % span
        tcert, tdiag = finite_certificate_for(FOUR_TABLE, span, a)
        self.assertEqual(tdiag["status"], "found", tdiag)
        self.assertEqual(verify(FOUR_TABLE, tcert)["status"], "verified")

    def test_finite_reachable_residue_rejected_by_generator(self):
        cert, diag = finite_certificate_for(FOUR_TABLE, 128, 1)
        self.assertIsNone(cert)
        self.assertEqual(diag["status"], "reachable_at_modulus")


class TestVDescent(unittest.TestCase):
    def test_v_on_four_extended_and_all_k8_tables(self):
        # v=A w 形式对任意有限四平方表成立：子表、人工 K=8 扩展小表
        # （一般下降搜索 UNKNOWN 的那张，手工添加非搜索得到）、全 K=8 候选表。
        A8 = [[2, 2, 0, 0], [2, -2, 0, 0], [0, 0, 2, 2], [0, 0, 2, -2]]
        A8b = [[2, -2, 0, 0], [2, 2, 0, 0], [0, 0, 2, 2], [0, 0, 2, -2]]
        extended = copy.deepcopy(FOUR_TABLE)
        extended["steps"] += [
            _step(8, 1, A8b, [1, 0, 0, 0]),
            _step(8, 3, A8, [-1, -1, -1, 0]),
            _step(8, 5, A8, [2, 1, 0, 0]),
            _step(8, 7, A8, [2, 1, 1, 1]),
        ]
        cs = {0: [0, 0, 0, 0], 1: [1, 0, 0, 0], 2: [1, 1, 0, 0],
              3: [1, 1, 1, 0], 4: [2, 0, 0, 0], 5: [2, 1, 0, 0],
              6: [2, 1, 1, 0], 7: [2, 1, 1, 1]}
        allk8 = _table(FOUR_GOAL, [_step(8, r, A8, cs[r]) for r in range(8)])
        for name, table in (("four", FOUR_TABLE), ("extended", extended),
                            ("allk8", allk8)):
            with self.subTest(table=name):
                cert, diag = search_v_descent(table)
                self.assertEqual(diag["status"], "found", diag)
                res = verify(table, cert)
                self.assertEqual(res["status"], "verified", res)
                self.assertEqual(res["conclusion"], "v_descent_gap")

    def test_v_on_synthetic_assorted_k_table(self):
        # 合成小表：K=3(A^T A=3I) 与 K=5(分块 [[2,1],[1,-2]]) 步混合，
        # Lodd=lcm(3,5,1,1)=15 由表导出，v 证书应自动成立。
        A3 = [[1, 1, 1, 0], [1, -1, 0, 1], [1, 0, -1, -1], [0, 1, -1, 1]]
        A5 = [[2, 1, 0, 0], [1, -2, 0, 0], [0, 0, 2, 1], [0, 0, 1, -2]]
        table = _table(FOUR_GOAL, [
            _step(3, 1, A3, [1, 0, 0, 0]),
            _step(3, 2, A3, [1, 1, 0, 0]),
            _step(5, 1, A5, [2, 0, 0, 0]),
            _step(5, 4, A5, [1, 1, 1, 1]),
            _step(2, 1, A2, [-1, -1, -1, 0]),
            _step(4, 1, I4X2, [-1, 0, 0, 0]),
            _step(4, 2, I4X2, [1, -1, 0, 0]),
        ])
        cert, diag = search_v_descent(table)
        self.assertEqual(diag["status"], "found", diag)
        res = verify(table, cert)
        self.assertEqual(res["status"], "verified", res)
        self.assertEqual(res["detail"]["odd_lcm"], 15)
        self.assertEqual(res["detail"]["unit_residue"], 1)

    def test_strict_threshold_off_by_one(self):
        # δ=-2 (vp=1) 的 r=1 步：强制 2^s|v 须 v2(Q(v))>=2s+1，
        # v2=2T 至多 s=T-1，故须 T>=vp(delta)+1=2。T=1 必须被拒。
        table = _table(FOUR_GOAL, [_step(2, 1, A2, [-1, -1, -1, 0])])
        cert, diag = search_v_descent(table)
        self.assertEqual(diag["status"], "found", diag)
        self.assertEqual(cert["params"]["t_min"], 2)
        bad = copy.deepcopy(cert)
        bad["params"]["t_min"] = 1
        self.assertEqual(verify(table, bad)["status"], "unknown")
        bad2 = copy.deepcopy(cert)
        bad2["params"]["unit_residue"] = 5
        self.assertEqual(verify(table, bad2)["status"], "unknown")

    def test_five_squares_out_of_v_scope(self):
        # 五平方和：全型模 8 引理不成立（亦删坐标后余四平方可达
        # 7 mod 8），v 证书不适用——只报 UNKNOWN，不作泛化断言。
        goal5 = ("exists a: exists b: exists c: exists d: exists e: "
                 "a^2+b^2+c^2+d^2+e^2=n")
        A5 = [[2 if i == j else 0 for j in range(5)] for i in range(5)]
        table = _table(goal5, [_step(4, 1, A5, [-1, 0, 0, 0, 0])])
        cert, diag = search_v_descent(table)
        self.assertIsNone(cert)
        self.assertEqual(diag["status"], "unknown")


class TestVerifierAgainstBrute(unittest.TestCase):
    def test_exists_residue_matches_naive_enumeration(self):
        cases = [
            ((1, 1, 1, 1), (2, -2, 0, 0), 16, {14}, 0),
            ((1, 1, 1, 1), (0, 0, 0, 0), 32, {28}, 0),
            ((2, 1, 1), (2, 0, -2), 9, {5}, 3),
            ((1, 1), (4, -2), 8, {7}, -2),
            ((1, 1, 1), (-4, 0, -2), 32, {12, 20}, 0),
        ]
        for coeffs, lin, m, q_targets, lin_target in cases:
            with self.subTest(coeffs=coeffs, lin=lin, m=m):
                naive = any(
                    sum(d * x * x for d, x in zip(coeffs, tup)) % m in
                    {q % m for q in q_targets}
                    and sum(l * x for l, x in zip(lin, tup)) % m == lin_target % m
                    for tup in itertools.product(range(m), repeat=len(coeffs)))
                self.assertEqual(
                    _exists_residue(list(coeffs), list(lin), set(q_targets),
                                    lin_target, m), naive)


class TestBenchmarkRoundtrip(unittest.TestCase):
    def test_build_and_verify_result_and_tamper(self):
        result = build_result(FOUR_TABLE, {"type": "test"})
        self.assertGreaterEqual(verify_result(result), 2)
        bad = copy.deepcopy(result)
        bad["finite"]["certificate"]["params"]["residue"] = 0
        with self.assertRaises(ValueError):
            verify_result(bad)

    def test_replay_must_match_recomputation(self):
        result = build_result(FOUR_TABLE, {"type": "test"})
        self.assertEqual(verify_result(result), 4)
        # 无证书却标 verified（伪造汇总）必须拒绝
        bad = copy.deepcopy(result)
        bad["descent"]["certificate"] = None
        with self.assertRaises(ValueError):
            verify_result(bad)
        # 篡改 replay 细节/结论必须拒绝
        bad = copy.deepcopy(result)
        bad["replay"]["finite"]["detail"]["statement"] = "伪造"
        with self.assertRaises(ValueError):
            verify_result(bad)
        bad = copy.deepcopy(result)
        bad["replay"]["v_descent"]["conclusion"] = "finite_modulus_gap"
        with self.assertRaises(ValueError):
            verify_result(bad)
        # 旧档兼容：删 v_descent 节与键的旧式结果仍可重放（3 张）
        old = copy.deepcopy(result)
        del old["v_descent"]
        del old["replay"]["v_descent"]
        self.assertEqual(verify_result(old), 3)
        # 旧式结果单边伪造 v_descent replay 必须拒绝
        old_bad = copy.deepcopy(old)
        old_bad["replay"]["v_descent"] = {
            "status": "verified", "conclusion": "v_descent_gap", "detail": {}}
        with self.assertRaises(ValueError):
            verify_result(old_bad)

    def test_build_old_table_rejects_nonzero_base_constant(self):
        import json
        import tempfile
        from unittest import mock
        from descent.qlift_check import _norm_problem, _parse_problem
        parsed = _parse_problem(_norm_problem(FOUR_TABLE["problem"]))
        wits = parsed["witnesses_int"]

        def archive_with_base_const(const):
            base_f = [{wits[0]: "1"}, {wits[1]: "1"},
                      {wits[2]: "1"}, {wits[3]: "1"}]
            if const:
                base_f[0][""] = "1"
            branch = {"certificate": {
                "k": 2, "r": 1,
                "F": [{wits[0]: "1", wits[1]: "1"}, {wits[0]: "1", wits[1]: "-1"},
                      {wits[2]: "1", wits[3]: "1"}, {wits[2]: "1", wits[3]: "-1"}],
                "base": {"k": 2, "F": base_f}}}
            data = {"problems": [{"case_id": "main-10",
                                  "problem": FOUR_TABLE["problem"],
                                  "guarded_branches": [branch]}]}
            handle = tempfile.NamedTemporaryFile(
                "w", suffix=".json", delete=False)
            handle.write(json.dumps(data))
            handle.close()
            return handle.name

        with mock.patch("benchmarks.guarded_lifts.verify_archive",
                        return_value=0):
            with self.assertRaises(ValueError):
                build_old_table(archive_with_base_const(True))
            table = build_old_table(archive_with_base_const(False))
        self.assertEqual(table["steps"][0]["c"], [0, 0, 0, 0])


class TestOldTable(unittest.TestCase):
    def test_old_table_descent_and_exact_predecessors(self):
        table = build_old_table("results/invariants/guarded_lifts.json")
        cert, diag = search_descent(table)
        self.assertEqual(diag["status"], "found", diag)
        res = verify(table, cert)
        self.assertEqual(res["status"], "verified", res)
        prm = res["detail"]
        self.assertEqual((prm["alpha"], prm["base_factor"]), (1, 4))
        vcert, vdiag = search_v_descent(table)
        self.assertEqual(vdiag["status"], "found", vdiag)
        vres = verify(table, vcert)
        self.assertEqual(vres["status"], "verified", vres)
        self.assertEqual(vres["detail"]["required_t_min"], 2)
        self.assertEqual(vres["detail"]["odd_lcm"], 1)
        # 独立精确枚举：族中样本（含 449 所在的子列）的全部非负前驱
        # 表示均不满足任何活动步的必要条件 2u.w=delta。
        parsed = parse_table(table)
        steps = parsed["steps"]
        for tau in (2, 3):
            for j in (0, 1):
                M = 1 + 4 ** tau * (8 * j + 7)
                hits = 0
                for st in steps:
                    K, r = st["K"], st["r"]
                    if (M - r) % K:
                        continue
                    n0 = (M - r) // K
                    for w0 in _reps4(n0):
                        for w in set(itertools.permutations(w0)):
                            if 2 * sum(ui * wi for ui, wi in zip(st["u"], w)) == st["delta"]:
                                hits += 1
                self.assertEqual(hits, 0, "M=%d 出现前驱命中" % M)


class TestMutations(unittest.TestCase):
    def setUp(self):
        self.cert, _ = search_descent(FOUR_TABLE)

    def _mutated(self, fn):
        cert = copy.deepcopy(self.cert)
        fn(cert)
        return verify(FOUR_TABLE, cert)

    def test_alpha_tamper_rejected(self):
        res = self._mutated(lambda c: c["params"].__setitem__("alpha", 2))
        self.assertEqual(res["status"], "unknown")

    def test_tmin_tamper_rejected(self):
        res = self._mutated(lambda c: c["params"].__setitem__("t_min", 0))
        self.assertEqual(res["status"], "unknown")

    def test_exponent_tamper_rejected(self):
        def f(c):
            for chk in c["params"]["step_checks"]:
                if chk["mode"] == "descent_zero_delta":
                    chk["exponent"] = 1
        self.assertEqual(self._mutated(f)["status"], "unknown")

    def test_c_tamper_with_recomputed_hash_rejected(self):
        cert = copy.deepcopy(self.cert)
        cert["table"]["steps"][3]["c"] = [-1, -1, 0, 0]
        cert["table_sha256"] = canonical_sha256(cert["table"])
        # 以被篡改的表本身待验：隔离数学拒绝（而非哈希不一致）
        self.assertEqual(verify(cert["table"], cert)["status"], "unknown")

    def test_A_tamper_breaks_scaling(self):
        bad = copy.deepcopy(FOUR_TABLE)
        bad["steps"][3]["A"][0][0] = 3
        with self.assertRaises(Exception):
            parse_table(bad)
        _c, diag = search_descent(bad)
        self.assertEqual(diag["status"], "unsupported_table")

    def test_noncanonical_r_rejected(self):
        bad = _table(FOUR_GOAL, [_step(4, 4, I4X2, [0, 0, 0, 0])])
        _c, diag = search_descent(bad)
        self.assertEqual(diag["status"], "unsupported_table")
        bad2 = _table(FOUR_GOAL, [_step(4, -1, I4X2, [0, 0, 0, 0])])
        _c, diag = search_descent(bad2)
        self.assertEqual(diag["status"], "unsupported_table")

    def test_unsupported_goals_rejected(self):
        for goal in ("exists a: exists b: a*b=n",
                     "exists a: exists b: a^2+b^2+2*a*b=n",
                     "exists a: exists b: a^2-b^2=n"):
            with self.subTest(goal=goal):
                bad = _table(goal, [_step(4, 1, [[2, 0], [0, 2]], [-1, 0])])
                _c, diag = search_descent(bad)
                self.assertEqual(diag["status"], "unsupported_table")
        bad = _table(FOUR_GOAL, FOUR_TABLE["steps"])
        bad["problem"]["given"] = ["n>=0"]
        _c, diag = search_descent(bad)
        self.assertEqual(diag["status"], "unsupported_table")


class TestBoundaries(unittest.TestCase):
    def test_odd_prime_descent_lemma_unavailable(self):
        # p=3 时小模下降引理在本搜索界内不成立：只报 UNKNOWN
        cert, diag = search_descent(FOUR_TABLE, primes=(3,))
        self.assertIsNone(cert)
        self.assertEqual(diag["status"], "unknown")

    def test_pair_difference_solutions_not_v_counterexample(self):
        # 澄清（非反例）：w=(x,x,3,1) 只说明 w 侧配对条件 a=b 在单步
        # 的约化前驱类有解，不保证目标落在 v 族 M-1=4^T*奇数 类。
        # K=8,r=1 的配对差步（A 首行 (2,-2,0,0)，c=e1）对这些 w
        # 确会产生 M=8n+1，但 v2(M-1)=5 为奇数，不在 4^T*奇数 类内；
        # K=4,r=2 步的产生目标 M=4n+2 在 v 族（只活动 r=1）中不活动。
        def v2(n):
            v = 0
            while n % 2 == 0:
                n //= 2
                v += 1
            return v
        for x in (1, 3, 5, 7, 11, 19):
            n = 2 * x * x + 10
            M = 8 * n + 1
            self.assertEqual(v2(M - 1) % 2, 1)
        # 整表（含 r=2 配对步与 K=8 r=1 配对步）仍有 v 证书
        A8b = [[2, -2, 0, 0], [2, 2, 0, 0], [0, 0, 2, 2], [0, 0, 2, -2]]
        table = _table(FOUR_GOAL, [
            _step(4, 0, I4X2, [0, 0, 0, 0]),
            _step(4, 2, I4X2, [1, -1, 0, 0]),
            _step(8, 1, A8b, [1, 0, 0, 0]),
        ])
        cert, diag = search_v_descent(table)
        self.assertEqual(diag["status"], "found", diag)
        self.assertEqual(verify(table, cert)["status"], "verified")

    def test_artificial_k8_extension_descent_unknown_but_finite_found(self):
        # 人工 K=8 扩展小表（手工添加，非搜索得到的扩展；与旧表
        # ——由已核验搜索归档转换——严格区分）：给子表添加配对差/混合步。
        # B=lcm(K) 变为 8 后有界下降搜索找不到证书（UNKNOWN），
        # 但有限模搜索仍在 L=256 检出缺口——说明下降判据不完备，
        # 且 UNKNOWN 绝不表示无障碍。
        A8 = [[2, 2, 0, 0], [2, -2, 0, 0], [0, 0, 2, 2], [0, 0, 2, -2]]
        A8b = [[2, -2, 0, 0], [2, 2, 0, 0], [0, 0, 2, 2], [0, 0, 2, -2]]
        extra = [
            _step(8, 1, A8b, [1, 0, 0, 0]),
            _step(8, 3, A8, [-1, -1, -1, 0]),
            _step(8, 5, A8, [2, 1, 0, 0]),
            _step(8, 7, A8, [2, 1, 1, 1]),
        ]
        tab = copy.deepcopy(FOUR_TABLE)
        tab["steps"] = tab["steps"] + extra
        cert, diag = search_descent(tab)
        self.assertIsNone(cert)
        self.assertEqual(diag["status"], "unknown")
        fcert, fdiag = search_finite(tab)
        self.assertEqual(fdiag["status"], "found", fdiag)
        self.assertEqual(fcert["params"]["modulus"], 256)
        self.assertEqual(fdiag["unreachable_at_found"], [113, 241])
        self.assertEqual(verify(tab, fcert)["status"], "verified")

    def test_step_count_resource_cap_boundary(self):
        # 整表步数资源上限 2048（集成副本由 1024 提高）：恰达上限可解析，
        # 超限拒绝；放宽上限不弱化逐项校验——上限内任一步破坏
        # A^T D A = K D 仍被拒绝。
        step = _step(2, 0, A2, [0, 0, 0, 0])
        at_cap = _table(FOUR_GOAL, [copy.deepcopy(step) for _ in range(2048)])
        parsed = parse_table(at_cap)
        self.assertEqual(len(parsed["steps"]), 2048)
        over_cap = _table(FOUR_GOAL, [copy.deepcopy(step) for _ in range(2049)])
        with self.assertRaises(ValueError):
            parse_table(over_cap)
        bad_last = copy.deepcopy(at_cap)
        bad_last["steps"][-1]["A"][0][0] += 1
        with self.assertRaises(ValueError):
            parse_table(bad_last)

    def test_pure_step_only_finite_gap(self):
        table = _table(FOUR_GOAL, [_step(4, 0, I4X2, [0, 0, 0, 0])])
        cert, diag = search_finite(table)
        self.assertEqual(diag["status"], "found", diag)
        self.assertEqual(cert["params"]["modulus"], 4)
        self.assertEqual(verify(table, cert)["status"], "verified")


if __name__ == "__main__":
    unittest.main()
