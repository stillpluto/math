"""阶段 18: lemma_match 跨题迁移 (交叉项图/系数锚点) 回归。

主案例对旧 lemma_squares._multi_transfer 构造性失败: 目标中有效平方的
一个根对角项被等式通道隐藏、一个交叉项被另一平方抵消 (遮蔽), 可见负
交叉只剩一项, 旧 _multi_worthwhile 直接放弃; 新迁移用等式/倍式/中点/
因子证据与局部比例一致性仍能找到。源库由真实 (经 verify 的) 源证书
训练, 并有删库 (空库) 与错签名对照。
"""
import itertools
import json
import time
import unittest
from copy import deepcopy
from fractions import Fraction
from pathlib import Path

from descent import lemma_squares
from descent.lemma_bank import LemmaBank, _canon_coeffs, ray, signature
from descent.lemma_match import transfer
from descent.proofcheck import InvalidProof, replay, verify
from descent.statement import mul_unchecked, parse_problem, show


def _sq(body):
    return mul_unchecked(body, body)


def _add(*polys):
    out = {}
    for p in polys:
        for k, v in p.items():
            out[k] = out.get(k, Fraction(0)) + v
    return {k: v for k, v in out.items() if v}


def _train(bodies):
    """用真实源证书训练库: 两件平方的 sos 证书经 verify 后入库。

    直接 sos 顶层含两件不同签名生成元, LemmaBank._extract 正从此类
    已核验子结构提签名 (非整题包装: 每件签名是真子结构)。
    """
    node = {"rule": "sos", "multiplier": None,
            "squares": [{"weight": "1",
                         "poly": {k: str(v) for k, v in sorted(b.items())}}
                        for b in bodies]}
    goal = show(_add(*[_sq(b) for b in bodies])) + ">=0"
    cert = {"goal": goal, "given": [], "domain": "real", "proof": node}
    verify(goal, cert, "", "real")  # 真实源证书: 独立重放通过才入库
    bank = LemmaBank()
    bank.learn(goal, "", "real", cert)
    return bank


def _deadline(seconds=10):
    return time.monotonic() + seconds


class LemmaMatchMixin:
    def assert_candidates_ok(self, results, sources, domains):
        for poly, node in results:
            self.assertTrue(poly)
            self.assertEqual(node["rule"], "sos")
            self.assertIsNone(node["multiplier"])
            replay(node, poly, domains, [], ">=")
            # 只实例化实际在库的签名 (规范型须与库中键逐字一致)。
            self.assertIn(signature(node), sources)


class MaskedHiddenRootTests(LemmaMatchMixin, unittest.TestCase):
    def setUp(self):
        self.bank = _train([
            {"a": Fraction(1), "b": Fraction(2), "c": Fraction(-1)},
            {"d": Fraction(1), "e": Fraction(-1)},
        ])
        # 期望迁移的平方: 根 bb 的对角 bbbb 只在等式 G 中 (目标里被消),
        # 交叉 ac 被附加平方 (a+c)^2 抵消为 0 (遮蔽)。
        self.desired = _sq({"a": Fraction(1), "bb": Fraction(2),
                            "c": Fraction(-1)})
        extra = _sq({"a": Fraction(1), "c": Fraction(1)})
        self.given = {"bbbb": Fraction(1), "aa": Fraction(-1),
                      "cc": Fraction(-1)}
        self.target = _add(self.desired, extra,
                           {k: -4 * v for k, v in self.given.items()})
        self.assertEqual(self.target, {"aa": Fraction(6), "cc": Fraction(6),
                                       "abb": Fraction(4), "bbc": Fraction(-4)})
        self.sources = self.bank.lookup(self.target)
        self.domains = {v: "real" for v in "abc"}
        self.assertTrue(any(k[0] == "sos3" for k in self.sources))

    def test_old_multi_transfer_fails_new_succeeds(self):
        # 旧法瓶颈在目标本身可判定: 根 {a,bb,c} 的可见负交叉仅 bbc 一项。
        self.assertFalse(lemma_squares._multi_worthwhile(
            self.target, ["a", "bb", "c"]))
        patterns = [k[1] for k in self.sources if k[0] == "sos3"]
        for outer in (["aa", "bbbb", "cc"], ["aa", "cc"]):
            old = list(lemma_squares.transfer(
                self.target, outer, ["abb", "bbc"], [],
                deadline=_deadline(), patterns=patterns))
            self.assertNotIn(ray(self.desired), [ray(p) for p, _ in old])
        # 新法经等式通道 (givens) 找到隐藏根 bb 与被遮蔽交叉 ac。
        results = list(transfer(self.target, self.domains, [self.given], [],
                                self.sources, deadline=_deadline()))
        self.assertIn(ray(self.desired), [ray(p) for p, _ in results])
        self.assert_candidates_ok(results, self.sources, self.domains)
        # 经等式倍式通道 (products, _support 第二返回值形状) 同样找到。
        products = [(self.given, {"rule": "eq_multiply", "given_index": 0,
                                   "factor": {"": "1"}})]
        via_products = list(transfer(self.target, self.domains, [], products,
                                     self.sources, deadline=_deadline()))
        self.assertIn(ray(self.desired), [ray(p) for p, _ in via_products])
        self.assert_candidates_ok(via_products, self.sources, self.domains)

    def test_end_to_end_full_certificate(self):
        # 真实链 (无手拼证书): 空库自主发现源题 -> verify 后 learn ->
        # 目标在新迁移下证出且两来源均为源记录 0 -> verify 独立重放;
        # 旧迁移 (lemma_match=False) 与删库均失败, 篡改系数被拒。
        from descent.lemma_search import search

        src_goal = ("u^2+4*v^2+w^2+4*u*v+x^2+2*x*y+y^2"
                    ">=2*u*w+4*v*w")
        found = search(parse_problem(src_goal), LemmaBank(),
                       deadline=_deadline(), mode="discover",
                       lemma_residual=True, lemma_batch=24)
        self.assertIsNotNone(found)
        src_node, src_evidence = found
        self.assertEqual(src_evidence["lemmas_proved"], 2)
        src_cert = {"goal": src_goal, "given": [], "domain": "real",
                    "proof": src_node}
        verify(src_goal, src_cert, "", "real")
        bank = LemmaBank()
        self.assertEqual(bank.learn(src_goal, "", "real", src_cert), 2)

        tgt_goal = "6*a^2+6*c^2+4*a*b^2>=4*b^2*c"
        tgt_given = "b^4=a^2+c^2"
        problem = parse_problem(tgt_goal, tgt_given)
        self.assertIsNone(search(problem, bank, deadline=_deadline(),
                                 mode="transfer", lemma_batch=24))
        self.assertIsNone(search(problem, LemmaBank(),
                                 deadline=_deadline(), mode="transfer",
                                 lemma_match=True, lemma_batch=24))
        found = search(problem, bank, deadline=_deadline(), mode="transfer",
                       lemma_match=True, lemma_batch=24)
        self.assertIsNotNone(found)
        node, evidence = found
        self.assertEqual(evidence["lemma_sources"], [0, 0])
        self.assertEqual(evidence["match_positions"], [0])
        cert = {"goal": tgt_goal, "given": problem.header()["given"],
                "domain": "real", "proof": node}
        verify(tgt_goal, cert, tgt_given, "real")
        bad = deepcopy(cert)
        combo = bad["proof"]
        while combo.get("rule") == "lemma":
            combo = combo["child"]
        self.assertEqual(combo["rule"], "lemma_combo")
        combo["ge_coeffs"][0] = str(Fraction(combo["ge_coeffs"][0]) + 1)
        with self.assertRaises(InvalidProof):
            verify(tgt_goal, bad, tgt_given, "real")

    def test_deleted_bank_control(self):
        # 删库对照: 空库快速返回, 不凭目标系数自行发现比例。
        self.assertEqual(LemmaBank().lookup(self.target), {})
        self.assertEqual(list(transfer(self.target, self.domains,
                                       [self.given], [], {},
                                       deadline=_deadline())), [])
        wrong = {("sos3", _canon_coeffs([1, 1, 1])): 0}
        results = list(transfer(self.target, self.domains, [self.given], [],
                                wrong, deadline=_deadline()))
        self.assertNotIn(ray(self.desired), [ray(p) for p, _ in results])
        self.assert_candidates_ok(results, wrong, self.domains)
        self.assertEqual(list(transfer(self.target, self.domains, [],
                                       [], {("wamgm", (Fraction(1, 2),) * 2): 0},
                                       deadline=_deadline())), [])


    def test_oversized_expansion_does_not_abort_other_matches(self):
        big = _canon_coeffs([1, 2, 2 ** 600])
        sources = {('sos3', big): 1, **self.sources}
        results = list(transfer(self.target, self.domains, [self.given], [],
                                sources, deadline=_deadline()))
        self.assertIn(ray(self.desired), [ray(p) for p, _ in results])
        self.assertNotIn(('sos3', big), [signature(n) for _, n in results])

    def test_int_tuple_pattern_key(self):
        # lookup 原生键的 pattern 元可为 int (与 Fraction 等值同哈希):
        # 规范化后仍须命中期望平方且签名可查回来源字典。
        desired = _sq({"a": Fraction(1), "bb": Fraction(1), "c": Fraction(-1)})
        extra = _sq({"a": Fraction(1), "c": Fraction(1)})
        target = _add(desired, extra, {k: -v for k, v in self.given.items()})
        canon = _canon_coeffs([1, 1, -1])
        mixed = tuple(int(v) if v.denominator == 1 else v for v in canon)
        sources = {("sos3", mixed): 0}
        results = list(transfer(target, self.domains, [self.given], [],
                                sources, deadline=_deadline()))
        self.assertIn(ray(desired), [ray(p) for p, _ in results])
        self.assert_candidates_ok(results, sources, self.domains)


class GrownBankTimingTests(LemmaMatchMixin, unittest.TestCase):
    def test_grown_bank_outputs_within_real_011s(self):
        # 增长库: 39 个 sos3 + 39 个 sos4 签名 (源证书逐个 verify 后并入同库)。
        records = []
        for k in range(2, 41):
            for body in ({"a": Fraction(1), "b": Fraction(k),
                          "c": Fraction(-1)},
                         {"a": Fraction(1), "b": Fraction(k),
                          "c": Fraction(-1), "d": Fraction(2)}):
                bank = _train([body, {"d": Fraction(1), "e": Fraction(-1)}])
                records.append(bank.records()[0])
        bank = LemmaBank(records)
        desired = _sq({"a": Fraction(1), "bb": Fraction(2),
                       "c": Fraction(-1)})
        extra = _sq({"a": Fraction(1), "c": Fraction(1)})
        given = {"bbbb": Fraction(1), "aa": Fraction(-1), "cc": Fraction(-1)}
        target = _add(desired, extra, {k: -4 * v for k, v in given.items()})
        sources = bank.lookup(target)
        self.assertGreaterEqual(
            sum(1 for kk in sources if kk[0] in ("sos3", "sos4")), 78)
        domains = {v: "real" for v in "abc"}
        start = time.monotonic()
        results = list(transfer(target, domains, [given], [], sources,
                                deadline=start + 0.11))
        elapsed = time.monotonic() - start
        # 真实 0.11s 期限内须有产出 (容忍调度 overshoot); 78 个同构诱饵
        # 签名下期望模式的种子排序不保证在前 32 内, 故放大 limit 复验
        # 增长库下的正确迁移 (每模式第一遍最佳一条覆盖全部模式)。
        self.assertLess(elapsed, 0.30)
        self.assertTrue(results)
        self.assert_candidates_ok(results, sources, domains)
        full = list(transfer(target, domains, [given], [], sources,
                             deadline=_deadline(), limit=200))
        self.assertIn(ray(desired), [ray(p) for p, _ in full])
        self.assert_candidates_ok(full, sources, domains)


class RealGrownBankTests(LemmaMatchMixin, unittest.TestCase):
    def test_real_grown_bank_d05_d08_within_011s(self):
        # 真实增长库 (phase18_benchmark.build_grown_bank, 经核验学习)
        # 与阶段17 D05/D08: lookup 后 deadline=0.11s 须有非空产出。
        import phase18_benchmark as b18

        from descent.lemma_search import _support
        from descent.proofengine import _initial_domains

        bank = b18.build_grown_bank()
        cases = {c["id"]: c for c in json.loads(
            (Path(__file__).parent / "phase17_hard.json").read_text())}
        for cid in ("D05", "D08"):
            case = cases[cid]
            problem = parse_problem(case["goal"], case["given"],
                                    case["domain"])
            poly = problem.goal.fact.p
            domains = _initial_domains(problem)
            givens = [s.fact.p for s in problem.given if s.fact.op == "="]
            _support_set, products = _support(poly, givens)
            sources = bank.lookup(poly)
            self.assertGreaterEqual(
                sum(1 for kk in sources
                    if kk[0].startswith("sos") and kk[0] != "sos"), 40)
            start = time.monotonic()
            results = list(transfer(poly, domains, givens, products,
                                    sources, deadline=start + 0.11))
            # deadline 本身为 0.11s, 只容忍调度 overshoot。
            self.assertLess(time.monotonic() - start, 0.16)
            self.assertTrue(results)
            self.assert_candidates_ok(results, sources, domains)


class ManyRootsTests(LemmaMatchMixin, unittest.TestCase):
    def _run_case(self, src_body, companion, tgt_body):
        bank = _train([src_body, companion])
        letters = "abcdefghijkl"
        target = _sq(tgt_body)
        # 诱饵: 全部根对角与交叉项都填正系数 (交叉图稠密, 全排列枚举爆炸),
        # 期望平方的大交叉项压过诱饵成为唯一符号/比例一致赋值。
        for x, y in itertools.combinations(letters, 2):
            t = ''.join(sorted(x + y))
            target[t] = target.get(t, Fraction(0)) + 1
        for x in letters:
            target[x + x] = target.get(x + x, Fraction(0)) + 9
        target = {k: v for k, v in target.items() if v}
        sources = bank.lookup(target)
        domains = {v: "real" for v in letters}
        start = time.monotonic()
        results = list(transfer(target, domains, [], [], sources,
                                deadline=_deadline(10)))
        self.assertLess(time.monotonic() - start, 10)
        self.assertLessEqual(len(results), 32)
        self.assertIn(ray(_sq(tgt_body)), [ray(p) for p, _ in results])
        self.assert_candidates_ok(results, sources, domains)
        return results

    def test_many_roots_size4(self):
        self._run_case(
            {"p": Fraction(1), "q": Fraction(2), "r": Fraction(-1),
             "s": Fraction(3)},
            {"t": Fraction(1), "u": Fraction(-2)},
            {"a": Fraction(3), "b": Fraction(6), "c": Fraction(-3),
             "d": Fraction(9)},
        )

    def test_many_roots_size6(self):
        self._run_case(
            {"p": Fraction(1), "q": Fraction(2), "r": Fraction(-1),
             "s": Fraction(3), "t": Fraction(1), "u": Fraction(-2)},
            {"v": Fraction(1), "w": Fraction(-1)},
            {"a": Fraction(2), "b": Fraction(4), "c": Fraction(-2),
             "d": Fraction(6), "e": Fraction(2), "f": Fraction(-4)},
        )


class BudgetTests(LemmaMatchMixin, unittest.TestCase):
    def test_deadline_limit_empty_determinism(self):
        bank = _train([
            {"a": Fraction(1), "b": Fraction(2), "c": Fraction(-1)},
            {"d": Fraction(1), "e": Fraction(-1)},
        ])
        target = {"aa": Fraction(6), "cc": Fraction(6),
                  "abb": Fraction(4), "bbc": Fraction(-4)}
        sources = bank.lookup(target)
        domains = {v: "real" for v in "abc"}
        expired = time.monotonic() - 1
        self.assertEqual(list(transfer(target, domains, [], [], sources,
                                       deadline=expired)), [])
        self.assertEqual(list(transfer(target, domains, [], [], sources,
                                       deadline=_deadline(), limit=0)), [])
        limited = list(transfer(target, domains, [], [], sources,
                                deadline=_deadline(), limit=3))
        self.assertLessEqual(len(limited), 3)
        full = list(transfer(target, domains, [], [], sources,
                             deadline=_deadline()))
        again = list(transfer(target, domains, [], [], sources,
                              deadline=_deadline()))
        self.assertEqual(full, again)
        keys = [tuple(sorted(p.items())) for p, _ in full]
        self.assertEqual(len(keys), len(set(keys)))
        self.assert_candidates_ok(full, sources, domains)


if __name__ == "__main__":
    unittest.main()
