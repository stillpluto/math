"""第18阶段: lemma_reduce 等式消去残差 vs 旧 search 与直接残差对照。

增益例 1 (非线性等式 + 等式倍式): 干净目标为 EX2 型四次 SOS
``(2yy-3zz+yz)^2 + (xx+3xz)^2``, 噪音 ``5*yz*(zz-xx)`` 污染后
旧 search 与 lemma_residual 直接反推都失败; lemma_reduce 用
``_support`` 的 products 把噪音精确消去、恢复干净交叉项后, 残差
通道生成的平方经 ``_combine`` 组合可整证书重放。去掉 products
(只剩 givens 本身) 时失败, 证明倍式列实际被用。

增益例 2 (非线性交换等式): EX3 型共享锚根 SOS 被 ``5*(ac-bd)``
污染交叉项; 同样旧搜索与直接残差失败、降噪剩余式成功。

每例均断言: 候选逐条无条件重放、签名可提取、非整体目标;
组合后整证书 verify 通过且至少两件引理正贡献、签名可入 LemmaBank。
"""
import json
import time
import unittest
from fractions import Fraction
from pathlib import Path

from descent import lemma_reduce, lemma_residual
from descent.lemma_bank import LemmaBank, ray, signature
from descent.lemma_reduce import discover
from descent.lemma_search import _combine, _extra_products, _support, search
from descent.proofcheck import replay, verify
from descent.proofengine import _initial_domains
from descent.statement import mul_unchecked, parse_problem, show


def _sq(body):
    body = {k: Fraction(v) for k, v in body.items() if v}
    return mul_unchecked(body, body)


def _add(*polys):
    out = {}
    for p in polys:
        for k, v in p.items():
            out[k] = out.get(k, Fraction(0)) + v
    return {k: v for k, v in out.items() if v}


def _scale(poly, c):
    return {k: v * c for k, v in poly.items() if v * c}


def _mono(s):
    return {s: Fraction(1)}


def _deadline(seconds=4):
    return time.monotonic() + seconds


# 例 1: EX2 型干净四次 SOS + 5*yz*(z^2-x^2) 噪音 (非线性等式, 倍式消噪)
EX2_CLEAN = _add(_sq({"yy": 2, "zz": -3, "yz": 1}), _sq({"xx": 1, "xz": 3}))
EX2_E = {"zz": Fraction(1), "xx": Fraction(-1)}
EX2_NOISE = _scale(mul_unchecked(_mono("yz"), EX2_E), 5)
EX2_GIVEN = "z^2=x^2"
EX2_POLY = _add(EX2_CLEAN, EX2_NOISE)

# 例 2: EX3 型共享锚根 SOS + 5*(ac-bd) 交叉污染 (非线性等式)
EX3_CLEAN = _add(_sq({"a": 1, "b": 2}), _sq({"a": 1, "b": 3, "c": 4}))
EX3_POLY = _add(EX3_CLEAN, _scale({"ac": Fraction(1), "bd": Fraction(-1)}, 5))
EX3_GIVEN = "a*c=b*d"


def _problem(poly, given):
    return parse_problem(show(poly) + ">=0", given, "real")


def _ctx(poly, given):
    problem = _problem(poly, given)
    domains = _initial_domains(problem)
    givens = [s.fact.p for s in problem.given if s.fact.op == "="]
    _support_set, products = _support(poly, givens)
    return problem, domains, givens, products


def _combine_cands(poly, domains, givens, products, cands):
    return _combine(poly, domains, givens, products,
                    [(p, proof, None) for p, proof in cands], _deadline())


def _positive(node):
    proofs = []
    cur = node
    while cur.get("rule") == "lemma":
        if cur.get("lemma_op") == ">=":
            proofs.append(cur["lemma_proof"])
        cur = cur["child"]
    assert cur.get("rule") == "lemma_combo"
    return [p for p, c in zip(proofs, cur["ge_coeffs"]) if Fraction(c) > 0]


def _cert(problem, node):
    return {"goal": problem.goal.source,
            "given": problem.header()["given"],
            "domain": problem.domain, "proof": node}


class GainTests(unittest.TestCase):
    def assert_gain(self, poly, given):
        problem, domains, givens, products = _ctx(poly, given)
        self.assertTrue(givens)
        # 旧冷发现失败、直接残差候选组合亦失败 (排除既有能力冒充增益)。
        self.assertIsNone(search(problem, LemmaBank(), mode="discover",
                                 deadline=_deadline(2)))
        direct = list(lemma_residual.discover(poly, domains, givens,
                                               deadline=_deadline(), limit=48))
        self.assertIsNone(_combine_cands(poly, domains, givens, products, direct),
                          "直接残差不应组合成功 (否则本例无增益)")
        cands = list(discover(poly, domains, givens, products,
                              deadline=_deadline(), limit=48))
        self.assertTrue(cands)
        found = _combine_cands(poly, domains, givens, products, cands)
        self.assertIsNotNone(found, "降噪残差候选应可由 _combine 组合")
        node, _refs = found
        verify(problem.goal.source, _cert(problem, node), given, "real")
        positive = _positive(node)
        self.assertGreaterEqual(len(positive), 2, "须至少两件引理贡献")
        bank = LemmaBank()
        learned = bank.learn(goal=problem.goal.source, given=given,
                             domain="real", certificate=_cert(problem, node))
        self.assertGreaterEqual(learned, 2)
        return problem, domains, givens, products, cands, node

    def test_gain_nonlinear_eq_product_noise_deg4(self):
        _p, _d, _g, products, _c, _n = self.assert_gain(EX2_POLY, EX2_GIVEN)
        # 倍式列实际出现: _support 给出 yz*(zz-xx) 的 eq_multiply 乘积。
        self.assertIn(mul_unchecked(_mono("yz"), EX2_E),
                      [p for p, _proof in products])

    def test_gain_nonlinear_cross_eq_shared_anchor(self):
        self.assert_gain(EX3_POLY, EX3_GIVEN)

    def test_products_are_essential_for_deg4_gain(self):
        _problem_obj, domains, givens, products = _ctx(EX2_POLY, EX2_GIVEN)
        # 只给 givens 本身 (无 products): 残差消去够不到倍式噪音, 失败。
        no_prod = list(discover(EX2_POLY, domains, givens, [],
                                deadline=_deadline(), limit=48))
        self.assertIsNone(_combine_cands(EX2_POLY, domains, givens, products,
                                         no_prod))
        # 给 products: 成功 (且组合节点引用等式倍式是 _combine 的等式列职责,
        # 此处只 assert 候选组合成功并整证重放)。
        with_prod = list(discover(EX2_POLY, domains, givens, products,
                                  deadline=_deadline(), limit=48))
        self.assertTrue(with_prod)
        found = _combine_cands(EX2_POLY, domains, givens, products, with_prod)
        self.assertIsNotNone(found)

    def test_duplicate_ratio_cancel_is_first_and_fast(self):
        # lead 增补倍式的形态: 两项同比例 (aad/bcc 均为噪音系数 4)
        # 的等式倍式应被重复比例直消优先命中, 流首项即干净剩余式,
        # 且短预算内候选可组合 (真实预算约 0.1s 量级)。
        clean = _add(_sq({"a": 1, "b": 1, "c": 1}), _sq({"b": 1, "c": 1, "d": 1}))
        poly = _add(clean, _scale({"aad": Fraction(1), "bcc": Fraction(-1)}, 4))
        problem, domains, givens, products = _ctx(poly, "a^2*d=b*c^2")
        eqs = lemma_reduce._eqs(givens, products)
        stream = lemma_reduce._residual_stream(poly, eqs, _deadline(2))
        self.assertEqual(next(stream), clean)
        start = time.monotonic()
        cands = list(discover(poly, domains, givens, products,
                              deadline=start + 0.5, limit=48))
        self.assertLess(time.monotonic() - start, 0.5)
        self.assertTrue(cands)
        self.assertIsNotNone(_combine_cands(poly, domains, givens, products, cands))
        verify(problem.goal.source,
               _cert(problem, _combine_cands(poly, domains, givens, products,
                                             cands)[0]),
               "a^2*d=b*c^2", "real")

    def test_stream_recovers_clean_residual(self):
        # 机制证据: 剩余式流中存在精确干净剩余式 EX2_CLEAN
        # (poly - 5*yz*(zz-xx) 直消一步即得), 且在短预算内可达。
        _p, domains, givens, products = _ctx(EX2_POLY, EX2_GIVEN)
        eqs = lemma_reduce._eqs(givens, products)
        residuals = list(lemma_reduce._residual_stream(
            EX2_POLY, eqs, _deadline(3)))
        self.assertIn(EX2_CLEAN, residuals)
        # 重复比例优先: 流首项应是某等式 >=2 项同比例直消的结果;
        # 本例无重复比例时流首项来自大系数单项直消, 仍非空流。
        self.assertTrue(residuals)


class FollowupHTests(unittest.TestCase):
    def test_h03_h09_local_recipes_combine(self):
        # 阶段18后续 H 题回归: 全部正对角根连通分量局部配方恢复被
        # 掩盖的平方; discover 候选 (限时内) 经 _combine 可组合且
        # 整证书可 replay。不读期望结论, 只验组合与重放。
        cases = json.loads(Path(__file__).with_name(
            "phase18_followup.json").read_text())
        for cid in ("H03", "H09"):
            item = next(c for c in cases if c["id"] == cid)
            problem = parse_problem(item["goal"], item["given"],
                                    item["domain"])
            poly = problem.goal.fact.p
            domains = _initial_domains(problem)
            givens = [s.fact.p for s in problem.given if s.fact.op == "="]
            _s, products = _support(poly, givens)
            products = products + list(_extra_products(poly, givens, products))
            cands = list(discover(poly, domains, givens, products,
                                  deadline=_deadline(2)))
            self.assertTrue(cands, cid)
            for p, proof in cands:
                replay(proof, p, domains, [], ">=")
                self.assertNotEqual(ray(p), ray(poly))
            found = _combine(poly, domains, givens, products,
                             [(p, pr, None) for p, pr in cands], _deadline(2))
            self.assertIsNotNone(found, cid)
            cert = _cert(problem, found[0])
            verify(item["goal"], cert, item["given"], item["domain"])


class SoundnessTests(unittest.TestCase):
    def _all(self):
        out = []
        for poly, given in ((EX2_POLY, EX2_GIVEN), (EX3_POLY, EX3_GIVEN)):
            _p, domains, givens, products = _ctx(poly, given)
            cands = list(discover(poly, domains, givens, products,
                                  deadline=_deadline(), limit=48))
            out.append((poly, domains, cands))
        return out

    def test_every_candidate_replays_extractable_not_goal(self):
        for poly, domains, cands in self._all():
            self.assertTrue(cands)
            seen = set()
            for p, proof in cands:
                self.assertTrue(p)
                self.assertTrue(all(isinstance(c, Fraction) and c
                                    for c in p.values()))
                self.assertNotEqual(ray(p), ray(poly),
                                    "候选不得是整体目标 (防注入完整证明)")
                self.assertNotIn(ray(p), seen)
                seen.add(ray(p))
                self.assertIsNotNone(signature(proof),
                                     "签名须能被既有库提取")
                replay(proof, p, domains, [], ">=")

    def test_limit_and_determinism(self):
        _p, domains, givens, products = _ctx(EX2_POLY, EX2_GIVEN)
        limited = list(discover(EX2_POLY, domains, givens, products,
                                deadline=_deadline(), limit=3))
        self.assertEqual(len(limited), 3)
        full1 = list(discover(EX2_POLY, domains, givens, products,
                              deadline=_deadline()))
        full2 = list(discover(EX2_POLY, domains, givens, products,
                              deadline=_deadline()))
        self.assertEqual(full1, full2)
        self.assertLessEqual(len(full1), 48)


class InterfaceTests(unittest.TestCase):
    def test_no_givens_fast_return(self):
        _p, domains, _givens, products = _ctx(EX2_POLY, EX2_GIVEN)
        start = time.monotonic()
        self.assertEqual(list(discover(EX2_POLY, domains, [], products,
                                       deadline=_deadline(30))), [])
        self.assertLess(time.monotonic() - start, 1.0,
                        "无 givens 应快速返回, 不做残差搜索")

    def test_deadline_limit_zero_trivial(self):
        _p, domains, givens, products = _ctx(EX2_POLY, EX2_GIVEN)
        self.assertEqual(list(discover(EX2_POLY, domains, givens, products,
                                       deadline=time.monotonic() - 1)), [])
        self.assertEqual(list(discover(EX2_POLY, domains, givens, products,
                                       deadline=_deadline(), limit=0)), [])
        self.assertEqual(list(discover({}, domains, givens, products,
                                       deadline=_deadline())), [])
        self.assertEqual(list(discover({"aa": Fraction(1)}, domains, [],
                                       products, deadline=_deadline())), [])

    def test_empty_products_still_uses_givens(self):
        # 例 2 只需 givens 本身消噪: 无 products 时仍应能生成可重放候选
        # 并组合成功 (接口对 products 为空不特判拒绝)。
        problem, domains, givens, products = _ctx(EX3_POLY, EX3_GIVEN)
        cands = list(discover(EX3_POLY, domains, givens, [],
                              deadline=_deadline(), limit=48))
        self.assertTrue(cands)
        for p, proof in cands:
            replay(proof, p, domains, [], ">=")


if __name__ == "__main__":
    unittest.main()
