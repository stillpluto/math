"""第17阶段: lemma_residual 残差反推 vs 旧 search(discover) 的对照测试。

例1 (正交叉多项平方): (a+b+c)^2+(b+c+d)^2 —— 交叉项全为正时旧
lemma_squares 多项平方有"至少两个可见负交叉"门控, 二项平方锥又
违反对角预算; Schur 通道逐行消元直接给出 b 主元行与 (a-d) 行。
例2 (四次隐藏根与单项式碰撞): (2yy-3zz+yz)^2+(xx+3xz)^2 —— 根 yz 的
对角 yyzz 同时是 yy*zz 交叉项, 锚根对角被污染为负, 须由伙伴对角
反推比例, 且旧门控只数到一个可见负交叉而跳过多项平方。
例3 (共享锚根): (a+2b)^2+(a+3b+4c)^2 —— 锚根 a 的预算被两个平方
分摊; Schur 通道先消 c 主元得第二平方的行, 再消 b 得 (a+2b) 行。
稠密正定例 (dim6 变量根、dim4 单项式根): Gram 对角与全交叉耦合,
每轮最大增益贪心不足以还原对角消元, 须独立 Schur 通道逐行配方。

每例均断言: 旧 search(mode='discover', 空库) 失败; 新候选经
原 _combine 组合后整证书 verify 通过; 至少两件引理正贡献;
签名可被 LemmaBank 提取。
"""
import time
import unittest
from fractions import Fraction

from descent.lemma_bank import LemmaBank, extracted_keys, ray, signature
from descent.lemma_residual import _score, discover
from descent.lemma_search import _combine, search
from descent.proofcheck import InvalidProof, replay, verify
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


EX1_P = _add(_sq({"a": 1, "b": 1, "c": 1}), _sq({"b": 1, "c": 1, "d": 1}))
EX2_GOAL = ("x^4 + 6*x^3*z + 9*x^2*z^2 + 4*y^4 + 4*y^3*z - 11*y^2*z^2 "
            "- 6*y*z^3 + 9*z^4>=0")
EX2_P = parse_problem(EX2_GOAL, "", "real").goal.fact.p
EX3_P = _add(_sq({"a": 1, "b": 2}), _sq({"a": 1, "b": 3, "c": 4}))


def _dense(roots, diags, off=1):
    """Gram 对角为 diags、非对角全为 off 的稠密正定二次型展开。"""
    poly = {}
    for r, d in zip(roots, diags):
        poly["".join(sorted(r + r))] = Fraction(d)
    for i in range(len(roots)):
        for j in range(i + 1, len(roots)):
            poly["".join(sorted(roots[i] + roots[j]))] = Fraction(2 * off)
    return poly


def _deadline(seconds=3):
    return time.monotonic() + seconds


def _problem(poly, given="", domain="real", goal=None):
    return parse_problem(goal or (show(poly) + ">=0"), given, domain)


def _candidates(problem, poly, given=""):
    domains = _initial_domains(problem)
    givens = [s.fact.p for s in problem.given if s.fact.op == "="]
    cands = list(discover(poly, domains, givens, deadline=_deadline()))
    return domains, givens, cands


def _combine_cands(poly, domains, givens, cands):
    return _combine(poly, domains, givens, [],
                    [(p, proof, None) for p, proof in cands], _deadline())


def _contributions(node):
    """返回 (正贡献引理证明列表, ge_coeffs) —— 须至少两件。"""
    proofs = []
    cur = node
    while cur.get("rule") == "lemma":
        if cur.get("lemma_op") == ">=":
            proofs.append(cur["lemma_proof"])
        cur = cur["child"]
    assert cur.get("rule") == "lemma_combo"
    positive = [p for p, c in zip(proofs, cur["ge_coeffs"]) if Fraction(c) > 0]
    return positive, cur["ge_coeffs"]


def _cert(problem, node):
    return {"goal": problem.goal.source,
            "given": problem.header()["given"],
            "domain": problem.domain, "proof": node}


class _GainMixin:
    def assert_gain(self, poly, goal=None, given="", domain="real"):
        """旧发现失败、新候选组合成功并整证书重放; 返回上下文。"""
        problem = _problem(poly, given=given, domain=domain, goal=goal)
        old = search(problem, LemmaBank(), mode="discover",
                     deadline=_deadline(2))
        self.assertIsNone(old, "旧 search(discover) 不应解出本例")
        domains, givens, cands = _candidates(problem, poly, given)
        self.assertTrue(cands)
        found = _combine_cands(poly, domains, givens, cands)
        self.assertIsNotNone(found, "新候选应可由 _combine 组合")
        node, _refs = found
        verify(problem.goal.source, _cert(problem, node), given, domain)
        positive, ge_coeffs = _contributions(node)
        self.assertGreaterEqual(len(positive), 2, "须至少两件引理贡献")
        self.assertTrue(all(Fraction(c) > 0 for c in ge_coeffs))
        bank = LemmaBank()
        learned = bank.learn(goal=problem.goal.source, given=given,
                             domain=domain, certificate=_cert(problem, node))
        self.assertGreaterEqual(learned, 2, "多件引理签名须可被库提取")
        self.assertEqual(len(extracted_keys(problem, node)), learned)
        return problem, domains, givens, cands, node


class GainTests(_GainMixin, unittest.TestCase):
    def test_ex1_positive_cross_multisquare_schur_rows(self):
        _p, _d, _g, cands, _n = self.assert_gain(EX1_P)
        # Schur 通道先行: 最大对角主元 b 的整行, 与消 b 后 a 的行。
        self.assertEqual(ray(cands[0][0]), ray(_sq(
            {"b": 1, "a": Fraction(1, 2), "c": 1, "d": Fraction(1, 2)})))
        self.assertEqual(ray(cands[1][0]), ray(_sq({"a": 1, "d": -1})))

    def test_ex2_deg4_collision_hidden_root(self):
        problem, _d, _g, cands, node = self.assert_gain(
            EX2_P, goal=EX2_GOAL)
        rays = {ray(p) for p, _proof in cands}
        self.assertIn(ray(_sq({"yy": 2, "zz": -3, "yz": 1})), rays)
        self.assertIn(ray(_sq({"xx": 1, "xz": 3})), rays)
        positive, _coeffs = _contributions(node)
        sigs = {signature(pr) for pr in positive}
        self.assertIn(("sos", Fraction(1, 3)), sigs)
        self.assertTrue(any(s and s[0].startswith("sos") and s[0] != "sos"
                            for s in sigs))

    def test_ex3_shared_anchor_schur_rows(self):
        _p, _d, _g, cands, _n = self.assert_gain(EX3_P)
        rays = [ray(p) for p, _proof in cands]
        # Schur 先消最大对角 c 得第二平方行, 再消 b 得 (a+2b) 行:
        # 共享锚根 a 的干净比例来自 Schur 更新后的子矩阵。
        self.assertEqual(rays[0], ray(_sq({"a": 1, "b": 3, "c": 4})))
        self.assertEqual(rays[1], ray(_sq({"a": 1, "b": 2})))

    def test_dense_dim6_vars_schur_channel(self):
        poly = _dense(["a", "b", "c", "d", "e", "f"], [2, 3, 4, 5, 6, 7])
        _p, _d, _g, cands, _n = self.assert_gain(poly)
        sizes = [len(pr["squares"][0]["poly"]) for _p2, pr in cands[:5]]
        self.assertEqual(sizes, [6, 5, 4, 3, 2])

    def test_dense_dim4_monomial_roots_schur_channel(self):
        poly = _dense(["ab", "cd", "ef", "gh"], [3, 4, 5, 6], off=2)
        _p, _d, _g, cands, _n = self.assert_gain(poly)
        sizes = [len(pr["squares"][0]["poly"]) for _p2, pr in cands[:3]]
        self.assertEqual(sizes, [4, 3, 2])


class SoundnessTests(unittest.TestCase):
    def _all_candidates(self):
        cases = []
        for poly, goal in ((EX1_P, None), (EX2_P, EX2_GOAL), (EX3_P, None)):
            problem = _problem(poly, goal=goal)
            domains, _g, cands = _candidates(problem, poly)
            cases.append((poly, domains, cands))
        nn_poly = {"aa": Fraction(1), "ab": Fraction(-2), "bb": Fraction(1)}
        cands = list(discover(nn_poly, {"a": "nn", "b": "nn"}, [],
                              deadline=_deadline()))
        cases.append((nn_poly, {"a": "nn", "b": "nn"}, cands))
        return cases

    def test_every_candidate_replays_and_is_extractable_signature(self):
        for poly, domains, cands in self._all_candidates():
            self.assertTrue(cands)
            seen = set()
            for p, proof in cands:
                self.assertTrue(all(isinstance(c, Fraction) and c
                                    for c in p.values()))
                self.assertNotEqual(ray(p), ray(poly),
                                    "候选不得是整体目标 (防注入完整证明)")
                self.assertNotIn(ray(p), seen)
                seen.add(ray(p))
                self.assertIsNotNone(signature(proof),
                                     "签名须能被既有库提取")
                replay(proof, p, domains, [], ">=")

    def test_invalid_proofs_are_rejected_by_replay(self):
        bad_wamgm = {"rule": "wamgm", "multiplier": None, "remainder_poly": {},
                     "groups": [{"monos": ["aa", "bb"],
                                 "weights": ["1/2", "1/4"],  # 和不为 1
                                 "target": "ab", "amount": "1"}]}
        poly = {"aa": Fraction(1, 2), "bb": Fraction(1, 4), "ab": Fraction(-1)}
        with self.assertRaises(InvalidProof):
            replay(bad_wamgm, poly, {"a": "real", "b": "real"}, [], ">=")
        bad_sos = {"rule": "sos", "multiplier": None,
                   "squares": [{"weight": "1",
                                "poly": {"a": "1", "b": "1"}}]}
        with self.assertRaises(InvalidProof):
            replay(bad_sos, {"aa": Fraction(1), "ab": Fraction(-2),
                             "bb": Fraction(1)},
                   {"a": "real", "b": "real"}, [], ">=")
        # 模块自身候选绝不含此类无效件 (内部逐条 replay 过滤)
        for _poly, domains, cands in self._all_candidates():
            for p, proof in cands:
                replay(proof, p, domains, [], ">=")

    def test_score_negative_cross_weight_is_strictly_positive(self):
        # 回归: 无正对角预算时以负交叉取消定权重, residual 与 e 同负
        # 商须为正 (旧写法 -residual/e 给出负权重并腐蚀剥离残差)。
        domains = {"a": "real", "b": "real"}
        gain, w = _score({"ab": Fraction(-4)}, {"ab": Fraction(-4)}, domains)
        self.assertGreater(w, 0)
        self.assertEqual((gain, w), (Fraction(8), Fraction(1)))
        gain, w = _score({"aa": Fraction(1), "ab": Fraction(-4)},
                         {"aa": Fraction(2), "ab": Fraction(-4)}, domains)
        self.assertEqual(w, Fraction(2))  # 正预算封顶, 仍严格为正
        self.assertGreater(gain, 0)

    def test_deadline_limit_determinism_and_trivial(self):
        domains = {"a": "real", "b": "real", "c": "real", "d": "real"}
        self.assertEqual(list(discover(EX1_P, domains, [],
                                       deadline=time.monotonic() - 1)), [])
        self.assertEqual(list(discover(EX1_P, domains, [],
                                       deadline=_deadline(), limit=0)), [])
        limited = list(discover(EX1_P, domains, [], deadline=_deadline(),
                                limit=3))
        self.assertEqual(len(limited), 3)
        full = list(discover(EX1_P, domains, [], deadline=_deadline()))
        self.assertEqual(full, list(discover(EX1_P, domains, [],
                                             deadline=_deadline())))
        self.assertEqual(list(discover({}, domains, [],
                                       deadline=_deadline())), [])
        self.assertEqual(list(discover({"aa": Fraction(1)}, domains, [],
                                       deadline=_deadline())), [])


class GivensTests(unittest.TestCase):
    def test_equality_given_is_accepted_and_combines(self):
        # 等式前提只作根池扩展与组合列来源; 本例不宣称相对旧搜索的
        # 增益 (旧搜索亦可借等式倍式解出), 只验接口兼容与可重放。
        problem = _problem(EX3_P, given="c=a-b")
        domains, givens, cands = _candidates(problem, EX3_P)
        self.assertEqual(len(givens), 1)
        self.assertTrue(cands)
        for p, proof in cands:
            replay(proof, p, domains, [], ">=")
        found = _combine_cands(EX3_P, domains, givens, cands)
        self.assertIsNotNone(found)
        node, _refs = found
        verify(problem.goal.source, _cert(problem, node), "c=a-b", "real")


if __name__ == "__main__":
    unittest.main()
