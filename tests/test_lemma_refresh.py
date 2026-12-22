"""阶段18: 发现阶段前24刷新排序回归 (lemma_reduce/lemma_match + 分批)。

根因: 迁移池 >=24 时, 发现阶段按入池序的前24与迁移阶段已失败的前24
完全相同, 第二次组合空转。本测用真实 trace 锁定修复:
- 迁移轮前24失败后, 发现轮前24按本轮生成顺序重排 (新 reduce 候选与
  复用的迁移候选混排, 复用者保留原 ID 与来源), 不与上轮重复;
- 整证书经 verify 独立重放, 贡献的来源与轨迹候选来源一致;
- 无 reduce/match 或有神经排序器时保持旧行为 (前24不变)。
"""
import time
import unittest
from fractions import Fraction

from descent.lemma_bank import LemmaBank
from descent.lemma_search import search
from descent.proofcheck import verify
from descent.statement import parse_problem, show
from tests.test_lemma_match import _train
from tests.test_lemma_reduce import EX2_GIVEN, EX2_POLY


def _bank():
    """足够大的迁移池: 一条比例 1/3 的源记录 + 大量诱饵签名记录。"""
    records = _train([{"a": Fraction(1), "b": Fraction(3)},
                      {"u": Fraction(1), "v": Fraction(-1)}]).records()
    for k in range(2, 30):
        for body in ({"a": Fraction(1), "b": Fraction(k), "c": Fraction(-1)},
                     {"a": Fraction(1), "b": Fraction(k), "c": Fraction(-1),
                      "d": Fraction(2)}):
            records += _train([body, {"d": Fraction(1),
                                      "e": Fraction(-1)}]).records()
    return LemmaBank(records)


def _run(bank, **kw):
    problem = parse_problem(show(EX2_POLY) + ">=0", EX2_GIVEN, "real")
    trace = []
    start = time.monotonic()
    res = search(problem, bank, deadline=start + 6, mode="hybrid",
                 lemma_trace=trace, lemma_batch=24, **kw)
    return problem, trace, res


def _first_batch(trace, round_index):
    for event in trace:
        if (event["event"] == "combination" and event["round"] == round_index
                and event.get("candidate_ids")):
            return event["candidate_ids"]
    return None


class RefreshTests(unittest.TestCase):
    def test_discover_front24_refreshed_sources_kept_cert_verifies(self):
        bank = _bank()
        problem, trace, res = _run(bank, lemma_reduce=True,
                                   lemma_residual=True)
        self.assertIsNotNone(res)
        node, evidence = res
        # 迁移池确有 >=24: 第一轮候选事件数与首批失败可查。
        round0_cands = [e for e in trace if e["event"] == "candidate"
                        and e["round"] == 0]
        self.assertGreaterEqual(len(round0_cands), 24)
        # 入池轨迹: 编号唯一连续, 无重复生成新编号 (复用原 ID)。
        ids = [e["candidate_id"] for e in trace if e["event"] == "candidate"]
        self.assertEqual(ids, list(range(len(ids))))
        first0 = _first_batch(trace, 0)
        first1 = _first_batch(trace, 1)
        self.assertIsNotNone(first0)
        self.assertIsNotNone(first1)
        # 两轮前24不再重复: 序列与集合均不同, 且发现轮前24混入复用
        # 的迁移 ID (原池内) 与本轮新 ID (原池外)。
        self.assertNotEqual(first1, first0)
        self.assertNotEqual(set(first1), set(first0))
        self.assertTrue(set(first1) & set(first0))
        self.assertTrue(any(cid >= len(round0_cands) for cid in first1))
        # 来源不丢: 成功组合的每个正贡献, 证据来源与轨迹候选来源一致。
        source_by_id = {e["candidate_id"]: e["bank_record_index"]
                        for e in trace if e["event"] == "candidate"}
        combined = next(e for e in trace if e["event"] == "combination"
                        and e["result"] == "combined")
        self.assertEqual(len(combined["contributions"]),
                         len(evidence["lemma_sources"]))
        for (cid, coeff), src in zip(combined["contributions"],
                                     evidence["lemma_sources"]):
            if Fraction(coeff) > 0:
                self.assertEqual(source_by_id[cid], src)
        self.assertIn(0, evidence["lemma_sources"])  # 复用的迁移来源在案
        self.assertTrue(evidence["reduce_positions"])  # 新发现确有贡献
        # 整证书独立重放。
        cert = {"goal": problem.goal.source,
                "given": problem.header()["given"], "domain": "real",
                "proof": node}
        verify(problem.goal.source, cert, EX2_GIVEN, "real")

    def test_no_refresh_without_reduce_or_match(self):
        bank = _bank()
        _problem, trace, _res = _run(bank, lemma_residual=True)
        first0 = _first_batch(trace, 0)
        first1 = _first_batch(trace, 1)
        self.assertIsNotNone(first0)
        self.assertIsNotNone(first1)
        self.assertEqual(first1[:len(first0)], first0)  # 旧行为不变

    def test_ranker_disables_refresh(self):
        bank = _bank()
        _problem, trace, _res = _run(
            bank, lemma_reduce=True, lemma_residual=True,
            lemma_ranker=lambda poly, p, proof: 0)
        first0 = _first_batch(trace, 0)
        first1 = _first_batch(trace, 1)
        self.assertIsNotNone(first0)
        self.assertIsNotNone(first1)
        self.assertEqual(first1[:len(first0)], first0)  # 神经排序行为不变


if __name__ == "__main__":
    unittest.main()
