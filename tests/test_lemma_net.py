"""候选引理神经网络排序器最小回归：加载、特征不变性、真实梯度训练。

只测 descent.lemma_net 与已训练模型文件 results/phase17-net.json；
排序分数不作证明的语义由模型文件与模块文档声明，测试只断言接口形态。
"""
import math
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from descent.lemma_net import (FEATURE_NAMES, extract_features, load_model,
                               make_model, pairwise_loss, save_model,
                               train_pairwise)

ROOT = Path(__file__).resolve().parents[1]
MODEL_PATH = ROOT / "results" / "phase17-net.json"

GOAL = {"aa": Fraction(2), "bb": Fraction(1), "cc": Fraction(1),
        "ab": Fraction(-1), "bc": Fraction(-1), "ac": Fraction(-1)}
CAND = {"aa": Fraction(1), "ab": Fraction(-2), "bb": Fraction(1)}
PROOF = {"rule": "sos", "multiplier": None,
         "squares": [{"weight": "1", "poly": {"a": "1", "b": "-1"}}]}


def _scaled(poly, factor):
    return {k: v * factor for k, v in poly.items()}


def _renamed_poly(poly, mapping):
    return {"".join(sorted(mapping[ch] for ch in term)): coeff
            for term, coeff in poly.items()}


def _renamed_proof(proof, mapping):
    squares = []
    for square in proof["squares"]:
        body = {"".join(sorted(mapping[ch] for ch in term)): coeff
                for term, coeff in square["poly"].items()}
        squares.append({"weight": square["weight"], "poly": body})
    return {"rule": "sos", "multiplier": None, "squares": squares}


class LemmaNetTests(unittest.TestCase):
    def test_shipped_model_loads_and_scores(self):
        self.assertTrue(MODEL_PATH.exists(), "缺少已训练模型 results/phase17-net.json")
        ranker = load_model(MODEL_PATH)
        self.assertTrue(callable(ranker))
        score = ranker(GOAL, CAND, PROOF)
        self.assertIsInstance(score, float)
        self.assertTrue(math.isfinite(score))
        # 接口允许只给 (poly, p, proof) 三参位置调用，proof 也可省略只排序多项式
        self.assertTrue(math.isfinite(ranker(GOAL, CAND, None)))

    def test_feature_length_and_empty_robustness(self):
        feats = extract_features(GOAL, CAND, PROOF)
        self.assertEqual(len(feats), len(FEATURE_NAMES))
        self.assertTrue(all(math.isfinite(x) for x in feats))
        empty = extract_features({}, {}, None)
        self.assertEqual(len(empty), len(FEATURE_NAMES))
        self.assertTrue(all(x == 0.0 for x in empty))

    def test_features_invariant_to_positive_scaling(self):
        base = extract_features(GOAL, CAND, PROOF)
        scaled = extract_features(_scaled(GOAL, Fraction(3, 2)),
                                  _scaled(CAND, Fraction(5)), PROOF)
        self.assertEqual(len(base), len(scaled))
        for a, b in zip(base, scaled):
            self.assertAlmostEqual(a, b, places=9)

    def test_features_invariant_to_variable_renaming(self):
        mapping = {"a": "x", "b": "y", "c": "z"}
        base = extract_features(GOAL, CAND, PROOF)
        renamed = extract_features(_renamed_poly(GOAL, mapping),
                                   _renamed_poly(CAND, mapping),
                                   _renamed_proof(PROOF, mapping))
        for a, b in zip(base, renamed):
            self.assertAlmostEqual(a, b, places=9)

    def test_train_pairwise_reduces_loss_and_updates_weights(self):
        groups = [
            ([[1.0, 0.9, 0.0, 0.0], [1.0, 0.7, 0.1, 0.0]],
             [[0.0, 0.0, 0.9, 1.0], [0.1, 0.0, 1.0, 0.8]]),
            ([[0.9, 1.0, 0.0, 0.1]],
             [[0.0, 0.1, 1.0, 0.9]]),
        ]
        model, history = train_pairwise(groups, hidden=4, epochs=40, seed=3)
        initial = history[0][1]
        final = pairwise_loss(model, groups)
        self.assertLess(final, initial)
        initial_model = make_model(4, hidden=4, seed=3)
        changed = any(abs(a - b) > 1e-12
                      for row_a, row_b in zip(model["weights"]["W1"],
                                              initial_model["weights"]["W1"])
                      for a, b in zip(row_a, row_b))
        self.assertTrue(changed, "训练须真实更新权重")
        from descent.lemma_net import score_features
        self.assertGreater(score_features(model, groups[0][0][0]),
                           score_features(model, groups[0][1][0]))

    def test_save_and_load_roundtrip(self):
        model = make_model(len(FEATURE_NAMES), hidden=4, seed=5)
        feats = extract_features(GOAL, CAND, PROOF)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "net.json"
            save_model(model, path)
            ranker = load_model(path)
            self.assertAlmostEqual(ranker(GOAL, CAND, PROOF),
                                   ranker.score_features(feats), places=12)


if __name__ == "__main__":
    unittest.main()
