"""qcompose_search.discover / qcompose_check.verify 的独立测试。

-found 用例：搜索返回的证书由测试内数值极化重算（不调用核验器
  的展开代码）复核两条恒等式，再由 verify 复核。
- tamper：分别构造只破坏第一式、只破坏第二式的证书，两者都必须
  被 verify 拒绝；畸形输入一律拒绝。
- not-found 用例只断言返回 None 与 stats 状态，不作存在性主张
  （lambda_impossible 除外，它对应文档中严格的必要条件）。
"""
from __future__ import annotations

import copy
import json
import unittest

from descent.qcompose_check import verify
from descent.qcompose_search import discover


def _Q(w, x):
    return sum(wi * xi * xi for wi, xi in zip(w, x))


def _B(B, x, y):
    n = len(x)
    return [sum(B[i][j][k] * x[j] * y[k] for j in range(n) for k in range(n))
            for i in range(n)]


def _basis(n, idxs):
    x = [0] * n
    for i in idxs:
        x[i] += 1
    return x


def _numeric_coeffs_eq1(w, B):
    """用数值求值+极化提取 Q(B(x,y))-Q(x)Q(y) 的全部系数并断言为零。"""
    n = len(w)

    def F(x, y):
        return _Q(w, _B(B, x, y)) - _Q(w, x) * _Q(w, y)

    for a in range(n):
        for b in range(a, n):
            xs = [a] if a == b else [a, b]
            for c in range(n):
                for d in range(c, n):
                    ys = [c] if c == d else [c, d]
                    # 对 x 双指标、y 双指标做包含-排除极化（四点公式，
                    # a==b 或 c==d 时退化为子公式）。
                    total = 0
                    def at(xidxs, yidxs):
                        return F(_basis(n, xidxs), _basis(n, yidxs))
                    if a == b and c == d:
                        total = at([a], [c])
                    elif a == b:
                        total = at([a], [c, d]) - at([a], [c]) - at([a], [d])
                    elif c == d:
                        total = at([a, b], [c]) - at([a], [c]) - at([b], [c])
                    else:
                        total = (at([a, b], [c, d]) - at([a, b], [c])
                                 - at([a, b], [d]) - at([a], [c, d])
                                 - at([b], [c, d]) + at([a], [c]) + at([a], [d])
                                 + at([b], [c]) + at([b], [d]))
                    assert total == 0, (a, b, c, d, total)


def _numeric_eq2(w, B, lam):
    n = len(w)
    for i in range(n):
        def G(x):
            return _B(B, x, x)[i] - lam[i] * _Q(w, x)
        for a in range(n):
            assert G(_basis(n, [a])) == 0
            for b in range(a + 1, n):
                assert G(_basis(n, [a, b])) - G(_basis(n, [a])) - G(_basis(n, [b])) == 0


class TestFound(unittest.TestCase):
    FOUND = ([1], [1, 1], [1, 4], [4, 1], [1, 2], [1, 1, 1, 1], [1, 4, 4, 4])

    def test_found_and_independent_recompute(self):
        for w in self.FOUND:
            with self.subTest(w=w):
                cert = discover(w)
                self.assertIsNotNone(cert)
                self.assertEqual(set(cert), {"kind", "weights", "B", "lambda"})
                self.assertEqual(cert["kind"], "bilinear_composition")
                self.assertEqual(cert["weights"], list(w))
                self.assertTrue(verify(w, cert))
                _numeric_coeffs_eq1(list(w), cert["B"])
                _numeric_eq2(list(w), cert["B"], cert["lambda"])

    def test_weight_order_control(self):
        c14 = discover([1, 4])
        c41 = discover([4, 1])
        self.assertIsNotNone(c14)
        self.assertIsNotNone(c41)
        self.assertEqual(c14["lambda"], [1, 0])
        self.assertEqual(c41["lambda"], [0, 1])
        self.assertTrue(verify([1, 4], c14))
        self.assertTrue(verify([4, 1], c41))
        # 把 [1,4] 的证书配到 [4,1] 的 weights 上必须被拒绝。
        self.assertFalse(verify([4, 1], c14))

    def test_deterministic(self):
        self.assertEqual(discover([1, 1, 1, 1]), discover([1, 1, 1, 1]))


class TestNotFound(unittest.TestCase):
    def test_three_dim_exhausted_in_budget(self):
        stats = {}
        self.assertIsNone(discover([1, 1, 1], stats=stats))
        self.assertEqual(stats["status"], "exhausted")

    def test_lambda_necessary_impossible(self):
        for w in ([5], [2, 5], [2, 2], [3, 7, 11]):
            with self.subTest(w=w):
                stats = {}
                self.assertIsNone(discover(w, stats=stats))
                self.assertEqual(stats["status"], "lambda_necessary_impossible")

    def test_tiny_node_budget(self):
        stats = {}
        self.assertIsNone(discover([1, 1, 1, 1], max_nodes=5, stats=stats))
        self.assertEqual(stats["status"], "budget_exceeded")
        self.assertLessEqual(stats["nodes"], 5)

    def test_coeff_bound_zero(self):
        stats = {}
        self.assertIsNone(discover([1, 1, 1, 1], coeff_bound=0, stats=stats))
        self.assertEqual(stats["status"], "exhausted")

    def test_invalid_budgets(self):
        for budgets in ({"time_limit": 0}, {"time_limit": -1}, {"time_limit": True},
                        {"max_nodes": 0}, {"max_nodes": True}, {"coeff_bound": -1},
                        {"time_limit": 1, "timeout": 2}):
            with self.subTest(budgets=budgets):
                self.assertIsNone(discover([1, 1], **budgets))


class TestMalformedWeights(unittest.TestCase):
    def test_discover_rejects(self):
        for w in ([], [0, 1], [-1], [True, 1], [1.0, 1], (1, 1), "11", None,
                  [1] * 7, [10 ** 7]):
            with self.subTest(w=w):
                self.assertIsNone(discover(w))

    def test_verify_rejects_weights_and_certs(self):
        cert = discover([1, 1])
        self.assertIsNotNone(cert)
        for w in ([], [0, 1], [True, 1], (1, 1), None):
            with self.subTest(w=w):
                self.assertFalse(verify(w, cert))
        bad_certs = [None, [], {}, {"kind": "bilinear_composition"}]
        for bc in bad_certs:
            self.assertFalse(verify([1, 1], bc))
        mutations = []
        d = copy.deepcopy(cert); d["extra"] = 1; mutations.append(d)
        d = copy.deepcopy(cert); del d["lambda"]; mutations.append(d)
        d = copy.deepcopy(cert); d["kind"] = "other"; mutations.append(d)
        d = copy.deepcopy(cert); d["weights"] = [1, 1, 1]; mutations.append(d)
        d = copy.deepcopy(cert); d["weights"] = (1, 1); mutations.append(d)
        d = copy.deepcopy(cert); d["B"] = d["B"][:1]; mutations.append(d)
        d = copy.deepcopy(cert); d["B"][0] = d["B"][0][:1]; mutations.append(d)
        d = copy.deepcopy(cert); d["B"][0][0] = d["B"][0][0][:1]; mutations.append(d)
        d = copy.deepcopy(cert); d["B"][0][0][0] = True; mutations.append(d)
        d = copy.deepcopy(cert); d["B"][0][0][0] = 0.5; mutations.append(d)
        d = copy.deepcopy(cert); d["B"][0][0][0] = "1"; mutations.append(d)
        d = copy.deepcopy(cert); d["lambda"] = [1]; mutations.append(d)
        d = copy.deepcopy(cert); d["lambda"][0] = False; mutations.append(d)
        d = copy.deepcopy(cert); d["B"][0][0][0] = 10 ** 7; mutations.append(d)
        for i, bc in enumerate(mutations):
            with self.subTest(mutation=i):
                self.assertFalse(verify([1, 1], bc))

    def test_json_weights_type_tamper_and_kind(self):
        # JSON 层的 true/1.0 会被 Python == 误判为 1；嵌套 weights 必须
        # 过严格解析器（审查指出的 [True, 1.0] 冒充 [1, 1]）。
        cert = discover([1, 1])
        self.assertIsNotNone(cert)
        tampered_weights = ([True, 1.0], [1.0, 1], [True, True], [1, True],
                            ["1", 1], [1, "1"], [1.0, 1.0])
        for bad_w in tampered_weights:
            with self.subTest(bad_weights=bad_w):
                d = copy.deepcopy(cert)
                d["weights"] = list(bad_w)
                d = json.loads(json.dumps(d))  # 模拟 JSON 文件层
                self.assertFalse(verify([1, 1], d))
        # kind 字段也须是规范 str（子类的相等冒充同样拒绝）。
        class _Str(str):
            pass
        for bad_kind in (b"bilinear_composition", 1, True,
                         ["bilinear_composition"], _Str("bilinear_composition")):
            with self.subTest(bad_kind=repr(bad_kind)):
                d = copy.deepcopy(cert)
                d["kind"] = bad_kind
                self.assertFalse(verify([1, 1], d))


class TestTamperIsolation(unittest.TestCase):
    def test_break_only_eq1(self):
        # dot/cross 证书里把 cross 分量整体清零：式 (2) 仍成立（lambda=[1,0]，
        # cross 在对角处本就为 0 且反对称），式 (1) 失效。
        cert = {"kind": "bilinear_composition", "weights": [1, 1],
                "B": [[[1, 0], [0, 1]], [[0, 0], [0, 0]]], "lambda": [1, 0]}
        # 先确认式 (2) 单独成立，隔离才有意义。
        _numeric_eq2([1, 1], cert["B"], cert["lambda"])
        self.assertFalse(verify([1, 1], cert))

    def test_break_only_eq2(self):
        # 复数乘积：式 (1) 成立，但 B0(x,x)=x0^2-x1^2 不是 lambda*Q(x) 的形状，
        # 任何 lambda 都救不了（扫描小范围 lambda 佐证）。
        B = [[[1, 0], [0, -1]], [[0, 1], [1, 0]]]
        # 确认式 (1) 在测试的重算下成立。
        _numeric_coeffs_eq1([1, 1], B)
        for lam in ([1, 0], [0, 1], [1, 1], [-1, 0], [0, 0]):
            cert = {"kind": "bilinear_composition", "weights": [1, 1],
                    "B": copy.deepcopy(B), "lambda": list(lam)}
            with self.subTest(lam=lam):
                self.assertFalse(verify([1, 1], cert))

    def test_single_entry_and_lambda_tamper_on_found(self):
        for w in ([1, 1], [1, 1, 1, 1], [1, 4, 4, 4]):
            cert = discover(w)
            self.assertIsNotNone(cert)
            with self.subTest(w=w, tamper="lambda"):
                d = copy.deepcopy(cert)
                d["lambda"][0] += 1
                self.assertFalse(verify(w, d))
            with self.subTest(w=w, tamper="B-entry"):
                d = copy.deepcopy(cert)
                d["B"][0][0][0] += 1
                self.assertFalse(verify(w, d))
            with self.subTest(w=w, tamper="weights-swap"):
                d = copy.deepcopy(cert)
                d["weights"] = list(reversed(d["weights"]))
                # 对称权重 [1,1]/[1,1,1,1] 反序相同，不构成篡改；仅非对称时断言。
                if list(reversed(w)) != list(w):
                    self.assertFalse(verify(w, d))


if __name__ == "__main__":
    unittest.main()
