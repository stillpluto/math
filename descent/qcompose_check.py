"""双线性平方和组合恒等式的独立精确核验器（不导入任何搜索模块）。

证书只主张下面两条多项式恒等式（局部关系，不是整题结论）：

  记 Q(x) = sum_i weights[i] * x_i^2（weights 为正整数，维数 1..6），
  B_i(x, y) = sum_{j,k} B[i][j][k] * x_j * y_k（B 为整数三维列表），
  则对一切（有理/整数）x、y：
    (1) Q(B(x, y)) = Q(x) * Q(y)；
    (2) B_i(x, x) = lambda[i] * Q(x)   （对每个输出分量 i）。

条件 (2) 的系数等价形式：B[i][j][j] = lambda[i]*weights[j]（对角），
且 j != k 时 B[i][j][k] + B[i][k][j] = 0（非对角反对称）。

核验器逐系数独立展开 (1)：左端对单项式 x_a*x_b*y_c*y_d
（a<=b、c<=d）的系数为 sum_i weights[i] * B[i][j][k]*B[i][j'][k']
（{j,j'}={a,b}、{k,k'}={c,d} 的有序对求和），右端系数只在
a=b、c=d 时为 weights[a]*weights[c]。也逐项复核 (2) 的全部系数。
不调用生成器、不信任任何摘要；字段、形状、类型（bool 不是整数）、
量级有任何不符都拒绝（返回 False）。

适用前提：weights 是长度 1..6 的正整数列表（每项 <= 10^6），
B 的三维列表形状与 weights 同维且每项 |.|<=10^6，lambda 为同维
整数列表（每项 |.|<=10^6）。verify 成功只表示该证书的这两条
局部恒等式成立。
"""
from __future__ import annotations

_MAX_DIM = 6
_MAX_ABS = 10 ** 6

_FIELDS = {"kind", "weights", "B", "lambda"}


def _is_int(v):
    return type(v) is int


def parse_weights(weights):
    """严格解析 weights，合法返回 list[int] 副本，否则抛 ValueError。"""
    if type(weights) is not list or not (1 <= len(weights) <= _MAX_DIM):
        raise ValueError("weights 必须是长度 1..%d 的列表" % _MAX_DIM)
    out = []
    for w in weights:
        if not _is_int(w) or not (1 <= w <= _MAX_ABS):
            raise ValueError("weights 每项必须是 1..%d 的整数（bool 不是整数）" % _MAX_ABS)
        out.append(w)
    return out


def valid_weights(weights):
    try:
        return parse_weights(weights)
    except Exception:
        return None


def _check_int_list(value, dim, what):
    if type(value) is not list or len(value) != dim:
        raise ValueError("%s 必须是长度 %d 的列表" % (what, dim))
    out = []
    for v in value:
        if not _is_int(v) or abs(v) > _MAX_ABS:
            raise ValueError("%s 每项必须是 |.|<=%d 的整数（bool 不是整数）" % (what, _MAX_ABS))
        out.append(v)
    return out


def _check_B(B, dim):
    if type(B) is not list or len(B) != dim:
        raise ValueError("B 必须有 %d 个输出分量" % dim)
    out = []
    for i in range(dim):
        mat = B[i]
        if type(mat) is not list or len(mat) != dim:
            raise ValueError("B[%d] 必须是 %d 行" % (i, dim))
        rows = []
        for j in range(dim):
            rows.append(_check_int_list(mat[j], dim, "B[%d][%d]" % (i, j)))
        out.append(rows)
    return out


def _verify_inner(weights, cert):
    w = parse_weights(weights)
    dim = len(w)
    if type(cert) is not dict or set(cert) != _FIELDS:
        raise ValueError("证书字段必须恰为 {'kind','weights','B','lambda'}")
    if type(cert["kind"]) is not str or cert["kind"] != "bilinear_composition":
        raise ValueError("kind 必须是 'bilinear_composition'")
    # 嵌套 weights 必须过同一严格解析器：直接 == 比较会让 [True, 1.0]
    # 因 Python 的 True==1、1.0==1 而冒充 [1, 1]。
    if parse_weights(cert["weights"]) != w:
        raise ValueError("证书 weights 与给定 weights 不一致")
    B = _check_B(cert["B"], dim)
    lam = _check_int_list(cert["lambda"], dim, "lambda")

    # 条件 (2) 逐系数：B_i(x, x) = lambda_i * Q(x)。
    for i in range(dim):
        for j in range(dim):
            if B[i][j][j] != lam[i] * w[j]:
                return False
            for k in range(j + 1, dim):
                if B[i][j][k] + B[i][k][j] != 0:
                    return False

    # 条件 (1) 逐系数展开：单项式 (a, b, c, d)，a<=b、c<=d。
    lhs = {}
    for i in range(dim):
        wi = w[i]
        mat = B[i]
        for j in range(dim):
            row_j = mat[j]
            for k in range(dim):
                v = row_j[k]
                if v == 0:
                    continue
                for j2 in range(dim):
                    row_j2 = mat[j2]
                    base = wi * v
                    a, b = (j, j2) if j <= j2 else (j2, j)
                    for k2 in range(dim):
                        v2 = row_j2[k2]
                        if v2 == 0:
                            continue
                        c, d = (k, k2) if k <= k2 else (k2, k)
                        key = (a, b, c, d)
                        lhs[key] = lhs.get(key, 0) + base * v2
    rhs = {}
    for a in range(dim):
        for c in range(dim):
            rhs[(a, a, c, c)] = w[a] * w[c]
    for key in set(lhs) | set(rhs):
        if lhs.get(key, 0) != rhs.get(key, 0):
            return False
    return True


def verify(weights, cert):
    """两条局部恒等式独立重算成立才返回 True；畸形/篡改一律 False。"""
    try:
        return _verify_inner(weights, cert) is True
    except Exception:
        return False
