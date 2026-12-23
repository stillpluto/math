"""有限仿射状态之间固定映射的精确闭合检查（诊断工具，不作证明签发）。

模型（与本轮边界命题一一对应）：
状态是见证空间中的仿射子空间 A = {w : E w = rhs}（精确有理数）；
一步是固定仿射映射 F(w)=M w+t、参数步 n -> k n+r（整数 k>=2、
0<=r<k），并要求在源状态的每个（实/有理）点上都成立
    Q(F(w)) = k Q(w) + r        （Q(w)=w^T G w）
以及 F(A_source) 包含于 A_target。

本模块只逐项复算这两条要求（参数化后二次多项式系数全零、
方向与基点均满足目标等式），并可复算有向环的复合映射与总偏移。
它不搜索候选、不产生整题结论；失败统一返回 rejected，
成功也只说明所给有限个映射在所给状态上满足上述恒等式。

下界公式（报告中有完整推导）：若 G 正定、F 把 A 映入自身且上式
在整个 A 上恒等，则总偏移 R = -(K-1) * min_{w in A} Q(w) <= 0。
signed permutation 是输出坐标的固定符号/重排置换，只按显式给定的
(perm, signs) 复算，不代表随 w 变化的 abs 分支在全状态上有效。
"""
from __future__ import annotations

from fractions import Fraction
from itertools import permutations, product


def _frac(value):
    if type(value) is int:
        return Fraction(value)
    if isinstance(value, Fraction):
        return value
    raise ValueError("只接受整数或 Fraction")


def _vec(values, dim=None):
    out = tuple(_frac(v) for v in values)
    if dim is not None and len(out) != dim:
        raise ValueError("向量长度不合法")
    return out


def _mat(rows, dim=None):
    out = tuple(_vec(row) for row in rows)
    if dim is not None and (len(out) != dim or any(len(r) != dim for r in out)):
        raise ValueError("矩阵形状不合法")
    if out and any(len(r) != len(out[0]) for r in out):
        raise ValueError("矩阵行长不一致")
    return out


def _equations(equations, dim):
    out = []
    for coeffs, rhs in equations:
        out.append((_vec(coeffs, dim), _frac(rhs)))
    return tuple(out)


def _dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Fraction(0))


def _mat_vec(mat, vec):
    return tuple(_dot(row, vec) for row in mat)


def _quad(gram, vec):
    return _dot(vec, _mat_vec(gram, vec))


def _bilinear(gram, a, b):
    return _dot(a, _mat_vec(gram, b))


def parametrize(equations, dim):
    """精确参数化 {w: E w=rhs}，返回 (特解, 方向基) 或不一致时 None。

    方向基取自约化行梯形形式：自由变量依次为单位向量方向，
    故同一仿射空间的不同等式组给出同一参数化（供闭合比较）。
    """
    if type(dim) is not int or dim < 0:
        raise ValueError("dim 不合法")
    rows = [[*_vec(coeffs, dim), _frac(rhs)] for coeffs, rhs in equations]
    pivots = []
    r = 0
    for c in range(dim):
        if r >= len(rows):
            break
        pick = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if pick is None:
            continue
        rows[r], rows[pick] = rows[pick], rows[r]
        pv = rows[r][c]
        rows[r] = [v / pv for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                factor = rows[i][c]
                rows[i] = [a - factor * b for a, b in zip(rows[i], rows[r])]
        pivots.append(c)
        r += 1
    for row in rows:
        if all(v == 0 for v in row[:dim]) and row[dim] != 0:
            return None
    particular = [Fraction(0)] * dim
    for i, c in enumerate(pivots):
        particular[c] = rows[i][dim]
    basis = []
    for free in range(dim):
        if free in pivots:
            continue
        vec = [Fraction(0)] * dim
        vec[free] = Fraction(1)
        for i, c in enumerate(pivots):
            vec[c] = -rows[i][free]
        basis.append(tuple(vec))
    return tuple(particular), tuple(basis)


def _solve_square(matrix, rhs):
    """精确求解方阵线性系统；奇异时返回 None。"""
    n = len(matrix)
    if n == 0:
        return ()
    rows = [[*_vec(row, n), _frac(rhs[i])] for i, row in enumerate(matrix)]
    for c in range(n):
        pick = next((i for i in range(c, n) if rows[i][c] != 0), None)
        if pick is None:
            return None
        rows[c], rows[pick] = rows[pick], rows[c]
        pv = rows[c][c]
        rows[c] = [v / pv for v in rows[c]]
        for i in range(n):
            if i != c and rows[i][c] != 0:
                factor = rows[i][c]
                rows[i] = [a - factor * b for a, b in zip(rows[i], rows[c])]
    return tuple(rows[i][n] for i in range(n))


def is_positive_definite(gram):
    """对称矩阵的精确正定判定（无选主元 LDL 顺序主元全正）。"""
    g = _mat(gram)
    n = len(g)
    if any(len(row) != n for row in g):
        raise ValueError("Gram 必须是方阵")
    if any(g[i][j] != g[j][i] for i in range(n) for j in range(n)):
        return False
    a = [list(row) for row in g]
    for i in range(n):
        if a[i][i] <= 0:
            return False
        for r in range(i + 1, n):
            if a[r][i] == 0:
                continue
            factor = a[r][i] / a[i][i]
            for c in range(i, n):
                a[r][c] -= factor * a[i][c]
    return True


def _is_symmetric(g):
    return all(g[i][j] == g[j][i]
               for i in range(len(g)) for j in range(len(g)))


def affine_minimum(equations, dim, gram):
    """参数化后求 Q 在仿射状态上的驻点值；方向二次型正定时即最小值。

    Gram 必须对称：非对称矩阵给出的双线性型不对应任何二次型的
    极化，入口直接以 asymmetric_gram 拒绝，不计算驻点。
    """
    g = _mat(gram, dim)
    if not _is_symmetric(g):
        return {"status": "asymmetric_gram", "dimension": None,
                "particular": None, "basis": None, "minimum": None,
                "stationary_value": None, "stationary_point": None,
                "is_minimum": False}
    param = parametrize(equations, dim)
    if param is None:
        return {"status": "inconsistent", "dimension": None,
                "particular": None, "basis": None, "minimum": None,
                "stationary_value": None, "stationary_point": None,
                "is_minimum": False}
    particular, basis = param
    m = len(basis)
    h = tuple(tuple(_bilinear(g, basis[i], basis[j]) for j in range(m))
              for i in range(m))
    grad = tuple(_bilinear(g, basis[j], particular) for j in range(m))
    if m == 0:
        value = _quad(g, particular)
        return {"status": "ok", "dimension": m, "particular": particular,
                "basis": basis, "minimum": value, "stationary_value": value,
                "stationary_point": particular, "is_minimum": True}
    sol = _solve_square(h, tuple(-v for v in grad))
    if sol is None:
        return {"status": "no_stationary_point", "dimension": m,
                "particular": particular, "basis": basis, "minimum": None,
                "stationary_value": None, "stationary_point": None,
                "is_minimum": False}
    point = tuple(particular[d] + sum(sol[j] * basis[j][d] for j in range(m))
                  for d in range(dim))
    value = _quad(g, point)
    is_min = is_positive_definite(h) if m else True
    return {"status": "ok", "dimension": m, "particular": particular,
            "basis": basis, "minimum": value if is_min else None,
            "stationary_value": value, "stationary_point": point,
            "is_minimum": is_min}


def _rejected(reason, **extra):
    out = {"status": "rejected", "reason": reason}
    out.update(extra)
    return out


def check_transition(source_equations, target_equations, matrix, offset,
                     k, r, gram):
    """复核一步固定仿射映射在整个源状态上的两条要求（见模块docstring）。"""
    try:
        m = _mat(matrix)
        dim = len(m)
        t = _vec(offset, dim)
        g = _mat(gram, dim)
        src = _equations(source_equations, dim)
        tgt = _equations(target_equations, dim)
    except Exception as exc:
        return _rejected("malformed", detail=str(exc)[:200])
    if not _is_symmetric(g):
        # 入口显式拒绝：非对称 Gram 不对应二次型极化，
        # 继续计算只会误报 identity_failure。
        return _rejected("asymmetric_gram", k=k, r=r)
    if type(k) is not int or type(r) is not int or k < 2 or not (0 <= r < k):
        return _rejected("invalid_step", k=k, r=r)
    source_param = parametrize(src, dim)
    if source_param is None:
        return _rejected("source_inconsistent")
    if parametrize(tgt, dim) is None:
        return _rejected("target_inconsistent")
    particular, basis = source_param
    image_point = tuple(a + b for a, b in zip(_mat_vec(m, particular), t))
    image_basis = tuple(_mat_vec(m, vec) for vec in basis)
    const_res = _quad(g, image_point) - k * _quad(g, particular) - r
    lin_res = tuple(
        2 * (_bilinear(g, image_basis[j], image_point)
             - k * _bilinear(g, basis[j], particular))
        for j in range(len(basis)))
    quad_res = tuple(
        tuple(_bilinear(g, image_basis[i], image_basis[j])
              - k * _bilinear(g, basis[i], basis[j])
              for j in range(len(basis)))
        for i in range(len(basis)))
    residual = {"constant": const_res, "linear": lin_res, "quadratic": quad_res}
    minimum = affine_minimum(src, dim, g)
    common = {
        "source_dimension": len(basis),
        "source_minimum": minimum["minimum"],
        "source_stationary_value": minimum["stationary_value"],
        "gram_positive_definite": is_positive_definite(g),
        "k": k, "r": r,
    }
    if const_res != 0 or any(v != 0 for v in lin_res) \
            or any(v != 0 for row in quad_res for v in row):
        return _rejected("identity_failure", residual=residual, **common)
    violations = []
    for idx, (coeffs, rhs) in enumerate(tgt):
        at_point = _dot(coeffs, image_point) - rhs
        on_basis = tuple(_dot(coeffs, vec) for vec in image_basis)
        if at_point != 0 or any(v != 0 for v in on_basis):
            violations.append({"equation": idx, "at_particular": at_point,
                               "on_basis": on_basis})
    if violations:
        return _rejected("target_not_reached", violations=tuple(violations),
                         residual=residual, **common)
    return {"status": "verified", "reason": "ok", "residual": residual,
            **common}


def compose_affine(maps):
    """复合仿射映射列 [(M1,t1),(M2,t2),...]（按此顺序作用）。"""
    maps = list(maps)
    if not maps:
        raise ValueError("maps 不得为空")
    total_m = _mat(maps[0][0])
    total_t = _vec(maps[0][1], len(total_m))
    for mat, off in maps[1:]:
        m2 = _mat(mat, len(total_m))
        t2 = _vec(off, len(total_m))
        total_t = tuple(a + b for a, b in zip(_mat_vec(m2, total_t), t2))
        total_m = tuple(
            tuple(sum(m2[i][s] * total_m[s][j] for s in range(len(total_m)))
                  for j in range(len(total_m)))
            for i in range(len(total_m)))
    return total_m, total_t


def cycle_totals(steps):
    """steps 为 (k,r) 列，返回复合步 n -> K n + R 的 (K,R)。"""
    total_k, total_r = 1, 0
    for k, r in steps:
        if type(k) is not int or type(r) is not int or k < 2 or not (0 <= r < k):
            raise ValueError("步参数不合法")
        total_r = k * total_r + r
        total_k = k * total_k
    return total_k, total_r


def check_cycle(transitions, gram):
    """复核一个有向环：逐边复核、复合后复核、闭合与下界公式复核。

    transitions 每项是 dict，键为 source_equations/target_equations/
    matrix/offset/k/r。要求末条目标状态（参数化意义下）等于首条源状态。
    """
    transitions = list(transitions)
    if not transitions:
        return _rejected("empty_cycle")
    try:
        dim = len(_mat(transitions[0]["matrix"]))
        g = _mat(gram, dim)
    except Exception as exc:
        return _rejected("malformed", detail=str(exc)[:200])
    step_results = []
    for tr in transitions:
        step_results.append(check_transition(
            tr["source_equations"], tr["target_equations"], tr["matrix"],
            tr["offset"], tr["k"], tr["r"], g))
    if any(s["status"] != "verified" for s in step_results):
        bad = next(s for s in step_results if s["status"] != "verified")
        return _rejected("step_failure", step_results=tuple(step_results),
                         first_failure=bad["reason"])
    try:
        total_k, total_r = cycle_totals([(tr["k"], tr["r"]) for tr in transitions])
        composed_m, composed_t = compose_affine(
            [(tr["matrix"], tr["offset"]) for tr in transitions])
    except Exception as exc:
        return _rejected("malformed", detail=str(exc)[:200])
    initial = _equations(transitions[0]["source_equations"], dim)
    closing = _equations(transitions[-1]["target_equations"], dim)
    if parametrize(initial, dim) != parametrize(closing, dim):
        return _rejected("not_closed", step_results=tuple(step_results),
                         total_k=total_k, total_r=total_r)
    composed = check_transition(initial, initial, composed_m, composed_t,
                                total_k, total_r, g)
    minimum = affine_minimum(initial, dim, g)
    formula = None
    if minimum["minimum"] is not None:
        formula = Fraction(total_r) + (total_k - 1) * minimum["minimum"]
    out = {
        "status": "verified" if composed["status"] == "verified"
                  and formula in (None, Fraction(0)) else "rejected",
        "reason": "ok" if composed["status"] == "verified"
                  and formula in (None, Fraction(0)) else "composed_failure",
        "step_results": tuple(step_results),
        "composed": composed,
        "total_k": total_k, "total_r": total_r,
        "source_minimum": minimum["minimum"],
        "source_stationary_value": minimum["stationary_value"],
        "formula_residual": formula,
        "gram_positive_definite": is_positive_definite(g),
    }
    return out


def apply_signed_permutation(matrix, offset, perm, signs):
    """输出坐标置换+符号：new_i = signs[i] * old_{perm[i]}。"""
    m = _mat(matrix)
    dim = len(m)
    t = _vec(offset, dim)
    perm = tuple(perm)
    signs = tuple(signs)
    if sorted(perm) != list(range(dim)) or len(signs) != dim \
            or any(s not in (1, -1) or type(s) is not int for s in signs):
        raise ValueError("perm/signs 不合法")
    new_m = tuple(tuple(signs[i] * m[perm[i]][j] for j in range(dim))
                  for i in range(dim))
    new_t = tuple(signs[i] * t[perm[i]] for i in range(dim))
    return new_m, new_t


def signed_permutations(dim):
    """枚举全部 (perm, signs)，dim<=4 时至多 384 项。"""
    if type(dim) is not int or dim < 0 or dim > 6:
        raise ValueError("dim 不合法")
    for perm in permutations(range(dim)):
        for signs in product((1, -1), repeat=dim):
            yield perm, signs
