"""代数结构证书的精确核验（与发现搜索器解耦）。

结构由二元二次型 Q(x,y)=Ax^2+Bxy+Cy^2 与双线性乘法律
(a,b)*(c,d) = (α ac+β ad+γ bc+δ bd, α' ac+β' ad+γ' bc+δ' bd)
的整系数表示。所有性质都用多项式恒等式精确验证：
系数表是 {指数元组: 整数或 Fraction}，零多项式是空表。
"""
from fractions import Fraction

# law = (α, β, γ, δ, α', β', γ', δ')


def _clean(p):
    return {k: v for k, v in p.items() if v}


def add(p, q):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, 0) + v
    return _clean(out)


def scale(p, c):
    return _clean({k: v * c for k, v in p.items()}) if c else {}


def mul(p, q):
    if not p or not q:
        return {}
    out = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            key = tuple(a + b for a, b in zip(e1, e2))
            out[key] = out.get(key, 0) + c1 * c2
    return _clean(out)


def const(c, n):
    return {(0,) * n: c} if c else {}


def var_poly(i, n):
    exp = [0] * n
    exp[i] = 1
    return {tuple(exp): 1}


def lin(coeffs, polys):
    out = {}
    for c, p in zip(coeffs, polys):
        out = add(out, scale(p, c))
    return out


def qpoly(form, x, y):
    a, b, c = form
    return lin([a, b, c], [mul(x, x), mul(x, y), mul(y, y)])


def law_pair(law, left, right):
    """left、right 是同一批变量上的两对多项式，返回乘积这一对。"""
    (a, b), (c, d) = left, right
    ac, ad, bc, bd = mul(a, c), mul(a, d), mul(b, c), mul(b, d)
    return (lin(law[0:4], [ac, ad, bc, bd]), lin(law[4:8], [ac, ad, bc, bd]))


def vars_pair(start, n):
    return (var_poly(start, n), var_poly(start + 1, n))


def positive_definite(form):
    a, b, c = form
    return a > 0 and 4 * a * c - b * b > 0


def norm_multiplicative(form, law):
    left = vars_pair(0, 4)
    right = vars_pair(2, 4)
    product = law_pair(law, left, right)
    return qpoly(form, *product) == mul(qpoly(form, *left), qpoly(form, *right))


def commutative(law):
    left = vars_pair(0, 4)
    right = vars_pair(2, 4)
    return law_pair(law, left, right) == law_pair(law, right, left)


def associative(law):
    x = vars_pair(0, 6)
    y = vars_pair(2, 6)
    z = vars_pair(4, 6)
    return law_pair(law, law_pair(law, x, y), z) == law_pair(law, x, law_pair(law, y, z))


def _const_pair(coords, n):
    return tuple(const(c, n) for c in coords)


def verify_unit(law, unit):
    """unit=(p,q)（可为 Fraction）满足 unit*x = x*unit = x 对一切 x。"""
    n = 2
    x = vars_pair(0, n)
    e = _const_pair(unit, n)
    return law_pair(law, e, x) == x and law_pair(law, x, e) == x


def verify_conjugation(form, law, matrix, unit):
    """J 为整系数线性对合，J(unit)=unit，且 x*J(x)=Q(x)*unit 恒成立，J≠id。"""
    (p, q, r, s) = matrix
    if (p, q, r, s) == (1, 0, 0, 1):
        return False
    if (p * p + q * r, p * q + q * s, r * p + s * r, r * q + s * s) != (1, 0, 0, 1):
        return False
    if (p * unit[0] + q * unit[1], r * unit[0] + s * unit[1]) != tuple(unit):
        return False
    n = 2
    x = vars_pair(0, n)
    jx = (lin([p, q], x), lin([r, s], x))
    qx = qpoly(form, *x)
    expected = (scale(qx, unit[0]), scale(qx, unit[1]))
    return law_pair(law, x, jx) == expected


def no_zero_divisors(form, law):
    """定理：正定性给出 Q(z)=0 iff z=0；范数可乘时 xy=0 蕴含 Q(x)Q(y)=0。"""
    return positive_definite(form) and norm_multiplicative(form, law)


def verify_equivalence(first, second, transport):
    """T: 第二组坐标 -> 第一组坐标（det=±1 的整数矩阵）把两个结构互相搬运。"""
    (a, b, c), law1 = first
    (a2, b2, c2), law2 = second
    (t11, t12), (t21, t22) = transport
    if abs(t11 * t22 - t12 * t21) != 1:
        return False
    n = 2
    x = vars_pair(0, n)
    mapped = (lin([t11, t12], x), lin([t21, t22], x))
    if qpoly((a2, b2, c2), *x) != qpoly((a, b, c), *mapped):
        return False
    n = 4
    v = vars_pair(0, n)
    w = vars_pair(2, n)
    transported = law_pair(law2, v, w)
    left = (lin([t11, t12], transported), lin([t21, t22], transported))
    mv = (lin([t11, t12], v), lin([t21, t22], v))
    mw = (lin([t11, t12], w), lin([t21, t22], w))
    return left == law_pair(law1, mv, mw)


def verify_structure(form, law):
    return {
        'positive_definite': positive_definite(form),
        'norm_multiplicative': norm_multiplicative(form, law),
        'commutative': commutative(law),
        'associative': associative(law),
    }
