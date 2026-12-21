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


# ---- 欧几里得覆盖证书（第二阶段） ----

def _frac(value):
    if isinstance(value, (list, tuple)):
        return Fraction(value[0], value[1])
    return Fraction(value)


def kappa(form):
    """Q(x,y) ≥ κ(x²+y²) 的有理下界：配方 Q≥((4AC-B²)/(4C))x² 且 Q≥((4AC-B²)/(4A))y²，
    两式相加除 2 得 κ=(4AC-B²)/(8·max(A,C))。要求正定。"""
    a, b, c = form
    if not positive_definite(form):
        raise ValueError('kappa 只对正定二次型成立')
    return Fraction(4 * a * c - b * b, 8 * max(a, c))


def _radius(kappa_value, bound):
    """最小正整数 R 使 R²κ ≥ bound；盒子外的格点距目标点两坐标差必 >R。"""
    bound = Fraction(bound)
    radius = 1
    while Fraction(radius * radius) * kappa_value < bound:
        radius += 1
    return radius


def q_eval(form, x, y):
    a, b, c = form
    x, y = _frac(x), _frac(y)
    return a * x * x + b * x * y + c * y * y


def verify_lower_bound(form, point, bound):
    """验证对所有整数格点 z 都有 Q(point-z) ≥ bound。

    无限格点由 κ 下界安全截断：目标点在 [0,1]² 内，盒外的 z 至少一坐标
    差 > R，从而 Q > κR² ≥ bound。
    """
    tx, ty = _frac(point[0]), _frac(point[1])
    if not (0 <= tx <= 1 and 0 <= ty <= 1):
        return False
    bound = _frac(bound)
    radius = _radius(kappa(form), bound)
    for zx in range(-radius, radius + 2):
        for zy in range(-radius, radius + 2):
            if q_eval(form, tx - zx, ty - zy) < bound:
                return False
    return True


def upper_bound(form, grid):
    """单位正方形均匀 grid×grid 细分后的精确上界：每格取最好的整数格点，
    Q(·-z) 是凸函数，故在矩形上的最大值在角点取得。"""
    if grid < 1:
        raise ValueError('grid 必须为正整数')
    candidates = [(x, y) for x in range(-1, 3) for y in range(-1, 3)]
    points = {}
    for i in range(grid + 1):
        for j in range(grid + 1):
            x, y = Fraction(i, grid), Fraction(j, grid)
            points[(i, j)] = {z: q_eval(form, x - z[0], y - z[1]) for z in candidates}
    best_overall = Fraction(0)
    for i in range(grid):
        for j in range(grid):
            corners = [(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)]
            best = min(max(points[c][z] for c in corners) for z in candidates)
            if best > best_overall:
                best_overall = best
    return best_overall


def verify_upper_bound(form, grid, claimed):
    return upper_bound(form, grid) <= _frac(claimed)


def verify_covering(form, grid):
    return upper_bound(form, grid) < 1


def _clip(poly, alpha, beta, gamma):
    """保留 αx+βy ≤ γ 半平面的多边形裁剪（精确有理插值）。"""
    if not poly:
        return poly
    out = []
    for i, cur in enumerate(poly):
        prev = poly[i - 1]
        cur_in = alpha * cur[0] + beta * cur[1] <= gamma
        prev_in = alpha * prev[0] + beta * prev[1] <= gamma
        if cur_in != prev_in:
            t = ((gamma - alpha * prev[0] - beta * prev[1])
                 / (alpha * (cur[0] - prev[0]) + beta * (cur[1] - prev[1])))
            out.append((prev[0] + t * (cur[0] - prev[0]),
                        prev[1] + t * (cur[1] - prev[1])))
        if cur_in:
            out.append(cur)
    return out


def voronoi_upper_bound(form):
    """精确覆盖半径平方：把单位正方形按最近格点分成 Voronoi 多边形，
    每格上 Q(·-z) 为凸函数，最大值在多边形顶点取得（有理精确枚举）。"""
    a, b, c = form

    def inner(u, v):
        return (a * u[0] * v[0] + Fraction(b, 2) * (u[0] * v[1] + u[1] * v[0])
                + c * u[1] * v[1])

    def q_of(u):
        return inner(u, u)

    square = [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)),
              (Fraction(1), Fraction(1)), (Fraction(0), Fraction(1))]
    # 中心范围自适应：最近格点距方内点 ≤ 上界 (A+C+|B|)/4，
    # 由 κ 下界得坐标范围；小形式时退化为原来的 [-2,3] 盒子附近
    bound = Fraction(a + c + abs(b), 4)
    kval = kappa(form)
    radius = 2
    while Fraction(radius * radius) * kval < bound:
        radius += 1
    centers = [(x, y) for x in range(-radius, radius + 2)
               for y in range(-radius, radius + 2)]
    best = Fraction(0)
    best_point = (Fraction(0), Fraction(0))
    for z in centers:
        cell = square
        for w in centers:
            if w == z:
                continue
            d = (z[0] - w[0], z[1] - w[1])
            alpha = inner((1, 0), d)
            beta = inner((0, 1), d)
            gamma = (q_of(z) - q_of(w)) / 2
            cell = _clip(cell, -alpha, -beta, -gamma)
            if not cell:
                break
        for vertex in cell:
            value = q_eval(form, vertex[0] - z[0], vertex[1] - z[1])
            if value > best:
                best, best_point = value, vertex
    return best, best_point


def verify_euclidean_certificate(cert):
    """整体复核一张分类证书：代数前提（单位元、共轭、结合、正定、范数可乘）
    逐项重验，再按声称的状态核对覆盖或否定证书。"""
    form = tuple(cert['form'])
    law = tuple(cert['law'])
    unit = tuple(_frac(v) for v in cert['unit'])
    matrix = (tuple(_frac(v) for v in cert['conjugation'])
              if cert['conjugation'] is not None else None)
    checks = verify_structure(form, law)
    if not (checks['positive_definite'] and checks['norm_multiplicative']
            and checks['associative']):
        return False
    if not verify_unit(law, unit):
        return False
    if cert['conjugation'] is None:
        if cert['status'] != 'UNKNOWN':
            return False
    elif not verify_conjugation(form, law, matrix, unit):
        return False
    bounds = cert['M']
    if not verify_lower_bound(form, bounds['lower_point'], bounds['lower']):
        return False
    if bounds.get('upper_method') == 'voronoi':
        exact, _point = voronoi_upper_bound(form)
        if _frac(bounds['upper']) != exact:
            return False
    elif not verify_upper_bound(form, bounds['grid'], bounds['upper']):
        return False
    covering = cert.get('covering')
    if covering is not None and not verify_upper_bound(form, covering['grid'],
                                                       covering['upper']):
        return False
    if cert['status'] == 'PROVED':
        return _frac(bounds['upper']) < 1 and cert['conjugation'] is not None
    if cert['status'] == 'DISPROVED':
        return verify_lower_bound(form, bounds['lower_point'], 1)
    return cert['status'] == 'UNKNOWN'
