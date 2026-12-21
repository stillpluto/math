"""参数化标准族的符号恒等式核验（第三阶段）。

偶族 E_n: Q(s,t)=s²+nt²，乘法律 (ss'-ntt', st'+ts')；
奇族 O_m: Q(s,t)=s²+st+mt²，乘法律 (ss'-mtt', st'+ts'+tt')。
参数 n/m 作为多项式变量与坐标一起展开，恒等式对一切参数值成立，
因此这里的通过不是有限枚举结论，而是整族的代数验证。
另含奇族最深洞点的等距与平方恒等式、以及下界分解恒等式。
"""
from fractions import Fraction

from . import discocheck as dc


def _mul(p, q):
    return dc.mul(p, q)


def _add(*polys):
    out = {}
    for p in polys:
        out = dc.add(out, p)
    return out


def _scale(p, c):
    return dc.scale(p, c)


def _var(i, n):
    return dc.var_poly(i, n)


def _prod_even(left, right, param):
    (s, t), (s2, t2) = left, right
    return (_add(_mul(s, s2), _scale(_mul(param, _mul(t, t2)), -1)),
            _add(_mul(s, t2), _mul(t, s2)))


def _q_even(pair, param):
    return _add(_mul(pair[0], pair[0]), _mul(param, _mul(pair[1], pair[1])))


def _prod_odd(left, right, param):
    (s, t), (s2, t2) = left, right
    return (_add(_mul(s, s2), _scale(_mul(param, _mul(t, t2)), -1)),
            _add(_mul(s, t2), _mul(t, s2), _mul(t, t2)))


def _q_odd(pair, param):
    return _add(_mul(pair[0], pair[0]), _mul(pair[0], pair[1]),
                _mul(param, _mul(pair[1], pair[1])))


def _family_checks(prod, qform, conj):
    n = 5
    param = _var(4, n)
    left = (_var(0, n), _var(1, n))
    right = (_var(2, n), _var(3, n))
    checks = {
        'norm_multiplicative': qform(prod(left, right, param), param)
        == _mul(qform(left, param), qform(right, param)),
    }
    conj_pair = conj(left, param)
    product = prod(left, conj_pair, param)
    checks['conjugation'] = product[0] == qform(left, param) and not product[1]
    return checks


def _odd_circumcentre_checks():
    m = _var(0, 1)
    u = (m, _add(_scale(m, 2), dc.const(-1, 1)))
    scaled = _add(_scale(m, 4), dc.const(-1, 1))          # 4m-1
    point = (u[0], u[1])
    value = _q_odd(point, m)
    expected = _mul(_mul(m, m), scaled)                    # m²(4m-1)
    checks = {'centre_value': value == expected}
    for label, vertex in (('e1', (scaled, dc.const(0, 1))),
                          ('e2', (dc.const(0, 1), scaled))):
        shifted = (_add(u[0], _scale(vertex[0], -1)), _add(u[1], _scale(vertex[1], -1)))
        checks[f'equidistant_{label}'] = _q_odd(shifted, m) == value
    return checks


def _odd_lower_identity():
    a, b, m = _var(0, 3), _var(1, 3), _var(2, 3)
    lhs = _add(_q_odd((a, b), m), _scale(a, -1), _scale(_mul(m, b), -1))
    half = _scale(_add(b, dc.const(-1, 3)), Fraction(1, 2))
    square = _mul(_add(a, half), _add(a, half))
    rest = _scale(_mul(_add(b, dc.const(-1, 3)),
                        _add(_scale(_mul(_add(_scale(m, 4), dc.const(-1, 3)), b), 1),
                             dc.const(1, 3))), Fraction(1, 4))
    return lhs == _add(square, rest)


def _point_values():
    half = dc.const(Fraction(1, 2), 3)
    neg_half = dc.const(Fraction(-1, 2), 3)
    param = _var(2, 3)
    even = _q_even((half, half), param)
    even_expected = _scale(_add(param, dc.const(1, 3)), Fraction(1, 4))
    odd = _q_odd((half, neg_half), param)
    odd_expected = _scale(param, Fraction(1, 4))
    return {'even_half_point': even == even_expected,
            'odd_half_point': odd == odd_expected}


def verify_families():
    results = {}
    results['even'] = _family_checks(
        _prod_even, _q_even, lambda pair, p: (pair[0], _scale(pair[1], -1)))
    results['odd'] = _family_checks(
        _prod_odd, _q_odd, lambda pair, p: (_add(pair[0], pair[1]), _scale(pair[1], -1)))
    results['odd_circumcentre'] = _odd_circumcentre_checks()
    results['odd_lower_identity'] = {'identity': _odd_lower_identity()}
    results['point_values'] = _point_values()
    flat = {}
    for group, checks in results.items():
        for name, ok in checks.items():
            flat[f'{group}.{name}'] = bool(ok)
    return flat


if __name__ == '__main__':
    import json
    print(json.dumps(verify_families(), ensure_ascii=False, indent=1))
