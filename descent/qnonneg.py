"""整系数一元多项式的非负证书。与见证形式、引理来源和搜索器无关。

在自然数上逐一核对 [0,S) 的值，再精确展开 P(S+m)，要求每个
系数非负。整数域还须对 P(-m) 重做同样的检查。只核验原式对应
的系数，证书内自报的多项式、域或尾部不能改变目标。
"""
from math import comb

from .qformula import Atom, poly_vars

MAX_DEGREE = 8
MAX_COEFF = 10 ** 6
MAX_SHIFT = 4096
RULES = {'natural': 'poly_nonneg_nat', 'integer': 'poly_nonneg_int'}


def _req(cond, msg):
    if not cond:
        raise ValueError(msg)


def _is_int(v):
    return type(v) is int


def coefficients(goal, params):
    """从当前作用域内的 P(x) >= 0 提取系数，多元式和有理系数不适用。"""
    if not isinstance(goal, Atom) or goal.op != '>=' or goal.modulus != 0:
        return None
    poly = goal.p
    names = poly_vars(poly)
    if len(names) != 1 or names[0] not in params:
        return None
    if any(len(m) > MAX_DEGREE or c.denominator != 1 or abs(c) > MAX_COEFF
           for m, c in poly.items()):
        return None
    return [int(poly.get(names[0] * i, 0)) for i in range(max(map(len, poly)) + 1)]


def trim(coeffs):
    out = list(coeffs)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def check_coeffs(raw, what='多项式系数'):
    """规范系数表：list[int] 低次到高次、末项非零（常数表除外）、有界。"""
    _req(type(raw) is list and 1 <= len(raw) <= MAX_DEGREE + 1,
         f'{what} 须为长度 1..{MAX_DEGREE + 1} 的 list[int]')
    for c in raw:
        _req(_is_int(c) and abs(c) <= MAX_COEFF,
             f'{what} 须为有界真整数（bool/浮点/非整数系数拒绝）')
    _req(len(raw) == 1 or raw[-1] != 0, f'{what} 末项须非零（规范修剪）')
    return list(raw)


def evaluate(coeffs, x):
    total = 0
    for c in reversed(coeffs):
        total = total * x + c
    return total


def shifted(coeffs, shift):
    """R(shift+m) 按 m 的展开系数（整数二项式展开）。"""
    deg = len(coeffs) - 1
    out = []
    for j in range(deg + 1):
        total = 0
        for k in range(j, deg + 1):
            total += coeffs[k] * comb(k, j) * shift ** (k - j)
        out.append(total)
    return trim(out)


# ---------------- 非负证书重放 ----------------

def _check_side(side, coeffs, want_side):
    _req(isinstance(side, dict)
         and set(side) == {'side', 'shift', 'prefix', 'tail'}, '半轴证书字段不合法')
    _req(side['side'] == want_side and type(side['side']) is str,
         f'半轴须按规范顺序为 {want_side}（截断/调包/重排拒绝）')
    shift = side['shift']
    _req(_is_int(shift) and 0 <= shift <= MAX_SHIFT, 'shift 须为有界真整数')
    prefix = side['prefix']
    _req(type(prefix) is list and len(prefix) == shift,
         '有限前缀长度须恰等于 shift（截断拒绝）')
    for i, v in enumerate(prefix):
        _req(_is_int(v), '前缀值须为真整数（bool/浮点拒绝）')
        _req(v == evaluate(coeffs, i), '前缀值与 R(i) 精确求值不一致（篡改拒绝）')
        _req(v >= 0, '前缀出现负值，非负证书不成立')
    tail = side['tail']
    _req(type(tail) is list and all(_is_int(v) for v in tail),
         '尾部系数须为真整数 list')
    expect = shifted(coeffs, shift)
    _req(tail == expect,
         '尾部系数与 R(shift+m) 二项式展开不一致（截断/改系数拒绝）')
    _req(all(v >= 0 for v in tail), '尾部系数须全部非负')


def check(poly_cert, coeffs, domain):
    """不匹配时抛出 ValueError，与旧代换证书使用同一套重放条件。"""
    _req(type(domain) is str and domain in RULES, '非负证书只支持自然数或整数')
    check_coeffs(coeffs)
    _req(isinstance(poly_cert, dict)
         and set(poly_cert) == {'kind', 'version', 'coeffs', 'domain', 'sides'},
         'poly_cert 字段不合法')
    _req(poly_cert['kind'] == RULES[domain]
         and type(poly_cert['kind']) is str, 'poly_cert kind 与域不符（调包拒绝）')
    _req(_is_int(poly_cert['version']) and poly_cert['version'] == 1,
         'poly_cert version 须为真整数 1')
    _req(type(poly_cert['domain']) is str and poly_cert['domain'] == domain,
         'poly_cert domain 与证书域不符')
    got = check_coeffs(poly_cert['coeffs'], 'poly_cert 系数')
    _req(got == list(coeffs), 'poly_cert 系数与原式抽取的 P 不一致（改系数拒绝）')
    sides = poly_cert['sides']
    _req(type(sides) is list, 'sides 须为 list')
    if domain == 'natural':
        _req(len(sides) == 1, '自然域非负证书须恰一条正半轴（截断/多余半轴拒绝）')
        _check_side(sides[0], list(coeffs), 'pos')
    else:
        _req(len(sides) == 2,
             '整数域非负证书须恰正负两条半轴（负半轴未覆盖拒绝）')
        _check_side(sides[0], list(coeffs), 'pos')
        neg = trim([c if i % 2 == 0 else -c for i, c in enumerate(coeffs)])
        _check_side(sides[1], neg, 'neg')
