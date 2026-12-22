"""平方和整除障碍的独立核验器（rule='residue_obstruction'）。

不导入任何搜索模块。节点以 JSON 多项式显式给出因子 A、B 与平方底 U、V；
核验器逐项精确重算恒等式、A>0、A=3 (mod 4) 与 gcd(U,V)=1，并要求文字
依据与由已验字段生成的文本逐字一致。

数学依据（初等数论）：A>0 且 A=3 (mod 4) 时，A 必有素因子 p=3 (mod 4)
（模 4 余 3 的正整数的 3 mod 4 素因子重数和为奇数）。若 p | U^2+V^2 且
gcd(U,V)=1，则 p 不同时整除 U、V，于是 (V*U^{-1})^2 = -1 (mod p)，
与 p=3 (mod 4) 时 -1 非剩余矛盾（由费马定理 t^(p-1)=1 而
(t^2)^((p-1)/2) = (-1)^((p-1)/2) = -1）。

节点字段（严格校验，篡改任一字段都会被拒）：
  通用: rule, kind, source, assumed_goal, basis, factor_a, square_u,
        square_v, positive, mod4, coprime
  kind='product'   另有 factor_b；源等式多项式 = A*B-(U^2+V^2)
  kind='shift'     另有 factor_b,left,right,shift,product_side；
                   源等式为 left=right，一侧 +shift = A*B，另一侧 +shift = U^2+V^2
  kind='dvd_const' 无 factor_b；源为 A | U^2+V^2 的整除原子（A 为常数模数）
  kind='dvd'       无 factor_b；源为 Predicate('divides', A, U^2+V^2)（A 可为变量多项式）
source 是扩展前提（gamma 加上 != 目标的等式假设，若 assumed_goal）的下标。
正性证据 positive: const / domain / ref(ref,const)
模 4 证据 mod4:    const / enum(modulus,residue,vars)（筛选只取自前提的
                   必要条件：等式、整除、gcd=1 的 mod 2 必要条件；
                   剩余类集合必须非空）
互素证据 coprime:  unit_const(which) / const / ref
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product as _cartesian
from math import gcd

from .statement import DOMAINS, add, mono, mul, power, show
from .qformula import Atom, FalseF, Predicate, atom, check_domain, free_vars as formula_vars, poly_from_json, poly_vars

_MAX_ENUM_VARS_4 = 6
_MAX_ENUM_VARS_8 = 5
_MAX_SHIFT_ABS = 10 ** 6


def _req(cond, msg):
    if not cond:
        raise ValueError(msg)


def _is_int_poly(p):
    return all(v.denominator == 1 for v in p.values())


def _const_int(p):
    if set(p) <= {''}:
        v = p.get('', Fraction(0))
        if v.denominator == 1:
            return int(v)
    return None


def _pred_parts(f):
    """Predicate 的 (name, polys)；非 Predicate 返回 None。"""
    if isinstance(f, Predicate):
        return f.name, f.polys
    return None


def _gcd_pair(f):
    """若 f 是 gcd(U,V)=1 的 Predicate，返回 (U,V)，否则 None。"""
    parts = _pred_parts(f)
    if parts is None:
        return None
    name, polys = parts
    if name != 'gcd':
        return None
    one = {'': Fraction(1)}
    if len(polys) == 3:
        if polys[2] != one:
            return None
        return polys[0], polys[1]
    return None


def _divides_pair(f):
    """若 f 是 Predicate('divides', A, S)，返回 (A,S)，否则 None。"""
    parts = _pred_parts(f)
    if parts is not None and parts[0] == 'divides' and len(parts[1]) == 2:
        return parts[1][0], parts[1][1]
    return None


def _canonical_int(raw, what='整数'):
    _req(isinstance(raw, str) and len(raw) <= 64, f'{what}应为规范整数字符串')
    try:
        v = int(raw)
    except ValueError:
        raise ValueError(f'{what}应为规范整数字符串') from None
    _req(str(v) == raw, f'{what}应为规范整数字符串')
    return v


# ---------------- 正性 ----------------

def _domain_positive(A, domain):
    if domain == 'natural':
        return bool(A) and all(v >= 0 for v in A.values()) and A.get('', Fraction(0)) > 0
    if domain == 'positive':
        return bool(A) and all(v >= 0 for v in A.values())
    return False


def _check_positive(ev, A, gamma, domain):
    _req(isinstance(ev, dict) and isinstance(ev.get('method'), str), '正性证据不合法')
    m = ev['method']
    if m == 'const':
        _req(set(ev) == {'method'}, 'const 正性证据字段不合法')
        c = _const_int(A)
        _req(c is not None and c > 0, 'A 不是正的整数常数')
        return
    if m == 'domain':
        _req(set(ev) == {'method'}, 'domain 正性证据字段不合法')
        _req(_domain_positive(A, domain), '该域下无法证明 A>0')
        return
    if m == 'ref':
        _req(set(ev) == {'method', 'ref', 'const'}, 'ref 正性证据字段不合法')
        i = ev['ref']
        _req(type(i) is int and 0 <= i < len(gamma), '正性引用无效')
        src = gamma[i]
        _req(isinstance(src, Atom) and src.op in ('>', '>='), '正性引用必须是严格/非负原子')
        k = _canonical_int(ev['const'], '正性偏移常数')
        want = add(A, {'': Fraction(1)}, -k) if k else dict(A)
        _req(src.p == want, '正性引用与 A 不匹配')
        _req((src.op == '>' and k >= 0) or (src.op == '>=' and k > 0),
             '正性引用的常数下界不足以推出 A>0')
        return
    raise ValueError('未知正性证据方法')


def _find_positive_evidence(A, gamma, domain):
    if not _is_int_poly(A):
        return None
    c = _const_int(A)
    if c is not None and c > 0:
        return {'method': 'const'}
    for i, g in enumerate(gamma):
        if not isinstance(g, Atom) or g.op not in ('>', '>='):
            continue
        diff = add(A, g.p, -1)
        k = _const_int(diff) if set(diff) <= {''} else None
        if k is None:
            continue
        if (g.op == '>' and k >= 0) or (g.op == '>=' and k > 0):
            return {'method': 'ref', 'ref': i, 'const': str(k)}
    if _domain_positive(A, domain):
        return {'method': 'domain'}
    return None


# ---------------- 模 4 ----------------

def _eval_mod(p, env, mod):
    total = 0
    for term, coeff in p.items():
        term_val = 1
        for ch in term:
            term_val = term_val * env[ch] % mod
        total = (total + int(coeff) * term_val) % mod
    return total


def _mod_filters(gamma, mod):
    """仅取自前提的必要模条件，返回 (filters, 涉及变量集)。"""
    filters, varset = [], set()
    for g in gamma:
        if isinstance(g, Atom) and g.op == '=' and _is_int_poly(g.p):
            filters.append(('eq', g.p, 0))
            varset.update(poly_vars(g.p))
        elif isinstance(g, Atom) and g.op == '|' and _is_int_poly(g.p) and g.modulus > 0 \
                and mod % g.modulus == 0:
            filters.append(('dvd', g.p, g.modulus))
            varset.update(poly_vars(g.p))
        else:
            pair = _gcd_pair(g)
            if pair is not None and all(_is_int_poly(p) for p in pair):
                filters.append(('cop2', pair[0], pair[1]))
                varset.update(poly_vars(pair[0]))
                varset.update(poly_vars(pair[1]))
                continue
            dpair = _divides_pair(g)
            if dpair is not None:
                k = _const_int(dpair[0])
                if k is not None and k > 0 and mod % k == 0 and _is_int_poly(dpair[1]):
                    filters.append(('dvd', dpair[1], k))
                    varset.update(poly_vars(dpair[1]))
    return filters, varset


def _check_mod4(ev, A, gamma):
    _req(isinstance(ev, dict) and isinstance(ev.get('method'), str), '模 4 证据不合法')
    m = ev['method']
    if m == 'const':
        _req(set(ev) == {'method', 'residue'} and ev['residue'] == '3', 'const 模证据不合法')
        c = _const_int(A)
        _req(c is not None and c % 4 == 3, 'A 不是模 4 余 3 的整数常数')
        return
    if m == 'enum':
        _req(set(ev) == {'method', 'modulus', 'residue', 'vars'} and ev['residue'] == '3',
             'enum 模证据不合法')
        mod = _canonical_int(ev['modulus'], '枚举模数')
        _req(mod in (4, 8), '枚举模数只允许 4 或 8')
        varlist = ev['vars']
        _req(isinstance(varlist, list)
             and all(isinstance(v, str) and len(v) == 1 and v.isalpha() and v.isascii()
                     for v in varlist)
             and varlist == sorted(set(varlist)), '枚举变量列表不合法')
        limit = _MAX_ENUM_VARS_4 if mod == 4 else _MAX_ENUM_VARS_8
        _req(len(varlist) <= limit, '枚举变量过多')
        filters, fvars = _mod_filters(gamma, mod)
        expected = sorted(set(poly_vars(A)) | fvars)
        _req(varlist == expected, '枚举变量与前提/A 不一致')
        _req(len(expected) <= limit, '枚举变量过多')
        survivors = 0
        for values in _cartesian(range(mod), repeat=len(varlist)):
            env = dict(zip(varlist, values))
            ok = True
            for f in filters:
                if f[0] == 'eq':
                    ok = _eval_mod(f[1], env, mod) == 0
                elif f[0] == 'dvd':
                    ok = _eval_mod(f[1], env, f[2]) == 0
                else:
                    ok = not (_eval_mod(f[1], env, 2) == 0 and _eval_mod(f[2], env, 2) == 0)
                if not ok:
                    break
            if not ok:
                continue
            survivors += 1
            _req(_eval_mod(A, env, 4) == 3, '并非所有可能剩余类都给出 A=3 (mod 4)')
        _req(survivors >= 1, '模类筛选为空，拒绝假晋升')
        return
    raise ValueError('未知模 4 证据方法')


def _find_mod4_evidence(A, gamma):
    if not _is_int_poly(A):
        return None
    c = _const_int(A)
    if c is not None:
        return {'method': 'const', 'residue': '3'} if c % 4 == 3 else None
    for mod in (4, 8):
        _, fvars = _mod_filters(gamma, mod)
        varlist = sorted(set(poly_vars(A)) | fvars)
        limit = _MAX_ENUM_VARS_4 if mod == 4 else _MAX_ENUM_VARS_8
        if len(varlist) > limit:
            continue
        ev = {'method': 'enum', 'modulus': str(mod), 'residue': '3', 'vars': varlist}
        try:
            _check_mod4(ev, A, gamma)
        except ValueError:
            continue
        return ev
    return None


# ---------------- 互素 ----------------

def _is_unit_const(p):
    return _const_int(p) in (1, -1)


def _check_coprime(ev, U, V, gamma):
    _req(isinstance(ev, dict) and isinstance(ev.get('method'), str), '互素证据不合法')
    m = ev['method']
    if m == 'unit_const':
        _req(set(ev) == {'method', 'which'}, 'unit_const 证据字段不合法')
        if ev['which'] == 'u':
            _req(_is_unit_const(U), 'U 不是 +-1 常数')
        elif ev['which'] == 'v':
            _req(_is_unit_const(V), 'V 不是 +-1 常数')
        else:
            raise ValueError('unit_const 的 which 不合法')
        return
    if m == 'const':
        _req(set(ev) == {'method'}, 'const 互素证据字段不合法')
        a, b = _const_int(U), _const_int(V)
        _req(a is not None and b is not None and gcd(abs(a), abs(b)) == 1,
             '两底数不是互素整数常数')
        return
    if m == 'ref':
        _req(set(ev) == {'method', 'ref'}, 'ref 互素证据字段不合法')
        i = ev['ref']
        _req(type(i) is int and 0 <= i < len(gamma), '互素引用无效')
        pair = _gcd_pair(gamma[i])
        _req(pair is not None, '互素引用不是 gcd=1 前提')
        _req(pair in ((U, V), (V, U)),
             '互素引用与两平方底不匹配')
        return
    raise ValueError('未知互素证据方法')


def _find_coprime_evidence(U, V, gamma):
    if not (_is_int_poly(U) and _is_int_poly(V)):
        return None
    if _is_unit_const(U):
        return {'method': 'unit_const', 'which': 'u'}
    if _is_unit_const(V):
        return {'method': 'unit_const', 'which': 'v'}
    a, b = _const_int(U), _const_int(V)
    if a is not None and b is not None and gcd(abs(a), abs(b)) == 1:
        return {'method': 'const'}
    for i, g in enumerate(gamma):
        pair = _gcd_pair(g)
        if pair is not None and pair in ((U, V), (V, U)):
            return {'method': 'ref', 'ref': i}
    return None


# ---------------- 文字依据 ----------------

def _basis_text(kind, source, assumed, A, B, U, V, positive, mod4, coprime,
                left=None, right=None, shift=None, product_side=None):
    au = f"({show(U)})^2+({show(V)})^2"
    if kind == 'dvd_const':
        ident = f'source premise {source} states {show(A)} | {au}'
    elif kind == 'dvd':
        ident = f'source premise {source} states divides({show(A)}, {au})'
    elif kind == 'product':
        ident = (f'source premise {source} gives, by exact polynomial expansion, '
                 f'({show(A)})*({show(B)}) = {au}')
    elif kind == 'shift':
        prod_side = left if product_side == 'left' else right
        sum_side = right if product_side == 'left' else left
        ident = (f'source premise {source} gives ({show(left)}) = ({show(right)}); '
                 f'adding the constant shift {shift} and expanding exactly gives '
                 f'({show(prod_side)})+({shift}) = ({show(A)})*({show(B)}) and '
                 f'({show(sum_side)})+({shift}) = {au}, hence '
                 f'({show(A)})*({show(B)}) = {au}')
    else:
        ident = 'exact polynomial identity bound to the source premise'
    return (
        f'residue_obstruction: {ident}; '
        f'{show(A)} > 0 by positive-evidence method {positive.get("method")}; '
        f'{show(A)} = 3 (mod 4) by mod4-evidence method {mod4.get("method")}; '
        f'gcd(({show(U)}),({show(V)})) = 1 by coprime-evidence method {coprime.get("method")}; '
        f'a positive integer congruent to 3 (mod 4) has a prime divisor p congruent to '
        f'3 (mod 4); p divides {show(A)} and hence {au}, p cannot divide both bases '
        f'by coprimality, so -1 would be a quadratic residue mod p, impossible for '
        f'p = 3 (mod 4) by Fermat little theorem; contradiction'
        + (' (the equality of the != goal is assumed)' if assumed else '')
    )


# ---------------- 主核验 ----------------

def _node_poly(data, params, what):
    p = poly_from_json(data)
    _req(set(poly_vars(p)) <= set(params), f'{what}含有作用域外的变量')
    _req(_is_int_poly(p), f'{what}必须是整系数多项式')
    return p


def verify(node, gamma, domain, goal):
    """独立重算并核验单个 residue_obstruction 节点；成功返回 True，否则抛 ValueError。"""
    try:
        return _verify(node, gamma, domain, goal)
    except ValueError:
        raise
    except Exception as e:  # 格式/类型错误统一拒绝
        raise ValueError(f'节点无法核验：{e}') from None


def _verify(node, gamma, domain, goal):
    _req(isinstance(domain, str) and domain in DOMAINS, '未知变量范围')
    _req(domain != 'real', 'residue_obstruction 需要整数类变量范围')
    _req(isinstance(gamma, (tuple, list)), 'gamma 应为公式元组/列表')
    gamma = tuple(gamma)
    check_domain(domain, goal, *gamma)
    assumed = False
    eff = list(gamma)
    if isinstance(goal, FalseF):
        pass
    elif isinstance(goal, Atom) and goal.op == '!=' and goal.modulus == 0:
        eff.append(atom(goal.p, '=', 0))
        assumed = True
    else:
        raise ValueError('该规则只能证明 FalseF 或 Atom != 目标')
    params = []
    for f in list(eff) + [goal]:
        for v in formula_vars(f):
            if v not in params:
                params.append(v)

    _req(isinstance(node, dict) and node.get('rule') == 'residue_obstruction',
         '节点规则不是 residue_obstruction')
    kind = node.get('kind')
    _req(kind in ('product', 'shift', 'dvd_const', 'dvd'), '节点 kind 不合法')
    common = {'rule', 'kind', 'source', 'assumed_goal', 'basis', 'factor_a',
              'square_u', 'square_v', 'positive', 'mod4', 'coprime'}
    if kind == 'product':
        want_fields = common | {'factor_b'}
    elif kind == 'shift':
        want_fields = common | {'factor_b', 'left', 'right', 'shift', 'product_side'}
    else:
        want_fields = common
    _req(set(node) == want_fields, '节点字段不合法')
    _req(node['assumed_goal'] is assumed, 'assumed_goal 与目标类型不匹配')
    _req(isinstance(node['basis'], str) and len(node['basis']) <= 8192, 'basis 不合法')
    source = node['source']
    _req(type(source) is int and 0 <= source < len(eff), 'source 引用无效')
    src = eff[source]

    A = _node_poly(node['factor_a'], params, '因子 A')
    U = _node_poly(node['square_u'], params, '平方底 U')
    V = _node_poly(node['square_v'], params, '平方底 V')
    _req(bool(U) or bool(V), '平方底不能同时为零')
    sumsq = add(power(U, 2), power(V, 2))
    B = left = right = None
    shift = None
    product_side = None
    if kind == 'dvd_const':
        _req(isinstance(src, Atom) and src.op == '|' and src.modulus > 0,
             'dvd_const 源必须是正模数整除原子')
        _req(A == {'': Fraction(src.modulus)}, 'A 与源整除模数不匹配')
        _req(src.p == sumsq, '源整除多项式与 U^2+V^2 不匹配')
    elif kind == 'dvd':
        pair = _divides_pair(src)
        _req(pair is not None, 'dvd 源必须是 Predicate divides')
        _req(pair[0] == A and pair[1] == sumsq,
             'A/平方和与源 Predicate divides 不匹配')
    else:
        B = _node_poly(node['factor_b'], params, '因子 B')
        _req(bool(B), '因子 B 不能为零')
        prod = mul(A, B)
        _req(isinstance(src, Atom) and src.op == '=', '源必须是等式原子')
        if kind == 'product':
            _req(src.p == add(prod, sumsq, -1), '源等式与 A*B-(U^2+V^2) 不匹配')
        else:
            left = _node_poly(node['left'], params, '左端')
            right = _node_poly(node['right'], params, '右端')
            _req(src.p == add(left, right, -1), '源等式与 left-right 不匹配')
            shift = _canonical_int(node['shift'], '常数偏移')
            _req(abs(shift) <= _MAX_SHIFT_ABS, '常数偏移超出界限')
            product_side = node['product_side']
            _req(product_side in ('left', 'right'), 'product_side 不合法')
            cp = {'': Fraction(shift)} if shift else {}
            if product_side == 'left':
                _req(add(left, cp) == prod and add(right, cp) == sumsq,
                     '偏移后恒等式不成立')
            else:
                _req(add(right, cp) == prod and add(left, cp) == sumsq,
                     '偏移后恒等式不成立')

    _check_positive(node['positive'], A, eff, domain)
    _check_mod4(node['mod4'], A, eff)
    _check_coprime(node['coprime'], U, V, eff)

    expected = _basis_text(kind, source, assumed, A, B, U, V,
                           node['positive'], node['mod4'], node['coprime'],
                           left=left, right=right, shift=shift,
                           product_side=product_side)
    _req(node['basis'] == expected, '文字依据与已验字段不一致')
    return True
