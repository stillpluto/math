"""有限计数碰撞的独立核验（rule='finite_collision'，E2）。

只重算证书，不导入搜索模块。目标须在剥离全称前缀与蕴含前缀后为
``∃a∃b. body``，body 合取叶恰含：a、b 的上界 ``a<=U``、``b<=U``
（U 为外部参数的整系数多项式）、不同性 ``a!=b``、碰撞
``K | F(b)-F(a)``（K 为外部参数多项式或正常数模数，F 为以 a 为变量、
系数只含外部参数的非恒整系数多项式）；可另含平凡下界 ``0<=a``、
``0<=b``。节点可出现在任意证明深度（普通量词子目标），不限顶层。
大小义务须由前提（gamma 与蕴含前件中的原子）逐条给出：
``K>0`` 与 ``K<=U``（域大小 U+1 严格大于余数个数 K；等势 K=U+1、
越界或缺失任一义务均拒绝）。映射、界、模数、差式与量词前缀全部由
证书提议、核验端从原题重算核对，证书自报不作依据；Lean 端另以
列表归纳引理（lean_replay/FiniteCount.lean）重证。

仅自然数域（区间 [0,U] 的列表长度为 U+1）；拒绝只意味着该充分
核验未通过，不解释为命题为假或无初等证明。
"""
from __future__ import annotations

from fractions import Fraction

from .statement import add, mono, mul, scale
from .qformula import (Atom, And, Exists, ForAll, Imp, Predicate,
                       check_domain, poly_from_json, poly_vars)

_MAX_FLAT = 32
_ONE = {'': Fraction(1)}


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _int_poly(p, what):
    _req(all(c.denominator == 1 for c in p.values()), f'{what}必须为整系数多项式')
    return p


def _rename(p, src, dst):
    out = {}
    for mono_key, coeff in p.items():
        key = ''.join(dst if ch == src else ch for ch in mono_key)
        key = ''.join(sorted(key))
        out[key] = out.get(key, Fraction(0)) + coeff
    return {k: v for k, v in out.items() if v}


def _ratio(p, q):
    """p 是否为 q 的非零有理倍；是则返回倍数，否则 None。"""
    if not q or not p or set(p) != set(q):
        return None
    k = None
    for key in q:
        r = p[key] / q[key]
        if k is None:
            k = r
        elif r != k:
            return None
    return k


def _atoms_of(f, out):
    if isinstance(f, And):
        _atoms_of(f.left, out)
        _atoms_of(f.right, out)
    elif isinstance(f, Atom):
        out.append(f)
    return out


def _strip(gamma, params, goal):
    """剥离 ∀ 前缀（记入 universals）与 → 前缀（记入新前提），返回其余。"""
    universals = []
    gamma_all = list(gamma)
    cur = goal
    while isinstance(cur, ForAll):
        _req(cur.var not in params and cur.var not in universals,
             'finite_collision 全称变量与参数重复')
        universals.append(cur.var)
        cur = cur.body
    imp_count = 0
    while isinstance(cur, Imp):
        gamma_all.append(cur.left)
        imp_count += 1
        cur = cur.right
        _req(imp_count <= 4, 'finite_collision 蕴含前缀过长')
    params_all = tuple(params) + tuple(universals)
    return cur, params_all, tuple(gamma_all), universals, imp_count


def _leaves(body):
    out = []

    def rec(f):
        if isinstance(f, And):
            rec(f.left)
            rec(f.right)
        else:
            out.append(f)

    rec(body)
    _req(len(out) <= _MAX_FLAT, 'finite_collision 目标合取叶过多')
    return out


def _shape_eq(actual, expected):
    """严格结构相等：叶须为真 int（type 恰为 int，拒绝 bool 的 0==False）、
    内节点须为恰二元 list，逐项比较，不用 Python 的 0==False 宽松相等。"""
    if type(expected) is int:
        return type(actual) is int and actual == expected
    return isinstance(actual, list) and len(actual) == 2 \
        and _shape_eq(actual[0], expected[0]) \
        and _shape_eq(actual[1], expected[1])


def _body_shape(body):
    """按原 And 树（左结合）记录合取形状：叶为序号，内节点为 [左, 右]。"""
    counter = [0]

    def rec(f):
        if isinstance(f, And):
            return [rec(f.left), rec(f.right)]
        i = counter[0]
        counter[0] += 1
        return i

    return rec(body)


def shape(gamma, params, goal):
    """重算目标形状：(universals, imp_count, params_all, gamma_all, a, b,
    leaves, body_shape, high, modulus, dividend)。"""
    cur, params_all, gamma_all, universals, imp_count = _strip(
        tuple(gamma), tuple(params), goal)
    _req(isinstance(cur, Exists), 'finite_collision 目标须为双存在量词结论')
    a = cur.var
    _req(isinstance(cur.body, Exists), 'finite_collision 须恰有两个存在量词')
    b = cur.body.var
    _req(a != b and a not in params_all and b not in params_all,
         'finite_collision 存在变量须互异且不在参数中')
    leaves = _leaves(cur.body.body)
    high = None
    modulus = None
    dividend = None
    seen = {'bound_a': 0, 'bound_b': 0, 'distinct': 0, 'collision': 0,
            'lower': 0}
    for leaf in leaves:
        if isinstance(leaf, Predicate) and leaf.name == 'divides':
            seen['collision'] += 1
            _req(seen['collision'] == 1, 'finite_collision 碰撞叶重复')
            modulus, dividend = leaf.polys
        elif isinstance(leaf, Atom) and leaf.op == '|':
            seen['collision'] += 1
            _req(seen['collision'] == 1, 'finite_collision 碰撞叶重复')
            modulus = {'': Fraction(leaf.modulus)}
            dividend = leaf.p
        elif isinstance(leaf, Atom) and leaf.op == '!=':
            k = _ratio(leaf.p, add(mono(a), mono(b), -1))
            _req(k is not None, 'finite_collision 不同性叶须为 a-b 的倍式')
            seen['distinct'] += 1
        elif isinstance(leaf, Atom) and leaf.op in ('>=', '>'):
            # 上界叶: U-a>=0（U 由叶重算，稍后统一）；下界叶: a>=0 或 b>=0
            if leaf.op == '>=' and _ratio(leaf.p, mono(a)) is not None \
                    and _ratio(leaf.p, mono(a)) > 0:
                seen['lower'] += 1
                continue
            if leaf.op == '>=' and _ratio(leaf.p, mono(b)) is not None \
                    and _ratio(leaf.p, mono(b)) > 0:
                seen['lower'] += 1
                continue
            # 上界叶 p = c*(U-var)（c>0，U 不含 a/b）：c=-p[var]，U=p 去 var 项后除以 c
            _req(leaf.op == '>=', 'finite_collision 上界叶须为非严格')
            done = False
            for var, tag in ((a, 'bound_a'), (b, 'bound_b')):
                coeff = -leaf.p.get(var, Fraction(0))
                if coeff <= 0:
                    continue
                u_cand = {key: val / coeff for key, val in leaf.p.items()
                          if key != var}
                target = add(u_cand, mono(var), -1)
                r = _ratio(leaf.p, target)
                if r is None or r <= 0:
                    continue
                if high is None:
                    high = u_cand
                _req(high == u_cand,
                     'finite_collision 两上界叶导出的域上界不一致')
                seen[tag] += 1
                done = True
                break
            _req(done, 'finite_collision 含意料外的序叶')
        else:
            _req(False, 'finite_collision 含意料外的目标叶')
    _req(seen['bound_a'] == 1 and seen['bound_b'] == 1
         and seen['distinct'] == 1 and seen['collision'] == 1,
         'finite_collision 义务叶须恰为双上界、不同性与碰撞各一')
    _req(seen['lower'] <= 2, 'finite_collision 下界叶过多')
    _req(high is not None and modulus is not None and dividend is not None,
         'finite_collision 未重算出界或模数')
    return {'universals': universals, 'imp_count': imp_count,
            'params_all': params_all, 'gamma_all': gamma_all,
            'a': a, 'b': b, 'leaves': leaves,
            'body_shape': _body_shape(cur.body.body), 'high': high,
            'modulus': modulus, 'dividend': dividend}


def _size_atoms(gamma_all):
    atoms = []
    for f in gamma_all:
        _atoms_of(f, atoms)
    return atoms


def _has_size(gamma_all, high, modulus):
    """前提须逐条给出 K>0（常量模数 >0 自明）与 K<=U（U-K 为零多项式时
    两界恒等，严格差 U+1>K 由多项式恒等给出，不需前提原子）。"""
    atoms = _size_atoms(gamma_all)
    diff = add(high, modulus, -1)  # U-K
    size_ok = not diff
    pos_ok = bool(modulus) and set(modulus) == {''} \
        and modulus[''] >= 1 and modulus[''].denominator == 1
    k_minus_one = add(modulus, _ONE, -1)
    for at in atoms:
        if at.modulus:
            continue
        r = _ratio(at.p, diff) if diff else None
        if r is not None and r > 0 and at.op in ('>=', '>'):
            size_ok = True
        if at.op == '>' and _ratio(at.p, modulus) is not None \
                and _ratio(at.p, modulus) > 0:
            pos_ok = True
        if at.op in ('>=', '>') and k_minus_one:
            r2 = _ratio(at.p, k_minus_one)
            if r2 is not None and r2 > 0:
                pos_ok = True
    if not pos_ok and len(modulus) == 1:
        # 单项式模数（系数为正）且其每个变量都有正性原子时，乘积为正
        (mono_key, coeff), = modulus.items()
        if coeff > 0 and mono_key:
            pos_vars = set()
            for at in atoms:
                if at.modulus:
                    continue
                for v in set(mono_key):
                    if at.op == '>' and _ratio(at.p, mono(v)) is not None \
                            and _ratio(at.p, mono(v)) > 0:
                        pos_vars.add(v)
                    if at.op == '>=' and _ratio(
                            at.p, add(mono(v), _ONE, -1)) is not None \
                            and _ratio(at.p, add(mono(v), _ONE, -1)) > 0:
                        pos_vars.add(v)
            if set(mono_key) <= pos_vars:
                pos_ok = True
    return size_ok, pos_ok


def verify(node, gamma, params, goal, domain):
    """重放 finite_collision 节点；成功返回 True，否则抛 ValueError。"""
    try:
        return _verify_inner(node, gamma, params, goal, domain) is True
    except _Bad as e:
        raise ValueError(str(e)) from None
    except ValueError:
        raise
    except Exception as e:
        raise ValueError(f'证书无法核验：{e}') from None


def _verify_inner(node, gamma, params, goal, domain):
    _req(isinstance(domain, str) and domain == 'natural',
         'finite_collision 只适用于自然数域')
    _req(isinstance(node, dict)
         and set(node) == {'rule', 'mapping', 'high', 'modulus',
                            'dividend', 'vars', 'universals',
                            'imp_count', 'body_leaves', 'body_shape'},
         'finite_collision 节点字段不合法')
    _req(node['rule'] == 'finite_collision', '规则名不符')
    check_domain(domain, goal)
    sh = shape(gamma, params, goal)
    a, b = sh['a'], sh['b']
    _req(node['vars'] == [a, b], 'finite_collision 见证变量与原题不符')
    _req(node['universals'] == sh['universals'],
         'finite_collision 全称前缀与原题不符')
    _req(type(node['imp_count']) is int
         and node['imp_count'] == sh['imp_count'],
         'finite_collision 蕴含前缀与原题不符')
    _req(type(node['body_leaves']) is int
         and node['body_leaves'] == len(sh['leaves']),
         'finite_collision body 叶数与原题不符')
    _req(_shape_eq(node['body_shape'], sh['body_shape']),
         'finite_collision body 合取树与原题不符')
    mapping = _int_poly(poly_from_json(node['mapping']), '映射')
    vars_m = set(poly_vars(mapping))
    _req(a in vars_m and vars_m - {a} <= set(sh['params_all']),
         'finite_collision 映射须以第一见证变量为变量、系数只含外部参数')
    _req(any(key.count(a) for key in mapping),
         'finite_collision 映射不能为常量')
    high = _int_poly(poly_from_json(node['high']), '域上界')
    modulus = _int_poly(poly_from_json(node['modulus']), '模数')
    dividend = _int_poly(poly_from_json(node['dividend']), '碰撞差式')
    _req(high == sh['high'], 'finite_collision 域上界与原题上界叶不符')
    _req(modulus == sh['modulus'], 'finite_collision 模数与原题碰撞叶不符')
    _req(dividend == sh['dividend'], 'finite_collision 差式与原题碰撞叶不符')
    _req(set(poly_vars(high)) <= set(sh['params_all'])
         and set(poly_vars(modulus)) <= set(sh['params_all']),
         'finite_collision 界与模数含有作用域外变量')
    fb = _rename(mapping, a, b)
    expect = add(fb, mapping, -1)
    _req(expect == dividend,
         'finite_collision 差式不等于 F(%s)-F(%s)' % (b, a))
    size_ok, pos_ok = _has_size(sh['gamma_all'], high, modulus)
    _req(size_ok, 'finite_collision 大小义务缺失或方向错误：须由前提给出 K<=U（严格差）')
    _req(pos_ok, 'finite_collision 正性义务缺失：须由前提给出 K>0')
    return True
