"""带系数的半和半差归一化独立核验器（rule='half_obstruction'）。

数学依据：整数 x、y 同奇偶时 u=(x+y)/2、v=(x-y)/2 为整数（v 是有符号
整数，可为负数或零，绝不按正数处理），且 x=u+v、y=u-v。源方程经本原
归一后形如 ax*x^k+ay*y^k+az*z^m=0（ax、ay 为非零整数系数，k>=1；
z 缺省时 az 为常数项，m=0）。代入 x=u+v、y=u-v 在 Z 上展开，以
全部系数的内容（整数最大公约数）约去得到正规化方程；展开式在
ay=-ax（差）时每项含因子 v、ay=ax 且 k 为奇数（和）时每项含因子 u，
其余情形输出平凡因子 1。约分与乘积分解都由精确多项式恒等式复核。

下游同余消费：核验器以 u、v、z 为模 M 的剩余类枚举正规化方程
P*Q+az_norm*z^m=0 与已声明的附加前提（平移后的等式/整除原子）、
互质前提 gcd(x,y)=1 的平移过滤（任一素数 p|M 不同时整除 x、y，
亦不同时整除 u、v；后者由公约数整除 x、y 的初等论证导出）。枚举
无合法赋值时源系统在整数上无解。互质证据与同奇偶证据必须显式：
同奇偶或来自单个模偶数整除前提、或一对显式余数前提、或源方程与
已声明必要条件（等式、整除、互质的素数过滤）在小模数下的枚举；
枚举为空时拒绝晋升。

适用条件：整数类变量范围；源必须是等式原子；系数为整数常数；
新鲜坐标 u、v 不在 gamma/目标/外层参数的自由变量中；v_signed
须为 True。本模块不导入任何搜索模块。
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product as _product
from math import gcd
from string import ascii_letters

from .statement import DOMAINS, add, mono, mul, power, replace, scale, show
from .qformula import (Atom, FalseF, Not, Predicate, atom, check_domain, free_vars,
                       poly_from_json, poly_vars)

_MAX_MODULUS = 32
_MAX_DOWNSTREAM_ASSIGNMENTS = 262144
_MAX_EXPONENT = 32
_ONE = {'': Fraction(1)}


def _req(cond, msg):
    if not cond:
        raise ValueError(msg)


def _canonical_int(raw, what='整数'):
    _req(isinstance(raw, str) and len(raw) <= 64, f'{what}应为规范整数字符串')
    try:
        v = int(raw)
    except ValueError:
        raise ValueError(f'{what}应为规范整数字符串') from None
    _req(str(v) == raw, f'{what}应为规范整数字符串')
    return v


def _primitive(p):
    """有理多项式 -> 等价的整系数本原多项式（正的最小公倍分母、除内容）。"""
    if not p:
        return {}
    lcm = 1
    for v in p.values():
        v = Fraction(v)
        lcm = lcm * v.denominator // gcd(lcm, v.denominator)
    out = {k: Fraction(int(Fraction(v) * lcm)) for k, v in p.items() if Fraction(v)}
    if not out:
        return {}
    g = 0
    for v in out.values():
        g = gcd(g, abs(int(v)))
    if g > 1:
        out = {k: v / g for k, v in out.items()}
    return out


def _is_letter(v):
    return isinstance(v, str) and len(v) == 1 and v in ascii_letters


def _fresh_pair(scope):
    free = [c for c in ascii_letters if c not in scope]
    return (free[0], free[1]) if len(free) >= 2 else None


def _pattern_for(F, x, y, z):
    """本原多项式是否为 ax*x^k+ay*y^k+az*z^m（z=None 时 az 为常数项或 0）。"""
    if not (_is_letter(x) and _is_letter(y) and x != y):
        return None
    if z is not None and not (_is_letter(z) and z not in (x, y)):
        return None
    by_var, const = {}, None
    for mon, c in F.items():
        distinct = set(mon)
        if not mon:
            if const is not None:
                return None
            const = c
            continue
        if len(distinct) != 1:
            return None
        (var,) = tuple(distinct)
        if var in by_var:
            return None
        by_var[var] = (len(mon), c)
    if x not in by_var or y not in by_var:
        return None
    kx, ax = by_var[x]
    ky, ay = by_var[y]
    if kx != ky or kx < 1:
        return None
    rest = set(by_var) - {x, y}
    if z is None:
        if rest:
            return None
        return {'x': x, 'y': y, 'z': None, 'k': kx, 'm': 0,
                'ax': int(ax), 'ay': int(ay), 'az': int(const) if const else 0}
    if rest != {z} or const is not None:
        return None
    m, az = by_var[z]
    if m < 1:
        return None
    return {'x': x, 'y': y, 'z': z, 'k': kx, 'm': m,
            'ax': int(ax), 'ay': int(ay), 'az': int(az)}


def _patterns(F):
    F = _primitive(F)
    if not F:
        return []
    vs = sorted(set(poly_vars(F)))
    out = []
    for x, y in combinations(vs, 2):
        rest = [v for v in vs if v not in (x, y)]
        if not rest:
            pat = _pattern_for(F, x, y, None)
        elif len(rest) == 1:
            pat = _pattern_for(F, x, y, rest[0])
        else:
            continue
        if pat is not None:
            out.append(pat)
    return out


def _normalize(pat, u, v):
    """展开 x=u+v、y=u-v，约去全部系数的内容，输出正规化乘积。"""
    x, y, z = pat['x'], pat['y'], pat['z']
    k, ax, ay, az = pat['k'], pat['ax'], pat['ay'], pat['az']
    splus = add(mono(u), mono(v))
    sminus = add(mono(u), mono(v), -1)
    eraw = add(scale(power(splus, k), ax), scale(power(sminus, k), ay))
    if z is not None:
        zpoly = power(mono(z), pat['m'])
    else:
        zpoly = _ONE
    hraw = add(eraw, scale(zpoly, az)) if az else dict(eraw)
    g = 0
    for c in hraw.values():
        g = gcd(g, abs(int(c)))
    if g == 0:
        return None
    hnorm = scale(hraw, Fraction(1, g))
    enorm = scale(eraw, Fraction(1, g))
    if ay == -ax:
        pexp = mono(v)
    elif ay == ax and k % 2 == 1:
        pexp = mono(u)
    else:
        pexp = dict(_ONE)
    if pexp == _ONE:
        qpoly = dict(enorm)
    else:
        (t,) = tuple(pexp)
        qpoly = {}
        for mon, c in enorm.items():
            if t not in mon:
                return None
            rest = list(mon)
            rest.remove(t)
            qpoly[''.join(rest)] = c
    if mul(pexp, qpoly) != enorm:
        return None
    return {'content': g, 'P': pexp, 'Q': qpoly, 'E_norm': enorm,
            'H_norm': hnorm, 'az_norm': az // g}


def _is_int_poly(poly):
    return all(Fraction(c).denominator == 1 for c in poly.values())


def _eval_mod(poly, env, mod):
    total = 0
    for mon, coeff in poly.items():
        _req(Fraction(coeff).denominator == 1, '模枚举多项式必须为整系数')
        value = int(coeff) % mod
        for ch in mon:
            value = value * env[ch] % mod
        total = (total + value) % mod
    return total


def _prime_factors(n):
    out, d = [], 2
    value = abs(int(n))
    while d * d <= value:
        if value % d == 0:
            out.append(d)
            while value % d == 0:
                value //= d
        d += 1 if d == 2 else 2
    if value > 1:
        out.append(value)
    return tuple(out)


def _translate(poly, pat, u, v):
    p1 = replace(poly, pat['x'], add(mono(u), mono(v)))
    return replace(p1, pat['y'], add(mono(u), mono(v), -1))


def _is_gcd_xy(f, x, y):
    if not (isinstance(f, Predicate) and f.name == 'gcd' and len(f.polys) == 3):
        return False
    a, b, t = f.polys
    return t == _ONE and ((a == mono(x) and b == mono(y))
                          or (a == mono(y) and b == mono(x)))


def _coprime_ref(eff, x, y):
    for i, g in enumerate(eff):
        if _is_gcd_xy(g, x, y):
            return i
    return None


def _residue_info(at, x, y):
    """显式整除原子的同奇偶信息：('diff',None) 或 ('res',var,a mod 2)。

    前提须为整系数多项式且模数偶：此时多项式值必为偶数。写原多项式
    = c*本原形，c 为偶数时结论恒真（偶倍式一切赋值皆偶）而无奇偶
    信息，必须拒绝；c 为奇数时本原形的偶性等价于原多项式的偶性。
    """
    if not (isinstance(at, Atom) and at.op == '|' and at.modulus > 0
            and at.modulus % 2 == 0 and _is_int_poly(at.p)):
        return None
    prim = _primitive(at.p)
    if not prim:
        return None
    ratios = {Fraction(c) / prim[k] for k, c in at.p.items()}
    if len(ratios) != 1:
        return None
    (mult,) = tuple(ratios)
    if mult.denominator != 1 or int(mult) % 2 == 0:
        return None
    forms = [prim, scale(prim, -1)]
    diffs = [{x: Fraction(1), y: Fraction(-1)}, {x: Fraction(1), y: Fraction(1)}]
    if any(p in diffs for p in forms):
        return ('diff', None)
    for p in forms:
        for var in (x, y):
            if set(p) <= {var, ''} and p.get(var) == 1:
                return ('res', var, int(-p.get('', Fraction(0))) % 2)
    return None


def _explicit_parity(eff, x, y):
    """搜索侧候选：单个差整除前提，或同余数的一对显式余数前提。"""
    infos = []
    for i, g in enumerate(eff):
        info = _residue_info(g, x, y)
        if info is not None:
            infos.append((i, info))
    for i, info in infos:
        if info[0] == 'diff':
            return {'method': 'explicit', 'refs': [i]}
    for r in (0, 1):
        xi = next((i for i, inf in infos if inf == ('res', x, r)), None)
        yi = next((i for i, inf in infos if inf == ('res', y, r)), None)
        if xi is not None and yi is not None:
            return {'method': 'explicit', 'refs': [xi, yi]}
    return None


def _check_parity_explicit(parity, eff, x, y):
    refs = parity['refs']
    _req(isinstance(refs, list) and 1 <= len(refs) <= 32
         and all(type(i) is int for i in refs) and len(set(refs)) == len(refs),
         '显式同奇偶前提列表不合法')
    infos = []
    for i in refs:
        _req(0 <= i < len(eff), '显式同奇偶前提引用越界')
        info = _residue_info(eff[i], x, y)
        _req(info is not None, '显式同奇偶前提不是模偶数的差/余数整除原子')
        infos.append(info)
    if any(inf[0] == 'diff' for inf in infos):
        return
    res = {inf[1]: inf[2] for inf in infos if inf[0] == 'res'}
    _req(x in res and y in res and res[x] == res[y],
         '显式余数前提不足以推出 x、y 同奇偶')


def _parity_vars(pat):
    return [pat['x'], pat['y']] + ([pat['z']] if pat['z'] is not None else [])


def _check_parity_enum(parity, eff, source, pat):
    modulus = parity['modulus']
    _req(type(modulus) is int and modulus in (2, 4, 8), '同奇偶枚举模数不合法')
    _req(parity['vars'] == _parity_vars(pat), '同奇偶枚举变量集与源方程不符')
    refs = parity['premises']
    _req(isinstance(refs, list) and len(refs) <= 32
         and all(type(i) is int for i in refs) and len(set(refs)) == len(refs),
         '同奇偶枚举前提列表不合法')
    src_prim = _primitive(eff[source].p)
    srcvars = set(_parity_vars(pat))
    filters = []
    for i in refs:
        _req(0 <= i < len(eff) and i != source, '同奇偶枚举前提引用无效')
        g = eff[i]
        if isinstance(g, Atom) and g.op == '=':
            _req(set(poly_vars(g.p)) <= srcvars, '同奇偶枚举等式前提变量越界')
            filters.append(('eq', _primitive(g.p), modulus))
        elif isinstance(g, Atom) and g.op == '|':
            _req(g.modulus > 0 and modulus % g.modulus == 0 and _is_int_poly(g.p)
                 and set(poly_vars(g.p)) <= srcvars, '同奇偶枚举整除前提不合法')
            filters.append(('dvd', g.p, g.modulus))
        elif _is_gcd_xy(g, pat['x'], pat['y']):
            filters.append(('gcd', None, None))
        else:
            _req(False, '同奇偶枚举前提类型不合法')
    legal = 0
    primes = _prime_factors(modulus)
    for values in _product(range(modulus), repeat=len(parity['vars'])):
        env = dict(zip(parity['vars'], values))
        if _eval_mod(src_prim, env, modulus) != 0:
            continue
        ok = True
        for kind, poly, meta in filters:
            if kind == 'eq':
                ok = _eval_mod(poly, env, modulus) == 0
            elif kind == 'dvd':
                ok = _eval_mod(poly, env, meta) == 0
            else:
                ok = not any(env[pat['x']] % p == 0 and env[pat['y']] % p == 0
                             for p in primes)
            if not ok:
                break
        if not ok:
            continue
        legal += 1
        _req(env[pat['x']] % 2 == env[pat['y']] % 2,
             '枚举剩余类中存在 x、y 奇偶不同的合法赋值')
    _req(legal >= 1, '同奇偶枚举合法剩余类为空，不晋升')


def _check_parity(parity, eff, source, pat):
    _req(isinstance(parity, dict), '同奇偶证据不合法')
    if parity.get('method') == 'explicit':
        _req(set(parity) == {'method', 'refs'}, '显式同奇偶证据字段不合法')
        _check_parity_explicit(parity, eff, pat['x'], pat['y'])
    elif parity.get('method') == 'enum':
        _req(set(parity) == {'method', 'modulus', 'vars', 'premises'},
             '枚举同奇偶证据字段不合法')
        _check_parity_enum(parity, eff, source, pat)
    else:
        _req(False, '未知同奇偶证据方法')


def _check_coprime(cop, eff, x, y):
    _req(isinstance(cop, dict), '互质证据不合法')
    if cop.get('method') == 'none':
        _req(set(cop) == {'method'}, '无互质证据字段不合法')
        return None
    _req(cop.get('method') == 'ref' and set(cop) == {'method', 'ref'},
         '互质证据字段不合法')
    i = cop['ref']
    _req(type(i) is int and 0 <= i < len(eff) and _is_gcd_xy(eff[i], x, y),
         '互质引用不是 gcd(x,y)=1 前提')
    return i


def _downstream_legal_exists(norm, pat, u, v, eff, modulus, premise_refs, cop_ref):
    """正规化方程与平移过滤在模 modulus 下是否有合法赋值（前提须已验形式）。"""
    srcvars = set(_parity_vars(pat))
    # 下游实际消费正规化乘积 P*Q（加回 z^m 项后与展开的 H_norm 恒等）
    zpoly = power(mono(pat['z']), pat['m']) if pat['z'] is not None else _ONE
    eq_poly = add(mul(norm['P'], norm['Q']), scale(zpoly, norm['az_norm'])) \
        if norm['az_norm'] else mul(norm['P'], norm['Q'])
    _req(eq_poly == norm['H_norm'], '正规化乘积与展开式不符')
    filters = [(eq_poly, modulus)]
    for i in premise_refs:
        at = eff[i]
        _req(isinstance(at, Atom), '下游前提必须是等式或整除原子')
        trans = _translate(at.p, pat, u, v)
        if at.op == '=':
            filters.append((_primitive(trans), modulus))
        elif at.op == '|':
            _req(_is_int_poly(trans) and modulus % at.modulus == 0,
                 '下游整除前提模数不被枚举模数覆盖')
            filters.append((trans, at.modulus))
        else:
            _req(False, '下游前提必须是等式或整除原子')
    varnames = [u, v] + ([pat['z']] if pat['z'] is not None else [])
    _req(not (set(poly_vars(norm['H_norm'])) - set(varnames)),
         '正规化方程含有作用域外的变量')
    for _i in premise_refs:
        _req(set(poly_vars(eff[_i].p)) <= srcvars, '下游前提变量越界')
    primes = _prime_factors(modulus) if cop_ref is not None else ()
    for values in _product(range(modulus), repeat=len(varnames)):
        env = dict(zip(varnames, values))
        if any(_eval_mod(poly, env, meta) != 0 for poly, meta in filters):
            continue
        if cop_ref is not None:
            bad = False
            for p in primes:
                if env[u] % p == 0 and env[v] % p == 0:
                    bad = True
                    break
                if (env[u] + env[v]) % p == 0 and (env[u] - env[v]) % p == 0:
                    bad = True
                    break
            if bad:
                continue
        return True
    return False


def _basis_text(source, assumed, pat, u, v, parity, coprime, content, ppoly,
                qpoly, az_norm, downstream):
    x, y, z = pat['x'], pat['y'], pat['z']
    zterm = f"{z}^{pat['m']}" if z is not None else '1'
    rhs = f"({az_norm})*{zterm}" if az_norm else '0'
    pm = parity.get('method')
    ptxt = (f"explicit premise refs {parity.get('refs')}" if pm == 'explicit'
            else f"enum modulus {parity.get('modulus')} vars {parity.get('vars')} "
                 f"premises {parity.get('premises')}")
    cm = coprime.get('method')
    ctxt = 'none' if cm == 'none' else f"ref {coprime.get('ref')}"
    return (
        f'half_obstruction: source premise {source} '
        f'{"(goal equality assumed)" if assumed else "(gamma equality)"} gives '
        f'({pat["ax"]})*{x}^{pat["k"]}+({pat["ay"]})*{y}^{pat["k"]}'
        f'+({pat["az"]})*{zterm}=0; '
        f'x=({u})+({v}) and y=({u})-({v}) for fresh signed integer coordinates '
        f'u={u}, v={v} (v_signed: no positivity assumed for v), justified by '
        f'parity evidence method {pm} ({ptxt}); gcd(x,y)=1 evidence method {cm} '
        f'({ctxt}); expanding exactly and dividing by integer content {content} '
        f'gives ({show(ppoly)})*({show(qpoly)})+{rhs}=0 as the normalized '
        f'equation; downstream congruence modulo {downstream.get("modulus")} '
        f'with premises {downstream.get("premises")} has no legal assignment '
        f'for the normalized product, hence the source system has no integer '
        f'solution; contradiction'
        + (' (the equality of the != goal is assumed)' if assumed else '')
    )


def verify(node, gamma, domain, goal, params=()):
    """独立重算：成功返回 True，否则抛 ValueError。不调用搜索。"""
    try:
        return _verify_inner(node, gamma, domain, goal, params)
    except ValueError:
        raise
    except Exception as e:
        raise ValueError(f'半和半差节点无法核验：{e}') from None


def _verify_inner(node, gamma, domain, goal, params):
    _req(isinstance(domain, str) and domain in DOMAINS, '未知变量范围')
    _req(domain != 'real', '半和半差归一化需要整数类变量范围')
    _req(isinstance(gamma, (tuple, list)) and len(gamma) <= 64, 'gamma 应为公式元组')
    gamma = tuple(gamma)
    if gamma:
        check_domain(domain, goal, *gamma)
    else:
        check_domain(domain, goal)
    assumed = False
    eff = list(gamma)
    if isinstance(goal, FalseF):
        pass
    elif isinstance(goal, Atom) and goal.op == '!=' and goal.modulus == 0:
        eff.append(atom(goal.p, '='))
        assumed = True
    elif isinstance(goal, Not) and isinstance(goal.sub, Atom) \
            and goal.sub.op == '=' and goal.sub.modulus == 0:
        eff.append(atom(goal.sub.p, '='))
        assumed = True
    else:
        raise ValueError('half_obstruction 仅支持 FalseF、Atom != 或 ¬(Atom =) 目标')
    eff = tuple(eff)

    fields = {'rule', 'source', 'assumed_goal', 'x', 'y', 'z', 'k', 'm', 'coeffs',
              'u', 'v', 'v_signed', 'parity', 'coprime', 'content', 'factors',
              'downstream', 'basis'}
    _req(isinstance(node, dict) and node.get('rule') == 'half_obstruction'
         and set(node) == fields, '证明节点字段不合法')
    _req(node['assumed_goal'] is assumed, 'assumed_goal 与目标类型不匹配')
    source = node['source']
    _req(type(source) is int and 0 <= source < len(eff), 'source 引用无效')
    src = eff[source]
    _req(isinstance(src, Atom) and src.op == '=' and src.modulus == 0,
         'source 必须是等式原子')
    x, y, z = node['x'], node['y'], node['z']
    _req(_is_letter(x) and _is_letter(y) and x != y, 'x、y 必须是不同单字母变量')
    _req(z is None or _is_letter(z), 'z 必须是单字母变量或 None')
    k, m = node['k'], node['m']
    if z is None:
        _req(type(m) is int and m == 0, '无 z 时 m 必须为 0')
    else:
        _req(type(m) is int and 1 <= m <= _MAX_EXPONENT, '指数不合法')
    _req(type(k) is int and 1 <= k <= _MAX_EXPONENT, '指数不合法')
    _req(isinstance(node['coeffs'], list) and len(node['coeffs']) == 3,
         'coeffs 必须是三个整数构成的列表')
    ax = _canonical_int(node['coeffs'][0], '系数 ax')
    ay = _canonical_int(node['coeffs'][1], '系数 ay')
    az = _canonical_int(node['coeffs'][2], '系数 az')
    _req(ax != 0 and ay != 0, 'x、y 系数不能为零')
    pat = _pattern_for(_primitive(src.p), x, y, z)
    _req(pat is not None, '源方程不是 x^k±y^k=c*z^m 形状（同指数纯幂三项）')
    _req(pat['k'] == k and pat['m'] == m
         and (pat['ax'], pat['ay'], pat['az']) == (ax, ay, az),
         '节点指数或系数与源方程重算不符')

    scope = set()
    for f in list(eff) + [goal]:
        scope.update(free_vars(f))
    for p_ in params or ():
        if isinstance(p_, str):
            scope.add(p_)
    scope.update({x, y} | ({z} if z else set()))
    u, v = node['u'], node['v']
    _req(_is_letter(u) and _is_letter(v) and u != v, 'u、v 必须是不同单字母变量')
    _req(u not in scope and v not in scope, 'u、v 必须是作用域外的新鲜变量')
    _req(node['v_signed'] is True, 'v 必须声明为有符号坐标（不得当作正数）')

    content = _canonical_int(node['content'], '内容约数')
    _req(content > 0, '内容约数必须为正')
    norm = _normalize(pat, u, v)
    _req(norm is not None, '展开后无法整除约公因子')
    _req(content == norm['content'], '内容约数与重算不符')
    factors = node['factors']
    _req(isinstance(factors, list) and len(factors) == 2, 'factors 必须是两个多项式')
    polys = []
    for data in factors:
        p = poly_from_json(data)
        _req(set(poly_vars(p)) <= {u, v}, '正规化乘积因子含有作用域外的变量')
        _req(all(c.denominator == 1 for c in p.values()), '乘积因子必须是整系数多项式')
        polys.append(p)
    _req(polys == [norm['P'], norm['Q']], '正规化乘积因子与重算不符')
    _req(bool(polys[0]) and bool(polys[1]), '正规化乘积因子不能为零')
    _req(mul(polys[0], polys[1]) == norm['E_norm'], '乘积与展开式不符')

    _check_parity(node['parity'], eff, source, pat)
    cop_ref = _check_coprime(node['coprime'], eff, x, y)

    down = node['downstream']
    _req(isinstance(down, dict) and set(down) == {'kind', 'modulus', 'premises'}
         and down.get('kind') == 'congruence', 'downstream 字段不合法')
    modulus = down['modulus']
    _req(type(modulus) is int and 2 <= modulus <= _MAX_MODULUS, '下游模数不合法')
    premises = down['premises']
    _req(isinstance(premises, list) and len(premises) <= 32
         and all(type(i) is int for i in premises)
         and len(set(premises)) == len(premises), '下游前提列表不合法')
    srcvars = set(_parity_vars(pat))
    for i in premises:
        _req(0 <= i < len(eff) and i != source, '下游前提引用无效')
        at = eff[i]
        _req(isinstance(at, Atom) and set(poly_vars(at.p)) <= srcvars,
             '下游前提变量越界')
        if at.op == '=':
            pass
        elif at.op == '|':
            _req(at.modulus > 0 and modulus % at.modulus == 0,
                 '下游整除前提模数不被枚举模数覆盖')
        else:
            _req(False, '下游前提必须是等式或整除原子')
    nvars = 2 + (1 if z is not None else 0)
    total = 1
    for _ in range(nvars):
        total *= modulus
        _req(total <= _MAX_DOWNSTREAM_ASSIGNMENTS, '下游枚举成本超上限')
    _req(not _downstream_legal_exists(norm, pat, u, v, eff, modulus, premises,
                                      cop_ref),
         '下游同余枚举存在合法赋值，正规化方程未被排除')

    _req(isinstance(node['basis'], str) and len(node['basis']) <= 8192, 'basis 不合法')
    expected = _basis_text(source, assumed, pat, u, v, node['parity'],
                           node['coprime'], norm['content'], polys[0], polys[1],
                           norm['az_norm'], down)
    _req(node['basis'] == expected, '文字依据与已验字段不一致')
    return True
