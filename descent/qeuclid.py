"""通用欧几里得行约化事实的引入（续延节点）与独立重放。

可信接口只有一个 ``euclid_facts`` 续延规则：对任意整数多项式对
``(U, V)``，在当前上下文中引入新鲜（或复用既有 ``gcd(U, V)=g``
前提的 g）整数符号 ``g, s, t, h, k``，并在扩展上下文加入四项已证
事实::

    gcd(U, V) = g ∧ g = U*s + V*t ∧ U = g*h ∧ V = g*k

随后任意 ``then`` 子证明可在扩展上下文中使用这些事实分别重放
主目标的存在引入、整除商与等式组合。本规则不证明任何特定形状
的结论，不假定裴蜀系数的存在，而是逐项核验下面的归纳模板。

数学依据。对整数值命题 ``P(u, v)``「存在整数 g,s,t,h,k 使上列四
式对 (u,v) 成立」，按度量 ``|v|`` 强归纳（自然数良序）：

- 基例 ``v = 0``：取 ``g = |u|``（``gcd(u,0)=|u|``）。核验器不与
  生成侧常量表比对，只要求证书的基例定义为整常数，并在三符号
  情形各取代表元（``u=0``、``u=1``、``u=-1``，``v=0``、``g=|u|``）
  逐项检查 ``u*s+v*t=g``、``u=g*h``、``v=g*k``：诸式关于 u 仿射，
  非零代表元决定系数（除以 ``u0≠0``），故对该符号一切 u 成立；
  ``zero`` 情形仅原点，诸式恒成立。
- 归纳步 ``v != 0``：带余除法给出整数 ``q, r`` 使
  ``u = q*v + r`` 且 ``0 <= r < |v|``。度量由 ``|v|`` 严格下降到
  ``|r|``（恒有 ``|r| < |v|``，与 u 的大小无关，无需交换）。
  对新数对 ``(v, r)`` 用归纳假设得到
  ``gcd(v,r)=g, g = v*s' + r*t', v = g*h', r = g*k'``。
  公约数集合 ``{d : d|u 且 d|v}`` 与 ``{d : d|v 且 d|r}`` 由
  ``u=qv+r`` 初等互推相等，故 ``gcd(u,v)=gcd(v,r)=g``。
  回代定义 ``s=t', t=s'-q*t', h=q*h'+k', k=h'``。核验器不调用
  生成候选函数、不比对预设答案：先要求步定义只依赖 ``q`` 与
  相应归纳系数，再引入与既有字母不交的独立形式变量 ``A,B,G``
  （仅本地多项式运算，不进入公式、无捕获），以 ``r=A-q*B`` 与
  归纳式 ``B=G*h'``、``r=G*k'`` 代换，逐项检查
  ``A*s+B*t == B*s' + r*t'``、``G*h == q*(G*h') + G*k'``、
  ``G*k == G*h'`` 的多项式恒等式。形式恒等式特化到任意具体
  ``(U,V,g)`` 取值仍成立，整系数行变换的可逆回代由此保证。

适用条件：仅 integer 域（系数与全部模板多项式须为整系数，
辅助符号均为整数值新鲜变量）；``g`` 复用模式要求当前上下文
已含精确的 ``gcd(U,V,g)`` 前提（确定性替换，不额外假定）。
证书逐项绑定 ``U, V``、``g`` 模式、新鲜字母、基例定义、除法
方程与边界（``0<=r`` 的下界多项式、上界除数 ``|V|`` 的多项式
``V``）、度量两端（``V`` 与 ``r``）、归纳步定义多项式；任一
篡改都会破坏恒等式或模板比对。
"""
from __future__ import annotations

from fractions import Fraction
from string import ascii_letters

from .statement import ONE, add, mono, mul, scale
from .qformula import (Atom, Exists, Predicate, all_vars, atom, children,
                       poly_from_json, poly_to_json, poly_vars, predicate)


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _poly_node(data, allowed, what='多项式'):
    p = poly_from_json(data)
    _req(set(poly_vars(p)) <= set(allowed), f'{what}含有作用域外的变量或非多项式')
    return p


def _int_poly(p):
    return all(v.denominator == 1 for v in p.values())


def _is_letter(x):
    return isinstance(x, str) and len(x) == 1 and x in ascii_letters


def _base_defs():
    neg_one = scale(ONE, -1)
    return {
        'zero': {'s': {}, 't': {}, 'h': {}, 'k': {}},
        'nonneg': {'s': dict(ONE), 't': {}, 'h': dict(ONE), 'k': {}},
        'neg': {'s': neg_one, 't': {}, 'h': dict(neg_one), 'k': {}},
    }


def _step_defs(qn, ih):
    q = mono(qn)
    return {
        's': mono(ih['t']),
        't': add(mono(ih['s']), mul(q, mono(ih['t'])), -1),
        'h': add(mul(q, mono(ih['h'])), mono(ih['k'])),
        'k': mono(ih['h']),
    }


def _facts_gamma(gamma, U, V, g_outer, names):
    sn, tn, hn, kn = names
    return gamma + (
        predicate('gcd', U, V, g_outer),
        atom(add(add(g_outer, mul(U, mono(sn)), -1), mul(V, mono(tn)), -1), '='),
        atom(add(U, mul(g_outer, mono(hn)), -1), '='),
        atom(add(V, mul(g_outer, mono(kn)), -1), '='),
    )


def verify(node, gamma, params, goal, domain):
    """重放 euclid_facts 前缀；成功返回 (扩展 gamma, 扩展 params)。

    ``then`` 子节点由调用方 (qcheck) 在扩展上下文中继续验证。
    """
    try:
        _req(domain == 'integer', '欧几里得行约化只在整数域成立')
        _req(isinstance(node, dict) and set(node) == {
            'rule', 'u', 'v', 'g', 'fresh', 'base', 'step', 'then'},
            '欧几里得事实节点字段不合法')
        params = tuple(params)
        gamma = tuple(gamma)
        U = _poly_node(node['u'], set(params), 'U')
        V = _poly_node(node['v'], set(params), 'V')
        _req(_int_poly(U) and _int_poly(V), 'U、V 必须为整数系数多项式')
        gspec = node['g']
        _req(isinstance(gspec, dict) and len(gspec) == 1, 'g 模式字段不合法')
        g_letter = None
        if 'fresh' in gspec:
            g_letter = gspec['fresh']
            _req(_is_letter(g_letter), 'g 新鲜字母不合法')
            g_outer = mono(g_letter)
        elif 'poly' in gspec:
            g_outer = _poly_node(gspec['poly'], set(params), 'g')
            _req(_int_poly(g_outer), '复用的 g 必须为整数系数多项式')
            _req(any(isinstance(g0, Predicate) and g0.name == 'gcd'
                     and len(g0.polys) == 3 and g0.polys == (U, V, g_outer)
                     for g0 in gamma),
                 '复用模式要求上下文已有精确的 gcd(U,V,g) 前提')
        else:
            _req(False, 'g 模式必须是 fresh 或 poly')
        fr = node['fresh']
        _req(isinstance(fr, dict) and set(fr) == {'s', 't', 'h', 'k'}
             and all(_is_letter(fr[k]) for k in fr), '新鲜符号字段不合法')
        sn, tn, hn, kn = fr['s'], fr['t'], fr['h'], fr['k']
        step = node['step']
        _req(isinstance(step, dict) and set(step) == {
            'quotient', 'remainder', 'ih', 'divmod', 'measure',
            's', 't', 'h', 'k'}, '归纳步字段不合法')
        qn, rn = step['quotient'], step['remainder']
        ih = step['ih']
        _req(_is_letter(qn) and _is_letter(rn) and isinstance(ih, dict)
             and set(ih) == {'g', 's', 't', 'h', 'k'}
             and all(_is_letter(ih[k]) for k in ih), '归纳步字母不合法')
        letters = [nm for nm in (g_letter, sn, tn, hn, kn, qn, rn)
                   if nm is not None] + [ih[k] for k in ('g', 's', 't', 'h', 'k')]
        forbidden = set(params) | set(poly_vars(U)) | set(poly_vars(V))
        if g_letter is None:
            forbidden |= set(poly_vars(g_outer))
        for g0 in gamma:
            forbidden.update(all_vars(g0))
        forbidden.update(all_vars(goal))
        _req(len(set(letters)) == len(letters) and not (set(letters) & forbidden),
             '辅助字母必须互异、新鲜且不逃逸')
        # 基例独立核验（不调用生成侧常量表）：定义仅整常数；在每符号
        # 情形取代表元 (u0,v0,g0) 检查 g=|u|、u*s+v*t=g、u=g*h、v=g*k。
        # 覆盖性：v=0 时各式关于 u 为仿射函数，代表元 u0!=0（正/负情形）
        # 处等式决定 s、h 系数（除以 u0），故对该符号一切 u 成立；
        # kv 由 g0=1、v0=0 决定为 0；tv 项恒为 0 不影响（基例仅 v=0）；
        # zero 情形仅原点 (0,0,0)，诸式恒成立。
        base = node['base']
        _req(isinstance(base, dict) and set(base) == {'zero', 'nonneg', 'neg'},
             '基例字段不合法')
        for case, (u0, v0, g0) in {'zero': (0, 0, 0), 'nonneg': (1, 0, 1),
                                  'neg': (-1, 0, 1)}.items():
            got = base[case]
            _req(isinstance(got, dict) and set(got) == {'s', 't', 'h', 'k'},
                 '基例定义字段不合法')
            vals = {}
            for key in ('s', 't', 'h', 'k'):
                p = _poly_node(got[key], set(params), '基例定义')
                _req(set(p) <= {''} and _int_poly(p), '基例定义必须为整常数')
                vals[key] = int(p.get('', Fraction(0)))
            _req(u0 * vals['s'] + v0 * vals['t'] == g0
                 and u0 == g0 * vals['h'] and v0 == g0 * vals['k'],
                 f'基例 {case} 代表元等式不成立')
        # 带余除法字段：A-q*B-r、0<=r 的 r、|B| 的多项式 B
        dv = step['divmod']
        _req(isinstance(dv, dict)
             and set(dv) == {'equation', 'lower', 'upper_divisor'},
             '带余除法字段不合法')
        eq_poly = add(add(U, mul(mono(qn), V), -1), mono(rn), -1)
        _req(_poly_node(dv['equation'], set(params) | {qn, rn}, '除法方程')
             == eq_poly, '除法方程 U-q*V-r 不符')
        _req(_poly_node(dv['lower'], set(params) | {rn}, '余数下界') == mono(rn),
             '余数下界必须恰为 r')
        _req(_poly_node(dv['upper_divisor'], set(params), '上界除数') == V,
             '余数上界的除数必须恰为 V')
        # 度量严格下降：|V| 到 |r|
        ms = step['measure']
        _req(isinstance(ms, dict) and set(ms) == {'before', 'after'},
             '度量字段不合法')
        _req(_poly_node(ms['before'], set(params), '度量前项') == V
             and _poly_node(ms['after'], set(params) | {rn}, '度量后项')
             == mono(rn), '度量必须恰为 |V| 到 |r|')
        # 归纳步独立核验（不与生成答案比对）：定义只准依赖 q 与归纳步
        # 相应系数且整系数；引入与全部既有字母不交的独立形式变量
        # A、B、G（仅本地多项式运算用，不进入公式、无捕获），以
        # r=A-q*B、归纳式 B=G*h'、r=G*k'、G=B*s'+r*t' 代换后逐项
        # 检查 A*s+B*t == B*s'+r*t'、G*h == q*(G*h')+G*k'、G*k == G*h'。
        # 形式恒等式对任意具体值特化成立，故覆盖一切 (U,V,g) 取值。
        allowed_step = {
            's': {qn, ih['s'], ih['t']},
            't': {qn, ih['s'], ih['t']},
            'h': {qn, ih['h'], ih['k']},
            'k': {qn, ih['h'], ih['k']},
        }
        got_defs = {}
        for key in ('s', 't', 'h', 'k'):
            got_defs[key] = _poly_node(step[key], allowed_step[key], '归纳步定义')
            _req(_int_poly(got_defs[key]), '归纳步定义必须为整系数')
        formal_free = [c for c in ascii_letters
                       if c not in forbidden and c not in set(letters)]
        _req(len(formal_free) >= 3, '没有可用的形式变量')
        FA, FB, FG = formal_free[:3]
        q_mono = mono(qn)
        r_formal = add(mono(FA), mul(q_mono, mono(FB)), -1)
        lhs = add(mul(mono(FA), got_defs['s']), mul(mono(FB), got_defs['t']))
        rhs = add(mul(mono(FB), mono(ih['s'])), mul(r_formal, mono(ih['t'])))
        _req(lhs == rhs, '形式回代恒等式 A*s+B*t == B*s\' + r*t\' 不成立')
        a_formal = add(mul(q_mono, mul(mono(FG), mono(ih['h']))),
                       mul(mono(FG), mono(ih['k'])))
        _req(mul(mono(FG), got_defs['h']) == a_formal,
             '形式恒等式 g*h == q*(g*h\') + g*k\' 不成立')
        _req(mul(mono(FG), got_defs['k']) == mul(mono(FG), mono(ih['h'])),
             '形式恒等式 g*k == g*h\' 不成立')
        gamma2 = gamma + (
            predicate('gcd', U, V, g_outer),
            atom(add(add(g_outer, mul(U, mono(sn)), -1),
                     mul(V, mono(tn)), -1), '='),
            atom(add(U, mul(g_outer, mono(hn)), -1), '='),
            atom(add(V, mul(g_outer, mono(kn)), -1), '='),
        )
        params2 = params + (() if g_letter is None else (g_letter,)) \
            + (sn, tn, hn, kn)
        return gamma2, params2
    except _Bad:
        raise
    except Exception as e:
        raise _Bad(f'证书无法核验：{e}') from None


def build_facts(gamma, params, goal, U, V, mode):
    """搜索侧构造 euclid_facts 前缀（不含 then）。

    ``mode`` 为 ``('fresh', None)`` 或 ``('reuse', G多项式)``。
    返回 ``(node, gamma2, params2)`` 或 None（形状/前提/字母不足）。
    """
    gamma, params = tuple(gamma), tuple(params)
    if not (_int_poly(U) and _int_poly(V)):
        return None
    if not set(poly_vars(U)) | set(poly_vars(V)) <= set(params):
        return None
    kind, G = mode
    g_letter = None
    if kind == 'reuse':
        if G is None or not _int_poly(G):
            return None
        if not any(isinstance(g0, Predicate) and g0.name == 'gcd'
                   and len(g0.polys) == 3 and g0.polys == (U, V, G)
                   for g0 in gamma):
            return None
        g_outer = G
    elif kind == 'fresh':
        g_outer = None
    else:
        return None
    forbidden = set(params) | set(poly_vars(U)) | set(poly_vars(V))
    if G is not None:
        forbidden |= set(poly_vars(G))
    for g0 in gamma:
        forbidden.update(all_vars(g0))
    forbidden.update(all_vars(goal))
    fresh_letters = [c for c in ascii_letters if c not in forbidden]
    need = 11 if kind == 'reuse' else 12
    if len(fresh_letters) < need:
        return None
    it = iter(fresh_letters)
    if kind == 'fresh':
        g_letter = next(it)
        g_outer = mono(g_letter)
        gspec = {'fresh': g_letter}
    else:
        gspec = {'poly': poly_to_json(G)}
    sn, tn, hn, kn = next(it), next(it), next(it), next(it)
    qn, rn = next(it), next(it)
    ih = {k: next(it) for k in ('g', 's', 't', 'h', 'k')}
    eq_poly = add(add(U, mul(mono(qn), V), -1), mono(rn), -1)
    defs = _step_defs(qn, ih)
    node = {
        'rule': 'euclid_facts',
        'u': poly_to_json(U),
        'v': poly_to_json(V),
        'g': gspec,
        'fresh': {'s': sn, 't': tn, 'h': hn, 'k': kn},
        'base': {case: {key: poly_to_json(poly) for key, poly in d.items()}
                 for case, d in _base_defs().items()},
        'step': {
            'quotient': qn,
            'remainder': rn,
            'ih': ih,
            'divmod': {'equation': poly_to_json(eq_poly),
                       'lower': poly_to_json(mono(rn)),
                       'upper_divisor': poly_to_json(V)},
            'measure': {'before': poly_to_json(V),
                        'after': poly_to_json(mono(rn))},
            's': poly_to_json(defs['s']),
            't': poly_to_json(defs['t']),
            'h': poly_to_json(defs['h']),
            'k': poly_to_json(defs['k']),
        },
    }
    gamma2 = _facts_gamma(gamma, U, V, g_outer, (sn, tn, hn, kn))
    params2 = params + (() if g_letter is None else (g_letter,)) \
        + (sn, tn, hn, kn)
    return node, gamma2, params2


def _collect(f, out):
    out.append(f)
    for c in children(f):
        _collect(c, out)


def pair_candidates(gamma, goal, params):
    """通用的 (U, V, mode) 候选：gamma gcd 前提、goal gcd 谓词、
    goal 等式原子中两个绑定变量的系数多项式。仅供搜索枚举。"""
    out, seen = [], set()
    pset = set(params)

    def add(U, V, mode):
        if not U and not V:
            return
        key = (tuple(sorted(U.items())), tuple(sorted(V.items())),
               mode[0], tuple(sorted(mode[1].items())) if mode[1] else None)
        if key not in seen and len(out) < 4:
            seen.add(key)
            out.append((U, V, mode))

    for g0 in gamma:
        if isinstance(g0, Predicate) and g0.name == 'gcd' and len(g0.polys) == 3:
            P, Q, G = g0.polys
            if _int_poly(P) and _int_poly(Q) and _int_poly(G):
                add(P, Q, ('reuse', G))
    forms = []
    _collect(goal, forms)
    for f in forms:
        if isinstance(f, Predicate) and f.name == 'gcd' and len(f.polys) == 3:
            P, Q, _G = f.polys
            if _int_poly(P) and _int_poly(Q):
                add(P, Q, ('fresh', None))
    for f in forms:
        if not (isinstance(f, Atom) and f.op == '=' and f.modulus == 0):
            continue
        bound_in_order = []
        for mn in f.p:
            for ch in mn:
                if ch not in pset and ch not in bound_in_order:
                    bound_in_order.append(ch)
        coeffs = {}
        ok = True
        for mn, c in f.p.items():
            hits = [v for v in bound_in_order if v in mn]
            if len(hits) > 1 or (hits and mn.count(hits[0]) != 1):
                ok = False
                break
            if hits:
                rest = mn.replace(hits[0], '')
                if any(v in rest for v in bound_in_order):
                    ok = False
                    break
                coeffs[hits[0]] = coeffs.get(hits[0], {})
                coeffs[hits[0]][rest] = coeffs[hits[0]].get(rest, Fraction(0)) + c
        if not ok:
            continue
        nz = [(v, {k: val for k, val in coeffs[v].items() if val})
              for v in bound_in_order if coeffs.get(v)]
        if len(nz) >= 2:
            (U, V) = nz[0][1], nz[1][1]
            if _int_poly(U) and _int_poly(V):
                reused = None
                for g0 in gamma:
                    if isinstance(g0, Predicate) and g0.name == 'gcd' \
                            and len(g0.polys) == 3 \
                            and g0.polys[:2] == (U, V):
                        reused = ('reuse', g0.polys[2])
                        break
                add(U, V, reused if reused else ('fresh', None))
    return out
