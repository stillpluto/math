"""通用乘积序推理的独立核验原语（rule='product_order'）。

只重算证书，不导入搜索模块。证书乘积恒等式由等式前提的常数系数线性组合
给出；因子与积的符号由可重放的符号证据给出（线性组合、积的同号因子、
偶次单项式；正整数域中非零单项式平方在组合中亦严格正，差的平方不然）。
主目标是单个严格/非严格 Atom：X*Y=Z、Y 恒非零、Z 的符号
决定 X 的符号，进而核对目标。

节点格式（JSON）::
  {'rule':'product_order', 'y':Y, 'z':Z,
   'product_terms':[{'ref':i,'coeff':str}],   # Σ coeff*gamma[i].p == X*Y-Z
   'y_sign':sign_ev(Y), 'z_sign':sign_ev(Z)}
符号证据 sign_ev(T) = {'poly':T, 'op':'>'|'>='|'<'|'<=', 'evidence':E}，E 为
{'kind':'combination','terms':[...],'squares':[...],'offset':str}（组合等于 T 或 -T）、
{'kind':'product','left':sign_ev(P),'right':sign_ev(Q)}（P*Q==T）或 {'kind':'even'}。
"""
from __future__ import annotations

from fractions import Fraction

from .statement import DOMAINS, add, mul, power, scale
from .qformula import (Atom, And, Exists, FalseF, ForAll, Imp, Not, Or, Predicate,
                       check_domain, free_vars, poly_from_json, poly_vars)

_MAX_GAMMA = 512
_MAX_TERMS = 128
_MAX_PRODUCT_TERMS = 32
_MAX_COMBO_TERMS = 32
_MAX_SQUARES = 16
_MAX_SIGN_NODES = 32
_MAX_SIGN_DEPTH = 4

_OP_SIGNS = {
    '=': frozenset({'zero'}),
    '!=': frozenset({'neg', 'pos'}),
    '>=': frozenset({'zero', 'pos'}),
    '>': frozenset({'pos'}),
    '<=': frozenset({'neg', 'zero'}),
    '<': frozenset({'neg'}),
}
_FORMULA_TYPES = (Atom, And, Or, Imp, Not, ForAll, Exists, FalseF, Predicate)


def _req(cond, msg):
    if not cond:
        raise ValueError(msg)


def _num(raw):
    _req(isinstance(raw, str) and len(raw) <= 2048, '应为有理数字符串')
    try:
        v = Fraction(raw)
    except (ValueError, ZeroDivisionError):
        raise ValueError('应为有理数字符串') from None
    _req(str(v) == raw, '有理数应为既约分数形式')
    return v


def _poly(data, params, what='多项式'):
    p = poly_from_json(data)
    _req(len(p) <= _MAX_TERMS, f'{what}项数过多')
    _req(set(poly_vars(p)) <= set(params), f'{what}含有作用域外的变量')
    return p


def formula_params(gamma, goal=None):
    """收集局部前提与目标中的自由变量，保留首次出现顺序。"""
    formulas = tuple(gamma) + (() if goal is None else (goal,))
    return tuple(dict.fromkeys(v for f in formulas for v in free_vars(f)))


def _check_gamma(gamma):
    _req(isinstance(gamma, (tuple, list)) and not isinstance(gamma, (str, bytes)),
         'gamma 应为公式元组')
    _req(len(gamma) <= _MAX_GAMMA, 'gamma 过多')
    for f in gamma:
        _req(isinstance(f, _FORMULA_TYPES), 'gamma 含有未知公式类型')
    return tuple(gamma)


def _domain_fact(domain, kind, v):
    if domain == 'natural':
        return ({v: Fraction(1)}, '>=') if kind == 'domain' else None
    if domain == 'positive':
        if kind == 'domain':
            return ({v: Fraction(1)}, '>')
        return ({v: Fraction(1), '': Fraction(-1)}, '>=')
    return None


def _combination_signs(payload, gamma, params, domain):
    """重放 atom 组合证据，返回 (evidence_poly, proven_sign_set)。"""
    _req(set(payload) == {'kind', 'terms', 'squares', 'offset'}, '组合证据字段不合法')
    terms, squares = payload['terms'], payload['squares']
    _req(isinstance(terms, list) and len(terms) <= _MAX_COMBO_TERMS, '组合项过多')
    _req(isinstance(squares, list) and len(squares) <= _MAX_SQUARES, '平方项过多')
    p_ev, strict, weak = {}, False, False
    for t in terms:
        _req(isinstance(t, dict) and 'coeff' in t, '组合项格式不合法')
        coeff = _num(t['coeff'])
        _req(coeff != 0, '组合系数不能为零')
        if set(t) == {'ref', 'coeff'}:
            i = t['ref']
            _req(type(i) is int and 0 <= i < len(gamma), '组合引用无效')
            src = gamma[i]
            _req(isinstance(src, Atom) and src.op in ('=', '>', '>=') and src.modulus == 0, '组合前提必须是等式或序原子')
            if src.op != '=':
                _req(coeff > 0, '序前提组合系数必须为正')
                weak = True
                if src.op == '>':
                    strict = True
            p_ev = add(p_ev, src.p, coeff)
        elif set(t) == {'domain', 'coeff'} or set(t) == {'domain1', 'coeff'}:
            kind = 'domain' if 'domain' in t else 'domain1'
            v = t[kind]
            _req(isinstance(v, str) and v in params, '域事实变量不在作用域内')
            fact = _domain_fact(domain, kind, v)
            _req(fact is not None, '该域下没有这种域事实')
            _req(coeff > 0, '域事实系数必须为正')
            weak = True
            if fact[1] == '>':
                strict = True
            p_ev = add(p_ev, fact[0], coeff)
        else:
            _req(False, '组合项字段不合法')
    for s in squares:
        _req(isinstance(s, dict) and set(s) == {'poly', 'coeff'}, '平方项格式不合法')
        coeff = _num(s['coeff'])
        _req(coeff > 0, '平方项系数必须为正')
        base = _poly(s['poly'], params, '平方底多项式')
        p_ev = add(p_ev, power(base, 2), coeff)
        weak = True
        # 正整数域中非零单项式底必非零，其平方严格正；多项式底（如差）
        # 可为零，自然/整数/实数域的变量单项式也可为零，均只给非严格性。
        if domain == 'positive' and len(base) == 1:
            strict = True
    offset = _num(payload['offset'])
    _req(offset >= 0, '常数偏移必须非负')
    if offset:
        p_ev = add(p_ev, {'': Fraction(1)}, offset)
        strict = True
    op_ev = '>' if strict else ('>=' if weak else '=')
    return p_ev, _OP_SIGNS[op_ev]


def _mul_signs(a, b):
    out = set()
    for x in a:
        for y in b:
            if x == 'zero' or y == 'zero':
                out.add('zero')
            else:
                out.add('pos' if x == y else 'neg')
    return frozenset(out)


def _verify_sign(ev, gamma, params, domain, depth=0, counter=None):
    if counter is None:
        counter = [0]
    counter[0] += 1
    _req(counter[0] <= _MAX_SIGN_NODES, '符号证据节点过多')
    _req(depth <= _MAX_SIGN_DEPTH, '符号证据嵌套过深')
    _req(isinstance(ev, dict) and set(ev) == {'poly', 'op', 'evidence'}, '符号证据字段不合法')
    _req(ev['op'] in _OP_SIGNS and ev['op'] != '!=', '符号证据关系不合法')
    claimed = _poly(ev['poly'], params, '符号证据多项式')
    payload = ev['evidence']
    _req(isinstance(payload, dict) and isinstance(payload.get('kind'), str), '符号证据载荷不合法')
    kind = payload['kind']
    if kind == 'combination':
        p_ev, proven = _combination_signs(payload, gamma, params, domain)
        if p_ev == scale(claimed, -1) and claimed:
            # 组合证明的是 -target 的正侧符号，翻转为 target 的符号集合
            flip = {'pos': 'neg', 'neg': 'pos', 'zero': 'zero'}
            proven = frozenset(flip[s] for s in proven)
        _req(p_ev == claimed or p_ev == scale(claimed, -1), '组合证据多项式与声称多项式不一致')
    elif kind == 'product':
        _req(set(payload) == {'kind', 'left', 'right'}, '积符号证据字段不合法')
        left, right = payload['left'], payload['right']
        for part in (left, right):
            _req(isinstance(part, dict) and set(part) == {'poly', 'op', 'evidence'}, '积因子证据不合法')
        lp = _poly(left['poly'], params, '积因子多项式')
        rp = _poly(right['poly'], params, '积因子多项式')
        _req(lp and rp, '积因子不能为零多项式')
        _req(mul(lp, rp) == claimed, '积因子之积与声称多项式不一致')
        ls = _verify_sign(left, gamma, params, domain, depth + 1, counter)
        rs = _verify_sign(right, gamma, params, domain, depth + 1, counter)
        proven = _mul_signs(ls, rs)
    elif kind == 'even':
        _req(set(payload) == {'kind'}, '偶单项式证据字段不合法')
        _req(len(claimed) == 1, '偶单项式证据必须是单项式')
        (mono_key, coeff), = claimed.items()
        _req(all(mono_key.count(ch) % 2 == 0 for ch in set(mono_key)), '单项式不是偶次的')
        if coeff > 0:
            proven = frozenset({'pos'}) if domain == 'positive' else frozenset({'zero', 'pos'})
        else:
            proven = frozenset({'neg'}) if domain == 'positive' else frozenset({'zero', 'neg'})
    else:
        _req(False, '未知符号证据类型')
    _req(proven <= _OP_SIGNS[ev['op']], '符号证据没有推出所声称的符号')
    return proven


def sign_set(evidence, gamma, domain, params=None):
    """独立重算一份符号证据对目标多项式的已证符号集合；不一致抛 ValueError。"""
    try:
        _req(isinstance(domain, str) and domain in DOMAINS, '未知变量范围')
        gamma = _check_gamma(gamma)
        check_domain(domain, *gamma)
        if params is None:
            params = formula_params(gamma)
        _req(isinstance(params, (tuple, list)), 'params 应为变量元组')
        return _verify_sign(evidence, gamma, tuple(params), domain)
    except ValueError:
        raise
    except Exception as e:
        raise ValueError(f'符号证据无法核验：{e}') from None


def verify(node, gamma, domain, goal):
    """独立重算 product_order 节点；通过返回 True，否则抛 ValueError。"""
    try:
        _req(isinstance(domain, str) and domain in DOMAINS, '未知变量范围')
        gamma = _check_gamma(gamma)
        _req(isinstance(goal, Atom) and goal.op in ('>', '>=') and goal.modulus == 0,
             'product_order 只核验单个严格或非严格原子目标')
        _req(bool(goal.p), '目标多项式不能为空')
        check_domain(domain, goal, *gamma)
        params = formula_params(gamma, goal)

        _req(isinstance(node, dict), '证明节点格式不合法')
        _req(set(node) == {'rule', 'y', 'z', 'product_terms', 'y_sign', 'z_sign'},
             'product_order 字段不合法')
        _req(node['rule'] == 'product_order', '证明规则不是 product_order')

        y = _poly(node['y'], params, '因子 y')
        z = _poly(node['z'], params, '积 z')
        _req(bool(y), '因子 y 不能为零多项式')

        # 乘积恒等式：X*Y - Z 必须恰由等式前提的常数系数线性组合给出。
        x = dict(goal.p)
        lhs = add(mul(x, y), z, -1)
        terms = node['product_terms']
        _req(isinstance(terms, list) and len(terms) <= _MAX_PRODUCT_TERMS, '乘积组合项不合法')
        combo = {}
        for t in terms:
            _req(isinstance(t, dict) and set(t) == {'ref', 'coeff'}, '乘积组合项字段不合法')
            coeff = _num(t['coeff'])
            _req(coeff != 0, '乘积组合系数不能为零')
            i = t['ref']
            _req(type(i) is int and 0 <= i < len(gamma), '乘积组合引用无效')
            src = gamma[i]
            _req(isinstance(src, Atom) and src.op == '=' and src.modulus == 0,
                 '乘积恒等式只能引用等式前提')
            combo = add(combo, src.p, coeff)
        _req(combo == lhs, '乘积恒等式不由等式前提线性组合推出')

        counter = [0]
        sy = _verify_sign(node['y_sign'], gamma, params, domain, 0, counter)
        _req(_poly(node['y_sign']['poly'], params) == y, 'y 的符号证据与 y 不一致')
        sz = _verify_sign(node['z_sign'], gamma, params, domain, 0, counter)
        _req(_poly(node['z_sign']['poly'], params) == z, 'z 的符号证据与 z 不一致')

        _req('zero' not in sy, '因子 y 的符号不能包含零，无法判定目标符号')
        sx = set()
        for vy in sy:
            for vz in sz:
                if vz == 'zero':
                    sx.add('zero')
                elif vy == vz:
                    sx.add('pos')
                else:
                    sx.add('neg')
        _req(sx <= _OP_SIGNS[goal.op], '乘积符号没有推出目标序关系')
        return True
    except ValueError:
        raise
    except Exception as e:
        raise ValueError(f'product_order 证书无法核验：{e}') from None
