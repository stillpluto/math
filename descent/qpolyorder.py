"""通用因子乘积序叶子的独立核验原语（rule='poly_factor_order'）。

只重算证书，不导入搜索模块。证书声称恒等式

    goal.p = A*B + Σ coeff_i * gamma[ref_i].p
             + Σ coeff_j * S_j^2 + offset

其中余项只能引用等式前提（系数任意）或序前提（系数为正）、平方项
系数为正、常数偏移非负。因子 A、B 的符号由 qorder 符号证据重放
（组合/积同号/偶单项式），不得为零多项式或常数。目标符号由因子
符号集与余项符号集的精确卷积推出并核对；弱界不能冒充严格界，
等式目标不在此规则范围内（仍由 eq_combination 等既有规则处理）。

节点格式（JSON）::

    {'rule':'poly_factor_order', 'goal_poly':goal.p, 'factors':[A,B],
     'remainder_terms':[{'ref':i,'coeff':str}], 'remainder_poly':R,
     'squares':[{'poly':S,'coeff':str}], 'offset':str,
     'factor_signs':[sign_ev(A), sign_ev(B)]}

goal_poly 与 remainder_poly 显式写入节点：核验器逐项重算
（goal_poly 必须等于目标、remainder_poly 必须等于余项展开），
Lean 重放据此以 ring 复核恒等式、nlinarith only 复核各符号义务，
不从上下文猜测目标或 premises。
"""
from __future__ import annotations

from fractions import Fraction

from .statement import DOMAINS, add, mul, power
from .qformula import Atom, check_domain, poly_from_json, poly_vars
from .qorder import _OP_SIGNS, formula_params, sign_set

_MAX_TERMS = 128
_MAX_FACTORS = 2
_MAX_REMAINDER_TERMS = 8
_MAX_SQUARES = 8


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


def _poly(data, params, what='多项式', *, integer=False):
    p = poly_from_json(data)
    _req(len(p) <= _MAX_TERMS, f'{what}项数过多')
    _req(set(poly_vars(p)) <= set(params), f'{what}含有作用域外的变量')
    if integer:
        _req(all(v.denominator == 1 for v in p.values()),
             f'{what}系数必须为整数')
    return p


def _nontrivial_factor(p, what):
    _req(bool(p), f'{what}不能为零多项式')
    _req(set(p) != {''}, f'{what}不能是常数因子')
    _req(max(len(k) for k in p) >= 1, f'{what}必须含非平凡单项式')


def _mul_signs(a, b):
    out = set()
    for x in a:
        for y in b:
            if x == 'zero' or y == 'zero':
                out.add('zero')
            else:
                out.add('pos' if x == y else 'neg')
    return frozenset(out)


def _add_signs(a, b):
    out = set()
    for x in a:
        for y in b:
            if x == 'zero':
                out.add(y)
            elif y == 'zero':
                out.add(x)
            elif x == y:
                out.add(x)
            else:
                out.update(('neg', 'zero', 'pos'))
    return frozenset(out)


def verify(node, gamma, domain, goal):
    """独立重算 poly_factor_order 节点；通过返回 True，否则抛 ValueError。"""
    try:
        _req(isinstance(domain, str) and domain in DOMAINS, '未知变量范围')
        _req(isinstance(gamma, (tuple, list)) and not isinstance(gamma, (str, bytes)),
             'gamma 应为公式元组')
        gamma = tuple(gamma)
        _req(len(gamma) <= 512, 'gamma 过多')
        _req(isinstance(goal, Atom) and goal.op in ('>', '>=') and goal.modulus == 0,
             'poly_factor_order 只核验单个严格或非严格原子目标')
        _req(bool(goal.p), '目标多项式不能为空')
        check_domain(domain, goal, *gamma)
        params = formula_params(gamma, goal)

        _req(isinstance(node, dict), '证明节点格式不合法')
        _req(set(node) == {'rule', 'goal_poly', 'factors', 'remainder_terms',
                            'remainder_poly', 'remainder_strict', 'squares',
                            'offset', 'factor_signs'},
             'poly_factor_order 字段不合法')
        _req(node['rule'] == 'poly_factor_order', '证明规则不是 poly_factor_order')
        _req(_poly(node['goal_poly'], params, '目标多项式', integer=True)
             == dict(goal.p), 'goal_poly 与目标多项式不一致（目标错绑）')

        factors_raw = node['factors']
        _req(isinstance(factors_raw, list) and len(factors_raw) == _MAX_FACTORS,
             '因子个数必须为 2')
        factors = []
        for i, raw in enumerate(factors_raw):
            p = _poly(raw, params, f'因子{i}', integer=True)
            _nontrivial_factor(p, f'因子{i}')
            factors.append(p)

        signs_raw = node['factor_signs']
        _req(isinstance(signs_raw, list) and len(signs_raw) == _MAX_FACTORS,
             '因子符号证据个数必须为 2')
        proven = []
        for i, ev in enumerate(signs_raw):
            _req(isinstance(ev, dict) and set(ev) == {'poly', 'op', 'evidence'},
                 '因子符号证据字段不合法')
            claimed = _poly(ev['poly'], params, f'因子{i}符号多项式')
            _req(claimed == factors[i], f'因子{i}的符号证据与因子不一致')
            proven.append(sign_set(ev, gamma, domain, params))

        terms = node['remainder_terms']
        _req(isinstance(terms, list) and len(terms) <= _MAX_REMAINDER_TERMS,
             '余项组合项不合法')
        remainder = {}
        rem_strict = rem_weak = False
        for t in terms:
            _req(isinstance(t, dict) and set(t) == {'ref', 'coeff'},
                 '余项组合项字段不合法')
            coeff = _num(t['coeff'])
            _req(coeff != 0, '余项组合系数不能为零')
            i = t['ref']
            _req(type(i) is int and 0 <= i < len(gamma), '余项组合引用无效')
            src = gamma[i]
            _req(isinstance(src, Atom) and src.modulus == 0
                 and src.op in ('=', '>', '>='), '余项只能引用普通原子前提')
            if src.op != '=':
                _req(coeff > 0, '序前提余项系数必须为正')
                rem_weak = True
                if src.op == '>':
                    rem_strict = True
            remainder = add(remainder, src.p, coeff)

        squares = node['squares']
        _req(isinstance(squares, list) and len(squares) <= _MAX_SQUARES,
             '平方项不合法')
        for s in squares:
            _req(isinstance(s, dict) and set(s) == {'poly', 'coeff'},
                 '平方项格式不合法')
            coeff = _num(s['coeff'])
            _req(coeff > 0, '平方项系数必须为正')
            base = _poly(s['poly'], params, '平方底多项式', integer=True)
            _req(bool(base), '平方底多项式不能为空')
            remainder = add(remainder, power(base, 2), coeff)
            rem_weak = True

        offset = _num(node['offset'])
        _req(offset >= 0, '常数偏移必须非负')
        if offset:
            remainder = add(remainder, {'': Fraction(1)}, offset)
            rem_weak = True
            rem_strict = True

        _req(_poly(node['remainder_poly'], params, '余项多项式') == remainder,
             'remainder_poly 与余项展开不一致')
        _req(add(mul(factors[0], factors[1]), remainder, 1) == dict(goal.p),
             '恒等式不成立：因子积与余项之和不等于目标多项式')

        _req(node['remainder_strict'] is rem_strict,
             'remainder_strict 与余项严格性重算不一致')
        rem_signs = (frozenset({'pos'}) if rem_strict
                     else frozenset({'zero', 'pos'}) if rem_weak
                     else frozenset({'zero'}))
        total = _add_signs(_mul_signs(proven[0], proven[1]), rem_signs)
        _req(total <= _OP_SIGNS[goal.op], '因子积与余项符号没有推出目标序关系')
        return True
    except ValueError:
        raise
    except Exception as e:
        raise ValueError(f'poly_factor_order 证书无法核验：{e}') from None
