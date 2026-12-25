"""poly_factor_order 叶子的 Lean 重放：显式义务链，无原题兜底。

每条义务都写成具名 have，只用 ring / nlinarith only [...] 从显式引用
（原前提 h{i}、域假设 domain_v、平方项 sq_nonneg 上一步具名 have）
重建，包括乘积符号：正/非负因子之积由 nlinarith only [因子符号have]
对两条显式前提的乘积重建，不调用 mul_pos/mul_nonneg 等乘积序定理，
也不使用 close()/elementary_arith/linarith/positivity/norm_num。

1. 因子符号 have（对应证书 factor_signs 的每条符号证据）；
2. 乘积符号 have（nlinarith only 从两条因子符号 have 重建乘积符号）；
3. 余项符号 have（对应 remainder_terms/squares/offset）；
4. 恒等式 have 由 ring 复核 goal_poly == A*B + remainder_poly；
5. 结论由 nlinarith only [恒等式, 乘积, 余项] 拼合。

正整数域中单项式平方的严格性由 domain_v 逐项链保留：先由
nlinarith only 以各 domain_v 假设的乘积证底单项式 > 0（排零条件），
再由其自身乘积证平方 > 0，不用 sq_nonneg 冒充严格。
"""
from __future__ import annotations

from fractions import Fraction

from descent import qformula as q

_REL = {'>': '>', '>=': '≥', '<': '<', '<=': '≤', '=': '='}


def _num_hint(form):
    return f'sq_nonneg (0 : {form.typ})'


def _expr(form, data):
    return form.poly(q.poly_from_json(data))


def _even_root_poly(ev):
    p = q.poly_from_json(ev['poly'])
    if len(p) != 1:
        return None
    (mono, _c), = p.items()
    from collections import Counter
    root = ''.join(ch * (n // 2) for ch, n in sorted(Counter(mono).items()))
    return {root: Fraction(1)} if root else {'': Fraction(1)}


def _even_root(form, ev):
    root = _even_root_poly(ev)
    return form.poly(root) if root is not None else None


def _pos_mono_steps(form, mono_dict, name):
    """正整数域下由 domain_v 逐项相乘证单项式 > 0（保留排零条件）。

    只适用于单项式且系数为正；每步仅以 nlinarith only [上一步, domain_v]
    重建乘积，最后一条 have 名为 name。
    """
    (mono, coeff), = mono_dict.items()
    expr = form.poly(mono_dict)
    var_list = [ch for ch in sorted(set(mono)) for _ in range(mono.count(ch))]
    if not var_list:
        return [f'have {name} : 0 < {expr}'
                f' := by nlinarith only [{_num_hint(form)}]']
    lines = [f'have {name}_f0 : 0 < x_{var_list[0]} := domain_{var_list[0]}']
    prev, cur = f'{name}_f0', f'(x_{var_list[0]})'
    for j, v in enumerate(var_list[1:], start=1):
        lines.append(f'have {name}_f{j} : 0 < {cur} * (x_{v})'
                     f' := by nlinarith only [{prev}, domain_{v}]')
        prev, cur = f'{name}_f{j}', f'({cur} * (x_{v}))'
    lines.append(f'have {name} : 0 < {expr} := by nlinarith only [{prev}]')
    return lines


def _strict_square_lines(form, base_dict, name):
    """正域单项式底的平方严格正：底由 domain 链排零后自身乘积重建。

    底系数可为负（负系数单项式作平方底）：此时对 -base 用正系数链
    排零，(-base)*(-base) 与 base*base 由 nlinarith 的环归一化等同。
    只适用于单项式底、系数非零。
    """
    bexpr = form.poly(base_dict)
    (mono, coeff), = base_dict.items()
    if coeff < 0:
        lines = _pos_mono_steps(form, {mono: -coeff}, name + '_b')
    else:
        lines = _pos_mono_steps(form, base_dict, name + '_b')
    lines.append(f'have {name} : 0 < ({bexpr}) * ({bexpr})'
                 f' := by nlinarith only [{name}_b]')
    return lines


def _collect(form, ev, refs, domains, squares, square_bases=None):
    payload = ev['evidence']
    kind = payload['kind']
    if kind == 'combination':
        for t in payload['terms']:
            if 'ref' in t:
                refs.append(t['ref'])
            elif 'domain' in t:
                domains.append(t['domain'])
            elif 'domain1' in t:
                domains.append(t['domain1'])
        for s in payload['squares']:
            base = form.square_poly(s['poly'])
            squares.append(form.poly(base))
            if square_bases is not None:
                square_bases.append(base)
    elif kind == 'product':
        _collect(form, payload['left'], refs, domains, squares, square_bases)
        _collect(form, payload['right'], refs, domains, squares, square_bases)
    elif kind == 'even':
        root = _even_root(form, ev)
        if root is not None:
            squares.append(root)
        for v in sorted(q.poly_vars(q.poly_from_json(ev['poly']))):
            if form.order:
                domains.append(v)


def _hints(form, ev):
    refs, domains, squares = [], [], []
    _collect(form, ev, refs, domains, squares)
    out = []
    for i in dict.fromkeys(refs):
        out.append(f'h{i}')
    if form.order:
        for v in dict.fromkeys(domains):
            out.append(f'domain_{v}')
    for s in dict.fromkeys(squares):
        out.append(f'sq_nonneg {s}')
    return out


def _signed_expr(expr, positive_side):
    return f'({expr})' if positive_side else f'(-({expr}))'


def sign_steps(form, ev, name):
    """生成证明符号证据 ev 所称符号的具名 have；返回行列表。"""
    expr = _expr(form, ev['poly'])
    rel = _REL[ev['op']]
    payload = ev['evidence']
    if payload['kind'] == 'product':
        left, right = payload['left'], payload['right']
        lines = sign_steps(form, left, name + '_l')
        lines += sign_steps(form, right, name + '_r')
        strict = ev['op'] in ('>', '<')
        for tag, sub, subname in (('l', left, name + '_l'), ('r', right, name + '_r')):
            sexpr = _expr(form, sub['poly'])
            pos_side = sub['op'] in ('>', '>=')
            want = f'0 < {_signed_expr(sexpr, pos_side)}' if strict and sub['op'] in ('>', '<') \
                else f'0 ≤ {_signed_expr(sexpr, pos_side)}'
            lname = f'{name}_{tag}0'
            lines.append(f'have {lname} : {want} := by nlinarith only [{subname}]')
        pos_l = left['op'] in ('>', '>=')
        pos_r = right['op'] in ('>', '>=')
        l0, r0 = f'{name}_l0', f'{name}_r0'
        if strict and left['op'] in ('>', '<') and right['op'] in ('>', '<'):
            lines.append(f'have {name}_mul : 0 < ({_signed_expr(_expr(form, left["poly"]), pos_l)})'
                         f' * ({_signed_expr(_expr(form, right["poly"]), pos_r)})'
                         f' := by nlinarith only [{l0}, {r0}]')
        else:
            lines.append(f'have {name}_mul : 0 ≤ ({_signed_expr(_expr(form, left["poly"]), pos_l)})'
                         f' * ({_signed_expr(_expr(form, right["poly"]), pos_r)})'
                         f' := by nlinarith only [{l0}, {r0}]')
        lines.append(f'have {name} : ({expr}) {rel} 0 := by nlinarith only [{name}_mul]')
        return lines
    if payload['kind'] == 'even' and form.order == '<' and ev['op'] in ('>', '<'):
        # 正域偶单项式严格符号：底单项式由 domain 链排零后自身乘积，
        # 不用 sq_nonneg 冒充严格（sq_nonneg 只给非负）。
        root = _even_root_poly(ev)
        if root is not None:
            lines = _strict_square_lines(form, root, name + '_sq')
            lines.append(f'have {name} : ({expr}) {rel} 0'
                         f' := by nlinarith only [{name}_sq]')
            return lines
    if payload['kind'] == 'combination' and form.order == '<' and ev['op'] in ('>', '<'):
        refs, domains, squares, bases = [], [], [], []
        _collect(form, ev, refs, domains, squares, bases)
        parts = [f'h{i}' for i in dict.fromkeys(refs)]
        parts += [f'domain_{v}' for v in dict.fromkeys(domains)]
        lines = []
        for idx, base in enumerate(bases):
            if len(base) == 1 and next(iter(base.values())) != 0:
                sname = f'{name}_sq{idx}'
                lines += _strict_square_lines(form, base, sname)
                parts.append(sname)
            else:
                parts.append(f'sq_nonneg {form.poly(base)}')
        tactic = f'nlinarith only [{", ".join(parts)}]' if parts \
            else f'nlinarith only [{_num_hint(form)}]'
        lines.append(f'have {name} : ({expr}) {rel} 0 := by {tactic}')
        return lines
    hints = _hints(form, ev)
    if hints:
        tactic = f'nlinarith only [{", ".join(hints)}]'
    else:
        tactic = f'nlinarith only [{_num_hint(form)}]'
    return [f'have {name} : ({expr}) {rel} 0 := by {tactic}']


def poly_factor_steps(form, node, count):
    a_expr = _expr(form, node['factors'][0])
    b_expr = _expr(form, node['factors'][1])
    rem_expr = _expr(form, node['remainder_poly'])
    goal_expr = _expr(form, node['goal_poly'])
    ev_a, ev_b = node['factor_signs']
    lines = sign_steps(form, ev_a, f'pf{count}_a')
    lines += sign_steps(form, ev_b, f'pf{count}_b')

    strict_prod = ev_a['op'] in ('>', '<') and ev_b['op'] in ('>', '<')
    for tag, ev, expr, subname in (('a', ev_a, a_expr, f'pf{count}_a'),
                                   ('b', ev_b, b_expr, f'pf{count}_b')):
        pos_side = ev['op'] in ('>', '>=')
        if strict_prod:
            want = f'0 < {_signed_expr(expr, pos_side)}'
        else:
            want = f'0 ≤ {_signed_expr(expr, pos_side)}'
        lines.append(f'have pf{count}_{tag}0 : {want}'
                     f' := by nlinarith only [{subname}]')
    pos_a = ev_a['op'] in ('>', '>=')
    pos_b = ev_b['op'] in ('>', '>=')
    if strict_prod:
        lines.append(f'have pf{count}_mul : 0 < ({_signed_expr(a_expr, pos_a)})'
                     f' * ({_signed_expr(b_expr, pos_b)})'
                     f' := by nlinarith only [pf{count}_a0, pf{count}_b0]')
        lines.append(f'have pf{count}_prod : ({a_expr}) * ({b_expr}) > 0'
                     f' := by nlinarith only [pf{count}_mul]')
    else:
        lines.append(f'have pf{count}_mul : 0 ≤ ({_signed_expr(a_expr, pos_a)})'
                     f' * ({_signed_expr(b_expr, pos_b)})'
                     f' := by nlinarith only [pf{count}_a0, pf{count}_b0]')
        lines.append(f'have pf{count}_prod : ({a_expr}) * ({b_expr}) ≥ 0'
                     f' := by nlinarith only [pf{count}_mul]')

    tail = [f'pf{count}_prod']
    rem_poly = q.poly_from_json(node['remainder_poly'])
    offset = Fraction(node['offset'])
    if rem_poly or node['remainder_terms'] or node['squares'] or offset:
        hints = [f"h{t['ref']}" for t in node['remainder_terms']]
        hints += [f'sq_nonneg {form.square_base(s["poly"])}' for s in node['squares']]
        rel = '>' if node['remainder_strict'] else '≥'
        if hints:
            tactic = f'nlinarith only [{", ".join(hints)}]'
        else:
            tactic = f'nlinarith only [{_num_hint(form)}]'
        lines.append(f'have pf{count}_rem : ({rem_expr}) {rel} 0 := by {tactic}')
        tail.append(f'pf{count}_rem')

    lines.append(f'have pf{count}_id : ({goal_expr}) = ({a_expr}) * ({b_expr})'
                 f' + ({rem_expr}) := by ring')
    lines.append(f'nlinarith only [pf{count}_id, {", ".join(tail)}]')
    return lines
