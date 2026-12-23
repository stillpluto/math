"""把非负性证书分支变成 Lean 中的逐项保序与恒等式义务。"""
from fractions import Fraction
from math import lcm
from string import ascii_letters

from descent.statement import add, mul_unchecked, power, replace
from .emit import Rejected, Unsupported, _raw_poly
from .tactics import branch


def var(name):
    if not isinstance(name, str) or len(name) != 1 or name not in ascii_letters:
        raise Rejected('分支变量非法')
    return 'x_' + name


def orders(names, leaves):
    """逐次比较插入新变量，Lean 的全序二分保证覆盖，允许相等。"""
    def insert(done, remaining, at):
        if not remaining:
            return leaves(''.join(done))
        x = remaining[0]
        placed = done[:at] + [x] + done[at:]
        yes = insert(placed, remaining[1:], 0)
        if at == len(done):
            return yes
        no = insert(done, remaining, at+1)
        return [f'rcases le_total {var(done[at])} {var(x)} with ord | ord',
                *branch(yes), *branch(no)]
    return insert([], names, 0)


def replay(form, node, p):
    rule = node['rule']
    if rule == 'order_cases':
        def leaf(order):
            gaps = node['branches'][order]['gaps']
            body, poly = [], p
            for a,b,g in zip(order, order[1:], gaps):
                x, y, t = map(var, (a,b,g))
                body += [f'obtain ⟨{t}, pos_{g}, rfl⟩ : ∃ t : {form.typ}, 0 ≤ t ∧ {x} = {y}+t := '
                         f'⟨{x}-{y}, by linarith, by ring⟩']
                poly = replace(poly, a, {b: Fraction(1), g: Fraction(1)})
            return body + replay(form, node['branches'][order]['child'], poly)
        return orders(node['vars'], leaf)
    if rule == 'shift':
        x = var(node['var'])
        g = node['new_var']
        steps = [f'obtain ⟨{var(g)}, pos_{g}, rfl⟩ : ∃ t : ℤ, 0 ≤ t ∧ {x} = t+1 := '
                 f'⟨{x}-1, by omega, by omega⟩']
        return steps + replay(form, node['child'], replace(p, node['var'], {g: 1, '': 1}))
    if rule == 'case_split':
        x = var(node['var'])
        tests, bodies = [], []
        for case in node['cases']:
            pattern = case['pattern']
            poly = _raw_poly(case['subst'], ascii_letters, '分类代入')
            if pattern == 'zero':
                tests.append(f'{x} = 0')
                body = ['rw [sign]']
            else:
                g = case['new_var']
                if pattern == 'mod':
                    m, r = case['modulus'], case['residue']
                    tests.append(f'{x} % {m} = {r}')
                    body = [f'obtain ⟨{var(g)}, rfl⟩ : ∃ t : ℤ, {x} = {m}*t+{r} := ⟨{x}/{m}, by omega⟩']
                else:
                    op, term, witness = {
                        'pos': ('≥', 't', x), 'neg_real': ('≤', '-t', f'-{x}'),
                        'shift_pos': ('>', 't+1', f'{x}-1'), 'neg': ('<', '-t-1', f'-{x}-1'),
                    }[pattern]
                    tests.append(f'{x} {op} 0')
                    body = [f'obtain ⟨{var(g)}, pos_{g}, rfl⟩ : ∃ t : {form.typ}, 0 ≤ t ∧ {x} = {term} := '
                            f'⟨{witness}, by elementary_arith, by elementary_arith⟩']
            bodies += branch(body + replay(form, case['child'], replace(p, node['var'], poly)))
        cover = ' ∨ '.join(tests)
        by = 'omega' if form.typ == 'ℤ' else f'exact le_total 0 {x}'
        return [f'have cover : {cover} := by {by}',
                'rcases cover with ' + ' | '.join(['sign']*len(tests)), *bodies]
    if rule not in ('coeff','sos','circuit'):
        raise Unsupported(f'非负分支暂不支持 {rule}')
    spec = node.get('multiplier')
    lines = []
    if spec:
        names = spec['vars']
        total = {'': Fraction(1)} if spec['kind'] == 'one_plus_sum_power' else {}
        for x in names:
            total = add(total, {x: Fraction(1)})
        s = form.poly(total)
        exp = spec['power']
        if spec['kind'] == 'sum_power' and exp:
            lines += [f'by_cases zeroCase : ¬ 0 < {s}']
            zero = [f'have zero_{x} : {var(x)} = 0 := by linarith' for x in names]
            lines += branch(zero + ['norm_num [' + ', '.join('zero_'+x for x in names) + ']'])
            lines += [f'have pos : 0 < {s} := not_not.mp zeroCase']
        lines += ['apply sub_nonneg.mp', 'apply nonneg_of_mul_nonneg_right (a := ' + s + f'^{exp}) _ (by positivity)']
        p = mul_unchecked(power(total, exp), p)
    hints = []
    for item in node.get('squares', []):
        poly = _raw_poly(item['poly'], ascii_letters, '平方项')
        weight = Fraction(item['weight'])
        p = add(p, mul_unchecked(poly, poly), -weight)
        d = lcm(*(c.denominator for c in poly.values()))
        hints.append('sq_nonneg ' + form.poly({m:c*d for m,c in poly.items()}))
    for item in node.get('circuits', []):
        a,b,m = (_raw_poly({item[key]:'1'}, ascii_letters, '电路项') for key in ('a','b','m'))
        diff = add(a,b,-1)
        p = add(p, mul_unchecked(power(diff,2),m), -Fraction(item['amount']))
        hints.append(f'mul_nonneg (sq_nonneg {form.poly(diff)}) (show 0 ≤ {form.poly(m)} by positivity)')
    d = lcm(*(c.denominator for c in p.values()))
    rest = form.poly({m:c*d for m,c in p.items()})
    lines += [f'have rem : 0 ≤ {rest} := by positivity',
              'linarith only [' + ', '.join(['rem',*hints]) + ']']
    return lines
