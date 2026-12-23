"""正整数和自然数上的见证构造。每个基例、递推步和覆盖条件交给 Lean。"""
from math import comb, lcm

from descent.qinvariant import _diff_to_power
from .tactics import branch, close, indent
from .emit import Unsupported


def construct(values):
    pairs = [f'({v}), ?_' for v in values]
    return ['refine ⟨' + ', '.join([*pairs, '?_']) + '⟩',
            'all_goals repeat first | apply And.intro',
            'all_goals ' + close()]


def cases(expr, k, proofs):
    if k == 1:
        return proofs[0]
    disj = ' ∨ '.join(f'{expr} = {r}' for r in range(k))
    labels = ' | '.join(['res'] * k)
    result = [f'have choices : {disj} := by omega', f'rcases choices with {labels}']
    for lines in proofs:
        result += branch(lines)
    return result


def recurrence(node, lower):
    k = node['k']
    steps = ['intro hn']
    for i, row in enumerate(node['base']):
        steps += [f'by_cases base : n = {lower+i}', *branch(['subst n', *construct(row)])]
    stride = node['mode'] == 'stride'
    prev = f'n - {k}' if stride else f'(n - {lower}) / {k} + {lower}'
    variables = [f'w{i}' for i in range(len(node['base'][0]))]
    bindings = ', '.join(f'{w}, h{w}' for w in variables)
    order = '≤' if lower == 0 else '<'
    steps += [f'let t := {prev}', f'have ht : 0 {order} t := by omega',
              f'obtain ⟨{bindings}, old⟩ := ih t.toNat (by omega) t rfl ht',
              'try simp only [and_assoc] at old']
    alternatives = []
    for r, matrix in enumerate(node['steps']):
        nxt = f't + {k}' if stride else f'{k} * (t - {lower}) + {r+lower}'
        rows = []
        for row in matrix:
            terms = [f'({a} : ℤ) * {v}' for a, v in zip(row, ['1','t',*variables]) if a]
            rows.append(' + '.join(terms) or '0')
        alternatives.append([f'have step : n = {nxt} := by omega', 'rw [step]', *construct(rows)])
    steps += cases(f'(n - {lower}) % {k}', len(alternatives), alternatives)
    return ['intro n', 'generalize eq : n.toNat = m',
            'induction m using Nat.strongRecOn generalizing n with', '| ind m ih =>', *indent(steps)]


def polynomial(coeffs, arg):
    if any(c.denominator != 1 for c in coeffs):
        raise Unsupported('该轨道须先分解整值多项式')
    return '(' + (' + '.join(f'({int(c)} : ℤ) * ({arg})^{i}'
                              for i,c in enumerate(coeffs) if c) or '0') + ')'


def progressions(node, lower):
    # 以共同分母 D 细分 t=D*u+s。多项式在每个子类的幂基系数均为整数。
    k = node['k']
    proofs = []
    for r, rows in enumerate(node['branches']):
        polys = [_diff_to_power(row) for row in rows]
        d = lcm(*(c.denominator for p in polys for c in p))
        if k*d > 128:
            raise Unsupported('差分轨道的剩余类数超过当前 Lean 展开预算')
        subcases = []
        for s in range(d):
            terms = []
            for p in polys:
                coeffs = [sum(c*comb(i,j)*s**(i-j)*d**j for i,c in enumerate(p) if i >= j)
                          for j in range(len(p))]
                terms.append(polynomial(coeffs, 'u'))
            subcases.append([f'have step : n = {lower+r} + {k} * ({d} * u + {s}) := by omega',
                             'rw [step]', *construct(terms)])
        proofs.append([f'let u := t / {d}', 'have hu : 0 ≤ u := by omega',
                       *cases(f't % {d}', d, subcases)])
    return ['intro n hn', f'let t := (n - {lower}) / {k}', 'have ht : 0 ≤ t := by omega',
            *cases(f'(n - {lower}) % {k}', k, proofs)]


def intervals(node):
    # 最小 j 满足 n < P(j)。由 j 不为零和最小性得到 P(j-1) ≤ n < P(j)。
    index = _diff_to_power(node['index'])
    rows = [_diff_to_power(row) for row in node['rows']]
    poly = polynomial(index, 'z')
    values = [polynomial(p, 't') for p in rows]
    return ['intro n hn', f'let P := fun (z : ℤ) => {poly}',
            'have existsUpper : ∃ j : ℕ, n < P j := by',
            '  refine ⟨n.toNat + 1, ?_⟩',
            '  have cast : ((n.toNat + 1 : ℕ) : ℤ) = n + 1 := by omega',
            '  rw [cast]', '  dsimp [P]', '  nlinarith',
            'have upper := Nat.find_spec existsUpper',
            'have pos : 0 < Nat.find existsUpper := by',
            '  by_contra bad', '  have hz : Nat.find existsUpper = 0 := by omega',
            '  rw [hz] at upper', '  norm_num [P] at upper', '  omega',
            'have low := Nat.find_min existsUpper (show Nat.find existsUpper - 1 < Nat.find existsUpper by omega)',
            'let t : ℤ := ↑(Nat.find existsUpper - 1)',
            'have ht : 0 ≤ t := by omega',
            'have nextIndex : (Nat.find existsUpper : ℤ) = t+1 := by omega',
            'have lower : P t ≤ n := le_of_not_gt low',
            'rw [nextIndex] at upper', 'dsimp [P] at upper lower',
            *construct(values)]


def witnesses(node, domain):
    lower = int(domain == 'positive')
    if node['rule'] == 'recursive_witness':
        return recurrence(node, lower)
    if node['rule'] == 'difference_induction':
        return progressions(node, lower)
    return intervals(node)


def well_order(node, form, count):
    """对两变量之和强归纳。每支须证明另一根合法、和严格下降、方程保持。"""
    u, v = node['vars']
    if node['eq_source'] == 'goal':
        steps = ['intro equation']
    else:
        h = 'h' + str(node['eq_ref']) + ''.join('.1' if s == 'left' else '.2'
                                                for s in node.get('eq_path', []))
        steps = ['exfalso', f'have equation := {h}']
    # 不携带可能随跳跃而失效的旁条件。
    steps += [f'try clear h{i}' for i in reversed(range(count)) if i not in node['kept_refs']]
    steps += [f'generalize measure : (x_{u} + x_{v}).toNat = m',
              f'induction m using Nat.strongRecOn generalizing x_{u} x_{v} with',
              '| ind m ih =>']
    first = node['branches'][0]
    body = [f"rcases le_total x_{first['smaller']} x_{first['larger']} with order | order"]
    for side in node['branches']:
        a, b = 'x_' + side['larger'], 'x_' + side['smaller']
        jump = form.term(side['other_root'])
        args = f'({a} := {jump}) ({b} := {b})'
        body += branch([f'have valid : 0 {form.order} {jump} := by nlinarith',
                        f'have dec : {jump} < {a} := by',
                        '  by_contra bad',
                        f'  have gap : {a} ≥ {b}+1 ∨ {a}={b} := by omega',
                        '  rcases gap with gap | gap <;> nlinarith',
                        f'apply ih ({jump} + {b}).toNat (by omega) {args} <;> elementary_arith'])
    return steps + indent(body)
