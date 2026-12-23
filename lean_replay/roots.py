"""互素乘积的幂见证。原题、因式恒等式、互素性和根的顺序在 Lean 中逐一核对。"""
from math import prod
from string import ascii_letters

from descent.power_check import _int_root
from descent import qformula as q
from .emit import Unsupported, Rejected
from .formula import Formula
from .induction import construct
from .tactics import residue_cases


def variable(v):
    if len(v) != 1 or v not in ascii_letters:
        raise Rejected('因式变量名非法')
    return f'x_{v}'


def term(data):
    parts = [str(data['coeff'])]
    for v, e in data['factors']:
        parts.append(variable(v) if e == 1 else f'{variable(v)}^{e}')
    return '(' + '*'.join(parts) + ')'


def transfer(x, y, givens):
    """已知 gcd(u,v)=1 且 u 和 v^k 都是 x,y 的线性组合，则 gcd(x,y)=1。"""
    for i, g in enumerate(givens):
        if not isinstance(g, q.Predicate) or g.name != 'gcd' or g.polys[2] != {'': 1}:
            continue
        for u, v in (g.polys[:2], g.polys[1::-1]):
            if u not in ({x: 1}, {y: 1}) or len(v) != 1:
                continue
            a, b = next(iter(u)), next(iter(v))
            if len(b) != 1 or b in (x,y) or v[b] != 1:
                continue
            for j, eq in enumerate(givens):
                if not isinstance(eq, q.Atom) or eq.op != '=':
                    continue
                pure = [m for m in eq.p if set(m) == {b}]
                if len(pure) != 1 or abs(eq.p[pure[0]]) != 1:
                    continue
                k, parts = len(pure[0]), {x: {}, y: {}}
                for m,c in eq.p.items():
                    if m == pure[0]:
                        continue
                    var = x if x in m else y
                    if var not in m:
                        break
                    parts[var][m.replace(var, '', 1)] = -c / eq.p[pure[0]]
                else:
                    left, right = (Formula('integer').poly(parts[z]) for z in (x,y))
                    return [f'have cp : Nat.Coprime x_{a}.natAbs x_{b}.natAbs := by',
                            f'  have src : (Int.gcd x_{a} x_{b} : ℤ) = 1 := by first | exact h{i} | rw [Int.gcd_comm]; exact h{i}',
                            '  rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_def]', '  omega',
                            f'have power : (Int.gcd x_{a} (x_{b}^{k}) : ℤ) = 1 := by',
                            f'  rw [Int.gcd_def, Int.natAbs_pow, (cp.pow_right {k}).gcd_eq_one]; rfl',
                            f'obtain ⟨u, v, eq⟩ := euclidRows x_{a} (x_{b}^{k})',
                            'rw [power] at eq',
                            f'have combo : x_{b}^{k} = {left} * x_{x} + {right} * x_{y} := by linarith only [h{j}]',
                            'rw [combo] at eq',
                            f'have doneCop := coprimeByLinear x_{x} x_{y} '
                            f'({left} * v + {"u" if a == x else "0"}) '
                            f'({right} * v + {"u" if a == y else "0"}) (by linarith only [eq])',
                            'rw [Int.gcd_def, doneCop.gcd_eq_one]; rfl']
    return []


def pair_steps(entry, givens):
    i, j = entry['pair']
    a, b = entry['combinations']
    x, y = map(term, entry['values'])
    factors = [val['factors'] for val in entry['values']]
    bridge = []
    if all(len(f) == 1 and f[0][1] == 1 for f in factors):
        bridge = transfer(factors[0][0][0], factors[1][0][0], givens)
    if not bridge:
        bridge = ['first | assumption | (rw [Int.gcd_comm]; assumption) | norm_num']
    lines = [f'have cop{i}_{j} : Nat.Coprime f{i}.natAbs f{j}.natAbs := by',
             f'  have p : (Int.gcd {x} {y} : ℤ) = 1 := by',
             '    ring_nf at *',
             *['    ' + line for line in bridge],
             f'  obtain ⟨s, t, eq⟩ := euclidRows {x} {y}',
             '  rw [p] at eq']
    coeff = [f'(({u})*s+({v})*t)' for u,v in zip(a,b)]
    lines += [f'  apply coprimeByLinear f{i} f{j} {coeff[0]} {coeff[1]}']
    facts = ['eq']
    for idx in (i, j):
        for var in ('s', 't'):
            facts.append(f'congrArg (fun z => {var} * z) linear{idx}')
    return [*lines, '  linarith only [' + ', '.join(facts) + ']']


def root_steps(proof, params, givens):
    ev = proof['evidence']
    k = ev['exponent']
    factors = ev['factors']
    ident = ev['identity']
    num, den = (_int_root(x, k) for x in ident['value'])
    if len(factors) < 2:
        raise Unsupported('幂分解至少需要两个因式')
    values = [f'f{i}' for i in range(len(factors))]
    steps, combinations = [], []
    product = ' * '.join(values)
    for i, f in enumerate(factors):
        terms = [f'({c} : ℤ)*{variable(v)}^{e}' for v,e,c in f['coeffs']]
        expr = '(' + ' + '.join(terms) + ')'
        combinations.append(expr)
        d = f['denominator']
        if d > 1:
            steps += [f'have exact{i} : {d} ∣ {expr} := by',
                      *['  '+line for line in residue_cases(params, d)]]
        steps += [f'let f{i} : ℤ := {expr} / {d}',
                  f'have linear{i} : {expr} = {d} * f{i} := by omega',
                  f'have pos{i} : 0 < f{i} := by elementary_arith']
    result = f"({num} * {term(ident['resultant_term'])})"
    dprod = prod(f['denominator'] for f in factors)
    steps += [f'let result : ℤ := {result} / {den}',
              f'have resultEq : {result} = {den} * result := by omega',
              'have positive : 0 < result := by elementary_arith',
              f'have balance : {product} = result^{k} := by',
              f"  have eq : {den**k} * ({' * '.join(combinations)}) = {dprod} * {result}^{k} := by elementary_arith",
              '  rw [' + ', '.join([*(f'linear{i}' for i in range(len(values))), 'resultEq']) + '] at eq',
              '  linarith only [eq]']
    for pair in ev['coprime_pairs']:
        steps += pair_steps(pair, givens)
    roots = {}
    for i, factor in enumerate(factors):
        rest = [j for j in range(len(values)) if j != i]
        other = ' * '.join(values[j] for j in rest)
        cop = [f'cop{i}_{j}' if i < j else f'cop{j}_{i}.symm' for j in rest]
        chain = cop[0]
        for c in cop[1:]:
            chain = f'({chain}.mul_right {c})'
        steps += [f'have cop{i} : Nat.Coprime f{i}.natAbs ({other}).natAbs := by',
                  f'  try simp only [Int.natAbs_mul]',
                  f'  exact {chain}',
                  f'obtain ⟨r{i}, pr{i}, root{i}⟩ := factorRoot f{i} ({other}) result {k}'
                  f' (by decide) pos{i} cop{i} (by linarith only [balance])']
        roots[proof['bijection'][factor['root']]] = f'r{i}'
    rp = ' * '.join(roots.values())
    rews = ', '.join(f'root{i}' for i in range(len(values)))
    steps += [f'have identity : {rp} = result := by',
              f'  apply positivePowEq _ _ {k} (by decide) (by positivity) positive',
              '  simp only [mul_pow]', f'  rw [{rews}]', '  exact balance']
    return steps + construct([roots[v] for v in proof['witnesses']])
