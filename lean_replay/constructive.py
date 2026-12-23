"""按构造证书重建正整数递降。Lean 单独核对映射、分支、根和下降量。"""
from math import isqrt
from pathlib import Path

from descent import gdcheck
from descent.algebra import Equation, Term, parse, var
from descent.facts import Common, State, saturate
from descent.rules import apply
from .emit import Unsupported
from .tactics import ROOT_LEMMAS, branch, indent

LEMMAS = ROOT_LEMMAS + '\n' + Path(__file__).with_name('Descent.lean').read_text(encoding='utf-8')
COP = '(by first | assumption | exact Nat.Coprime.symm (by assumption))'


def need(condition, reason):
    if not condition:
        raise Unsupported('构造递降暂不支持' + reason)


def term(t):
    factors = [str(t.coeff)] if t.coeff != 1 else []
    factors += [f'v_{x}' if k == 1 else f'v_{x}^{k}' for x, k in t.factors]
    return '*'.join(factors) or '1'


def equation(eq):
    return ' + '.join(map(term, eq.lhs)) + ' = ' + term(eq.rhs)


def scale(state, child, eq, ref):
    (x, j), (y, k), (z, n) = eq.powers
    need(j == k and j % n == 0, '跨等号约分')
    d = state.at(ref, Common).d
    rows = child.records[child.start:child.start+4]
    u, v, w = [next(iter(row.fact.names - eq.names - {d})) for row in rows[:3]]
    factor = f'(v_{d}^{j//n})'
    return [f'obtain ⟨v_{u}, def_{u}⟩ := Int.gcd_dvd_left v_{x} v_{y}',
            f'obtain ⟨v_{v}, def_{v}⟩ := Int.gcd_dvd_right v_{x} v_{y}',
            f'change v_{x} = v_{d} * v_{u} at def_{u}',
            f'change v_{y} = v_{d} * v_{v} at def_{v}',
            f'have pos_{u} := pos_of_mul_pos_right (def_{u} ▸ pos_{x} : 0 < v_{d}*v_{u}) pos_{d}.le',
            f'have pos_{v} := pos_of_mul_pos_right (def_{v} ▸ pos_{y} : 0 < v_{d}*v_{v}) pos_{d}.le',
            f'obtain ⟨v_{w}, pos_{w}, def_{w}, reduced⟩ := dividePower {factor} v_{z} '
            f'(v_{u}^{j}+v_{v}^{k}) {n} (by decide) (by positivity) pos_{z} (by',
            f'  rw [def_{u}, def_{v}] at solution',
            '  linarith only [solution])',
            f'have gt := one_lt_pow₀ gt_{d} (show {j//n} ≠ 0 by decide)',
            f'have smaller := mul_lt_mul_of_pos_right gt pos_{w}']


def roots(eq, evidence):
    fs = evidence['factors']
    k = evidence['exponent']
    if all(f['denominator'] == 1 and len(f['coeffs']) == 1
           and f['coeffs'][0][1:] == [1, 1] for f in fs):
        # 每个因式分别与剩余因式的积互素。根用 gcd 构造。
        xs = [f['coeffs'][0][0] for f in fs]
        need(len(xs) >= 2, '单因子开方')
        steps = []
        for x, f in zip(xs, fs):
            r = f['root']
            rest = [y for y in xs if y != x]
            others = '*'.join(f'v_{y}' for y in rest)
            steps += [f'have cop_{r} : RelPrime v_{x} ({others}) := by',
                      '  unfold RelPrime',
                      '  try simp only [Int.natAbs_mul]']
            for _ in rest[1:]:
                steps += ['  apply Nat.Coprime.mul_right']
            steps += ['  all_goals first | assumption | exact Nat.Coprime.symm (by assumption)',
                      f'obtain ⟨v_{r}, pos_{r}, def_{r}⟩ := factorRoot v_{x} ({others}) '
                      f'({term(eq.rhs.root(k))}) {k} (by decide) pos_{x} cop_{r} (by linarith)']
        return steps
    need(k == 2 and len(fs) == 2 and eq.powers, '此因式分组')
    # 按子证书给出的半差、半和绑定根名，不能假定直角边顺序。
    a, b, c = (t.root(2) for t in eq.terms)
    need(a and b and c, '非平方三项式')
    factors = {}
    for f in fs:
        coeffs = {(x, e): n for x, e, n in f['coeffs']}
        need(f['denominator'] == 2 and coeffs.pop(c.atom, None) == 1 and len(coeffs) == 1,
             '非半和差因式')
        (base, sign), = coeffs.items()
        factors[base, sign] = f['root']
    if (b.atom, -1) in factors:
        a, b = b, a
    need((a.atom, -1) in factors and (a.atom, 1) in factors, '非共轭因子')
    u, v = factors[a.atom, -1], factors[a.atom, 1]
    (x, i), (y, j) = a.atom, b.atom
    return [f'have legs_{u} : RelPrime v_{x} v_{y} := {COP}',
            f'have cp_{u} := copPowers legs_{u} {i} {j}',
            f'obtain ⟨v_{u}, v_{v}, pos_{u}, pos_{v}, diff_{u}, sum_{u}, prod_{u}, '
            f'pair_{u}, leg_{u}, left_{u}, right_{u}⟩ :=',
            f'  halfRoots (v_{x}^{i}) (v_{y}^{j}) ({term(c)}) (by positivity) (by positivity)'
            f' (by positivity) cp_{u} (by first | assumption | simpa only [pow_one] using odd_{x})'
            ' (by linarith)',
            f'have base_{u} := copBase v_{x} {i} (by decide) leg_{u}']


def minimum(state, eq, args):
    z = state.goal.rhs.atom[0]
    need(len(args) == 1 or args[1] == {'kind': 'var', 'var': z}, '非右端底数度量')
    witnesses = eq.witnesses(state.goal)
    values = ' '.join(f'({term(witnesses[x])})' for x, _ in state.goal.powers)
    steps = [f'apply smallerSolution {values} (by positivity) (by positivity) (by positivity)',
             '· first | assumption | linarith']
    terms = {str(t): t for _, fact in state.facts(Equation) for t in fact.terms}
    terms.update({x: var(x) for x in state.names})
    for i, (a, op, b, ref) in enumerate(args[0]):
        need(a in terms and b in terms, '非单项式界')
        left, right = terms[a], terms[b]
        if op == '<=' and left.atom and right.atom and left.atom[0] == right.atom[0]:
            proof = f'nlinarith only [pos_{left.atom[0]}]'
        elif op == '<' and ref and isinstance(state.records[ref-1].fact, Common):
            proof = 'linarith only [smaller]'
        elif op == '<' and ref and left in state.at(ref).lhs:
            other, = [t for t in state.at(ref).lhs if t != left]
            proof = f'linarith [show 0 < {term(other)} by positivity]'
        else:
            proof = 'first | assumption | linarith'
        steps.append(f'have edge{i} : {term(left)} {op} {term(right)} := by {proof}')
    steps.append('linarith only [' + ', '.join(f'edge{i}' for i in range(len(args[0]))) + ']')
    return steps


def walk(state, node):
    op, index, *args = node['action']
    eq = state.at(index)
    branches = node['branches']
    if op == 'MIN':
        return minimum(state, eq, args)
    if op == 'ROOTS':
        children = gdcheck.check_roots(state, index, *args)
    else:
        children = apply(state, node['action'])

    def visit(key):
        return walk(children[key], branches[key])

    if op == 'GCD':
        need(eq == state.goal and eq.gcd_pair == tuple(t.atom[0] for t in eq.lhs), '此公因子分支')
        x, y = eq.gcd_pair
        common = children['>1']
        d = common.records[common.start].fact.d
        return [f'by_cases primitive : RelPrime v_{x} v_{y}', *branch(visit('=1')),
                f'let v_{d} : ℤ := Int.gcd v_{x} v_{y}',
                f'have pos_{d} : 0 < v_{d} := by',
                f'  have := Int.gcd_pos_of_ne_zero_left v_{y} pos_{x}.ne\'', '  omega',
                f'have gt_{d} : 1 < v_{d} := by',
                '  unfold RelPrime at primitive', '  rw [Nat.coprime_iff_gcd_eq_one] at primitive',
                f'  simp only [v_{d}, Int.gcd_def] at *', '  omega', *visit('>1')]
    if op == 'PARITY':
        (x, j), (y, k), (z, n) = eq.powers
        need(eq == state.goal and j == k and j % 2 == n % 2 == 0
             and children.get('01') == '10'
             and all(branches[l]['action'][0] == 'FALSE' for l in ('00','11')), '非对称奇偶分支')
        # 同奇同偶由 legParity 排除；镜像支交换两个实参，保留下降量。
        m = j//2
        return [f'have oriented (v_{x} v_{y} : ℤ) (pos_{x} : 0 < v_{x}) (pos_{y} : 0 < v_{y})',
                f'    (primitive : RelPrime v_{x} v_{y}) (solution : {equation(eq)})',
                f'    (oddPower : v_{x}^{m}%2 = 1) : False := by',
                f'  have odd_{x} := oddBase v_{x} {m} (by decide) oddPower', *indent(visit('10')),
                f'have par := legParity (c := v_{z}^{n//2}) (copPowers primitive {m} {m}) '
                '(by linarith only [solution])',
                'rcases par.1 with h | h',
                f'· exact oriented v_{x} v_{y} pos_{x} pos_{y} primitive solution h.1',
                f'· exact oriented v_{y} v_{x} pos_{y} pos_{x} primitive.symm (by linarith) h.1']
    child = children['next']
    if op == 'ROOTS':
        steps = roots(eq, args[0])
    elif op == 'SCALE':
        need(eq == state.goal, '中间式缩放')
        steps = scale(state, child, eq, args[0])
    elif op == 'CANCEL':
        d = isqrt(eq.lhs[0].coeff)
        r, = child.names - state.names
        z = eq.rhs.atom[0]
        steps = [f'obtain ⟨v_{r}, pos_{r}, def_{r}, reduced_{r}⟩ := dividePower {d} v_{z} '
                 f'({term(Term(eq.lhs[0].factors))}) 2 (by decide) (by decide) pos_{z} (by linarith)']
    elif op == 'SUB':
        x, val = state.at(args[0]).definition
        new = child.records[child.start].fact
        steps = [f'have sub{child.start} : {equation(new)} := by',
                 f'  have src : {equation(eq)} := by first | assumption | linarith',
                 f'  rw [show v_{x} = {term(val)} by first | symm; assumption | linarith] at src', '  linarith only [src]']
    else:
        raise Unsupported(f'未接入的递降步骤 {op}')
    return steps + visit('next')


def replay(cert, source):
    original, goal = parse(cert['goal']), parse(cert['candidate'])
    (x, j), (y, k), (z, n) = goal.powers
    rhs, power = original.rhs.atom
    state = saturate(State(goal, frozenset(cert['rules']), original.names))
    return [f'refine descendThird (fun a b c => a^{j} + b^{k} = c^{n}) ?_ '
            f'x_{x} x_{y} (x_{rhs}^{power//n}) (by elementary_arith) (by elementary_arith) '
            f'(by positivity) (by linarith only [{source}])',
            f'intro v_{x} v_{y} v_{z} pos_{x} pos_{y} pos_{z} solution smallerSolution',
            f'change {equation(goal)} at solution', *walk(state, cert['tree'])]


def kernel_steps(node, count, order):
    # 自然演绎可能在进入此节点前已引入部分变量或等式前提。
    names = []
    for _, v in node['eigen']:
        names.append(f'x_{v}')
        if order:
            names.append(f'domain_{v}')
    ref = node['source']['ref']
    steps = []
    if ref == count:
        if names:
            steps.append('first | (intro ' + ' '.join(names) + f' h{ref})'
                         ' | (intro negated; obtain ⟨' + ', '.join(names) + f', h{ref}⟩ := negated)')
        else:
            steps.append(f'intro h{ref}')
    else:
        steps.append('exfalso')
    projections = ''.join('.1' if side == 'left' else '.2' for side in node['source']['path'])
    return steps + replay(node['certificate'], f'h{ref}{projections}')
