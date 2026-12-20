"""由目标和当前事实生成候选推理。这里只提出证据，正确性由 logic 逐步检查。"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, islice, product
from math import lcm

from .coefficients import solve
from .logic import MAX_RESIDUES, environment, modular_facts, ordered_sides, square_bound
from .statement import ONE, SUM_NAMES, Fact, TooLarge, add, mono, mul, replace, scale


def pack(p):
    return {k: str(v) for k, v in p.items()}


def _degree(p):
    return max(map(len, p), default=0)


def _quotient(large, small):
    for x in small:
        if x not in large:
            return None
        large = large.replace(x, '', 1)
    return large


def _root(term):
    if all(term.count(x) % 2 == 0 for x in set(term)):
        return term[::2]


def _complete(p):
    """逐次配方。从平方项及交叉项计算系数，减去一项后再选主项。"""
    roots = {r for k in p if (r := _root(k)) is not None} | {''}
    for x in sorted(roots, key=lambda k: (-len(k), k))[:24]:
        c = p.get(''.join(sorted(x * 2)), 0)
        if c <= 0:
            continue
        base = mono(x)
        for term, value in p.items():
            y = _quotient(term, x)
            if y is not None and x != y and y in roots:
                base[y] = value / (2 * c)
        yield base
        p = add(p, mul(base, base), -c)
        if not p:
            break


def reductions(p, lines):
    """从等式中选可解出的变量。消去它，同时记录乘数，保证每次都能重放。"""
    eliminated = set()
    for i, line in enumerate(lines, 1):
        f = line.fact
        if f.op != '=' or not f.p:
            continue
        variables = set(''.join(p))
        for x in sorted(variables - eliminated):
            if x not in f.p or any(x in k and k != x for k in f.p):
                continue
            if any(y in k for y in eliminated for k in f.p):
                continue
            # 按 x 的最高次数逐轮消去，p_原 = 商 * 等式左端 + p_余。
            q = {}
            while (degree := max((k.count(x) for k in p), default=0)):
                leading = {k.replace(x, '', 1): v / f.p[x]
                           for k, v in p.items() if k.count(x) == degree}
                q = add(q, leading)
                p = add(p, mul(leading, f.p), -1)
            eliminated.add(x)
            yield i, q, p
            break


def square_goals(statement):
    """反向产生充分条件。陈述的两边和差均从输入计算。"""
    f = statement.fact
    if f.op == '=' and f.p and _degree(f.p) <= 4:
        return [Fact(scale(mul(f.p, f.p), -1), '>=')]
    a, b = ordered_sides(statement)
    if f.op in ('>=', '>') and a and b and max(_degree(a), _degree(b)) <= 4:
        return [Fact(a, '>='), Fact(add(mul(a, a), mul(b, b), -1), f.op)]
    return []


def equal_square_goals(statement):
    a, b = statement.left, statement.right
    if statement.sign == '=' and a and b and max(_degree(a), _degree(b)) <= 1:
        return [Fact(a, '>='), Fact(b, '>='), Fact(add(mul(a, a), mul(b, b), -1), '=')]
    return []


def squares(problem, lines, rules, subgoals):
    """选取前提、单项式根、配方结果及相关二项式作为平方底数。"""
    goal = problem.goal.fact
    if goal.op not in ('>=', '>', '!=') and not subgoals:
        return
    # 反向比较两边的平方时，所需的正平方可以比原目标高一倍次数。
    degree = max(_degree(f.p) for f in [goal, *subgoals])
    for i, line in enumerate(lines, 1):
        f = line.fact
        if f.op in ('!=', '>') and f.p and _degree(f.p) * 2 <= degree:
            yield {'op': 'SQUARE', 'base': pack(f.p), 'refs': [i]}
    bases = list(_complete(goal.p))
    if goal.op == '!=':
        bases.extend(_complete(scale(goal.p, -1)))
    if 'PRODUCT' in rules:
        for _, _, remainder in reductions(goal.p, lines):
            bases.extend(_complete(remainder))
    roots = {r for k in goal.p if (r := _root(k)) is not None}
    relevant = set(goal.p)
    for line in lines:
        relevant.update(line.fact.p)
    for target in subgoals:
        relevant.update(target.p)
    if any(len(k) >= 2 for k in relevant):
        roots.update(problem.names)
        roots.add('')
    bases += [line.fact.p for line in lines if line.fact.op == '>=' and line.fact.p]
    bases += [mono(k) for k in sorted(roots) if k]
    for x, y in combinations(sorted(roots), 2):
        cross = ''.join(sorted(x + y))
        if cross in relevant:
            for sign in (-1, 1):
                bases.append(add(mono(x), mono(y), sign))
    seen = set()
    for base in bases:
        key = tuple(sorted(base.items()))
        if key not in seen and _degree(base) * 2 <= 100:
            seen.add(key)
            if problem.domain != 'real' and 'RESIDUE' in rules and square_bound(base):
                yield {'op': 'SQUARE', 'base': pack(base), 'refs': [], 'discrete': True}
            yield {'op': 'SQUARE', 'base': pack(base), 'refs': []}


def products(problem, lines, depth):
    """按目标的单项式反推乘数，按已知符号前向扩展乘积。"""
    goal = problem.goal.fact
    if goal.op == '|':
        return
    degree = _degree(goal.p)
    if any(line.depth == depth - 1 and line.fact.op == '=' for line in lines):
        for i, factor, _ in reductions(goal.p, lines):
            if set(factor) - {''}:
                yield {'op': 'PRODUCT', 'factor': pack(factor), 'refs': [i]}
    eqs = [(i, line.fact.p) for i, line in enumerate(lines, 1)
           if line.depth == depth - 1 and line.fact.op == '=' and line.fact.p]
    for i, p in eqs:
        targets = set(goal.p)
        for line in lines:
            if line.fact.op == '=':
                targets.update(line.fact.p)
        factors = set(problem.names)
        for t in targets:
            for k in p:
                q = _quotient(t, k)
                if q:
                    factors.add(q)
        for factor in sorted(factors, key=lambda k: (len(k), k)):
            if len(factor) + _degree(p) <= max(degree, 2):
                yield {'op': 'PRODUCT', 'factor': {factor: '1'}, 'refs': [i]}
    if goal.op == '=' or degree < 2:
        return
    positive = [(i, line) for i, line in enumerate(lines, 1)
                if line.fact.op in ('>', '>=') and line.fact.p]
    for (i, a), (j, b) in combinations_with_replacement(positive, 2):
        if max(a.depth, b.depth) != depth - 1:
            continue
        if _degree(a.fact.p) + _degree(b.fact.p) <= degree:
            yield {'op': 'PRODUCT', 'refs': [i, j]}


def combination(lines, p, op, reverse):
    """求满足目标系数且不改变不等号方向的权重。常数 1 可作严格正项。"""
    refs, columns = [], []
    for i, line in enumerate(lines, 1):
        f = line.fact
        if f.op == '=' or op != '=' and f.op in ('>=', '>'):
            refs.append(i)
            columns.append((f.p, f.op))
    if op != '=':
        columns.append((ONE, '>'))
    weights = solve(p, columns, strict=op == '>', reverse=reverse)
    if not weights:
        return None
    offset = weights.pop(len(refs), 0)
    indices = sorted(weights)
    return {'op': 'COMBINE', 'refs': [refs[i] for i in indices], 'offset': str(offset),
            'weights': [str(weights[i]) for i in indices]}


def primitive(series):
    """对每个最高次项消去一次差分，自动得到未知部分和多项式。"""
    k = series.index
    residual, f = series.body, {}
    if max((m.count(k) for m in residual), default=0) > 16:
        raise TooLarge('被加数关于求和变量的次数超过 16')
    while residual:
        m = max(residual, key=lambda term: term.count(k))
        d = m.count(k) + 1
        term = {''.join(sorted(m + k)): residual[m] / d}
        f = add(f, term)
        delta = add(term, replace(term, k, add(mono(k), ONE, -1)), -1)
        residual = add(residual, delta, -1)
    return add(f, replace(f, k, scale(ONE, series.lower - 1)), -1)


def residues(problem, reverse):
    goal = problem.goal.fact
    if (goal.op not in ('|', '!=') or problem.domain == 'real'
            or set(''.join(goal.p)) & set(SUM_NAMES)):
        return
    refs = modular_facts(problem)
    moduli = [goal.modulus] if goal.op == '|' else list(range(2, 13))
    for i in refs:
        m = problem.given[i-1].fact.modulus
        if m:
            moduli.append(lcm(goal.modulus or 1, m))
    # 模数较小时可以提升到倍数，以保留更多前提中的信息。
    if goal.op == '|':
        moduli += [goal.modulus * i for i in range(2, 5)]
    for m in sorted(set(moduli), reverse=reverse):
        selected = [i for i in refs if not problem.given[i-1].fact.modulus
                    or m % problem.given[i-1].fact.modulus == 0]
        if m <= MAX_RESIDUES:
            yield {'op': 'RESIDUE', 'refs': selected, 'modulus': m}


def _samples(problem):
    # 按最大坐标的下标扩展盒子，先测试所有变量都很小的取值。
    values = [] if problem.domain == 'positive' else [0]
    for i in range(1, 7):
        values.append(i)
        if problem.domain in ('real', 'integer'):
            values.append(-i)
    if problem.domain == 'real':
        values += [Fraction(1, 2), Fraction(-1, 2), Fraction(1, 3), Fraction(3, 2)]
    for s in [*problem.given, problem.goal]:
        for side in (s.left, s.right):
            if set(side) == {''}:
                c = side['']
                if (abs(c) <= 99 and c not in values and
                        (problem.domain == 'real' or c.denominator == 1 and
                         (problem.domain == 'integer' or c >= (problem.domain == 'positive')))):
                    values.append(c)
    if not problem.names:
        yield {}
        return
    for k in range(len(values)):
        for indices in product(range(k + 1), repeat=len(problem.names)):
            if k in indices:
                yield {x: values[i] for x, i in zip(problem.names, indices)}


def witness(problem, *, limit=4096):
    """有限枚举只用于否证。没有见证不携带任何真假信息。"""
    cost = sum(sum(len(k) + 1 for k in s.fact.p) for s in [*problem.given, problem.goal])
    budget = min(limit, max(32, 250000 // max(1, cost)))
    if problem.sums:
        budget = min(budget, 512)
    count = 0
    for values in islice(_samples(problem), budget):
        count += 1
        env = environment(problem, values)
        if all(s.fact.holds(env) for s in problem.given) and not problem.goal.fact.holds(env):
            return {k: str(v) for k, v in values.items()}, count
    return None, count
