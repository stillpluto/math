"""由目标和当前事实生成候选推理。这里只提出证据，正确性由 logic 逐步检查。"""
import math
import random
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, islice, permutations, product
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


_SOS_CACHE = {}


def _ldl(gram, basis, p):
    """精确 LDL 分解。成功时返回底数多项式列表，权重由重构等式保证。"""
    n = len(basis)
    rest = [row[:] for row in gram]
    bases, weights = [], []
    for i in range(n):
        d = rest[i][i]
        if d < 0:
            return []
        if d == 0:
            if any(rest[i][j] for j in range(n)):
                return []
            continue
        row = [Fraction(0)] * n
        row[i] = Fraction(1)
        for j in range(i + 1, n):
            row[j] = rest[i][j] / d
        bases.append({basis[j]: row[j] for j in range(i, n) if row[j]})
        weights.append(d)
        for j in range(i, n):
            for k in range(i, n):
                rest[j][k] -= d * row[j] * row[k]
    recon = {}
    for base, weight in zip(bases, weights):
        recon = add(recon, scale(mul(base, base), weight))
    return bases if recon == p else []


def _sos_bases(p):
    """在目标自身的置换对称性下参数化 Gram 矩阵，枚举自由参数找平方和分解。

    只生成候选平方底数。自由参数至多三个，用有理网格枚举；结果按多项式缓存，
    即使枚举无果也只是一次有界搜索，正确性始终由核验器检查。
    """
    key = tuple(sorted(p.items()))
    if key in _SOS_CACHE:
        return _SOS_CACHE[key]
    result = _sos_search(p)
    if len(_SOS_CACHE) > 256:
        _SOS_CACHE.clear()
    _SOS_CACHE[key] = result
    return result


def _sos_search(p):
    if not p:
        return []
    degrees = {len(k) for k in p}
    if len(degrees) != 1:
        return []
    degree = degrees.pop()
    if degree < 4 or degree % 2:
        return []
    half = degree // 2
    variables = sorted(set(''.join(p)))
    if len(variables) > 4:
        return []
    basis = [''.join(t) for t in combinations_with_replacement(variables, half)]
    if not 4 <= len(basis) <= 10:
        return []
    index = {m: i for i, m in enumerate(basis)}

    def mapped(mono_key, trans):
        return ''.join(sorted(mono_key.translate(trans)))

    group = []
    for perm in permutations(variables):
        trans = str.maketrans(''.join(variables), ''.join(perm))
        if {mapped(k, trans): v for k, v in p.items()} == p:
            group.append([index[mapped(m, trans)] for m in basis])
    # Gram 矩阵在对称群下不变：以置换轨道为未知数。
    orbit_id = {}
    unknowns = 0
    for i in range(len(basis)):
        for j in range(i, len(basis)):
            if (i, j) in orbit_id:
                continue
            members = set()
            for image in group:
                a, b = image[i], image[j]
                members.add((min(a, b), max(a, b)))
            for pair in members:
                orbit_id[pair] = unknowns
            unknowns += 1
    equations = {}
    for i in range(len(basis)):
        for j in range(i, len(basis)):
            prod = ''.join(sorted(basis[i] + basis[j]))
            coeff = equations.setdefault(prod, {})
            oid = orbit_id[(i, j)]
            coeff[oid] = coeff.get(oid, 0) + (1 if i == j else 2)
    rows = []
    for prod in sorted(set(equations) | set(p)):
        coeff = equations.get(prod, {})
        rows.append([Fraction(coeff.get(o, 0)) for o in range(unknowns)]
                    + [p.get(prod, Fraction(0))])
    pivots, rank = [], 0
    for col in range(unknowns):
        found = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if found is None:
            continue
        rows[rank], rows[found] = rows[found], rows[rank]
        pivot = rows[rank][col]
        rows[rank] = [v / pivot for v in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                factor = rows[i][col]
                rows[i] = [a - factor * b for a, b in zip(rows[i], rows[rank])]
        pivots.append(col)
        rank += 1
        if rank == len(rows):
            break
    if any(not any(row[:unknowns]) and row[unknowns] for row in rows):
        return []
    free = [c for c in range(unknowns) if c not in pivots]
    if len(free) > 3:
        return []
    pivot_row = {c: rows[k] for k, c in enumerate(pivots)}
    if not free:
        grids = [()]
    elif len(free) <= 2:
        grids = product([Fraction(i, 2) for i in range(-6, 9)], repeat=len(free))
    else:
        grids = product([Fraction(i) for i in range(-4, 5)], repeat=len(free))
    for combo in grids:
        values = [Fraction(0)] * unknowns
        for c, v in zip(free, combo):
            values[c] = v
        for c in pivots:
            row = pivot_row[c]
            values[c] = row[unknowns] - sum(row[f] * values[f] for f in free)
        gram = [[values[orbit_id[(min(i, j), max(i, j))]]
                 for j in range(len(basis))] for i in range(len(basis))]
        result = _ldl(gram, basis, p)
        if result:
            return result
    return []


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
    bases.extend(_sos_bases(goal.p))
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
    # 分类子问题中差变量的交叉单项式未必出现在残差中，且残差常带负系数；
    # 此时放行变量之差的平方底数，顶层搜索仍按交叉单项式是否相关控制额度。
    differences = ('ORDER' not in rules and 'AUX' not in rules
                   and any(v < 0 for v in goal.p.values()))
    for x, y in combinations(sorted(roots), 2):
        cross = ''.join(sorted(x + y))
        if cross in relevant or (differences and len(x) == len(y) == 1
                                 and x.isalpha() and y.isalpha()):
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

    def _monomial(line):
        return len(line.fact.p) == 1 and next(iter(line.fact.p.values())) > 0

    # 单项式与单项式的乘积链先行，否则复合乘积会挤占候选事实额度。
    pairs = sorted(combinations_with_replacement(positive, 2),
                   key=lambda pair: not (_monomial(pair[0][1]) and _monomial(pair[1][1])))
    for (i, a), (j, b) in pairs:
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


def _float_terms(poly, names):
    index = {c: i for i, c in enumerate(names)}
    if any(c not in index for term in poly for c in term):
        return None
    return [(float(v), tuple((index[c], term.count(c)) for c in set(term)))
            for term, v in poly.items()]


def _eval_float(terms, x):
    total = scale = 0.0
    for coeff, exps in terms:
        v = coeff
        for idx, e in exps:
            v *= x[idx] ** e
        total += v
        scale += abs(v)
    return total, scale


def _nelder_mead(f, x0, max_evals, target):
    n = len(x0)
    pts = [x0[:]]
    for i in range(n):
        p = x0[:]
        p[i] += 0.7
        pts.append(p)
    evals = 0

    def ev(p):
        nonlocal evals
        evals += 1
        return f(p)

    vals = [ev(p) for p in pts]
    while evals < max_evals:
        order = sorted(range(n + 1), key=lambda i: vals[i])
        pts = [pts[i] for i in order]
        vals = [vals[i] for i in order]
        if vals[0] < target:
            break
        cent = [sum(p[i] for p in pts[:-1]) / n for i in range(n)]
        xr = [cent[i] + (cent[i] - pts[-1][i]) for i in range(n)]
        vr = ev(xr)
        if vr < vals[0]:
            if evals >= max_evals:
                pts[-1], vals[-1] = xr, vr
                break
            xe = [cent[i] + 2 * (cent[i] - pts[-1][i]) for i in range(n)]
            ve = ev(xe)
            pts[-1], vals[-1] = (xe, ve) if ve < vr else (xr, vr)
        elif vr < vals[-2]:
            pts[-1], vals[-1] = xr, vr
        else:
            if evals >= max_evals:
                break
            xc = [cent[i] + 0.5 * (pts[-1][i] - cent[i]) for i in range(n)]
            vc = ev(xc)
            if vc < vals[-1]:
                pts[-1], vals[-1] = xc, vc
            else:
                for i in range(1, n + 1):
                    if evals >= max_evals:
                        break
                    pts[i] = [pts[0][j] + 0.5 * (pts[i][j] - pts[0][j]) for j in range(n)]
                    vals[i] = ev(pts[i])
    best = min(range(len(vals)), key=lambda i: vals[i])
    return pts[best], vals[best], evals


def _round_exact(problem, x):
    names = list(problem.names)
    if problem.domain == 'positive':
        candidates = [[Fraction(max(1, round(v * s))) for v in x]
                      for s in (1, 100, 10000, 1000000)]
    elif problem.domain == 'natural':
        candidates = [[Fraction(max(0, round(v * s))) for v in x]
                      for s in (1, 100, 10000, 1000000)]
    elif problem.domain == 'integer':
        candidates = [[Fraction(round(v)) for v in x]]
    else:
        candidates = [[Fraction(v).limit_denominator(d) for v in x]
                      for d in (1000, 100000, 10000000)]
    for cand in candidates:
        env = dict(zip(names, cand))
        try:
            if (problem.defined(env)
                    and all(s.fact.holds(env) for s in problem.given)
                    and not problem.goal.fact.holds(env)):
                return {k: str(v) for k, v in env.items()}
        except (KeyError, ValueError, ZeroDivisionError):
            continue
    return None


def _optimize_witness(problem, eval_budget):
    """浮点 Nelder-Mead 最小化归一化目标；命中后有理化并精确核验才返回。

    只搜索不裁决：浮点近似的成败不影响声音性，最终见证必须通过精确代入。
    """
    names = list(problem.names)
    if (not names or problem.sums or problem.goal.fact.op not in ('>=', '>')
            or any(s.fact.op == '|' for s in problem.given)):
        return None, 0
    goal_terms = _float_terms(problem.goal.fact.p, names)
    given_terms = [(_float_terms(s.fact.p, names), s.fact.op) for s in problem.given]
    if goal_terms is None or any(t is None for t, _ in given_terms):
        return None, 0
    total_terms = len(goal_terms) + sum(len(t) for t, _ in given_terms)
    max_evals = min(eval_budget, max(600, 400000 // max(1, total_terms)))
    if max_evals < 50:
        return None, 0
    exponential = problem.domain in ('positive', 'natural')

    def to_x(y):
        if exponential:
            return [math.exp(max(-12.0, min(12.0, v))) for v in y]
        return [max(-1e6, min(1e6, v)) for v in y]

    def objective(y):
        x = to_x(y)
        gv, gs = _eval_float(goal_terms, x)
        score = gv / (gs + 1e-300)
        penalty = 0.0
        for terms, op in given_terms:
            v, sc = _eval_float(terms, x)
            if op in ('>=', '>'):
                penalty += max(0.0, -v) / (sc + 1e-300)
            elif op == '=':
                penalty += abs(v) / (sc + 1e-300)
        return score + 1e4 * penalty

    rng = random.Random(987654321)
    n = len(names)
    alt = [8.0 if i % 2 == 0 else 1.0 for i in range(n)]
    starts = [[a * math.exp(rng.gauss(0, 0.5)) for a in alt], alt,
              [1.0 if i % 2 == 0 else 8.0 for i in range(n)], [1.0] * n,
              [math.exp(rng.uniform(-1, 2)) if exponential else rng.gauss(0, 1.5)
               for _ in range(n)]]
    if not exponential:
        starts.insert(1, [8.0 if i % 2 == 0 else -1.0 for i in range(n)])
    used = 0
    per_start = max(200, max_evals // 3)
    for sx in starts:
        if used >= max_evals:
            break
        y0 = [math.log(max(1e-9, v)) if exponential else v for v in sx]
        ybest, _score, evals = _nelder_mead(objective, y0,
                                            min(per_start, max_evals - used), -1e-4)
        used += evals
        found = _round_exact(problem, to_x(ybest))
        if found:
            return found, used
    return None, used


def witness(problem, *, limit=4096):
    """有限枚举只用于否证。没有见证不携带任何真假信息。

    穷举小取值失败后，再用有界浮点优化探索较大取值的见证；
    优化相只提名候选，最终仍须精确代入核验。
    """
    cost = sum(sum(len(k) + 1 for k in s.fact.p) for s in [*problem.given, problem.goal])
    budget = min(limit, max(32, 250000 // max(1, cost)))
    if problem.sums:
        budget = min(budget, 512)
    count = 0
    for values in islice(_samples(problem), budget):
        count += 1
        env = environment(problem, values)
        if problem.defined(env) and all(s.fact.holds(env) for s in problem.given) \
                and not problem.goal.fact.holds(env):
            return {k: str(v) for k, v in values.items()}, count
    remaining = limit - count
    if remaining > 0:
        found, extra = _optimize_witness(problem, remaining)
        count += extra
        if found:
            return found, count
    return None, count
