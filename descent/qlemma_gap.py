"""从未解的序目标反推一个缺口。只构造已有 atom 规则能重放的组合。"""
import time
from fractions import Fraction
from itertools import combinations
from math import lcm

from .lemma_residual import _bad, _half, _pair_ratios, _prod
from .qconflict import _flatten_and
from .qformula import Atom, atom, free_vars, poly_from_json, poly_to_json
from .qlinear import solve
from .statement import add, power, scale


def affine_points(grid, gamma, params, domain, deadline):
    """用线性等式校正小赋值。轮换主元，避免总把同一变量固定在零点。

    解 Aδ = b - Ax，自由分量的改变量为零。只给出试探点，调用者还要
    核对全部原前提，尤其是未参与求解的严格界、非线性约束和合取。
    """
    equations = [f.p for g in gamma for f in (_flatten_and(g) or ())
                 if f.op == '=' and f.poly and all(len(m) <= 1 for m, _ in f.poly)]
    if not equations or len(equations) > 16 or not params:
        yield from grid
        return
    for i, xs in enumerate(grid):
        if time.monotonic() >= deadline:
            return
        shift = i % len(params)
        vs = params[shift:] + params[:shift]
        rows = [[p.get(v, Fraction(0)) for v in vs] for p in equations]
        env = dict(zip(params, xs))
        rhs = [-p.get('', Fraction(0)) - sum(a * env[v] for a, v in zip(row, vs))
               for p, row in zip(equations, rows)]
        delta = solve(rows, rhs)
        if delta is None:  # 同一个线性系统无解，不能由此给出正式结论。
            return
        env.update((v, env[v] + d) for v, d in zip(vs, delta))
        if all(abs(x) <= 256 and (domain == 'real' or x.denominator == 1)
               and (domain != 'natural' or x >= 0) and (domain != 'positive' or x > 0)
               for x in env.values()):
            yield tuple(env[v] for v in params)


def _unresolved(p, domain):
    # 单项式直接看不出非负的部分。它们有可能相互抵消，不能据此否定目标。
    domains = {v: 'nn' for m in p for v in m} if domain in ('natural', 'positive') else {}
    return _bad(p, domains)


def _square_parts(p, deadline):
    """用正对角项和交叉项反解 w(u+rv)²，要求至少消去一个对角项。"""
    roots = [_half(m) for m, c in p.items() if c > 0 and _half(m) is not None]
    for u, v in combinations(roots, 2):
        if time.monotonic() >= deadline:
            return
        cross = p.get(_prod(u, v))
        if not cross:
            continue
        a, b = p[_prod(u, u)], p[_prod(v, v)]
        for r in _pair_ratios(p, u, v):
            w = cross / (2 * r)
            if w <= 0 or w > a or w*r*r > b or (w != a and w*r*r != b):
                continue
            # 直接用整系数平方底，避免在整数域把有理数运算写成整除。
            base = {u: Fraction(r.denominator), v: Fraction(r.numerator)}
            w /= r.denominator ** 2
            rest = add(p, power(base, 2), -w)
            yield rest, {'poly': poly_to_json(base), 'coeff': str(w)}


def _known_parts(gamma, p):
    """从目标消去一个正倍数的已知界，剩余部分才是需要的引理。"""
    for i, g in enumerate(gamma):
        if not isinstance(g, Atom) or g.op not in ('>', '>=') or not g.poly:
            continue
        ratios = [p.get(m, 0) / c for m, c in g.poly]
        weight = min(ratios)
        if weight > 0:
            yield add(p, g.p, -weight), {'ref': i, 'coeff': str(weight)}, g.op == '>'


def backward(gamma, goal, domain, deadline, analysis):
    """若 G = wL + 已知非负部分，留下 L 的符号义务及从 L 到 G 的试用方案。"""
    p = goal.p
    missing = _unresolved(p, domain)
    analysis['unresolved_terms'] = poly_to_json(missing)
    analysis['strict'] = goal.op == '>'
    if not missing and goal.op != '>':
        return

    def propose(rest, squares, terms=(), strict=False):
        if not rest or not (set(missing) & set(rest) or goal.op == '>'):
            return
        relation = '>' if goal.op == '>' and not strict else '>='
        if relation == '>=' and not _unresolved(rest, domain):
            return
        den = lcm(*(c.denominator for c in rest.values()))
        lemma = atom(scale(rest, den), relation)
        if not free_vars(lemma):
            return
        refs = [*terms, {'ref': len(gamma), 'coeff': str(Fraction(1, den))}]
        evidence = dict(method='combination', terms=refs, squares=squares, offset='0')
        yield lemma, dict(rule='atom', evidence=evidence)

    for rest, term, strict in _known_parts(gamma, p):
        yield from propose(rest, [], [term], strict)
    for rest, square in _square_parts(p, deadline):
        yield from propose(rest, [square])
        # 与剩余难点无关的独立平方可以一次移到已知侧，无需另发明引理。
        difficult = set(''.join(_unresolved(rest, domain)))
        spare = [m for m, c in rest.items() if m and c > 0 and not difficult.intersection(m)
                 and _half(m) is not None]
        if spare and difficult:
            squares = [square] + [{'poly': {_half(m): '1'}, 'coeff': str(rest[m])}
                                  for m in spare]
            yield from propose({m: c for m, c in rest.items() if m not in spare}, squares)


def integral_squares(tree):
    """保持 cP² = (c/d²)(dP)²。只复制发生变化的路径，不修改缓存证据。"""
    if isinstance(tree, list):
        values = [integral_squares(t) for t in tree]
        return tree if all(a is b for a, b in zip(tree, values)) else values
    if not isinstance(tree, dict):
        return tree
    if tree.get('rule') == 'atom':
        ev = tree['evidence']
        squares = ev.get('squares', [])
        fixed = list(squares)
        for i, item in enumerate(squares):
            p = poly_from_json(item['poly'])
            den = lcm(*(c.denominator for c in p.values()))
            if den > 1:
                fixed[i] = dict(poly=poly_to_json(scale(p, den)),
                                coeff=str(Fraction(item['coeff']) / den**2))
        if fixed != squares:
            return dict(tree, evidence=dict(ev, squares=fixed))
        return tree
    changed = {}
    for key, item in tree.items():
        if isinstance(item, (dict, list)):
            new = integral_squares(item)
            if new is not item:
                changed[key] = new
    return dict(tree, **changed) if changed else tree
