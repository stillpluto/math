"""单步推理内核。这里不选择目标、动作或证明路径。"""
from itertools import combinations, product
from math import isqrt, prod

from . import binary
from .algebra import Equation, Term, fresh, var
from .facts import Common, Coprime, Parity, require, saturate
from .forms import Multiple


def allocate(state, n):
    names = fresh(state.names, n)
    state.names.update(names)
    return tuple(map(var, names))


def _gcd(state, i):
    state.needs('GCD', 'CASE')
    eq = state.at(i)
    require(eq.gcd_pair, '需要三个不同的底数，其中两项同次')
    x, y = eq.gcd_pair
    primitive, common = state.child(), state.child()
    primitive.add(Coprime(x, y), 'GCD', i)
    d, = allocate(common, 1)
    common.add(Common(x, y, d.atom[0]), 'GCD', i)
    return {'=1': primitive, '>1': common}


def _parity(state, i):
    state.needs('CASE', 'MOD')
    eq = state.at(i)
    require(eq.powers is not None, '奇偶分支需要两个幂的和')
    x, y = (t.atom[0] for t in eq.lhs)
    require(x != y, '不能分别指定同一变量的奇偶性')
    domains = [(1, 0) if state.parity(t) is None else (state.parity(t),) for t in (x, y)]
    symmetric = state.symmetric(x, y)
    children = {}
    for a, b in product(*domains):
        label = f'{a}{b}'
        if symmetric and label[::-1] in children:
            children[label] = label[::-1]  # 只有全部事实对称时才允许共用另一支
            continue
        child = state.child()
        child.add(Parity(x, a), 'CASE', i)
        child.add(Parity(y, b), 'CASE', i)
        children[label] = child
    return children


def _scale(state, i, common_id):
    state.needs('EQ', 'DIV', 'POW', 'ORD')
    eq = state.at(i)
    common = state.at(common_id, Common)
    require(eq.gcd_pair == (common.a, common.b) and eq.scale_weights,
            '公因子或指数不满足整次幂约分条件')
    # d 的同一幂整除两项，就整除第三项（可为和或差）。再按同次幂整除取商。
    d = var(common.d)
    reduced, defs, refs = {}, {}, []
    for (name, _), weight, quotient in zip(eq.powers, eq.scale_weights, allocate(state, 3)):
        reduced[name] = quotient
        defs[name] = d**weight * quotient
        rule = 'DIV' if name in eq.gcd_pair else 'POW'
        refs.append(state.add(Equation((defs[name],), var(name)), rule, i, common_id))
    new = eq.replace(reduced)
    factor = d**dict(eq.powers)[common.a]
    multiplied = Equation(tuple(factor*t for t in new.lhs), factor*new.rhs)
    require(eq.replace(defs).polynomial() == multiplied.polynomial(), '约分不保持等式')
    state.add(new, 'EQ', i, *refs)


def _pythagorean(state, i):
    """通用引理：U=(C+A)/2,V=(C-A)/2 互素，UV=(B/2)^2，故 U=M²,V=N²。"""
    state.needs('PY', 'EQ', 'DIV', 'COP', 'MOD', 'SQ', 'ORD')
    eq = state.at(i)
    require(eq.powers and all(n % 2 == 0 for _, n in eq.powers), '不是三个平方的关系')
    a, b, c = (var(x, n//2) for x, n in eq.powers)
    if state.parity(a.atom[0]) == 0:
        a, b = b, a
    x, y = a.atom[0], b.atom[0]
    refs = (i, state.ref(Coprime(x, y)), state.ref(Parity(x, 1)), state.ref(Parity(y, 0)))
    m, n = allocate(state, 2)
    # 两个半和差是正整数。相加、相减、相乘分别恢复 C、A、B。
    state.add(Equation((a, n**2), m**2), 'PY', *refs)
    state.add(Equation((Term((), 2)*m*n,), b), 'PY', *refs)
    state.add(Equation((m**2, n**2), c), 'PY', *refs)
    state.add(Coprime(m.atom[0], n.atom[0]), 'PY', *refs)


def _substitute(state, i, definition_id):
    eq, definition = state.at(i), state.at(definition_id)
    require(i != definition_id and definition.definition, '代入需要另一条变量定义')
    name, value = definition.definition
    require(name in eq.names and name not in value.names, '替换对象不符')
    result = eq.replace({name: value})
    require(result not in state.index, '代入未产生新等式')
    state.add(result, 'EQ', i, definition_id)


def _conjugate(state, difference_id, sum_id):
    state.needs('EQ', 'CONJ')
    difference, total = state.at(difference_id), state.at(sum_id)
    result = difference.conjugate_product(total)
    require(result is not None and result not in state.index, '两式不能配成新的平方差')
    state.add(result, 'CONJ', difference_id, sum_id)


def _square_product(eq):
    require(len(eq.lhs) == 1 and eq.rhs.atom and eq.rhs.atom[1] == 2, '右侧须为平方')
    return eq.lhs[0], eq.rhs.atom[0]


def _cancel(state, i):
    state.needs('DIV', 'POW', 'EQ')
    term, name = _square_product(state.at(i))
    d = isqrt(term.coeff)
    require(d > 1 and d*d == term.coeff, '常数因子必须是大于 1 的平方')
    # d² | name² 保证商是正整数，不依赖未经检查的有理数除法。
    h, = allocate(state, 1)
    ref = state.add(Equation((Term(h.factors, d),), var(name)), 'POW', i)
    state.add(Equation((Term(term.factors),), h**2), 'EQ', i, ref)


def _extract(state, i, rule='SQ'):
    state.needs(rule, 'COP')
    eq = state.at(i)
    require(len(eq.lhs) == 1 and eq.rhs.atom, '需要乘积等于幂')
    root, k = eq.rhs.atom
    require(k == 2 if rule == 'SQ' else k > 2, '拆分规则与幂次不符')
    term = eq.lhs[0]
    require(term.coeff == 1 and len(term.names) >= 2 and all(n == 1 for _, n in term.factors),
            '需要若干正整数因子的乘积')
    refs = [state.ref(Coprime(a, b)) for a, b in combinations(term.names, 2)]
    roots = allocate(state, len(term.names))
    powers = [state.add(Equation((r**k,), var(factor)), rule, i, *refs)
              for factor, r in zip(term.names, roots)]
    if rule == 'POWER':
        state.needs('EQ', 'POW')
        state.add(Equation((prod(roots, start=Term(())),), var(root)), 'POW', i, *powers)


# 分支规则与单后继规则都是无状态的。证书回放只调用指定规则，不枚举候选。
BRANCH = {'GCD': _gcd, 'PARITY': _parity, 'NORM': binary.norm_cases,
          'PDIVIDE': binary.pdivide}
SINGLE = {'SCALE': _scale, 'PY': _pythagorean, 'SUB': _substitute, 'CONJ': _conjugate,
          'CANCEL': _cancel, 'SQ': _extract, 'POWER': lambda s, i: _extract(s, i, 'POWER'),
          'ORIENT': binary.orient, 'DISTRIBUTE': binary.distribute,
          'VALUE': binary.value_from_equation,
          'COMPOSE': binary.compose, 'ABS': binary.absolute_factors}


def apply(state, action):
    op, *ids = action
    require(op in BRANCH or op in SINGLE, f'未知规则 {op}')
    require(len(ids) == (2 if op in ('SCALE', 'SUB', 'CONJ', 'ORIENT', 'DISTRIBUTE', 'PDIVIDE', 'COMPOSE') else 1),
            '前提数量不对')
    if op in BRANCH:
        children = BRANCH[op](state, *ids)
    else:
        child = state.child()
        SINGLE[op](child, *ids)
        children = {'next': child}
    require(children, '没有任何后继分支')
    for child in children.values():
        if not isinstance(child, str):
            child.used.add(tuple(action))
            saturate(child)
    return children


def order_edges(state):
    """(左项, 关系, 右项, 依据编号)。编号 0 表示乘正整数只会增大或不变。"""
    for i, bound in state.facts(Multiple):
        yield bound.name, '<=', bound.bound, i
    terms = set()
    for i, eq in state.facts(Equation):
        terms.update(eq.terms)
        for t in eq.lhs:
            if len(eq.lhs) == 1:
                yield str(t), '=', str(eq.rhs), i
                yield str(eq.rhs), '=', str(t), i
            else:
                yield str(t), '<', str(eq.rhs), i
                if t.atom and eq.rhs.atom and t.atom[1] == eq.rhs.atom[1] > 1:
                    yield t.atom[0], '<', eq.rhs.atom[0], i
    strict = {common.d: i for i, common in state.facts(Common)}
    terms.update(var(x) for term in tuple(terms) for x in term.names)
    terms = sorted(terms)
    for b in terms:
        powers = dict(b.factors)
        for a in terms:
            if a == b or b.coeff % a.coeff or any(powers.get(x, 0) < n for x, n in a.factors):
                continue
            left = dict(a.factors)
            ref = next((strict[x] for x, n in b.factors if x in strict and n > left.get(x, 0)), 0)
            yield str(a), '<' if ref or a.coeff < b.coeff else '<=', str(b), ref
