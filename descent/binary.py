"""齐次式上的局部推理。所有分支和整除条件都在回放时重新计算。"""
from itertools import combinations, product
from math import gcd, prod

from .algebra import Equation, Term, fresh, var
from .facts import Conflict, Coprime, require
from .forms import (X, Y, ONE, Form, Multiple, PrimeTo, Representation, Value,
                    factor, multiply, norm, pair_power, primitive_sign, signatures, vectors)


def coordinates(state):
    names = fresh(state.names, 2)
    state.names.update(names)
    return names


def _pure_power(n, prime):
    if n <= 1:
        return False
    while n % prime == 0:
        n //= prime
    return n == 1


def orient(state, i, p):
    """只有局部剩余类保证恰一项被 p 整除时，才可选它为新的右项。"""
    state.needs('MOD', 'CASE', 'COP', 'EQ', 'ORD')
    eq = state.at(i)
    require(type(p) is int and 2 <= p <= 13 and all(p % j for j in range(2, p)),
            '需要小素数')
    require(eq.powers and len(eq.names) == 3, '需要三个不同底数')
    (x, k), (y, j), (z, e) = eq.powers
    require(k == j == e and k > 1 and k % 2 == 1, '不能给偶次幂任意变号')
    refs = [state.ref(Coprime(a, b)) for a, b in combinations((x, y, z), 2)]
    patterns = signatures(k, p)
    require(patterns and all(sum(s) == 1 for s in patterns),
            f'模 {p**2} 不能确定恰有一项被 {p} 整除')
    # 若选中左项，则将另一左项变号移到右侧，原斜边移到左侧。
    axes = coordinates(state)
    w, = fresh(state.names)
    state.names.add(w)
    ref = state.add(Multiple(w, p, z), 'MOD', i, *refs)
    state.add(Coprime(*axes), 'COP', ref, *refs)
    state.add(Value(axes, X**k + Y**k, 1, w, k), 'CASE', i, ref)


def distribute(state, i, multiple_id):
    """一次因子 L 与余因子 Q 的公因子只能来自 Q(b,-a)，其中 L=aX+bY。"""
    state.needs('FACTOR', 'MOD', 'POW', 'COP', 'DIV', 'EQ')
    value = state.at(i, Value)
    multiple = state.at(multiple_id, Multiple)
    k, p = value.exponent, multiple.prime
    cp = state.ref(Coprime(*value.axes))
    require(value.root == multiple.name and value.scale == 1 and k >= 2, '缺少右侧的整除依据')
    content, lines, q = factor(value.form)
    require(content == 1 and len(lines) == 1 and q.degree > 0 and lines[0]*q == value.form,
            '需要一个一次因子和余因子')
    line, = lines
    a, b = line.coeffs
    require(gcd(a, b) == 1 and _pure_power(abs(q.value(b, -a)), p),
            f'模 {p} 的条件不能覆盖所有可能的公因子')
    # 偶次正定余因子，或奇次幂和除以底数和，保证两个因子都为正。
    definite = q.degree == 2 and q.coeffs[0] > 0 and q.coeffs[1]**2 < 4*q.coeffs[0]*q.coeffs[2]
    odd_sum = k % 2 and value.form == X**k + Y**k and line == X + Y
    require(definite or odd_sum, '尚未证明因子为正')
    modulus = p*p
    residues = {q.value(u, v) % modulus for u, v in product(range(modulus), repeat=2)
                if gcd(u, v, p) == 1 and value.form.value(u, v) % modulus == 0}
    require(residues and all(r and r % p == 0 for r in residues),
            '不能确定余因子中例外素数的指数恰为 1')
    # p 在 Q 中恰有一次，其余素数只落在一侧，指数都被 k 整除。
    s, t = coordinates(state)
    refs = (i, multiple_id, cp)
    lhs = state.add(Value(value.axes, line, p**(k-1), s, k), 'FACTOR', *refs)
    rhs = state.add(Value(value.axes, q, p, t, k), 'FACTOR', *refs)
    state.add(PrimeTo(t, p), 'MOD', rhs, *refs)
    state.add(Equation((Term((), p)*var(s)*var(t),), var(value.root)), 'POW', lhs, rhs, i)


def _divisor(t, p):
    # 若 N(x,y) 是 p 的倍数，寻找能整除所有相容整数对的范数 p 元素。
    possible = [(x, y) for x, y in product(range(p), repeat=2) if norm(t, x, y) % p == 0]
    for a, b in vectors(t, p):
        conjugate = (a+t*b, -b)
        if all(all(v % p == 0 for v in multiply(t, xy, conjugate)) for xy in possible):
            return (a, b)
    return None


def norm_cases(state, i):
    """本原二次型等于常数乘幂。整数对引理给出幂乘单位，逐一保留单位分支。"""
    state.needs('NORM', 'POW', 'COP', 'EQ', 'DIV', 'CASE')
    value = state.at(i, Value)
    p, k = value.scale, value.exponent
    require(value.form.degree == 2, '需要二次型')
    t = value.form.coeffs[1]
    require(abs(t) <= 1 and value.form == norm(t, X, Y), '尚未证明该二次型有带余除法')
    cp = state.ref(Coprime(*value.axes))
    away = state.ref(PrimeTo(value.root, p))
    require(_pure_power(4-t*t, p), '未排除判别式的素因子')
    divisor = _divisor(t, p)
    require(divisor is not None, '找不到整除性已证的整数对')
    choices = {multiply(t, divisor, unit) for unit in vectors(t, 1)}
    if k % 2:
        choices = {primitive_sign(d) for d in choices}
    power = pair_power(t, k)
    branches = {}
    for d in sorted(choices):
        # 分配律在整数和齐次式中一致。直接用坐标系数生成两条式子。
        a, b = d
        f, g = power
        images = (a*f - b*g, b*f + (a+t*b)*g)
        require(norm(t, *images) == p*(value.form**k), '范数恒等式不成立')
        child = state.child()
        axes = coordinates(child)
        rep = Representation(value.axes, axes, images, t, p, value.root, divisor)
        ref = child.add(rep, 'NORM', i, cp, away)
        child.add(Coprime(*axes), 'COP', ref, cp)
        child.add(Value(axes, value.form, 1, value.root, 1), 'NORM', ref)
        branches[f'({a},{b})'] = child
    return branches


def compose(state, i, rep_id):
    state.needs('EQ')
    value = state.at(i, Value)
    rep = state.at(rep_id, Representation)
    require(value.axes == rep.source, '代入坐标不匹配')
    image = value.form.compose(*rep.images)
    new = Value(rep.axes, image, value.scale, value.root, value.exponent)
    require(new not in state.index, '代入未产生新等式')
    ref = state.add(new, 'EQ', i, rep_id)
    # 检查像式是否可能被给定系数整除。穷举局部剩余类，绝不枚举解的大小。
    m = new.scale
    if 'MOD' in state.rules and 1 < m <= 64 and m % rep.prime == 0:
        away = state.ref(PrimeTo(rep.root, rep.prime))
        norm_ref = state.ref(Value(rep.axes, norm(rep.t, X, Y), 1, rep.root, 1))
        possible = {image.value(u, v) % m for u, v in product(range(m), repeat=2)
                    if norm(rep.t, u, v) % rep.prime}
        if 0 not in possible:
            residues = '、'.join(map(str, sorted(possible)))
            state.add(Conflict(f'左侧模 {m} 只能为 {residues}，右侧为 0'), 'MOD', ref, norm_ref, away)


def absolute_factors(state, i):
    """提取互素一次因子的绝对值。若有带符号的线性关系，枚举符号并恢复正数和式。"""
    state.needs('FACTOR', 'COP', 'EQ', 'ORD', 'DIV')
    value = state.at(i, Value)
    cp = state.ref(Coprime(*value.axes))
    content, lines, rest = factor(value.form)
    require(rest == ONE and abs(content) == value.scale and len(lines) >= 2
            and content*prod(lines, start=ONE) == value.form, '还不能完全分解为一次因子')
    for left, right in combinations(lines, 2):
        a, b = left.coeffs
        c, d = right.coeffs
        require(abs(a*d-b*c) == 1, '一次因子的行列式无法保证互素')
    names = fresh(state.names, len(lines))
    state.names.update(names)
    for a, b in combinations(names, 2):
        state.add(Coprime(a, b), 'COP', i, cp)
    term = prod(map(var, names), start=Term(()))
    state.add(Equation((term,), var(value.root, value.exponent)), 'FACTOR', i, cp)
    if len(lines) == 3 and any(lines[0] == s*lines[1] + t*lines[2]
                               for s, t in product((1, -1), repeat=2)):
        # 非零三项带符号和为 0。取最大绝对值为最后一个，另外两项之和恰等于它。
        a, b, c = map(var, names)
        state.add(Equation((a, b), c), 'EQ', i, cp)
