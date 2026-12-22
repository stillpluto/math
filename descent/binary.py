"""齐次式上的局部推理。所有分支和整除条件都在回放时重新计算。"""
from itertools import combinations, product
from math import gcd, prod

from .algebra import Equation, Term, fresh, var
from .distribution import (DistributionEvidence, ENUMERATION_WORK_LIMIT, form_from_equation,
                           is_prime, known_divisibility, plan_distribution)
from .facts import Conflict, Coprime, require
from .forms import (X, Y, ONE, Form, Multiple, PrimeTo, Representation, Value,
                    factor, multiply, norm, pair_power, primitive_sign, signatures,
                    spec_multiply, spec_norm, vectors)
from .normring import (NormStatement, branch_coeffs, checked_statement, find_divisor, images_for,
                       prime_factors, spec_for_coeffs, spec_for_form, statement_from_equation)


def coordinates(state):
    names = fresh(state.names, 2)
    state.names.update(names)
    return names


def _pure_power(n, prime):
    # 严格限制参数：prime=1 时逐次整除不会缩小 n（死循环），prime<2 或非整数一律拒绝。
    if type(n) is not int or type(prime) is not int or n <= 1 or prime < 2:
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


def value_from_equation(state, i):
    """定义性重写：二元齐次等式 F(x,y)=c·R^k 直接读成 Value，不增加数学假设。"""
    state.needs('EQ')
    eq = state.at(i)
    candidate = form_from_equation(eq)
    require(candidate is not None and candidate.exponent >= 2,
            '等式不是二元齐次式等于常数乘幂')
    require(candidate not in state.index, '该齐次式已有 Value')
    state.add(candidate, 'EQ', i)


def pdivide(state, i, p):
    """素数整除二分：p 为素数时，gcd(R,p)=1 或 p|R，二者必居其一。"""
    state.needs('CASE', 'MOD')
    value = state.at(i, Value)
    require(is_prime(p), 'p 必须是素数')
    known, conflict = known_divisibility(state, value.root)
    require(not conflict and p not in known, '该素数的整除性已知')
    plain = state.child()
    plain.add(PrimeTo(value.root, p), 'MOD', i)
    divisible = state.child()
    divisible.add(Multiple(value.root, p, value.root), 'CASE', i)
    return {f'{p}∤{value.root}': plain, f'{p}|{value.root}': divisible}


def _legacy_applicable(value, p):
    k = value.exponent
    if value.scale != 1 or k < 2:
        return False
    content, lines, q = factor(value.form)
    if content != 1 or len(lines) != 1 or q.degree == 0 or lines[0] * q != value.form:
        return False
    line, = lines
    a, b = line.coeffs
    if gcd(a, b) != 1 or not _pure_power(abs(q.value(b, -a)), p):
        return False
    definite = q.degree == 2 and q.coeffs[0] > 0 and q.coeffs[1]**2 < 4*q.coeffs[0]*q.coeffs[2]
    odd_sum = k % 2 and value.form == X**k + Y**k and line == X + Y
    if not (definite or odd_sum):
        return False
    # 奇素数幂和（k=p 为奇素数）先用 LTE 代数结论：p²|F 蕴于 p|x+y 且
    # p∤xy，故 v_p(Q)=v_p(k)=1，无需模 p² 枚举。
    if odd_sum and k == p and is_prime(k):
        return True
    if (p * p) ** 2 * (value.form.degree + 1) > ENUMERATION_WORK_LIMIT:
        return False
    modulus = p * p
    residues = {q.value(u, v) % modulus for u, v in product(range(modulus), repeat=2)
                if gcd(u, v, p) == 1 and value.form.value(u, v) % modulus == 0}
    return bool(residues and all(r and r % p == 0 for r in residues))


def distribute(state, i, ref_id):
    """一次因子与余因子的整数分配。

    前提是坐标互素（不是假设公因子为 1）。旧路径保留原有纯幂余式与
    模 p² 论证；一般路径见 distribution.py：伪除余式给出两因子公因子的
    有限素因子界，例外素数（整除界、右侧系数或内容者）的赋值余数对在
    全部相容本原剩余类上必须一致；根在各例外素数处的已知整除/不整除
    事实分别决定那些剩余类的附加条件。
    """
    state.needs('FACTOR', 'MOD', 'POW', 'COP', 'DIV', 'EQ')
    value = state.at(i, Value)
    ref = state.at(ref_id, (Multiple, PrimeTo))
    k, p = value.exponent, ref.prime
    cp = state.ref(Coprime(*value.axes))
    divisible = isinstance(ref, Multiple)
    # Multiple 的模数须为素数；PrimeTo 的模数可为合数（如 6），
    # 由 known_divisibility 按素因子展开后参与分配。
    require(ref.name == value.root and value.scale > 0 and k >= 2
            and type(p) is int and p >= 2 and (not divisible or is_prime(p)),
            '缺少右侧的整除依据')
    known, conflict = known_divisibility(state, value.root)
    require(not conflict, '根在同一素数处整除事实矛盾')
    if divisible and _legacy_applicable(value, p):
        _, lines, q = factor(value.form)
        line, = lines
        s, t = coordinates(state)
        refs = (i, ref_id, cp)
        lhs = state.add(Value(value.axes, line, p**(k-1), s, k), 'FACTOR', *refs)
        rhs = state.add(Value(value.axes, q, p, t, k), 'FACTOR', *refs)
        state.add(PrimeTo(t, p), 'MOD', rhs, *refs)
        state.add(Equation((Term((), p)*var(s)*var(t),), var(value.root)), 'POW', lhs, rhs, i)
        return
    plan = plan_distribution(value.form, value.scale, k, p, divisible, known)
    require(plan is not None, '一次因子分配的伪除/赋值条件不满足')
    s, t = coordinates(state)
    refs = (i, ref_id, cp)
    evidence = DistributionEvidence(
        plan.content, plan.linear, plan.quotient, plan.pseudo.quotient,
        plan.pseudo.remainder, plan.pseudo.bound, plan.pseudo.axis,
        plan.sign, p, divisible)
    state.add(evidence, 'FACTOR', *refs)
    linear_sign = (1 if plan.content > 0 else -1) * plan.sign
    lhs = state.add(Value(value.axes, linear_sign * plan.linear, plan.scale_left, s, k),
                    'FACTOR', *refs)
    rhs = state.add(Value(value.axes, plan.sign * plan.quotient, plan.scale_right, t, k),
                    'FACTOR', *refs)
    if plan.prime_to_quotient:
        state.add(PrimeTo(t, p), 'MOD', rhs, *refs)
    equation = Equation((Term((), plan.coeff_num) * var(s) * var(t),),
                        Term((), plan.coeff_den) * var(value.root))
    state.add(equation, 'POW', lhs, rhs, i)


def _divisor(t, p):
    # 若 N(x,y) 是 p 的倍数，寻找能整除所有相容整数对的范数 p 元素（旧 t 参数入口）。
    spec = spec_for_coeffs((1, t, 1))
    return find_divisor(spec, p) if spec else None


def _prime_to_refs(state, root, modulus):
    single = PrimeTo(root, modulus)
    if single in state.index:
        return (state.ref(single),)
    return tuple(state.ref(PrimeTo(root, q)) for q in prime_factors(modulus))


def norm_cases(state, i):
    """本原正定二次型等于 s*f^k，s 为分歧素数或 s=1（根与 2d 互素）。

    前提是普通正定型等式（Equation 事实）或等价的 Value 事实；参数类型
    与范围在任何纯幂/枚举计算前严格检查（见 normring.checked_statement）。
    提取方向的初等证明见 normring 模块。偶次幂保留全部单位倍分支，
    奇次幂只吸收总负号；对角 d=3 只保留满足整数像约束的 Eisenstein 系数。
    """
    state.needs('NORM', 'POW', 'COP', 'EQ', 'DIV', 'CASE')
    fact = state.at(i, (Value, Equation))
    if isinstance(fact, Value):
        require(fact.form.degree == 2, '需要二次型')
        stmt = NormStatement(fact.axes, fact.form.coeffs, fact.scale, fact.root, fact.exponent)
    else:
        stmt = statement_from_equation(fact)
        require(stmt is not None, '需要正定型等式')
    form = stmt.form
    require(spec_for_form(form) is not None, '尚未证明该二次型有带余除法')
    spec = checked_statement(stmt)
    p, k, t = stmt.prime, stmt.exponent, stmt.coeffs[1]
    cp = state.ref(Coprime(*stmt.axes))
    if p == 1:
        away = _prime_to_refs(state, stmt.root, 2 * spec.d)
        divisor = (1, 0)
    elif spec.is_diag3:
        away = _prime_to_refs(state, stmt.root, 6)
        divisor = find_divisor(spec, p)
    else:
        away = (state.ref(PrimeTo(stmt.root, p)),)
        divisor = find_divisor(spec, p)
    require(divisor is not None, '找不到整除性已证的整数对')
    branches = {}
    for d in branch_coeffs(spec, p, k):
        # 分配律在整数和齐次式中一致。直接用坐标系数生成两条式子。
        images = images_for(spec, d, k)
        require(spec_norm(spec.coeffs, *images) == p*(form**k), '范数恒等式不成立')
        child = state.child()
        axes = coordinates(child)
        rep = Representation(stmt.axes, axes, images, t, p, stmt.root, divisor, spec.d)
        ref = child.add(rep, 'NORM', i, cp, *away)
        child.add(Coprime(*axes), 'COP', ref, cp)
        child.add(Value(axes, form, 1, stmt.root, 1), 'NORM', ref)
        branches[f'({d[0]},{d[1]})'] = child
    return branches


def _away_ref(state, name, p):
    """gcd(name,p)=1 的依据：先取精确 PrimeTo(name,p)，否则取模数是 p 的倍数的
    PrimeTo（如 PrimeTo(f,6) 推出 gcd(f,3)=1）。精确优先保证旧证书引用编号不变。"""
    exact = PrimeTo(name, p)
    if exact in state.index:
        return state.ref(exact)
    for _, fact in state.facts(PrimeTo):
        if fact.name == name and type(fact.prime) is int and fact.prime > 0 and fact.prime % p == 0:
            return state.ref(fact)
    return state.ref(exact)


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
    coeffs = rep.form_coeffs
    require(spec_for_coeffs(coeffs) is not None, '尚未证明该二次型有带余除法')
    if 'MOD' in state.rules and type(m) is int and type(rep.prime) is int \
            and rep.prime > 1 and 1 < m <= 64 and m % rep.prime == 0:
        away = _away_ref(state, rep.root, rep.prime)
        norm_ref = state.ref(Value(rep.axes, Form(coeffs), 1, rep.root, 1))
        possible = {image.value(u, v) % m for u, v in product(range(m), repeat=2)
                    if spec_norm(coeffs, u, v) % rep.prime}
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
