"""多项式的因式分解证据：完全平方、重复因子及非负项之和。"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm

from .facts import InvalidProof, require
from .statement import ONE, Fact, TooLarge, add, mono, mul, scale, show


def _order(term):
    # 按总次数、再按字母指数排序。这一顺序与乘单项式相容。
    return len(term), tuple(-ord(x) for x in term)


def _quotient(a, b):
    for x in b:
        if x not in a:
            return None
        a = a.replace(x, '', 1)
    return a


def _divide(p, divisor):
    """只返回能整除的商；每轮取消当前的最高项。"""
    leading = max(divisor, key=_order)
    q = {}
    for _ in range(256):
        if not p:
            return q
        term = max(p, key=_order)
        base = _quotient(term, leading)
        if base is None:
            return None
        value = p[term] / divisor[leading]
        q[base] = value
        p = add(p, mul({base: value}, divisor), -1)
    return q if not p else None


def _square_root(p):
    """反求 P=c*Q² 的首项系数 c>0 与首项系数为 1 的有理多项式 Q。"""
    term = max(p, key=_order)
    c = p[term]
    if c <= 0 or any(n % 2 for n in Counter(term).values()):
        return None
    leading = term[::2]
    base = mono(leading)
    residual = add(scale(p, 1 / c), mul(base, base), -1)
    for _ in range(255):
        if not residual:
            return c, base
        term = max(residual, key=_order)
        key = _quotient(term, leading)
        if key is None or _order(key) >= _order(min(base, key=_order)):
            return None
        delta = {key: residual[term] / 2}
        # (base+delta)^2-base^2 = delta*(2*base+delta)。
        residual = add(residual, mul(delta, add(scale(base, 2), delta)), -1)
        base = add(base, delta)
    return (c, base) if not residual else None


def _common(p, domain):
    counts = Counter(next(iter(p)))
    for k in p:
        counts &= Counter(k)
    # 实数、整数只能直接提出偶次幂；其余域的变量本身也非负。
    return ''.join(x * (n if domain in ('natural', 'positive') else n - n % 2)
                   for x, n in sorted(counts.items()))


def _linear_factors(p):
    """从现有变量生成有限的有理线性二项式供整除试探。"""
    if max(map(len, p)) > 16 or len(p) > 64:
        return
    names = sorted(set(''.join(p)))
    pairs = list(combinations(names, 2))
    if len(set(map(len, p))) > 1:
        pairs += [(x, '') for x in names]
    ratios = sorted({Fraction(m, n) for m in range(1, 4) for n in range(1, 4)},
                    key=lambda r: (r.numerator + r.denominator, r))
    for x, y in pairs:
        for r in ratios:
            for sign in (-1, 1):
                yield add(mono(x), mono(y), sign * r)


def _split_base(base):
    """展开前的平方底数可以继续拆分，每个拆出的因子仍带平方。"""
    factors = []
    common = _common(base, 'natural')
    if common:
        factors.append(mono(common))
        base = _divide(base, mono(common))
    for factor in _linear_factors(base):
        while max(map(len, base)) and (quotient := _divide(base, factor)) is not None:
            factors.append(factor)
            base = quotient
    if base != ONE:
        factors.append(base)
    return factors


def _nonnegative_terms(p, domain):
    return all(v > 0 and (domain in ('natural', 'positive') or
                         all(n % 2 == 0 for n in Counter(k).values())) for k, v in p.items())


def _positive_product(p, domain):
    """尝试将多项式表示为正系数、平方与非负项和的乘积。"""
    if not p:
        return None
    squares = []
    common = _common(p, domain)
    if common:
        p = _divide(p, mono(common))
        squares.append(('monomials', mono(common)))
    root = _square_root(p)
    if not root and not _nonnegative_terms(p, domain):
        for factor in _linear_factors(p):
            # 第一次整除不足以保证符号，必须检查相同因子的第二次整除。
            while (q := _divide(p, factor)) is not None and (q := _divide(q, factor)) is not None:
                squares.append(('square', factor))
                p = q
            root = _square_root(p)
            if root or _nonnegative_terms(p, domain):
                break
    if root:
        c, base = root
        for f in _split_base(base):
            d = lcm(*(v.denominator for v in f.values()))
            c /= d * d
            squares.append(('square', scale(f, d)))
        return c, squares
    if _nonnegative_terms(p, domain):
        return Fraction(1), squares + [('monomials', p)]
    return None


def proposals(problem, lines):
    """搜索可展开核验的因式分解；等式只作无条件消元。"""
    from .strategies import pack, reductions

    goal = problem.goal.fact
    if goal.op != '>=' or problem.sums or not goal.p or max(map(len, goal.p)) < 4:
        return
    refs, multipliers = [], []

    def proposal(p):
        try:
            result = _positive_product(p, problem.domain)
        except TooLarge:
            return None
        if not result:
            return None
        c, factors = result
        # 单独的非负单项式或普通正项和已有其它基础规则处理。
        if not refs and (not any(len(base) > 1 for _, base in factors) or
                         len(factors) == 1 and factors[0][0] != 'square'):
            return None
        return {'op': 'FACTORIZE', 'refs': refs.copy(), 'multipliers': multipliers.copy(),
                'coefficient': str(c),
                'factors': [{'kind': kind, 'base': pack(base)} for kind, base in factors]}

    step = proposal(goal.p)
    if step:
        yield step
    for ref, q, p in reductions(goal.p, lines):
        refs.append(ref)
        multipliers.append(pack(q))
        step = proposal(p)
        if step:
            yield step


def derive(problem, step, sources):
    """独立重算每个乘积、前提项及符号，完全不执行因式分解搜索。"""
    from .logic import _number, unpack

    try:
        goal = problem.goal.fact
        require(goal.op == '>=' and not problem.sums, '因式分解需要普通多项式非负目标')
        require(isinstance(step, dict) and set(step) == {'op', 'refs', 'multipliers',
                'coefficient', 'factors'} and step['op'] == 'FACTORIZE', '因式分解证据字段不符')
        refs = step['refs']
        require(isinstance(refs, list) and all(type(i) is int and i > 0 for i in refs)
                and len(refs) == len(set(refs)) == len(sources), '等式引用不合法')
        multipliers = step['multipliers']
        require(isinstance(multipliers, list) and len(multipliers) == len(sources), '等式与乘数数量不一致')
        coefficient = _number(step['coefficient'])
        require(coefficient > 0, '因式分解的常数系数须为正')
        factors = step['factors']
        require(isinstance(factors, list) and len(factors) <= 100, '因子数量不合法')
        names = set(problem.names)

        def polynomial(data):
            p = unpack(data)
            require(p and set(''.join(p)) <= names, '因式为空或含额外变量')
            return p

        p, pieces = scale(ONE, coefficient), []
        if coefficient != 1 or not factors:
            pieces.append(str(coefficient))
        for item in factors:
            require(isinstance(item, dict) and set(item) == {'kind', 'base'}, '因子格式不合法')
            base = polynomial(item['base'])
            if item['kind'] == 'square':
                p = mul(p, mul(base, base))
                pieces.append(f'({show(base)})^2')
            else:
                require(item['kind'] == 'monomials' and _nonnegative_terms(base, problem.domain),
                        '因子包含未证非负的单项式')
                p = mul(p, base)
                pieces.append(f'({show(base)})')
        formula = '*'.join(pieces)
        remainder, substitutions = goal.p, []
        for source, data in zip(sources, multipliers):
            require(source.op == '=' and source.p and set(''.join(source.p)) <= names, '消元需要等式前提')
            q = polynomial(data)
            reduced = add(remainder, mul(q, source.p), -1)
            detail = f'已知 ${show(source.p)} = 0$'
            # 证据给出了确切的消元乘数，根据它取消的变量显示相应代入式。
            for x in sorted(set(''.join(remainder)) - set(''.join(reduced))):
                if x in source.p and all(x not in k or k == x for k in source.p):
                    value = scale(add(source.p, {x: source.p[x]}, -1), -1 / source.p[x])
                    detail += f'，解得 ${x} = {show(value)}$'
                    break
            substitutions.append(detail + '。')
            remainder = reduced
        require(p == remainder, '乘积与等式校正项展开后不等于待证多项式')
        detail = ''.join(substitutions)
        action = '利用上述等式消元并' if substitutions else ''
        left, right = (s.strip() for s in problem.goal.source.split(problem.goal.sign))
        if problem.goal.sign == '<=':
            left, right = right, left
        difference = f'({left}) - ({right})'
        detail += f'原不等式两边作差，{action}因式分解，得 ${difference} = {formula}$。'
        detail += '实数的平方、各非负单项式之和均非负，正系数乘积也非负，'
        detail += f'所以 ${formula} >= 0$，原不等式成立。'
        return goal, detail
    except InvalidProof:
        raise
    except (ValueError, ArithmeticError, TypeError, KeyError, AttributeError, IndexError) as error:
        raise InvalidProof(f'因式分解证据无法核验，{error}') from error
