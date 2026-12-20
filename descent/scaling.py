"""通过同余推出齐次方程的解可以同比缩小。"""
from itertools import product
from math import gcd, isqrt, prod

from .facts import require
from .statement import Problem, show


MAX_MODULUS = 256
MAX_RESIDUES = 32768
MAX_WORK = 300000


def _equation(problem):
    if type(problem) is not Problem or problem.domain != 'positive' or problem.sums:
        return None
    fact = problem.goal.fact
    if fact.op != '!=' or not fact.p:
        return None
    degrees = {len(k) for k in fact.p}
    if len(degrees) != 1 or 0 in degrees or any(v.denominator != 1 for v in fact.p.values()):
        return None
    names = tuple(sorted(set(''.join(fact.p))))
    return names, degrees.pop()


def _work(poly, modulus, divisors):
    total = prod(modulus // d for d in divisors)
    cost = sum(1 + len(set(k)) for k, c in poly.items() if c % modulus)
    return total, total <= MAX_RESIDUES and total * max(cost, 1) <= MAX_WORK


def _infer(poly, names, modulus, divisors):
    """在给定整除条件下，完整计算方程剩余类各坐标的最大公因数。"""
    indices = {x: i for i, x in enumerate(names)}
    powers = {}
    terms = []
    for k, c in poly.items():
        coefficient = int(c) % modulus
        if not coefficient:
            continue
        factors = []
        for x in sorted(set(k)):
            exponent = k.count(x)
            if exponent not in powers:
                powers[exponent] = tuple(pow(r, exponent, modulus) for r in range(modulus))
            factors.append((indices[x], powers[exponent]))
        terms.append((coefficient, factors))

    inferred = [modulus] * len(names)
    kept = 0
    for values in product(*(range(0, modulus, d) for d in divisors)):
        value = sum(c * prod(table[values[i]] for i, table in factors) for c, factors in terms)
        if value % modulus:
            continue
        kept += 1
        inferred = [gcd(d, r) for d, r in zip(inferred, values)]
        if inferred == divisors:
            # 剩余的坐标也都是已有除数的倍数，公因数不可能再变小。
            return inferred, None
    return inferred, kept


def _has_binary_root(poly, names):
    # 有非零的 0/1 整根就不可能用这类同余推出所有坐标有共同因子。
    indices = {x: i for i, x in enumerate(names)}
    terms = [(sum(1 << indices[x] for x in set(k)), int(c)) for k, c in poly.items()]
    return any(sum(c for support, c in terms if support & mask == support) == 0
               for mask in range(1, 1 << len(names)))


def _primes(limit):
    for n in range(2, limit + 1):
        if all(n % d for d in range(2, isqrt(n) + 1)):
            yield n


def proposals(problem, lines):
    equation = _equation(problem)
    if equation is None:
        return
    names, _ = equation
    poly = problem.goal.fact.p
    if _has_binary_root(poly, names):
        return
    for prime in _primes(19):
        stages = []
        divisors = [1] * len(names)
        modulus = prime
        while modulus <= MAX_MODULUS:
            _, possible = _work(poly, modulus, divisors)
            if not possible:
                break
            inferred, _ = _infer(poly, names, modulus, divisors)
            if inferred != divisors:
                stages.append({'modulus': modulus, 'divisors': inferred})
                factor = gcd(*inferred)
                if factor > 1:
                    yield {'op': 'SCALE_DOWN', 'refs': [], 'stages': stages, 'factor': factor}
                    return
                divisors = inferred
            modulus *= prime


def derive(problem, step):
    equation = _equation(problem)
    require(equation is not None, '同比递降需要正整数变量与整系数齐次多项式的非零命题')
    require(isinstance(step, dict) and set(step) == {'op', 'refs', 'stages', 'factor'}
            and step['op'] == 'SCALE_DOWN' and step['refs'] == [], '同比递降证据格式不合法')
    names, degree = equation
    poly = problem.goal.fact.p
    stages, factor = step['stages'], step['factor']
    require(isinstance(stages, list) and 0 < len(stages) <= MAX_MODULUS.bit_length(), '递降的同余阶段数量不合法')
    require(type(factor) is int and 2 <= factor <= MAX_MODULUS, '同比缩小的因子须为大于 1 的整数')
    previous = 1
    divisors = [1] * len(names)
    detail = [f'反设 ${show(poly)} = 0$ 存在正整数解，取各坐标之和最小的一组。']
    for stage in stages:
        require(isinstance(stage, dict) and set(stage) == {'modulus', 'divisors'}, '同余阶段格式不合法')
        modulus, claimed = stage['modulus'], stage['divisors']
        require(type(modulus) is int and previous < modulus <= MAX_MODULUS and modulus % previous == 0,
                '各阶段的模数须依次增大且为前一模数的倍数')
        require(isinstance(claimed, list) and len(claimed) == len(names)
                and all(type(d) is int and 1 <= d <= modulus and modulus % d == 0 for d in claimed),
                '整除因子必须为该阶段模数的正因子')
        total, possible = _work(poly, modulus, divisors)
        require(possible, '同比递降的剩余类枚举超出限制')
        inferred, kept = _infer(poly, names, modulus, divisors)
        require(claimed == inferred and inferred != divisors, '枚举剩余类无法推出证据声称的整除关系')
        conditions = '，'.join(f'${d} | {x}$' for x, d in zip(names, inferred) if d > 1)
        prior = '，'.join(f'${d} | {x}$' for x, d in zip(names, divisors) if d > 1)
        constraint = f'保留满足 {prior} 的取值，' if prior else ''
        detail.append(f'对方程取模 {modulus}，{constraint}枚举全部 {total} 种剩余类。'
                      f'其中 {kept} 种满足同余式 ${show(poly)} \\equiv 0$，每种均有 {conditions}。')
        previous, divisors = modulus, inferred
    require(gcd(*divisors) == factor, '未推出所有坐标均被声称的共同因子整除')
    new_sum = '+'.join(f'{x}/{factor}' for x in names)
    old_sum = '+'.join(names)
    detail.append(f'因此所有坐标都能同除以 ${factor}$，所得坐标仍为正整数。'
                  f'原式是 {degree} 次齐次多项式，同除后原式的值为 $0/{factor}^{degree} = 0$，'
                  f'仍是一组解，且 ${new_sum} < {old_sum}$，与所取解的坐标和最小矛盾。')
    return problem.goal.fact, ''.join(detail)
