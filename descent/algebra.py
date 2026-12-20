"""正整数单项式。等式把减项移到另一侧，保留乘积结构和整数系数。"""
from __future__ import annotations

import re
from collections import Counter
from dataclasses import dataclass
from functools import cached_property
from itertools import combinations
from string import ascii_uppercase


@dataclass(frozen=True, order=True)
class Term:
    factors: tuple[tuple[str, int], ...]
    coeff: int = 1

    @cached_property
    def atom(self) -> tuple[str, int] | None:
        if self.coeff == 1 and len(self.factors) == 1:
            return self.factors[0]
        return None

    @cached_property
    def names(self):
        return tuple(x for x, _ in self.factors)

    def __mul__(self, other: Term) -> Term:
        powers = Counter(dict(self.factors))
        powers.update(dict(other.factors))
        return Term(tuple(sorted(powers.items())), self.coeff * other.coeff)

    def __pow__(self, k: int) -> Term:
        return Term(tuple((x, n*k) for x, n in self.factors), self.coeff**k)

    def root(self, k: int) -> Term | None:
        """只提取能逐项整除指数、系数为 1 的单项式正根。"""
        if self.coeff == 1 and self.factors and all(n % k == 0 for _, n in self.factors):
            return Term(tuple((x, n//k) for x, n in self.factors))
        return None

    def replace(self, env: dict[str, Term]) -> Term:
        result = Term((), self.coeff)
        for x, n in self.factors:
            result *= env.get(x, var(x)) ** n
        return result

    def residue(self, env, modulus):
        value = self.coeff
        for x, e in self.factors:
            value = value * pow(env[x], e, modulus) % modulus
        return value % modulus

    def __str__(self):
        parts = [str(self.coeff)] if self.coeff != 1 or not self.factors else []
        return '*'.join(parts + [x if e == 1 else f'{x}^{e}' for x, e in self.factors])


def var(name: str, exponent: int = 1) -> Term:
    return Term(((name, exponent),))


def fresh(taken, count=1):
    taken = set(taken)
    result = []
    i = 0
    while len(result) < count:
        name = ascii_uppercase[i] if i < len(ascii_uppercase) else f'V{i}'
        if name not in taken:
            result.append(name)
        i += 1
    return tuple(result)


@dataclass(frozen=True)
class Equation:
    """左侧是一项或两项之和，右侧为一项。"""
    lhs: tuple[Term, ...]
    rhs: Term

    def __post_init__(self):
        object.__setattr__(self, 'lhs', tuple(sorted(self.lhs)))

    @property
    def terms(self):
        return self.lhs + (self.rhs,)

    @cached_property
    def names(self):
        return frozenset(x for term in self.terms for x in term.names)

    @cached_property
    def powers(self):
        if len(self.lhs) == 2 and all(t.atom for t in self.terms):
            return tuple(t.atom for t in self.terms)
        return None

    @cached_property
    def gcd_pair(self):
        """跨等号查找同次幂。三项同次时沿用两加数的顺序。"""
        if self.powers and len(self.names) == 3:
            for (x, j), (y, k) in combinations(self.powers, 2):
                if j == k:
                    return tuple(sorted((x, y)))
        return None

    @cached_property
    def scale_weights(self):
        """公因数的共同幂能否从每一项完整提出？"""
        if self.gcd_pair:
            degree = dict(self.powers)[self.gcd_pair[0]]
            if all(degree % k == 0 for _, k in self.powers):
                return tuple(degree // k for _, k in self.powers)
        return None

    @cached_property
    def definition(self):
        if len(self.lhs) == 1 and self.rhs.atom and self.rhs.atom[1] == 1:
            return self.rhs.atom[0], self.lhs[0]
        return None

    def replace(self, env):
        return Equation(tuple(t.replace(env) for t in self.lhs), self.rhs.replace(env))

    def polynomial(self):
        """按幂次合并同类项，给出左边减右边的稀疏整数系数表。"""
        result = Counter()
        for term in self.lhs:
            result[term.factors] += term.coeff
        result[self.rhs.factors] -= self.rhs.coeff
        return {k: n for k, n in result.items() if n}

    def witnesses(self, target: Equation) -> dict[str, Term] | None:
        """按目标的变量顺序还原正整数解。左边允许交换，下降量仍取单个底数。"""
        if len(self.lhs) != 2 or not self.rhs.atom or self.rhs.atom[1] != target.rhs.atom[1]:
            return None
        (x, j), (y, k), (z, _) = target.powers
        for a, b in (self.lhs, self.lhs[::-1]):
            u, v = a.root(j), b.root(k)
            if u and v:
                return {x: u, y: v, z: var(self.rhs.atom[0])}
        return None

    def matches(self, target: Equation) -> bool:
        return self.witnesses(target) is not None

    def conjugate_product(self, other: Equation) -> Equation | None:
        """若两式可分别读成 S=U−V、T=U+V，消去交叉项。"""
        if len(self.lhs) != 2 or len(other.lhs) != 2 or self.rhs not in other.lhs:
            return None
        for s, v in (self.lhs, self.lhs[::-1]):
            if other.lhs == tuple(sorted((self.rhs, v))):
                return Equation((s*other.rhs, v**2), self.rhs**2)
        return None

    def __str__(self):
        return ' + '.join(map(str, self.lhs)) + ' = ' + str(self.rhs)


def parse(source: str) -> Equation:
    def power(text):
        match = re.fullmatch(r'([A-Za-z][A-Za-z0-9]*)\s*\^\s*([1-9][0-9]*)', text.strip())
        if not match or int(match[2]) < 2:
            raise ValueError('请输入形如 a^j + b^k = c^m 的方程，指数为至少 2 的整数')
        return var(match[1], int(match[2]))

    if not isinstance(source, str) or source.count('=') != 1:
        raise ValueError('需要一个等号')
    left, right = source.split('=')
    goal = Equation(tuple(power(s) for s in left.split('+')), power(right))
    if not goal.powers or len(goal.names) != 3:
        raise ValueError('需要两个加数和三个不同的正整数变量')
    return goal
