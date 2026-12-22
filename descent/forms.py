"""二元齐次式的整数运算。第 i 个系数对应 X^(d-i) Y^i。"""
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import gcd, isqrt


@dataclass(frozen=True)
class Form:
    coeffs: tuple[int, ...]

    @property
    def degree(self):
        return len(self.coeffs) - 1

    def __add__(self, other):
        return Form(tuple(a+b for a, b in zip(self.coeffs, other.coeffs, strict=True)))

    def __sub__(self, other):
        return self + (-1)*other

    def __rmul__(self, coefficient):
        return Form(tuple(coefficient*a for a in self.coeffs))

    def __mul__(self, other):
        values = [0] * (self.degree + other.degree + 1)
        for i, a in enumerate(self.coeffs):
            for j, b in enumerate(other.coeffs):
                values[i+j] += a*b
        return Form(tuple(values))

    def __pow__(self, k):
        result = ONE
        for _ in range(k):
            result = result * self
        return result

    def value(self, x, y):
        return sum(c*x**(self.degree-i)*y**i for i, c in enumerate(self.coeffs))

    def compose(self, a, b):
        result = Form((0,) * (a.degree*self.degree+1))
        for i, c in enumerate(self.coeffs):
            if c:
                result += c * (a**(self.degree-i) * b**i)
        return result

    def text(self, axes):
        pieces = []
        for i, c in enumerate(self.coeffs):
            if not c:
                continue
            terms = [str(abs(c))] if abs(c) != 1 or not self.degree else []
            for name, e in zip(axes, (self.degree-i, i)):
                if e:
                    terms.append(name if e == 1 else f'{name}^{e}')
            sign = (' - ' if pieces else '-') if c < 0 else (' + ' if pieces else '')
            pieces.append(sign + '*'.join(terms))
        return ''.join(pieces) or '0'


X, Y, ONE = Form((1, 0)), Form((0, 1)), Form((1,))


def _divisors(n):
    for i in range(1, isqrt(abs(n))+1):
        if n % i == 0:
            yield i
            if i*i != abs(n):
                yield abs(n)//i


def _linear_factor(form):
    """有理根定理给出一次因子候选，整除后再相乘核对。"""
    c = form.coeffs
    if c[0] == 0:
        return Y, Form(c[1:])
    if c[-1] == 0:
        return X, Form(c[:-1])
    for a, b, sign in product(_divisors(c[0]), _divisors(c[-1]), (1, -1)):
        b *= sign
        if gcd(a, b) != 1 or form.value(b, -a):
            continue
        q = []
        previous = 0
        for coefficient in c[:-1]:
            previous = (coefficient - b*previous)//a
            q.append(previous)
        linear, quotient = Form((a, b)), Form(tuple(q))
        if linear*quotient == form:
            return linear, quotient
    return None


@lru_cache(maxsize=512)
def factor(form):
    content = gcd(*form.coeffs)
    if not content:
        return 0, (), ONE
    rest = Form(tuple(v//content for v in form.coeffs))
    factors = []
    while rest.degree:
        split = _linear_factor(rest)
        if not split:
            break
        line, rest = split
        factors.append(line)
    if not rest.degree:
        content *= rest.coeffs[0]
        rest = ONE
    return content, tuple(factors), rest


def norm(t, a, b):
    return a*a + t*(a*b) + b*b


# 参数化范数型系数 (A,B,C)：Q(a,b)=A*a²+B*a*b+C*b²，恒有 A=1。
# d=1: Z[i] 的 a²+b²；d=2: Z[√-2] 的 a²+2b²；d=3: Eisenstein 的 a²±ab+b²，
# 以及对角型 a²+3b²（经 (x+y,2y) 映至 Eisenstein，见 normring 模块说明；
# 其乘法在 Eisenstein 环中进行，不用 Z[√-3] 次序乘法）。
RING_COEFFS = {(1, 0, 1): 1, (1, 0, 2): 2, (1, -1, 1): 3, (1, 1, 1): 3, (1, 0, 3): 3}


def spec_norm(coeffs, a, b):
    """系数 (A,B,C) 的二次型在整数对或齐次式对上的值。"""
    A, B, C = coeffs
    return A*(a*a) + B*(a*b) + C*(b*b)


def spec_multiply(coeffs, left, right):
    """基 {1,w}（w²=B*w-C）下的乘法，对整数对与齐次式对一致。"""
    _, B, C = coeffs
    a, b = left
    c, d = right
    return a*c - C*(b*d), a*d + b*c + B*(b*d)


def spec_conjugate(coeffs, pair):
    a, b = pair
    return a + coeffs[1]*b, -b


def spec_vectors(coeffs, size):
    # 三个范数型均满足 Q(a,b) >= (a²+b²)/2，故 |a|,|b| <= sqrt(2*size) 完整。
    bound = isqrt(2*size)
    return [(a, b) for a, b in product(range(-bound, bound+1), repeat=2)
            if spec_norm(coeffs, a, b) == size]


def spec_pair_power(coeffs, exponent):
    result = (X, Y)
    for _ in range(1, exponent):
        result = spec_multiply(coeffs, result, (X, Y))
    return result


def multiply(t, left, right):
    """整数对的乘法，形式元满足 w²=t w−1。同一实现也可展开多项式。"""
    a, b = left
    c, d = right
    return a*c - b*d, a*d + b*c + t*(b*d)


def pair_power(t, exponent):
    result = (X, Y)
    for _ in range(1, exponent):
        result = multiply(t, result, (X, Y))
    return result


def vectors(t, size):
    # |t|<=1 时 N(a,b) >= (a²+b²)/2，下面的枚举是完整的。
    bound = isqrt(2*size)
    return [(a, b) for a, b in product(range(-bound, bound+1), repeat=2)
            if norm(t, a, b) == size]


def primitive_sign(pair):
    a, b = pair
    return pair if (a, b) > (0, 0) else (-a, -b)


@lru_cache(maxsize=128)
def signatures(exponent, prime):
    """本原等幂和模 p²。返回各项是否被 p 整除的全部可能组合。"""
    modulus = prime**2
    powers = {pow(i, exponent, modulus) for i in range(modulus)}
    patterns = set()
    for a, b in product(powers, repeat=2):
        c = (a+b) % modulus
        bits = tuple(v % prime == 0 for v in (a, b, c))
        if c in powers and sum(bits) <= 1:
            patterns.add(bits)
    return frozenset(patterns)


# 带符号的坐标只在齐次式中使用。与主引擎交换的底数、商及绝对值始终为正。
@dataclass(frozen=True)
class Value:
    axes: tuple[str, str]
    form: Form
    scale: int
    root: str
    exponent: int

    def __str__(self):
        scalar = '' if self.scale == 1 else f'{self.scale}*'
        power = '' if self.exponent == 1 else f'^{self.exponent}'
        return f'{self.form.text(self.axes)} = {scalar}{self.root}{power}'


@dataclass(frozen=True)
class Multiple:
    name: str
    prime: int
    bound: str

    def __str__(self):
        return f'{self.prime} | {self.name}, 0 < {self.name} <= {self.bound}'


@dataclass(frozen=True)
class PrimeTo:
    name: str
    prime: int

    def __str__(self):
        return f'gcd({self.name}, {self.prime}) = 1'


@dataclass(frozen=True)
class Representation:
    source: tuple[str, str]
    axes: tuple[str, str]
    images: tuple[Form, Form]
    t: int
    prime: int
    root: str
    divisor: tuple[int, int]
    # 参数化整环编号 d=1,2,3；0 表示旧记录，由 t 推断（t=0 时为 Gaussian d=1）。
    d: int = 0

    @property
    def ring_d(self):
        return self.d or (1 if self.t == 0 else 3)

    @property
    def form_coeffs(self):
        """源二次型的系数：对角 d=3 由 (d=3,t=0) 区分，其余由 t 与 d=2 区分。"""
        if self.ring_d == 3 and self.t == 0:
            return (1, 0, 3)
        if self.ring_d == 2:
            return (1, 0, 2)
        return (1, self.t, 1)

    def __str__(self):
        return ', '.join(f'{name} = {image.text(self.axes)}'
                         for name, image in zip(self.source, self.images))
