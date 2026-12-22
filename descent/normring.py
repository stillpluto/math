"""参数化 NORM(d=1,2,3)：三个欧几里得整环上的范数提取。

环与对角范数（Q_d(u,v)=u²+d·v²）：
  d=1  Z[i]，        Q=u²+v²，    单位 4 个，环判别式 -4；
  d=2  Z[√-2]，      Q=u²+2v²，   单位 ±1，环判别式 -8；
  d=3  Eisenstein Z[ω]（ω²+ω+1=0），
                     Q_eis(a,b)=a²-ab+b²，单位 6 个，环判别式 -3。
d=3 的对角型 x²+3y² 不是环基，而是经坐标映射进入 Eisenstein 环：
Eisenstein 对 (A_e,B_e)=(x+y,2y) 的范数 A_e²-A_e·B_e+B_e² 恰等于 x²+3y²。
不能直接使用次序 Z[√-3]（4=2·2=(1+√-3)(1-√-3)，非唯一分解）；
若 gcd(x,y)=1 且 x²+3y² 为奇数，则 x,y 异奇偶，(x+y,2y) 两坐标互素，
故映射后的元素本原。另一基的 a²+ab+b²（t=1,h=1）是同一 Eisenstein 环的
另一生成元基（w²=w-1），与 canonical 基互为整数 unimodular 变换。

适用模式（Q 为源范数型，P 本原即两坐标互素，Q(P)=s·f^k）：
  分歧模式 s=p：p 为素数且环判别式绝对值是 p 的正整数次幂
    （d=1,2 时 p=2，d=3 时 p=3），且 p∤f；
  单位模式 s=1：gcd(f,2d)=1（d=1,2 时 f 为奇数，d=3 时 gcd(f,6)=1）。
使用纯幂判别式检查前先由 2<=p<=|判别式| 与类型检查限制参数，
p=1 只走单位模式，不进入分歧模式的比较循环。

提取方向（完备性）。三个环关于范数都是欧几里得的：对商按坐标取最近
整数，误差范数至多 3/4（Z[i] 为 x²+y²<=1/2，Z[√-2] 为 x²+2y²<=3/4，
Eisenstein 为 x²-xy+y²<=3/4），余数范数严格小于除数。故有最大公因数
与 Bézout 恒等式。分歧模式先由有限模 p 枚举得 D（Q(D)=p）整除一切
Q(P)≡0 (mod p) 的 P，写 P=D·U；单位模式取 D=1、U=P。两种模式都有
Q(U)=f^k 且 U 本原。取 V=gcd(U,Ū)：不能直接断言 V 整除整数 f——V 只在
环中同时整除 U 与 Ū。写 U=(a,b)（环元素 a+b·w），环关系为 w²=t·w−h，
其中范数型为 a²+t·a·b+h·b²（t 为中间系数、h 为第三系数），共轭
Ū=(a+t·b,−b)。则在环中 V | U−Ū = b·(2w−t)，且 V | U·Ū=(f^k,0)
（下记 V|f^k）；取范数得 N(V) 同时整除 N(b·(2w−t))=b²·|Δ| 与
N((f^k,0))=f^(2k)，其中 Δ=t²−4h，|Δ| 对三环分别为 4,8,3。
而 gcd(b,f)=1 由 U 本原性推出：素数 ℓ|b 且 ℓ|f ⇒ ℓ|f^k=a²+t·a·b+h·b²
⇒ ℓ|a，与 gcd(a,b)=1 矛盾。两种模式下 gcd(f,环判别式)=1（分歧模式由
判别式是 p 的幂与 p∤f；单位模式由 gcd(f,2d)=1 对 d=1,2,3 分别推出
与 4,8,3 互素），故 gcd(f^(2k),b²·|Δ|)=1，于是 N(V)=1，V 是单位。

关键一步 G=gcd(U,f) 满足 G^k 与 U 只差单位：先用 Bézout 升幂引理——
若 αx+βy=1，展开 (αx+βy)^(m+n-1)=1，每项或含 α^m 或含 β^n，
故 α^m,β^n 互素。写 U=G·U₁、(f,0)=G·F₁（在环中整除），则 gcd(U₁,F₁)=1，
升幂得 gcd(U₁^k,F₁^k)=1，于是 gcd(U^k,f^k) 与 G^k 只差单位。
另一方面 f^k=U·Ū（作为环元素 (f^k,0)），且
gcd(U^k,U·Ū)=U·gcd(U^(k-1),Ū)，后一因子为单位（gcd(U,Ū)=1 时由同一
升幂引理得互素）。故 G^k 与 U 只差单位。于是 P=(c,d)·G^k，其中
Q(c,d)=s、Q(G)=f（范数的正整数 k 次根唯一）、G 本原（整数公约数会
同时整除 U 的两坐标）、(c,d) 是 D 的单位倍（单位模式即 (c,d) 本身
是单位；此处 (c,d) 是系数对，不再沿用上面 U=(a,b) 的坐标名）。
k 为奇数时把总负号吸收到 G^k 中；k 为偶数时不能丢单位
（例如 Z[i] 中 i 不是单位的平方），保留全部单位倍分支。

对角 d=3 的整数像约束：在 Eisenstein 环中写 P=ε·G^k 后，取单位 δ
使 H=δ·G 的第二坐标为偶数——模 2 时 G 非零（Q(G)=f 为奇数），
δ mod 2 可取 F₄* 中 G 的逆，三个模类各有单位代表。则 H=(p+q,2q)
对应对角坐标 (p,q)，且 P=C·H^k（C=ε·δ^(-k)）。模 2 看，
P≡(1,0)、H^k≡(1,0)（p,q 异奇偶因 Q(H)=f 为奇数），故 C≡(1,0) (mod 2)：
单位模式只剩 C=±1，分歧模式只剩 C=±(1,2)（Eisenstein 坐标）。
此时 Eisenstein 坐标 (A_e,B_e)=C·H^k 的第二坐标系数全偶（第二坐标
初段为 2q，乘法逐次保持偶性；C 再乘时偶性由 C 的第二坐标偶性保持），
故对角像 (X,Y)=(A_e−B_e/2,B_e/2) 是整数齐次式（X,Y 是对角坐标，
不同于 Eisenstein 坐标 A_e,B_e），并满足展开恒等式
A_e²−A_e·B_e+B_e² = X²+3Y² = s·(p²+3q²)^k（把新变量写作 (u,v) 即
s·(u²+3v²)^k）。核验器逐分支检查系数偶性、全部合法系数集合、
幂展开与该恒等式。d=1,2 的对角型即环本身：此时记环坐标为 (A,B)、
新变量为 (u,v)，s=1 时 (A,B) 为单位倍的环幂，恒有
A²+d·B²=(u²+d·v²)^k；此处 (A,B) 与 (u,v) 同属一个环坐标系，
不要与上一段 d=3 的 Eisenstein 坐标 (A_e,B_e) 及对角像 (X,Y) 混同。
"""
import re
from dataclasses import dataclass
from itertools import product as _product
from math import isqrt

from .algebra import fresh
from .facts import InvalidProof
from .forms import (Form, ONE, primitive_sign, spec_conjugate, spec_multiply, spec_norm,
                    spec_pair_power, spec_vectors)

EISENSTEIN = (1, -1, 1)
DIAG3 = (1, 0, 3)


@dataclass(frozen=True)
class RingSpec:
    d: int
    coeffs: tuple[int, int, int]
    basis: str
    mul_coeffs: tuple[int, int, int]   # 环乘法系数（对角 d=3 为 Eisenstein）
    disc_abs: int                      # 环判别式绝对值（对角 d=3 为 3，非次序的 12）

    @property
    def is_diag3(self):
        return self.coeffs == DIAG3


SPECS = {
    (1, 0, 1): RingSpec(1, (1, 0, 1), '1, i', (1, 0, 1), 4),
    (1, 0, 2): RingSpec(2, (1, 0, 2), '1, sqrt(-2)', (1, 0, 2), 8),
    (1, -1, 1): RingSpec(3, (1, -1, 1), '1, ω', (1, -1, 1), 3),
    (1, 1, 1): RingSpec(3, (1, 1, 1), '1, -ω²', (1, 1, 1), 3),
    (1, 0, 3): RingSpec(3, (1, 0, 3), 'diag via Eisenstein (x+y,2y)', EISENSTEIN, 3),
}


def spec_for_coeffs(coeffs):
    return SPECS.get(tuple(coeffs))


def spec_for_form(form):
    return SPECS.get(form.coeffs) if form.degree == 2 else None


def canonical_spec(d):
    for spec in SPECS.values():
        if spec.d == d and spec.coeffs[1] <= 0 and not spec.is_diag3:
            return spec
    return None


def is_prime(n):
    return type(n) is int and n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def is_pure_power(n, p):
    if type(n) is not int or type(p) is not int or n <= 1 or p < 2:
        return False
    while n % p == 0:
        n //= p
    return n == 1


def prime_factors(n):
    out, m, q = [], n, 2
    while q * q <= m:
        if m % q == 0:
            out.append(q)
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        out.append(m)
    return out


def units(spec):
    return spec_vectors(spec.mul_coeffs, 1)


def diag_coeffs(p, k):
    """对角 d=3 的合法 Eisenstein 系数：范数 p 且 mod 2 同余 (1,0)。"""
    elems = [e for e in spec_vectors(EISENSTEIN, p) if e[0] % 2 == 1 and e[1] % 2 == 0]
    if k % 2:
        return sorted({primitive_sign(e) for e in elems})
    return sorted(elems)


def branch_coeffs(spec, p, k):
    """范数为 p 的全部系数；奇次幂把总负号吸收到幂中，偶次幂保留全部单位。"""
    if spec.is_diag3:
        return diag_coeffs(p, k)
    elems = spec_vectors(spec.mul_coeffs, p)
    if k % 2:
        return sorted({primitive_sign(e) for e in elems})
    return sorted(elems)


def find_divisor(spec, p):
    """在环乘法下返回范数为 p 且整除一切模 p 范数零化坐标的整数对，无则 None。"""
    coeffs = spec.mul_coeffs
    possible = [(x, y) for x, y in _product(range(p), repeat=2)
                if spec_norm(coeffs, x, y) % p == 0]
    for cand in spec_vectors(coeffs, p):
        conj = spec_conjugate(coeffs, cand)
        if all(all(v % p == 0 for v in spec_multiply(coeffs, xy, conj)) for xy in possible):
            return cand
    return None


def diag_images(coeff, k):
    """对角 d=3 的整数像：C·((U+V)+2Vω)^k 的 Eisenstein 对映回对角坐标。"""
    base = (Form((1, 1)), Form((0, 2)))          # H=(U+V, 2V)，U,V 为新坐标
    pair = base
    for _ in range(1, k):
        pair = spec_multiply(EISENSTEIN, pair, base)
    A, B = spec_multiply(EISENSTEIN, (coeff[0] * ONE, coeff[1] * ONE), pair)
    if any(c % 2 for c in B.coeffs):
        raise InvalidProof('整数像约束不成立：Eisenstein 第二坐标系数不全偶')
    y_form = Form(tuple(c // 2 for c in B.coeffs))
    return A + (-1) * y_form, y_form


def images_for(spec, coeff, k):
    if spec.is_diag3:
        return diag_images(coeff, k)
    a, b = coeff
    f, g = spec_pair_power(spec.mul_coeffs, k)
    return spec_multiply(spec.mul_coeffs, (a * ONE, b * ONE), (f, g))


@dataclass(frozen=True)
class NormStatement:
    axes: tuple[str, str]
    coeffs: tuple[int, int, int]
    prime: int
    root: str
    exponent: int

    @property
    def spec(self):
        return spec_for_coeffs(self.coeffs)

    @property
    def form(self):
        return Form(self.coeffs)

    @property
    def text(self):
        scale = '' if self.prime == 1 else f'{self.prime}*'
        return f'{self.form.text(self.axes)} = {scale}{self.root}^{self.exponent}'


def _strict(stmt):
    ok = (isinstance(stmt.axes, tuple) and len(stmt.axes) == 2 and len(set(stmt.axes)) == 2
          and all(isinstance(x, str) and x for x in stmt.axes)
          and isinstance(stmt.coeffs, tuple) and len(stmt.coeffs) == 3
          and all(type(x) is int for x in stmt.coeffs)
          and type(stmt.prime) is int and stmt.prime >= 1
          and type(stmt.exponent) is int and stmt.exponent >= 1
          and isinstance(stmt.root, str) and stmt.root and stmt.root not in stmt.axes)
    if not ok:
        raise InvalidProof('参数不合法')


def checked_statement(stmt):
    _strict(stmt)
    spec = stmt.spec
    if spec is None:
        raise InvalidProof(f'二次型 {stmt.coeffs} 不是 d=1,2,3 的范数型')
    if stmt.prime > 1 and not (stmt.prime <= spec.disc_abs and is_prime(stmt.prime)
                              and is_pure_power(spec.disc_abs, stmt.prime)):
        raise InvalidProof('范数提取要求 s=1 或 s 为分歧素数且判别式绝对值是 s 的正整数次幂')
    return spec


def _orient(names, coeffs):
    """变量命名次序不决定系数次序：优先 sorted 次序，另一 次序合范数型时交换。"""
    if spec_for_coeffs(coeffs):
        return names, coeffs
    swapped = (coeffs[2], coeffs[1], coeffs[0])
    if spec_for_coeffs(swapped):
        return (names[1], names[0]), swapped
    return names, coeffs


def parse_norm_equation(text):
    """解析普通正定型等式，如 'a^2+2*b^2=2*f^3'、'a^2-a*b+b^2=3*f^3'、'a^2+3*b^2=f^3'。"""
    if not isinstance(text, str) or text.count('=') != 1:
        raise InvalidProof('需要形如 a^2+2*b^2=2*f^3 的等式')
    lhs, rhs = (s.replace(' ', '') for s in text.split('='))
    m = re.fullmatch(r'(?:(\d+)\*)?([A-Za-z][A-Za-z0-9]*)\^([1-9]\d*)', rhs)
    if not m:
        raise InvalidProof('右侧须为常数倍原子幂')
    prime, root, exponent = int(m[1] or 1), m[2], int(m[3])
    quad = {}
    names = set()
    for raw in re.findall(r'[+-]?[^+-]+', lhs):
        sign = -1 if raw.startswith('-') else 1
        body = raw.lstrip('+-')
        coeff = sign
        if '*' in body and body.split('*', 1)[0].isdigit():
            head, body = body.split('*', 1)
            coeff *= int(head)
        factors = []
        for part in body.split('*'):
            fm = re.fullmatch(r'([A-Za-z][A-Za-z0-9]*)(?:\^([1-9]\d*))?', part)
            if not fm:
                raise InvalidProof('左侧须为二次齐次式')
            factors.append((fm[1], int(fm[2] or 1)))
            names.add(fm[1])
        if sum(e for _, e in factors) != 2:
            raise InvalidProof('左侧须为二次齐次式')
        key = tuple(sorted(factors))
        quad[key] = quad.get(key, 0) + coeff
    if len(names) != 2 or root in names:
        raise InvalidProof('左侧须为两个变量的二次型，右侧为第三个变量的幂')
    a, b = sorted(names)
    coeffs = (quad.get(((a, 2),), 0), quad.get(((a, 1), (b, 1)), 0), quad.get(((b, 2),), 0))
    if set(quad) - {((a, 2),), ((a, 1), (b, 1)), ((b, 2),)}:
        raise InvalidProof('左侧须为二次齐次式')
    axes, coeffs = _orient((a, b), coeffs)
    return NormStatement(axes, coeffs, prime, root, exponent)


def statement_from_equation(eq):
    """把普通等式事实读成 NormStatement，不符合正定型/范数型时返回 None。"""
    if len(eq.rhs.factors) != 1 or eq.rhs.coeff <= 0:
        return None
    (root, exponent), = eq.rhs.factors
    quad, names = {}, set()
    for term in eq.lhs:
        if sum(e for _, e in term.factors) != 2:
            return None
        quad[term.factors] = quad.get(term.factors, 0) + term.coeff
        names.update(term.names)
    if len(names) != 2 or root in names:
        return None
    a, b = sorted(names)
    coeffs = (quad.get(((a, 2),), 0), quad.get(((a, 1), (b, 1)), 0), quad.get(((b, 2),), 0))
    axes, coeffs = _orient((a, b), coeffs)
    return NormStatement(axes, coeffs, eq.rhs.coeff, root, exponent)


def build_local_proof(source):
    """由普通正定型等式构建局部提取证明。

    两坐标互素与根互素条件是局部引理的前提假设，记录在返回的 premises 中，
    由 check.verify_norm_local 独立核验；构建时逐分支复核范数恒等式。
    """
    stmt = parse_norm_equation(source) if isinstance(source, str) else source
    spec = checked_statement(stmt)
    if stmt.prime == 1:
        divisor = (1, 0)
        prime_to = [[stmt.root, q] for q in prime_factors(2 * spec.d)]
    elif spec.is_diag3:
        divisor = find_divisor(spec, stmt.prime)
        prime_to = [[stmt.root, q] for q in prime_factors(6)]
    else:
        divisor = find_divisor(spec, stmt.prime)
        prime_to = [[stmt.root, stmt.prime]]
    if divisor is None:
        raise InvalidProof('找不到整除性已证的整数对')
    axes = fresh(set(stmt.axes) | {stmt.root}, 2)
    branches = []
    for coeff in branch_coeffs(spec, stmt.prime, stmt.exponent):
        images = images_for(spec, coeff, stmt.exponent)
        if spec_norm(spec.coeffs, *images) != stmt.prime * stmt.form ** stmt.exponent:
            raise InvalidProof('范数恒等式不成立')
        branches.append({'coeff': list(coeff), 'images': [list(im.coeffs) for im in images]})
    return {
        'statement': {'axes': list(stmt.axes), 'coeffs': list(stmt.coeffs), 'prime': stmt.prime,
                      'root': stmt.root, 'exponent': stmt.exponent, 'd': spec.d, 'text': stmt.text},
        'premises': {'coprime': list(stmt.axes), 'prime_to': prime_to},
        'divisor': list(divisor),
        'axes': list(axes),
        'branches': branches,
    }


def verify_local_proof(proof):
    from .check import verify_norm_local
    return verify_norm_local(proof)
