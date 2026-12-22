"""齐次式一次因子的整数分配：伪除、余式界与赋值分配。

设二元齐次式 F = c·L·Q，其中 L=aX+bY 是一次因子，Q 为 primitive 余因子，
c 为整数内容。记 g0=gcd(a,b)，(a',b')=(a,b)/g0。

伪除恒等式（取 a'≠0 时；a'=0 时交换 X、Y 的角色）：
    a'^m·Q(X,Y) = (a'X+b'Y)·H(X,Y) + Q(-b',a')·Y^m，   m=deg Q，
H 为整数系数齐次式（程序按伪除递推构造并逐系数核验）。在互素整数点
(x,y) 上，任一同时整除 L(x,y) 与 Q(x,y) 的整数都整除 |g0·Q(-b',a')|：
两个恒等式给出它整除该余式乘以 x^m 与 y^m 的公因数 1。

若 F(x,y)=S·R^k（S>0、gcd(x,y)=1），上界只限制素因子集
{ℓ : ℓ | M·S·c}（M 为上述界）。对每个这样的 ℓ，程序在模 ℓ^(μ+1)
（μ=v_ℓ(M)）下枚举本原剩余类：最小赋值 ≤μ，故被枚举的较小赋值是精确的；
另一赋值的模 k 余数由 β+γ ≡ v_ℓ(S)-v_ℓ(c) (mod k) 决定。
可分配当且仅当所有相容类的余数对相同。齐次性允许按单位缩放，
故只需代表元 (1,v) 与 (u,1)（u 被 ℓ 整除），不枚举全部对。
PrimeTo(R,m) 表示 gcd(R,m)=1：m 的每个素因子都已判定与 R 互素
（Multiple(R,m) 同理给出每个素因子整除 R），故按素因子展开识别。
枚举有总工作量上限（只影响完备性、不影响健全性）：先试奇素数幂和的
LTE 代数结论，仍超限则拒绝分配而非无界枚举。

正性：余因子须恒号。用三个可逐项核验的充分条件：二次正定、
非零单项式指数均偶且系数非负、以及奇次幂和商 (U^d+V^d)/(U+V)（d 为奇数时该商
对非零实数 (U,V) 恒正：分子分母同号）。此时 F>0 蕴于两因子同号，
取符号后的因子等于正的常数倍 k 次幂。
"""
from dataclasses import dataclass
from math import gcd

from .forms import X, Y, Form, Multiple, PrimeTo, Value, factor

# 枚举总工作量上限（代表元数×次数项数）：超限拒绝分配，不影响健全性。
ENUMERATION_WORK_LIMIT = 1_000_000


def is_prime(n):
    if not isinstance(n, int) or isinstance(n, bool) or n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_factors(n):
    """正整数的素因子分解（试除法，完整不截断）。"""
    result = {}
    n = abs(n)
    d = 2
    while d * d <= n:
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def valuation(n, p):
    """整数 n≠0 的 p-adic 赋值。"""
    n = abs(n)
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def known_divisibility(state, name):
    """根在各素数处的已知整除性 {素数: 是否整除} 及矛盾标志。

    PrimeTo(R,m)（与合数互素）展开为 m 的素因子均为 False；
    Multiple(R,m) 展开为均为 True。
    """
    known, conflict = {}, False
    for _, fact in state.facts(Multiple):
        if fact.name == name:
            for prime in prime_factors(fact.prime):
                if known.get(prime) is False:
                    conflict = True
                known[prime] = True
    for _, fact in state.facts(PrimeTo):
        if fact.name == name:
            for prime in prime_factors(fact.prime):
                if known.get(prime) is True:
                    conflict = True
                known[prime] = False
    return known, conflict


@dataclass(frozen=True)
class PseudoDivision:
    primitive: Form
    quotient: Form
    remainder: int
    bound: int
    axis: str  # 'Y' 表示余式项为 remainder·Y^m，'X' 表示 remainder·X^m


def _pseudo_quotient_x(line, q):
    """line 首项系数非零时，按 X 伪除，返回 (H, 余式)。"""
    a, b = line.coeffs
    m = q.degree
    h = []
    for i in range(m):
        numerator = a**m * q.coeffs[i] - (b * h[-1] if h else 0)
        if numerator % a:
            return None
        h.append(numerator // a)
    result = Form(tuple(h))
    remainder = q.value(-b, a)
    if a**m * q != line * result + remainder * (Y**m):
        return None
    return result, remainder


def pseudo_division(line, q):
    """一般一次式的伪除。返回 PseudoDivision，或在余因子为常数/恒等式不符时返回 None。"""
    if line.degree != 1 or q.degree < 1:
        return None
    a, b = line.coeffs
    g0 = gcd(a, b)
    if not g0:
        return None
    primitive = Form((a // g0, b // g0))
    pa, pb = primitive.coeffs
    if pa:
        split = _pseudo_quotient_x(primitive, q)
        if not split:
            return None
        h, remainder = split
        axis = 'Y'
    else:
        swapped_line = Form((pb, pa))
        swapped_q = Form(tuple(reversed(q.coeffs)))
        split = _pseudo_quotient_x(swapped_line, swapped_q)
        if not split:
            return None
        h_swapped, remainder = split
        h = Form(tuple(reversed(h_swapped.coeffs)))
        axis = 'X'
        if pb**q.degree * q != primitive * h + remainder * (X**q.degree):
            return None
    return PseudoDivision(primitive, h, remainder, abs(g0 * remainder), axis)


def split_form(form, index):
    """按第 index 个一次因子分组：F = content·L·Q。"""
    content, lines, rest = factor(form)
    if index >= len(lines):
        return None
    quotient = rest
    for j, line in enumerate(lines):
        if j != index:
            quotient = line * quotient
    if content * (lines[index] * quotient) != form:
        return None
    return content, lines[index], quotient


def groupings(form):
    _, lines, _ = factor(form)
    for index in range(len(lines)):
        split = split_form(form, index)
        if split and split[2].degree >= 1:
            yield split


def _positive_candidate(form, linear_pos, quotient_pos):
    """quotient_pos 是否在所有非零整数点恒正（三个充分条件，见模块 docstring）。"""
    degree = quotient_pos.degree
    if degree == 2:
        a, b, c = quotient_pos.coeffs
        if a > 0 and b * b < 4 * a * c:
            return True
    if degree % 2 == 0 and quotient_pos.coeffs[0] > 0 and quotient_pos.coeffs[-1] > 0 \
            and all(v >= 0 for v in quotient_pos.coeffs) \
            and all(v == 0 or i % 2 == 0 for i, v in enumerate(quotient_pos.coeffs)):
        return True
    d = form.degree
    if d % 2 == 1 and degree >= 2:
        a, b = linear_pos.coeffs
        if a and b:
            u, v = Form((a, 0)), Form((0, b))
            if u**d + v**d == form:
                return True
    return False


def constant_sign(form, content, linear, quotient):
    """余因子的恒号 σ（quotient_pos=σ·quotient 恒正），无此证书时返回 None。"""
    for sign in (1, -1):
        linear_pos = sign * (1 if content > 0 else -1) * linear
        if _positive_candidate(form, linear_pos, sign * quotient):
            return sign
    return None


def _capped_valuation(value, prime, modulus):
    if value % modulus == 0:
        return None
    return valuation(value, prime)


def _power_sum_case(form, linear, quotient, content, scale, ell):
    """X^d+Y^d（d 为奇素数、ell=d、尺度与内容为 1）时成立的代数情形。"""
    d = form.degree
    return scale == 1 and abs(content) == 1 and ell == d and d % 2 == 1 and is_prime(d) \
        and linear == X + Y and form.coeffs[0] == 1 and form.coeffs[-1] == 1 \
        and all(v == 0 for v in form.coeffs[1:-1]) \
        and abs(content) * (linear * quotient) == form


def _allocation_for_prime(form, linear, quotient, content, scale, exponent,
                          ell, mu, divisible):
    # 奇素数幂和先用代数结论（LTE）：ell∤R 时两赋值均为 0；ell|R 时
    # 由模 ell 得 ell|x+y 且 ell∤xy，故 v_ell(Q)=v_ell(d)=1。
    if _power_sum_case(form, linear, quotient, content, scale, ell):
        if divisible is False:
            return (0, 0), 0
        if divisible is True:
            return ((exponent - 1) % exponent, 1 % exponent), 1
        return None
    s = valuation(scale, ell)
    target = s - valuation(abs(content), ell)
    cap = mu + 1
    modulus = ell**cap
    if (modulus + modulus // ell) * (form.degree + 1) > ENUMERATION_WORK_LIMIT:
        return None
    lower = s + (exponent if divisible else 0)
    imposed = min(lower, cap)
    exact = divisible is False
    representatives = [(1, v) for v in range(modulus)] \
        + [(u, 1) for u in range(0, modulus, ell)]
    pairs = set()
    quotient_exact = set()
    all_quotient_exact = True
    for u, v in representatives:
        f_value = form.value(u, v)
        if imposed and f_value % (ell**imposed):
            continue
        if exact and s < cap and f_value % (ell**(s + 1)) == 0:
            continue
        beta = _capped_valuation(linear.value(u, v), ell, modulus)
        gamma = _capped_valuation(quotient.value(u, v), ell, modulus)
        if beta is not None and gamma is not None:
            if (beta + gamma - target) % exponent:
                continue
            pairs.add((beta % exponent, gamma % exponent))
            quotient_exact.add(gamma)
        elif beta is not None:
            pairs.add((beta % exponent, (target - beta) % exponent))
            all_quotient_exact = False
        elif gamma is not None:
            pairs.add(((target - gamma) % exponent, gamma % exponent))
            quotient_exact.add(gamma)
        else:
            return None
        if len(pairs) > 1:
            return None
    if len(pairs) != 1:
        return None
    exact_value = quotient_exact.pop() if all_quotient_exact and len(quotient_exact) == 1 else None
    return pairs.pop(), exact_value


@dataclass(frozen=True)
class DistributionPlan:
    content: int
    linear: Form
    quotient: Form
    sign: int
    pseudo: PseudoDivision
    scale_left: int
    scale_right: int
    coeff_num: int
    coeff_den: int
    prime_to_quotient: bool


@dataclass(frozen=True)
class DistributionEvidence:
    content: int
    linear: Form
    quotient: Form
    pseudo_quotient: Form
    remainder: int
    bound: int
    axis: str
    sign: int
    prime: int
    divisible: bool

    def __str__(self):
        return (f'伪除证据 c={self.content} L={self.linear.coeffs} Q={self.quotient.coeffs} '
                f'H={self.pseudo_quotient.coeffs} R={self.remainder} M={self.bound} '
                f'axis={self.axis} sign={self.sign} p={self.prime} div={self.divisible}')


def plan_distribution(form, scale, exponent, prime, divisible, known=None):
    """寻找一次因子分组与常数缩放，使两因子分别为常数倍 k 次幂。

    known 可给出根在多个素数处的整除/不整除事实（True/False），
    每个例外素数分别用其事实限制剩余类。
    """
    if known is None:
        # 合数 PrimeTo 模数展开为其素因子（Multiple 模数须为素数，见下）。
        known = {prime: True} if divisible else {p: False for p in prime_factors(prime)}
    if scale <= 0 or exponent < 2 or type(prime) is not int or prime < 2 or form.degree < 2:
        return None
    if divisible and not is_prime(prime):
        return None
    for content, linear, quotient in groupings(form):
        pseudo = pseudo_division(linear, quotient)
        if not pseudo or not pseudo.remainder:
            continue
        sign = constant_sign(form, content, linear, quotient)
        if sign is None:
            continue
        bound_factors = prime_factors(pseudo.bound)
        exceptional = sorted(set(bound_factors) | set(prime_factors(scale))
                               | set(prime_factors(abs(content))))
        left_exp, right_exp, quotient_exact = {}, {}, None
        for ell in exceptional:
            allocated = _allocation_for_prime(
                form, linear, quotient, content, scale, exponent,
                ell, bound_factors.get(ell, 0), known.get(ell))
            if allocated is None:
                break
            (left_exp[ell], right_exp[ell]), exact_value = allocated
            if ell == prime:
                quotient_exact = exact_value
        else:
            scale_left = 1
            scale_right = 1
            for ell in exceptional:
                scale_left *= ell**left_exp[ell]
                scale_right *= ell**right_exp[ell]
            num = den = 1
            for ell in exceptional:
                diff = valuation(abs(content), ell) + left_exp[ell] + right_exp[ell] \
                    - valuation(scale, ell)
                if diff % exponent:
                    break
                if diff > 0:
                    num *= ell**(diff // exponent)
                else:
                    den *= ell**(-diff // exponent)
            else:
                prime_to = quotient_exact is not None \
                    and quotient_exact == right_exp.get(prime, 0)
                return DistributionPlan(content, linear, quotient, sign, pseudo,
                                        scale_left, scale_right, num, den, prime_to)
    return None


def derived_primes(form, scale, exponent):
    """由数据导出的候选素数：S、指数、内容与每个分组余式界的素因子。"""
    primes = set(prime_factors(scale)) | set(prime_factors(exponent))
    for content, linear, quotient in groupings(form):
        pseudo = pseudo_division(linear, quotient)
        if pseudo and pseudo.remainder:
            primes |= set(prime_factors(pseudo.bound)) | set(prime_factors(abs(content)))
    return sorted(primes)


def form_from_equation(eq):
    """把二元齐次等式读成 Value；形状不符时返回 None。"""
    names = set()
    for term in eq.lhs:
        names.update(term.names)
    if len(names) != 2:
        return None
    axes = tuple(sorted(names))
    degree = None
    coeffs = None
    for term in eq.lhs:
        factors = dict(term.factors)
        term_degree = sum(factors.values())
        if degree is None:
            degree = term_degree
            if degree < 1:
                return None
            coeffs = [0] * (degree + 1)
        elif term_degree != degree:
            return None
        coeffs[factors.get(axes[1], 0)] += term.coeff
    if coeffs is None or not any(coeffs) or len(eq.rhs.factors) != 1 or eq.rhs.coeff <= 0:
        return None
    root, exponent = eq.rhs.factors[0]
    return Value(axes, Form(tuple(coeffs)), eq.rhs.coeff, root, exponent)
