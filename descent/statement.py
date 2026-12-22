"""初等命题的输入语言。单项式用排过序的字母串表示，系数始终是有理数。"""
from __future__ import annotations

import re
from dataclasses import dataclass
from fractions import Fraction
from itertools import groupby
from math import prod
from string import ascii_letters

try:
    from . import _fastpoly
except ImportError:  # 未编译可选 C 加速模块时走纯 Python 路径，结果相同。
    _fastpoly = None

DOMAINS = {'real': '实数', 'integer': '整数', 'natural': '非负整数', 'positive': '正整数'}
SUM_NAMES = 'ΣΦΨΩ'
Poly = dict[str, Fraction]
ONE = {'': Fraction(1)}


class TooLarge(ValueError):
    pass


def checked(p):
    if len(p) > 131072 or any(len(k) > 100 or abs(v.numerator).bit_length() > 1024
                              or v.denominator.bit_length() > 1024 for k, v in p.items()):
        raise TooLarge('多项式过大，请限制在 131072 项、总次数 100 以内，并减小系数')
    return p


def mono(key):
    return {key: Fraction(1)}


def add(p, q, weight=1):
    out = p.copy()
    for k, v in q.items():
        out[k] = out.get(k, 0) + weight * v
        if not out[k]:
            del out[k]
    return checked(out)


def scale(p, c):
    return checked({k: c * v for k, v in p.items()}) if c else {}


def mul(p, q):
    if len(p) * len(q) > 16384:
        raise TooLarge('乘积展开项数过多，请简化输入')
    out = {}
    for a, b in p.items():
        for x, y in q.items():
            k = ''.join(sorted(a + x))
            out[k] = out.get(k, 0) + b * y
    return checked({k: v for k, v in out.items() if v})


def _integral(p):
    return all(v.denominator == 1 for v in p.values())


def mul_unchecked(p, q):
    """不设乘积规模守护的乘法，仅供规模可控的批量构造使用，结果仍过 checked。

    系数全为整数时走整数累积，省去逐项 Fraction 归一化开销。
    """
    if len(p) * len(q) > 4000000:
        raise TooLarge('乘积展开项数过多，请简化输入')
    if _integral(p) and _integral(q):
        if _fastpoly is not None:
            try:
                return checked({k: Fraction(v) for k, v in _fastpoly.mul_int(p, q).items()})
            except Exception:
                pass
        out = {}
        for a, b in p.items():
            ib = int(b)
            for x, y in q.items():
                k = ''.join(sorted(a + x))
                out[k] = out.get(k, 0) + ib * int(y)
        return checked({k: Fraction(v) for k, v in out.items() if v})
    out = {}
    for a, b in p.items():
        for x, y in q.items():
            k = ''.join(sorted(a + x))
            out[k] = out.get(k, 0) + b * y
    return checked({k: v for k, v in out.items() if v})


def power(p, n):
    result = ONE
    while n:
        if n % 2:
            result = mul(result, p)
        n //= 2
        if n:
            p = mul(p, p)
    return result


def degree_in(p, var):
    """多项式 p 在变量 var 中的次数；零多项式返回 -1。"""
    if not p:
        return -1
    return max(term.count(var) for term in p)


def leading_coeff_in(p, var):
    """p 按 var 的首项系数（其余变量的多项式，不含 var）。零多项式为空。"""
    deg = degree_in(p, var)
    if deg < 0:
        return {}
    out = {}
    for term, coeff in p.items():
        if term.count(var) == deg:
            out[term.replace(var, '')] = out.get(term.replace(var, ''), Fraction(0)) + coeff
    return {k: v for k, v in out.items() if v}


def pseudo_divmod(dividend, divisor, var):
    """以 var 为主元的伪带余除法（整系数，不要求除式首一）。

    返回 (scale, quotient, remainder, exponent)，满足恒等式
        scale * dividend == quotient * divisor + remainder，
    其中 scale = leading_coeff_in(divisor, var) ** exponent，
    remainder 在 var 中的次数小于除式，或 remainder 为零多项式。
    除式在 var 中次数为 0 或除式为零多项式时返回 None。
    调用方/核验器不得信任本实现，只应复核返回的恒等式与次数条件。
    """
    if not divisor:
        return None
    deg_div = degree_in(divisor, var)
    if deg_div < 1:
        return None
    lc = leading_coeff_in(divisor, var)
    if not lc:
        return None
    quotient = {}
    remainder = dict(dividend)
    scale = dict(ONE)
    exponent = 0
    # 不变式：scale * dividend == quotient * divisor + remainder
    while remainder and degree_in(remainder, var) >= deg_div:
        dr = degree_in(remainder, var)
        lc_r = leading_coeff_in(remainder, var)
        term = {}
        shift = var * (dr - deg_div)
        for t, c in lc_r.items():
            key = ''.join(sorted(t + shift))
            term[key] = term.get(key, Fraction(0)) + c
        term = {k: v for k, v in term.items() if v}
        quotient = add(mul_unchecked(lc, quotient), term)
        remainder = add(mul_unchecked(lc, remainder),
                        mul_unchecked(term, divisor), -1)
        scale = mul_unchecked(lc, scale)
        exponent += 1
        if degree_in(remainder, var) >= dr:  # 每次必须消去首项
            return None
    return scale, quotient, remainder, exponent


def replace(p, name, value):
    # 幂次缓存加原地累积，避免逐项拷贝累积多项式（大残差时是平方级开销）；
    # 系数全为整数时走整数累积路径，省去逐项 Fraction 归一化。
    max_e = max((k.count(name) for k in p), default=0)
    if _integral(p) and _integral(value):
        if _fastpoly is not None:
            try:
                return checked({k: Fraction(v)
                                for k, v in _fastpoly.replace_int(p, name, value).items()})
            except Exception:
                pass
        powers = [{'': 1}]
        for _ in range(max_e):
            prev, nxt = powers[-1], {}
            for a, va in prev.items():
                for b, vb in value.items():
                    key = ''.join(sorted(a + b))
                    nxt[key] = nxt.get(key, 0) + va * int(vb)
            powers.append({k: v for k, v in nxt.items() if v})
        out = {}
        for k, v in p.items():
            base = k.replace(name, '')
            iv = int(v)
            for term, coeff in powers[k.count(name)].items():
                key = ''.join(sorted(base + term))
                out[key] = out.get(key, 0) + iv * coeff
        return checked({k: Fraction(v) for k, v in out.items() if v})
    powers = [ONE]
    for _ in range(max_e):
        powers.append(mul(powers[-1], value))
    out = {}
    for k, v in p.items():
        base = k.replace(name, '')
        for term, coeff in powers[k.count(name)].items():
            key = ''.join(sorted(base + term))
            out[key] = out.get(key, 0) + v * coeff
    return checked({k: v for k, v in out.items() if v})


def evaluate(p, env):
    return sum((v * prod(env[c] for c in k) for k, v in p.items()), Fraction(0))


def show(p):
    parts = []
    for term in sorted(p, key=lambda k: (-len(k), k)):
        v = p[term]
        sign = (' - ' if v < 0 else ' + ') if parts else ('-' if v < 0 else '')
        factors = [str(abs(v))] if not term or abs(v) != 1 else []
        for x, group in groupby(term):
            e = len(list(group))
            factors.append(x if e == 1 else f'{x}^{e}')
        parts.append(sign + '*'.join(factors))
    return ''.join(parts) or '0'


@dataclass(frozen=True)
class FiniteSum:
    index: str
    lower: int
    upper: str
    body: Poly

    def __str__(self):
        return f'sum({self.index},{self.lower},{self.upper},{show(self.body)})'


@dataclass(frozen=True)
class Fact:
    """比较一律朝向零。整除时 modulus 是正整数除数。"""
    p: Poly
    op: str
    modulus: int = 0

    def __str__(self):
        if self.op == '|':
            return f'{self.modulus} | {show(self.p)}'
        return f'{show(self.p)} {self.op} 0'

    def holds(self, env):
        v = evaluate(self.p, env)
        if self.op == '|':
            return v % self.modulus == 0
        return {'=': v == 0, '!=': v != 0, '>=': v >= 0, '>': v > 0}[self.op]


@dataclass(frozen=True)
class Statement:
    source: str
    left: Poly
    right: Poly
    sign: str
    fact: Fact
    # 原式（含嵌套/约分）中每个除法子式的分母非零条件多项式：
    # 通分约分后 fact 只剩通分形式，原式定义域必须随命题保留，
    # 否则 x/x>0 之类会在分母为零点被误证/误否（11.7）。
    nonzero: tuple = ()

    def matches(self, text):
        # 允许网页和命令行使用不同的空格与上标，数字、变量、运算符必须逐个相同。
        return same_source(self.source, text)


@dataclass
class Problem:
    given: list[Statement]
    goal: Statement
    domain: str
    names: tuple[str, ...]
    sums: dict[str, FiniteSum]

    def header(self):
        return {'schema': 'elementary/1', 'domain': self.domain,
                'given': [s.source for s in self.given], 'goal': self.goal.source}

    def display(self, text):
        for symbol, series in self.sums.items():
            text = text.replace(symbol, str(series))
        return text

    def defined(self, env):
        """env 是否落在全部前提与目标的原始定义域内（各分母非零）。"""
        if self.goal is None:
            return True
        for statement in (*self.given, self.goal):
            for poly in statement.nonzero:
                if evaluate(poly, env) == 0:
                    return False
        return True


_SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹'
_TOKENS = re.compile(r'sum(?=\s*\()|[0-9]+(?:\.[0-9]+)?|>=|<=|!=|\S')
_CHARS = str.maketrans({'≥': '>=', '≤': '<=', '≠': '!=', '∣': '|', '＝': '=', '＋': '+',
                        '−': '-', '–': '-', '×': '*', '·': '*', '÷': '/', '（': '(', '）': ')',
                        '，': ',', '；': ';'})


def _normalize(s):
    return re.sub('[' + _SUP + ']+', lambda m: '^' + ''.join(str(_SUP.index(c)) for c in m[0]),
                  s.translate(_CHARS).replace('**', '^')).strip()


def same_source(source, text):
    return (isinstance(text, str) and len(text) <= 256
            and _TOKENS.findall(source) == _TOKENS.findall(_normalize(text)))


def nonzero_monomial_var(poly):
    """poly 是单变量单项式 c*v^k（c!=0, k>=1）时返回 v，否则 None。"""
    if len(poly) == 1:
        term = next(iter(poly))
        if term and len(set(term)) == 1:
            return term[0]
    return None


class _Parser:
    def __init__(self, text, problem):
        self.source = text
        self.problem = problem
        self.tokens = _TOKENS.findall(text)
        self.used = set()
        self.pos = 0
        self.inside_sum = False
        self.nonzero = []

    @property
    def token(self):
        return self.tokens[self.pos] if self.pos < len(self.tokens) else ''

    def take(self, expected=None):
        t = self.token
        if not t or expected and t != expected:
            raise ValueError(f'这里需要 {expected or "一个表达式"}')
        self.pos += 1
        return t

    def expression(self):
        # 表达式以 (分子, 分母) 有理式表示，分母为多项式乘积，关系层统一通分。
        p = self.term()
        while self.token in ('+', '-'):
            sign = self.take()
            q = self.term()
            p = (add(mul(p[0], q[1]), mul(q[0], p[1]), 1 if sign == '+' else -1),
                 mul(p[1], q[1]))
        return p

    def term(self):
        p = self.factor()
        while self.token and (self.token in ('*', '/', '(', 'sum') or self.token in ascii_letters):
            op = self.take() if self.token in ('*', '/') else '*'
            q = self.factor()
            if op == '/':
                if not q[0]:
                    raise ValueError('分母不能为零')
                # 原始定义域：除子式的分子（值非零）与分母（子式有定义）
                # 都必须非零；约分/通分后仍保留，嵌套分式逐层登记。
                self.nonzero.append(dict(q[0]))
                self.nonzero.append(dict(q[1]))
                if self.token and (self.token in ascii_letters or self.token in ('(', 'sum')):
                    raise ValueError('除法后请显式写乘号，例如 (1/2)*x')
                p = (mul(p[0], q[1]), mul(p[1], q[0]))
            else:
                p = (mul(p[0], q[0]), mul(p[1], q[1]))
        return p

    def factor(self):
        sign = 1
        while self.token in ('+', '-'):
            if self.take() == '-':
                sign = -sign
        t = self.take()
        if t == '(':
            p = self.expression()
            self.take(')')
        elif t == 'sum':
            p = self.finite_sum()
        elif t in ascii_letters:
            self.used.add(t)
            p = (mono(t), ONE)
        elif t[0] in '0123456789':
            p = (scale(ONE, Fraction(t)), ONE)
        else:
            raise ValueError(f'无法识别“{t}”，请使用单字母变量、数字和括号')
        if self.token == '^':
            self.take()
            n = self.take()
            if not n.isascii() or not n.isdigit() or int(n) > 100:
                raise ValueError('指数必须是 0 至 100 的整数')
            if not p[0] and int(n) == 0:
                raise ValueError('请避免使用 0 的 0 次方')
            p = (power(p[0], int(n)), power(p[1], int(n)))
        return (scale(p[0], sign), p[1])

    def finite_sum(self):
        if self.inside_sum or self.problem.domain not in ('positive', 'natural'):
            raise ValueError('有限和的上限需取非负整数或正整数，暂不支持嵌套求和')
        self.take('(')
        index = self.take()
        self.take(',')
        lower = self.take()
        self.take(',')
        upper = self.take()
        self.take(',')
        if (index not in ascii_letters or upper not in ascii_letters
                or index == upper or lower not in ('0', '1')):
            raise ValueError('求和格式为 sum(k,1,n,k^2)，下限为 0 或 1，两个字母须不同')
        used, self.used = self.used, set()
        self.inside_sum = True
        saved_nonzero, self.nonzero = self.nonzero, []
        body, body_den = self.expression()
        inner_nonzero, self.nonzero = self.nonzero, saved_nonzero
        self.inside_sum = False
        # 和式内层分式（如 1/(1/k) 约分后分母为 1）的定义域条件涉及
        # 束变量 k，无法提升到命题层——不得静默丢弃，明确拒绝解析。
        if any(term for poly in inner_nonzero for term in poly):
            raise ValueError('有限和的被加项暂不支持嵌套分式，请展开或去掉分式')
        self.used = used | (self.used - {index}) | {upper}
        if body_den != ONE:
            raise ValueError('有限和的被加项暂不支持分式')
        self.take(')')
        series = FiniteSum(index, int(lower), upper, body)
        sums = self.problem.sums
        for symbol, known in sums.items():
            if known == series:
                return (mono(symbol), ONE)
        if len(sums) >= len(SUM_NAMES):
            raise ValueError('同一问题最多支持四个有限和')
        symbol = SUM_NAMES[len(sums)]
        sums[symbol] = series
        return (mono(symbol), ONE)

    def _denominator_nonnegative(self, den):
        """通分分母在变量范围与已读条件中是否处处非负（仅接受充分判据）。"""
        if not den or any(v < 0 for v in den.values()):
            return False
        nonneg = set()
        if self.problem.domain in ('positive', 'natural'):
            nonneg = set(ascii_letters)
        for s in self.problem.given:
            f = s.fact
            if f.op not in ('>=', '>'):
                continue
            letters = set(''.join(f.p)) - {''}
            # 单变量仿射事实 a*v + c >= 0（a>0）蕴含 v 非负仅当 c<=0
            # （c>0 时只给出 v >= -c/a，不能推出 v>=0）。
            # 结构须严格：多项式只能含 v 与常数两类项——x^2+x>=0 不是
            # 仿射事实，不得登记 x 非负（11.7：x=-2 时 1/x>=0 被误证）。
            if len(letters) == 1:
                letter = next(iter(letters))
                if set(f.p) <= {letter, ''} and f.p.get(letter, Fraction(0)) > 0 \
                        and f.p.get('', Fraction(0)) <= 0:
                    nonneg.add(letter)

        def term_nonnegative(term):
            return (not term or all(term.count(c) % 2 == 0 for c in set(term))
                    or all(c in nonneg for c in set(term)))

        return all(term_nonnegative(k) for k in den)

    def statement(self):
        if re.search(r'[∀∃]|\b(?:exists|forall)\b', self.source, re.IGNORECASE):
            raise ValueError('含量词，请使用量化命题入口')
        if not 0 < len(self.source) <= 256 or self.source.count('(') > 32:
            raise ValueError('每条关系需要 1 至 256 个字符，括号不超过 32 对')
        if re.search(r'[0-9][Ee][+-]?[0-9]', self.source):
            raise ValueError('不支持科学记数法，若 e 是变量请用 * 表示相乘')
        for name in re.findall(r'([A-Za-z]{2,})\s*\(', self.source):
            if name != 'sum':
                raise ValueError(f'不支持函数 {name}，若表示相乘请写 *')
        an, ad = self.expression()
        if self.token not in ('=', '!=', '>=', '<=', '<', '>', '|'):
            raise ValueError('需要比较符号 =、!=、>=、<=、>、< 或整除符号 |')
        op = self.take()
        bn, bd = self.expression()
        if self.token:
            raise ValueError(f'多出的“{self.token}”，请将每个条件分开输入')
        def nonzero_tuple():
            out, seen = [], set()
            for poly in self.nonzero:
                if not poly or all(not term for term in poly):
                    continue
                key = tuple(sorted(poly.items()))
                if key not in seen:
                    seen.add(key)
                    out.append(dict(poly))
            return tuple(out)

        if op == '|':
            if self.problem.domain == 'real':
                raise ValueError('整除关系需要选择整数、正整数或非负整数')
            if ad != ONE or bd != ONE:
                raise ValueError('整除关系不支持分式')
            if (set(an) != {''} or an[''].denominator != 1 or an[''] <= 0
                    or any(v.denominator != 1 for v in bn.values())
                    or set(''.join(bn)) & set(SUM_NAMES)):
                raise ValueError('整除应写成“正整数 | 整系数多项式”')
            f = Fact(bn, '|', int(an['']))
            return Statement(self.source, an, bn, op, f, nonzero_tuple())
        # 通分：两侧同乘 bd、ad 后比较，分母在条件范围内非负时方向不变。
        left, right = mul(an, bd), mul(bn, ad)
        den = mul(ad, bd)
        if den != ONE and not self._denominator_nonnegative(den):
            raise ValueError('分母在已知条件与变量范围下无法证明非负，请补充变量的非负或为正条件')
        if op in ('<', '<='):
            f = Fact(add(right, left, -1), op.replace('<', '>'))
        else:
            f = Fact(add(left, right, -1), op)
        return Statement(self.source, left, right, op, f, nonzero_tuple())


def _conditions(given):
    if isinstance(given, (tuple, list)) and all(isinstance(s, str) for s in given):
        given = '\n'.join(given)
    if not isinstance(given, str) or len(given) > 2048:
        raise ValueError('已知条件需要 2048 字符以内的文本')
    level, buf = 0, ''
    for c in _normalize(given) + '\n':
        if c == '(':
            level += 1
        if c == ')':
            level -= 1
        if c in ',;\n' and level == 0:
            if buf.strip():
                # 链式比较拆成相邻条件，逗号只在括号外分隔。
                parts = re.split(r'(<=|>=|!=|[=<>])', buf)
                if len(parts) > 3 and '|' not in buf:
                    for i in range(0, len(parts) - 2, 2):
                        yield ''.join(parts[i:i+3]).strip()
                else:
                    yield buf.strip()
            buf = ''
        else:
            buf += c
    if level:
        raise ValueError('已知条件中的括号不匹配')


def parse_problem(goal, given='', domain='real'):
    if not isinstance(domain, str) or domain not in DOMAINS:
        raise ValueError('请选择实数、整数、非负整数或正整数')
    if not isinstance(goal, str) or not goal.strip() or len(goal) > 256:
        raise ValueError('待证结论需要 1 至 256 个字符')
    problem = Problem([], None, domain, (), {})
    names = set()

    def read(text, label):
        parser = _Parser(text, problem)
        try:
            statement = parser.statement()
        except ValueError as error:
            raise ValueError(f'{label}中{error}') from None
        names.update(parser.used)
        return statement

    for i, s in enumerate(_conditions(given), 1):
        if i > 16:
            raise ValueError('最多可输入 16 条已知条件')
        problem.given.append(read(s, f'第 {i} 条条件'))
    problem.goal = read(_normalize(goal), '待证结论')
    if len(names) > 12:
        raise ValueError('同一问题最多支持 12 个自由变量')
    problem.names = tuple(sorted(names))
    return problem
