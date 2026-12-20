"""初等命题的输入语言。单项式用排过序的字母串表示，系数始终是有理数。"""
from __future__ import annotations

import re
from dataclasses import dataclass
from fractions import Fraction
from itertools import groupby
from math import prod
from string import ascii_letters

DOMAINS = {'real': '实数', 'integer': '整数', 'natural': '非负整数', 'positive': '正整数'}
SUM_NAMES = 'ΣΦΨΩ'
Poly = dict[str, Fraction]
ONE = {'': Fraction(1)}


class TooLarge(ValueError):
    pass


def checked(p):
    if len(p) > 256 or any(len(k) > 100 or abs(v.numerator).bit_length() > 1024
                            or v.denominator.bit_length() > 1024 for k, v in p.items()):
        raise TooLarge('多项式过大，请限制在 256 项、总次数 100 以内，并减小系数')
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


def power(p, n):
    result = ONE
    while n:
        if n % 2:
            result = mul(result, p)
        n //= 2
        if n:
            p = mul(p, p)
    return result


def replace(p, name, value):
    out = {}
    for k, v in p.items():
        out = add(out, mul(mono(k.replace(name, '')), power(value, k.count(name))), v)
    return out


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


class _Parser:
    def __init__(self, text, problem):
        self.source = text
        self.problem = problem
        self.tokens = _TOKENS.findall(text)
        self.used = set()
        self.pos = 0
        self.inside_sum = False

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
        p = self.term()
        while self.token in ('+', '-'):
            sign = self.take()
            p = add(p, self.term(), 1 if sign == '+' else -1)
        return p

    def term(self):
        p = self.factor()
        while self.token and (self.token in ('*', '/', '(', 'sum') or self.token in ascii_letters):
            op = self.take() if self.token in ('*', '/') else '*'
            q = self.factor()
            if op == '/':
                if set(q) != {''}:
                    raise ValueError('分母必须是非零常数')
                if self.token and (self.token in ascii_letters or self.token in ('(', 'sum')):
                    raise ValueError('除法后请显式写乘号，例如 (1/2)*x')
                p = scale(p, 1 / q[''])
            else:
                p = mul(p, q)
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
            p = mono(t)
        elif t[0] in '0123456789':
            p = scale(ONE, Fraction(t))
        else:
            raise ValueError(f'无法识别“{t}”，请使用单字母变量、数字和括号')
        if self.token == '^':
            self.take()
            n = self.take()
            if not n.isascii() or not n.isdigit() or int(n) > 100:
                raise ValueError('指数必须是 0 至 100 的整数')
            if not p and int(n) == 0:
                raise ValueError('请避免使用 0 的 0 次方')
            p = power(p, int(n))
        return scale(p, sign)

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
        body = self.expression()
        self.inside_sum = False
        self.used = used | (self.used - {index}) | {upper}
        self.take(')')
        series = FiniteSum(index, int(lower), upper, body)
        sums = self.problem.sums
        for symbol, known in sums.items():
            if known == series:
                return mono(symbol)
        if len(sums) >= len(SUM_NAMES):
            raise ValueError('同一问题最多支持四个有限和')
        symbol = SUM_NAMES[len(sums)]
        sums[symbol] = series
        return mono(symbol)

    def statement(self):
        if not 0 < len(self.source) <= 256 or self.source.count('(') > 32:
            raise ValueError('每条关系需要 1 至 256 个字符，括号不超过 32 对')
        if re.search(r'[0-9][Ee][+-]?[0-9]', self.source):
            raise ValueError('不支持科学记数法，若 e 是变量请用 * 表示相乘')
        for name in re.findall(r'([A-Za-z]{2,})\s*\(', self.source):
            if name != 'sum':
                raise ValueError(f'不支持函数 {name}，若表示相乘请写 *')
        a = self.expression()
        if self.token not in ('=', '!=', '>=', '<=', '<', '>', '|'):
            raise ValueError('需要比较符号 =、!=、>=、<=、>、< 或整除符号 |')
        op = self.take()
        b = self.expression()
        if self.token:
            raise ValueError(f'多出的“{self.token}”，请将每个条件分开输入')
        if op == '|':
            if self.problem.domain == 'real':
                raise ValueError('整除关系需要选择整数、正整数或非负整数')
            if (set(a) != {''} or a[''].denominator != 1 or a[''] <= 0
                    or any(v.denominator != 1 for v in b.values())
                    or set(''.join(b)) & set(SUM_NAMES)):
                raise ValueError('整除应写成“正整数 | 整系数多项式”')
            f = Fact(b, '|', int(a['']))
        elif op in ('<', '<='):
            f = Fact(add(b, a, -1), op.replace('<', '>'))
        else:
            f = Fact(add(a, b, -1), op)
        return Statement(self.source, a, b, op, f)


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
    if len(names) > 8:
        raise ValueError('同一问题最多支持 8 个自由变量')
    problem.names = tuple(sorted(names))
    return problem
