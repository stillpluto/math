"""量化题面转写。共享逻辑语法，保留原式两侧的运算，不用展开后的差代替原题。"""
from dataclasses import dataclass
from fractions import Fraction
from math import lcm
from string import ascii_letters

from descent import qformula as q
from .emit import Rejected, Unsupported, _poly_render, _rat


@dataclass(frozen=True)
class Comparison:
    left: str
    op: str
    right: str


@dataclass(frozen=True)
class Prime:
    value: str


@dataclass(frozen=True)
class CommonDivisor:
    a: str
    b: str
    dividend: str


class SourceParser(q._Parser):
    """连接词和量词的作用域沿用题面语法。只允许数字、字母与固定运算符进入 Lean。"""

    def __init__(self, text, typ):
        super().__init__(q._tokenize(text))
        self.typ = typ
        self.free = set()

    def atom(self):
        if self.tok == '@PRIME':
            self.take()
            self.take('(')
            value = self.expr()
            self.take(')')
            return Prime(value)
        if self.tok == '@GCD':
            self.take()
            self.take('(')
            a = self.expr()
            self.take(',')
            b = self.expr()
            self.take(')')
            if self.tok == '|':
                self.take()
                return CommonDivisor(a, b, self.expr())
            lhs = f'((Int.gcd {a} {b}) : ℤ)'
        else:
            lhs = self.expr()
        result = None
        while self.tok in self._CMP_OPS:
            op = self.take()
            rhs = self.expr()
            item = Comparison(lhs, op, rhs)
            result = item if result is None else q.And(result, item)
            lhs = rhs
        if result is None:
            raise ValueError('缺少比较关系')
        return result

    def expr(self):
        left = self.term()
        while self.tok in ('+', '-'):
            left = f'({left} {self.take()} {self.term()})'
        return left

    def term(self):
        left = self.factor()
        while self.tok and (self.tok in ('*', '(') or self.tok[0] in ascii_letters
                            or self.tok[0].isdigit()):
            if self.tok == '*':
                self.take()
            left = f'({left} * {self.factor()})'
        return left

    def factor(self):
        neg = False
        while self.tok in ('+', '-'):
            if self.take() == '-':
                neg = not neg
        token = self.take()
        if token == '(':
            result = self.expr()
            self.take(')')
        elif len(token) == 1 and token in ascii_letters:
            if token not in self.bound:
                self.free.add(token)
            result = 'x_' + token
        elif token[0].isdigit():
            result = _rat(Fraction(token), self.typ)
        elif token == '@GCD' and self.typ == 'ℤ':
            self.take('(')
            a = self.expr()
            self.take(',')
            b = self.expr()
            self.take(')')
            result = f'((Int.gcd {a} {b}) : ℤ)'
        else:
            raise ValueError('无法转写的算术项')
        if self.tok == '^':
            self.take()
            exponent = self.take()
            if not exponent.isascii() or not exponent.isdigit():
                raise Rejected('指数必须是自然数')
            result = f'({result} ^ {int(exponent)})'
        return f'(-{result})' if neg else result


_REL = {'=': '=', '==': '=', '!=': '≠', '>': '>', '>=': '≥', '<': '<', '<=': '≤', '|': '∣'}
_JOIN = {q.And: '∧', q.Or: '∨', q.Imp: '→'}


class Formula:
    def __init__(self, domain):
        self.domain = domain
        self.typ = 'ℝ' if domain == 'real' else 'ℤ'
        self.order = {'natural': '≤', 'positive': '<'}.get(domain)

    def poly(self, p):
        names = sorted(set(''.join(p)))
        if any(v not in ascii_letters for v in names):
            raise Rejected('非法变量名')
        return _poly_render(p, names, self.typ)

    def term(self, data):
        p = q.poly_from_json(data)
        if self.typ == 'ℤ':
            # qcheck 要求分数见证引用整除前提。具体整除与回代仍由 Lean 验证。
            d = lcm(*(c.denominator for c in p.values()))
            if d > 1:
                return f'({self.poly({k: c*d for k,c in p.items()})} / {d})'
        return self.poly(p)

    def square_poly(self, data):
        """平方非负提示只需等比例的平方底。整数域用公分母放大，避免整除截断。"""
        p = q.poly_from_json(data)
        if self.typ == 'ℤ':
            d = lcm(*(c.denominator for c in p.values()))
            if d > 1:
                return {m: c*d for m, c in p.items()}
        return p

    def square_base(self, data):
        return self.poly(self.square_poly(data))

    def render(self, f):
        if isinstance(f, Prime):
            return f'(ElementaryPrime {f.value})'
        if isinstance(f, CommonDivisor):
            zero = f'({f.a} = 0 ∧ {f.b} = 0 ∧ {f.dividend} = 0)'
            guard = f'0 {self.order} divisor ∧ ' if self.order else ''
            return (f'({zero} ∨ (∃ divisor : ℤ, {guard}'
                    f'(Int.gcd {f.a} {f.b} : ℤ) = divisor ∧ divisor ∣ {f.dividend}))')
        if isinstance(f, Comparison):
            return f'({f.left} {_REL[f.op]} {f.right})'
        if isinstance(f, q.Atom):
            if f.op == '|':
                return f'(({f.modulus} : ℤ) ∣ {self.poly(f.p)})'
            # 整数上的中间比较式可有有理系数，正公分母不改变符号。
            d = lcm(*(c.denominator for c in f.p.values())) if self.typ == 'ℤ' else 1
            expr = self.poly({k: c*d for k, c in f.p.items()})
            return f'({expr} {_REL[f.op]} 0)'
        if isinstance(f, q.Predicate) and f.name == 'is_prime':
            return f'(ElementaryPrime {self.poly(f.polys[0])})'
        if isinstance(f, q.Predicate) and f.name == 'divides':
            return f'({self.poly(f.polys[0])} ∣ {self.poly(f.polys[1])})'
        if isinstance(f, q.Predicate) and f.name == 'gcd':
            a, b, c = map(self.poly, f.polys)
            return f'(((Int.gcd {a} {b}) : ℤ) = {c})'
        if isinstance(f, q.FalseF):
            return 'False'
        if isinstance(f, q.Not):
            return f'(¬ {self.render(f.sub)})'
        if type(f) in _JOIN:
            return f'({self.render(f.left)} {_JOIN[type(f)]} {self.render(f.right)})'
        if isinstance(f, (q.ForAll, q.Exists)):
            return self.bind(f.var, self.render(f.body), isinstance(f, q.Exists))
        raise Unsupported('尚无该谓词的 Lean 定义')

    def bind(self, var, body, exists=False):
        if len(var) != 1 or var not in ascii_letters:
            raise Rejected('非法量词变量')
        if self.order:
            op = '∧' if exists else '→'
            body = f'0 {self.order} x_{var} {op} {body}'
        quantifier = '∃' if exists else '∀'
        return f'({quantifier} (x_{var} : {self.typ}), {body})'

    def parse(self, text):
        parser = SourceParser(text, self.typ)
        try:
            formula = parser.parse()
        except ValueError as error:
            raise Unsupported(f'暂不能转写原式，{error}') from error
        return formula, parser.free

    def statement(self, goal, given):
        encoded, premises, names = q.compile_context(goal, given)
        _, _, params, implicit = q.prepare(q.parse_formula(encoded), q.parse_given(premises))
        raw, free = self.parse(encoded)
        assumptions = []
        for text in q.split_given(premises):
            f, variables = self.parse(text)
            assumptions.append(self.render(f))
            free.update(variables)
        # 展开时抵消的变量仍出现在原式，须显式绑定，不能留给 Lean 自动推断。
        params = params + tuple(sorted(free.difference(params, implicit)))
        target = self.render(raw)
        for v in reversed(implicit):
            target = self.bind(v, target)
        target = ' → '.join([*assumptions, target])
        for v in reversed(params):
            target = self.bind(v, target)
        return target, params, len(assumptions), implicit, raw, names
