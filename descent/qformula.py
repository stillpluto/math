"""带作用域的量化多项式命题解析。

公式以不可变 AST 表示；多项式沿用 statement.py 的精确有理系数稀疏字典。
原子恒归一化为 ``p op 0``，其中 op 只取 ``= != >= >`` 或整除 ``|``。
只支持单字母变量与多项式（不支持除法），重复绑定同一变量（遮蔽/捕获）明确拒绝。
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from fractions import Fraction
from string import ascii_letters

from .statement import ONE, add, checked, mono, mul, power, scale

OPS = ('=', '!=', '>=', '>')
MAX_FORMULA_LEN = 2048
MAX_DEPTH = 48
MAX_NODES = 512
MAX_VARS = 12
MAX_EXPONENT = 20


def _poly_items(p):
    return tuple(sorted((k, Fraction(v)) for k, v in p.items() if v))


@dataclass(frozen=True)
class Atom:
    poly: tuple  # tuple[tuple[str, Fraction], ...]，按单项式排序
    op: str = '='
    modulus: int = 0

    @property
    def p(self):
        return dict(self.poly)


@dataclass(frozen=True)
class Not:
    sub: object


@dataclass(frozen=True)
class And:
    left: object
    right: object


@dataclass(frozen=True)
class Or:
    left: object
    right: object


@dataclass(frozen=True)
class Imp:
    left: object
    right: object


@dataclass(frozen=True)
class ForAll:
    var: str
    body: object


@dataclass(frozen=True)
class Exists:
    var: str
    body: object


@dataclass(frozen=True)
class FalseF:
    pass


def atom(p, op='=', modulus=0):
    return Atom(_poly_items(checked(dict(p))), op, int(modulus))


def poly_to_json(p):
    out = {}
    for k in sorted(p):
        v = Fraction(p[k])
        if v:
            out[k] = str(v)
    return out


_LETTERS = set(ascii_letters)


def poly_from_json(data):
    if not isinstance(data, dict) or len(data) > 4096:
        raise ValueError('多项式格式不合法')
    out = {}
    for k, raw in data.items():
        if not isinstance(k, str) or len(k) > 100 or list(k) != sorted(k) or not set(k) <= _LETTERS:
            raise ValueError('多项式单项式格式不合法')
        if not isinstance(raw, str) or len(raw) > 2048:
            raise ValueError('多项式系数应为有理数字符串')
        try:
            v = Fraction(raw)
        except (ValueError, ZeroDivisionError):
            raise ValueError('多项式系数应为有理数字符串') from None
        if str(v) != raw or not v:
            raise ValueError('多项式系数应为既约有理数字符串且不含零项')
        out[k] = v
    return checked(out)


def formula_to_json(f):
    if isinstance(f, Atom):
        return {'kind': 'atom', 'poly': poly_to_json(f.p), 'op': f.op, 'modulus': f.modulus}
    if isinstance(f, FalseF):
        return {'kind': 'false'}
    if isinstance(f, Not):
        return {'kind': 'not', 'sub': formula_to_json(f.sub)}
    if isinstance(f, And):
        return {'kind': 'and', 'left': formula_to_json(f.left), 'right': formula_to_json(f.right)}
    if isinstance(f, Or):
        return {'kind': 'or', 'left': formula_to_json(f.left), 'right': formula_to_json(f.right)}
    if isinstance(f, Imp):
        return {'kind': 'imp', 'left': formula_to_json(f.left), 'right': formula_to_json(f.right)}
    if isinstance(f, ForAll):
        return {'kind': 'forall', 'var': f.var, 'body': formula_to_json(f.body)}
    if isinstance(f, Exists):
        return {'kind': 'exists', 'var': f.var, 'body': formula_to_json(f.body)}
    raise ValueError('未知公式类型')


def formula_from_json(data):
    remaining = MAX_NODES

    def _decode(data, _depth=0, _bound=frozenset()):
        nonlocal remaining
        remaining -= 1
        if remaining < 0:
            raise ValueError('公式节点过多')
        if _depth > MAX_DEPTH or not isinstance(data, dict):
            raise ValueError('公式格式不合法')
        kind = data.get('kind')
        if kind == 'atom':
            if set(data) != {'kind', 'poly', 'op', 'modulus'}:
                raise ValueError('原子公式字段不合法')
            if data['op'] not in OPS and data['op'] != '|':
                raise ValueError('原子关系不合法')
            if type(data['modulus']) is not int or data['modulus'] < 0:
                raise ValueError('整除模数不合法')
            if (data['op'] == '|') != (data['modulus'] > 0):
                raise ValueError('整除模数与关系不匹配')
            return atom(poly_from_json(data['poly']), data['op'], data['modulus'])
        if kind == 'false':
            if set(data) != {'kind'}:
                raise ValueError('假公式字段不合法')
            return FalseF()
        if kind == 'not':
            if set(data) != {'kind', 'sub'}:
                raise ValueError('否定公式字段不合法')
            return Not(_decode(data['sub'], _depth + 1, _bound))
        if kind in ('and', 'or', 'imp'):
            if set(data) != {'kind', 'left', 'right'}:
                raise ValueError('复合公式字段不合法')
            cls = {'and': And, 'or': Or, 'imp': Imp}[kind]
            return cls(_decode(data['left'], _depth + 1, _bound),
                       _decode(data['right'], _depth + 1, _bound))
        if kind in ('forall', 'exists'):
            if set(data) != {'kind', 'var', 'body'}:
                raise ValueError('量化公式字段不合法')
            v = data['var']
            if not (isinstance(v, str) and len(v) == 1 and v in ascii_letters):
                raise ValueError('量化变量必须是单个字母')
            if v in _bound:
                raise ValueError('量化变量在作用域内重复绑定（遮蔽/捕获），手造公式不合法')
            cls = ForAll if kind == 'forall' else Exists
            return cls(v, _decode(data['body'], _depth + 1, _bound | {v}))
        raise ValueError('未知公式类型')

    result = _decode(data)
    if len(all_vars(result)) > MAX_VARS:
        raise ValueError('公式变量过多')
    return result


def check_domain(domain, *formulas):
    """整除关系与旧入口一样，只在整数类域中解释。"""
    if domain == 'real':
        for f in formulas:
            if isinstance(f, Atom) and f.op == '|':
                raise ValueError('整除关系需要选择整数、正整数或非负整数')
            check_domain(domain, *children(f))


def children(f):
    if isinstance(f, Not):
        return (f.sub,)
    if isinstance(f, (And, Or, Imp)):
        return (f.left, f.right)
    if isinstance(f, (ForAll, Exists)):
        return (f.body,)
    return ()


def count_nodes(f):
    return 1 + sum(count_nodes(c) for c in children(f))


def is_quantifier_free(f):
    if isinstance(f, (ForAll, Exists)):
        return False
    return all(is_quantifier_free(c) for c in children(f))


def poly_vars(p):
    out = []
    for k in sorted(p):
        for ch in k:
            if ch not in out:
                out.append(ch)
    return out


def free_vars(f, bound=frozenset()):
    out = []

    def walk(g, bnd):
        if isinstance(g, Atom):
            for k in sorted(g.p):
                for ch in k:
                    if ch not in bnd and ch not in out:
                        out.append(ch)
        elif isinstance(g, (ForAll, Exists)):
            walk(g.body, bnd | {g.var})
        else:
            for c in children(g):
                walk(c, bnd)

    walk(f, bound)
    return tuple(out)


def all_vars(f):
    out = []

    def walk(g):
        if isinstance(g, Atom):
            for ch in poly_vars(g.p):
                if ch not in out:
                    out.append(ch)
        elif isinstance(g, (ForAll, Exists)):
            if g.var not in out:
                out.append(g.var)
            walk(g.body)
        else:
            for c in children(g):
                walk(c)

    walk(f)
    return tuple(out)


def bound_vars(f):
    out = []
    if isinstance(f, (ForAll, Exists)):
        out.append(f.var)
    for c in children(f):
        out.extend(bound_vars(c))
    return tuple(out)


def _fresh_name(forbidden):
    for ch in ascii_letters:
        if ch not in forbidden:
            return ch
    raise ValueError('没有可用的单字母变量来避免捕获，请减少变量或改名')


def subst(f, var, term):
    """把自由的 var 替换为多项式 term；若内层绑定变量与 term 冲突则 alpha 改名。"""
    term = checked(dict(term))
    tvars = set(poly_vars(term))

    def walk(g):
        if isinstance(g, Atom):
            if var not in ''.join(g.p):
                return g
            from .statement import replace as _replace
            return atom(_replace(g.p, var, term), g.op, g.modulus)
        if isinstance(g, Not):
            return Not(walk(g.sub))
        if isinstance(g, (And, Or, Imp)):
            return type(g)(walk(g.left), walk(g.right))
        if isinstance(g, (ForAll, Exists)):
            if g.var == var:
                return g
            body = g.body
            binder = g.var
            if binder in tvars:
                forbidden = set(all_vars(g)) | tvars | {var}
                fresh = _fresh_name(forbidden)
                body = walk_rename(body, binder, fresh)
                binder = fresh
            return type(g)(binder, walk(body))
        return g

    def walk_rename(g, old, new):
        # 只重命名自由出现的 old（不进入同名内层绑定）
        if isinstance(g, Atom):
            if old not in ''.join(g.p):
                return g
            from .statement import replace as _replace
            return atom(_replace(g.p, old, mono(new)), g.op, g.modulus)
        if isinstance(g, Not):
            return Not(walk_rename(g.sub, old, new))
        if isinstance(g, (And, Or, Imp)):
            return type(g)(walk_rename(g.left, old, new), walk_rename(g.right, old, new))
        if isinstance(g, (ForAll, Exists)):
            if g.var == old:
                return g
            return type(g)(g.var, walk_rename(g.body, old, new))
        return g

    return walk(f)


def is_quantified(text):
    if not isinstance(text, str) or not text.strip():
        return False
    if '∀' in text or '∃' in text:
        return True
    return re.search(r'\b(forall|exists)\b', text, re.IGNORECASE) is not None


def quantified_context(goal, given):
    """统一入口也接受重复的 --given 参数，普通命题保留原来的分隔规则。"""
    if isinstance(given, (tuple, list)) and all(isinstance(x, str) for x in given):
        given = '\n'.join(given)
    if is_quantified(goal) or is_quantified(given):
        if not isinstance(given, str):
            raise ValueError('已知条件需要文本')
        return given
    return None


# ---------------- 解析 ----------------

_SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹'
_CHAR_MAP = str.maketrans({
    '≥': '>=', '≤': '<=', '≠': '!=', '∣': '|', '＝': '=', '＋': '+', '−': '-', '–': '-',
    '—': '-', '×': '*', '·': '*', '÷': '/', '（': '(', '）': ')', '，': ',', '；': ';',
    '：': ':', '∧': '&', '∨': '@OR', '¬': '!', '⇒': '=>', '→': '=>', '∀': '@A', '∃': '@E',
    '⊥': '@F',
})
_KEYWORDS = {'forall': '@A', 'exists': '@E', 'implies': '=>', 'and': '&', 'or': '@OR',
             'not': '!', 'false': '@F', 'true': '@T'}


def _normalize(text):
    text = re.sub('[' + _SUP + ']+',
                  lambda m: '^' + ''.join(str(_SUP.index(c)) for c in m[0]), text)
    return text.translate(_CHAR_MAP).replace('**', '^')


def _tokenize(text):
    if '@' in text:
        raise ValueError('不能直接输入内部公式记号')
    text = _normalize(text)
    toks = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
            continue
        if c == '@' and i + 1 < n and text[i + 1] in 'AEFTO':
            if text[i + 1] == 'O' and i + 2 < n and text[i + 2] == 'R':
                toks.append('@OR')
                i += 3
            else:
                toks.append(text[i:i + 2])
                i += 2
            continue
        if text.startswith('=>', i):
            toks.append('=>')
            i += 2
            continue
        if text.startswith('->', i):
            toks.append('=>')
            i += 2
            continue
        if text[i:i + 2] in ('>=', '<=', '!=', '=='):
            toks.append(text[i:i + 2])
            i += 2
            continue
        if c.isalpha() and c.isascii():
            j = i
            while j < n and text[j].isascii() and text[j].isalpha():
                j += 1
            word = text[i:j]
            low = word.lower()
            if low in _KEYWORDS:
                toks.append(_KEYWORDS[low])
                i = j
                continue
            if len(word) > 1:
                raise ValueError(f'不支持多字母名称“{word}”，变量必须是单个字母')
            toks.append(word)
            i = j
            continue
        if c.isdigit():
            j = i
            while j < n and text[j].isdigit():
                j += 1
            if j + 1 < n and text[j] == '.' and text[j + 1].isdigit():
                j += 1
                while j < n and text[j].isdigit():
                    j += 1
            toks.append(text[i:j])
            i = j
            continue
        toks.append(c)
        i += 1
    return toks


class _Parser:
    def __init__(self, toks):
        self.toks = toks
        self.pos = 0
        self.bound = []
        self.depth = 0

    @property
    def tok(self):
        return self.toks[self.pos] if self.pos < len(self.toks) else ''

    def take(self, expected=None):
        t = self.tok
        if not t or (expected and t != expected):
            raise ValueError(f'这里需要 {expected or "一个表达式"}，得到“{t or "结尾"}”')
        self.pos += 1
        return t

    def parse(self):
        f = self.imp()
        if self.tok:
            raise ValueError(f'多余的“{self.tok}”，请检查括号或公式是否完整')
        return f

    def imp(self):
        left = self.or_()
        if self.tok == '=>':
            self.take()
            return Imp(left, self.imp())
        return left

    def or_(self):
        left = self.and_()
        while self.tok in ('@OR',):
            self.take()
            left = Or(left, self.and_())
        return left

    def and_(self):
        left = self.unary()
        while self.tok == '&':
            self.take()
            left = And(left, self.unary())
        return left

    def unary(self):
        self.depth += 1
        if self.depth > MAX_DEPTH:
            raise ValueError('公式嵌套过深')
        try:
            if self.tok == '!':
                self.take()
                return Not(self.unary())
            if self.tok == '@F':
                self.take()
                return FalseF()
            if self.tok == '@T':
                self.take()
                return atom(ONE, '>=')
            if self.tok in ('@A', '@E'):
                return self.quantifier()
            return self.primary()
        finally:
            self.depth -= 1

    def quantifier(self):
        q = self.take()
        v = self.tok
        if not (len(v) == 1 and v in ascii_letters):
            raise ValueError('量词后需要单个字母变量')
        self.take()
        if v in self.bound:
            raise ValueError(f'变量 {v} 在当前作用域内重复绑定（遮蔽/捕获），暂不支持，请改用其他字母')
        if self.tok in (':', '.', ','):
            self.take()
        self.bound.append(v)
        try:
            body = self.imp()
        finally:
            self.bound.pop()
        return ForAll(v, body) if q == '@A' else Exists(v, body)

    def primary(self):
        if self.tok == '(':
            # (x+1)^2 = y 的左括号属于多项式，(x=y ∧ y=z) 的属于公式。
            start = self.pos
            try:
                return self.atom()
            except ValueError:
                self.pos = start
            self.take()
            f = self.imp()
            self.take(')')
            return f
        return self.atom()

    def atom(self):
        left = self.poly_expr()
        op = self.tok
        if op not in ('=', '==', '!=', '>=', '<=', '>', '<', '|'):
            raise ValueError(f'需要比较符号，得到“{op or "结尾"}”')
        self.take()
        right = self.poly_expr()
        if op == '|':
            if set(left) != {''} or left[''].denominator != 1 or left[''] <= 0:
                raise ValueError('整除应写成“正整数 | 多项式”')
            return atom(right, '|', int(left['']))
        diff = add(left, right, -1)
        if op in ('=', '=='):
            return atom(diff, '=')
        if op == '!=':
            return atom(diff, '!=')
        if op == '>=':
            return atom(diff, '>=')
        if op == '>':
            return atom(diff, '>')
        if op == '<=':
            return atom(scale(diff, -1), '>=')
        return atom(scale(diff, -1), '>')

    def poly_expr(self):
        p, _ = self.poly_term()
        while self.tok in ('+', '-'):
            sign = self.take()
            q, _ = self.poly_term()
            p = add(p, q, 1 if sign == '+' else -1)
        return p

    def poly_term(self):
        p = self.poly_factor()
        while True:
            t = self.tok
            if t == '*':
                self.take()
                q = self.poly_factor()
                p = mul(p, q)
            elif t == '/':
                raise ValueError('量化公式暂不支持除法表达式')
            elif t == '(' or (len(t) == 1 and t in ascii_letters) or (t and t[0].isdigit()):
                q = self.poly_factor()
                p = mul(p, q)
            else:
                break
        return p, None

    def poly_factor(self):
        sign = 1
        while self.tok in ('+', '-'):
            if self.take() == '-':
                sign = -sign
        t = self.tok
        if t == '(':
            self.take()
            # 括号内可能是多项式也可能误写完整公式；原子层只接受多项式
            p = self.poly_expr()
            self.take(')')
        elif len(t) == 1 and t in ascii_letters:
            self.take()
            p = mono(t)
        elif t and t[0].isdigit():
            self.take()
            p = {'': Fraction(t)} if Fraction(t) else {}
        else:
            raise ValueError(f'无法识别“{t or "结尾"}”，请使用单字母变量、数字和括号')
        if self.tok == '^':
            self.take()
            e = self.tok
            if not (e.isascii() and e.isdigit()):
                raise ValueError('指数必须是整数')
            self.take()
            ei = int(e)
            if ei > MAX_EXPONENT:
                raise ValueError(f'指数超过上限 {MAX_EXPONENT}')
            if not p and ei == 0:
                raise ValueError('请避免使用 0 的 0 次方')
            p = power(p, ei)
        return scale(p, sign)


def parse_formula(text):
    if not isinstance(text, str) or not text.strip():
        raise ValueError('公式不能为空')
    if len(text) > MAX_FORMULA_LEN:
        raise ValueError('公式过长')
    toks = _tokenize(text)
    if not toks:
        raise ValueError('公式不能为空')
    try:
        f = _Parser(toks).parse()
    except (ValueError, ArithmeticError, RecursionError) as e:
        raise ValueError(str(e)) from None
    if count_nodes(f) > MAX_NODES:
        raise ValueError('公式节点过多')
    if len(all_vars(f)) > MAX_VARS:
        raise ValueError(f'同一问题最多支持 {MAX_VARS} 个变量')
    return f


def split_given(text):
    """按换行或分号（括号外）分隔 given 文本，返回原始条件串列表。

    逗号可能作量词分隔符，故不拆逗号。
    """
    if text is None:
        text = ''
    if not isinstance(text, str):
        raise ValueError('已知条件需要文本')
    if len(text) > 4096:
        raise ValueError('已知条件过长')
    if not text.strip():
        return []
    normalized = text.translate(str.maketrans('；（），', ';(),'))
    parts, buf, level = [], '', 0
    for c in normalized + '\n':
        if c == '(':
            level += 1
        elif c == ')':
            level -= 1
        if c in ';\n' and level == 0:
            if buf.strip():
                parts.append(buf.strip())
            buf = ''
        else:
            buf += c
    if level:
        raise ValueError('已知条件中的括号不匹配')
    return parts


def parse_given(text):
    """given 按换行或分号分隔（逗号可能作量词分隔符，故不拆逗号）。"""
    parts = split_given('' if text is None else text)
    if len(parts) > 16:
        raise ValueError('最多可输入 16 条已知条件')
    return [parse_formula(p) for p in parts]


def prepare(goal_f, given_fs):
    """隐式自由变量全称化：不在 given 中出现的 goal 自由变量包一层 ∀。

    返回 (gamma, wrapped_goal, params, wrapped_vars)；params 是 given 的自由变量。
    """
    given_free = []
    for f in given_fs:
        for v in free_vars(f):
            if v not in given_free:
                given_free.append(v)
    wrapped_vars = tuple(v for v in free_vars(goal_f) if v not in given_free)
    goal = goal_f
    # 另一个子式可能局部绑定了同名字母，外包的全称变量须先避开它。
    avoid = set(all_vars(goal_f)) | set(given_free)
    for v in reversed(wrapped_vars):
        if v in bound_vars(goal):
            name = _fresh_name(avoid)
            avoid.add(name)
            goal = subst(goal, v, mono(name))
            v = name
        goal = ForAll(v, goal)
    return tuple(given_fs), goal, tuple(given_free), wrapped_vars
