"""带作用域的量化多项式命题解析。

公式以不可变 AST 表示；多项式沿用 statement.py 的精确有理系数稀疏字典。
原子恒归一化为 ``p op 0``，其中 op 只取 ``= != >= >`` 或整除 ``|``。
内部变量仍是单字母；``compile_context`` 把多字符标识符统一编码为不冲突的
单字母。数论关系用不可变 ``Predicate`` 表示：``gcd(a,b)=t`` 为三元谓词
``Predicate('gcd', (a, b, t))``，``is_prime(p)`` 为一元，变量整除 ``d|c``
为 ``Predicate('divides', (d, c))``；正整数常数模数仍用 ``Atom('|')``。
重复绑定同一变量（遮蔽/捕获）明确拒绝。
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


PREDICATE_NAMES = ('gcd', 'is_prime', 'divides')
_PREDICATE_ARITY = {'gcd': (3,), 'is_prime': (1,), 'divides': (2,)}


def _canonical_poly_arg(arg):
    """把单个多项式参数归一为 Atom.poly 形式的 tuple（dict 或键值对元组均可）。"""
    if isinstance(arg, dict):
        return _poly_items(checked(dict(arg)))
    try:
        return _poly_items(checked({k: Fraction(v) for k, v in dict(arg).items()}))
    except (TypeError, ValueError) as e:
        raise ValueError('Predicate 参数应为稀疏多项式 dict') from e


@dataclass(frozen=True)
class Predicate:
    """数论谓词：gcd(a,b)=t、is_prime(p)、divides(d,c)。"""

    name: str
    args: tuple

    def __post_init__(self):
        if not isinstance(self.name, str):
            raise ValueError('Predicate 名称应为字符串')
        name = self.name.strip().lower()
        if name not in PREDICATE_NAMES:
            raise ValueError(f'未知数论谓词“{self.name}”')
        raw = self.args
        if isinstance(raw, dict):
            raw = (raw,)
        if not isinstance(raw, (tuple, list)):
            raise ValueError('Predicate 参数应为多项式元组')
        if len(raw) not in _PREDICATE_ARITY[name]:
            raise ValueError(f'谓词 {name} 参数个数不合法：{len(raw)}')
        object.__setattr__(self, 'name', name)
        object.__setattr__(self, 'args', tuple(_canonical_poly_arg(a) for a in raw))

    @property
    def polys(self):
        return tuple(dict(p) for p in self.args)


def predicate(name, *polys):
    """Predicate 工厂：predicate('gcd', a, b, t) 等，参数为稀疏多项式 dict。"""
    return Predicate(name, tuple(polys))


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
    if isinstance(f, Predicate):
        return {'kind': 'predicate', 'name': f.name,
                'args': [poly_to_json(p) for p in f.polys]}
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
        if kind == 'predicate':
            if set(data) != {'kind', 'name', 'args'}:
                raise ValueError('数论谓词字段不合法')
            if data['name'] not in PREDICATE_NAMES:
                raise ValueError('数论谓词名称不合法')
            if not isinstance(data['args'], list):
                raise ValueError('数论谓词参数不合法')
            # 个数/名称交叉校验与多项式合法性均在构造与 poly_from_json 中完成
            return predicate(data['name'], *[poly_from_json(a) for a in data['args']])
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
    """整除关系与数论谓词只在整数类域中解释，实数域明确拒绝。

    任何域（包括由手造 JSON 构造的公式）下，Predicate 的每个参数多项式
    都必须为整系数，防止小数系数在整数赋值下冒充整数值。
    """
    for f in formulas:
        if isinstance(f, Predicate):
            if any(v.denominator != 1 for p in f.polys for v in p.values()):
                raise ValueError('数论谓词参数必须为整系数多项式')
            if domain == 'real':
                raise ValueError('数论谓词（gcd/is_prime/整除）需要选择整数、正整数或非负整数')
        if isinstance(f, Atom):
            if (type(f.modulus) is not int or
                    not ((f.op in OPS and f.modulus == 0) or (f.op == '|' and f.modulus > 0))):
                raise ValueError('非法比较符或模数')
        if domain == 'real' and isinstance(f, Atom) and f.op == '|':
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
        elif isinstance(g, Predicate):
            for p in g.polys:
                for ch in poly_vars(p):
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
        elif isinstance(g, Predicate):
            for p in g.polys:
                for ch in poly_vars(p):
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


def _gcd_divides_formula(a, b, rhs, bound=()):
    """``gcd(a,b)|rhs`` 的域无关一阶翻译（不扩展到任意嵌套多项式）。

    数学依据：gcd(0,0)=0 且 0|c 当且仅当 c=0；一般情形取
    d=gcd(a,b)（非负、且 a=b=0 时为 0）。因此在整数、非负与正整数
    域中均等价于 ``(a=0∧b=0∧rhs=0) ∨ ∃d.(gcd(a,b)=d ∧ d|rhs)``：
    整数/非负域零支已被存在支（d=0）覆盖，正整数域中零支单独覆盖
    a=b=rhs=0 的情形（此时无正 witness d）。新鲜变量 d 避开 bound
    与 a、b、rhs 的全部变量，避免捕获。
    """
    forbidden = set(bound)
    for p in (a, b, rhs):
        forbidden.update(poly_vars(p))
    d = _fresh_name(forbidden)
    zero = And(atom(a, '='), And(atom(b, '='), atom(rhs, '=')))
    main = Exists(d, And(predicate('gcd', a, b, mono(d)),
                         predicate('divides', mono(d), rhs)))
    return Or(zero, main)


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
        if isinstance(g, Predicate):
            if all(var not in ''.join(dict(p)) for p in g.args):
                return g
            from .statement import replace as _replace
            return predicate(g.name, *(_replace(dict(p), var, term) for p in g.args))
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
        if isinstance(g, Predicate):
            if all(old not in ''.join(dict(p)) for p in g.args):
                return g
            from .statement import replace as _replace
            return predicate(g.name, *(_replace(dict(p), old, mono(new)) for p in g.args))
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


_IDENT_RE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')


def is_quantified(text):
    """是否应路由到量化公式层：量词、新谓词、明显逻辑、变量整除、含 ``_``/数字的变量名。

    纯多字母连写（如 ``xy`` 的隐式乘法）与正整数常数整除（``3|x``）不因此路由，
    以免破坏旧命题解析；它们仍可由本层直接解析。
    """
    if not isinstance(text, str) or not text.strip():
        return False
    # 连续比较和多字符函数必须整体分词，未知函数不回落为字母乘积。
    if any(len(re.findall(r'[<>]=?|[≤≥]', part)) > 1
           for part in re.split(r'[,;，；\n]', text)):
        return True
    if any(m.group().lower() != 'sum' and len(m.group()) > 1
           and _followed_by_paren(text, m.end()) for m in _IDENT_RE.finditer(text)):
        return True
    if '∀' in text or '∃' in text:
        return True
    if re.search(r'\b(forall|exists)\b', text, re.IGNORECASE):
        return True
    if re.search(r'\b(gcd|is_prime)\s*\(', text, re.IGNORECASE):
        return True
    if any(c in text for c in '∧∨¬⇒→⊥') or '=>' in text or '->' in text or '&' in text:
        return True
    if re.search(r'\b(and|or|not|implies|false|true)\b', text, re.IGNORECASE):
        return True
    if re.search(r'(?<![=!<>])!(?!=)', text):
        return True
    for div in ('|', '∣'):
        start = 0
        while True:
            idx = text.find(div, start)
            if idx < 0:
                break
            prefix = text[:idx]
            cut = max(prefix.rfind(c) for c in '=<>!&∧∨¬⇒,;:(')
            segment = prefix[cut + 1:] if cut >= 0 else prefix
            if re.search(r'[A-Za-z_]', segment):
                return True
            start = idx + 1
    for m in _IDENT_RE.finditer(text):
        w = m.group()
        if '_' in w or any(ch.isdigit() for ch in w):
            return True
    return False


def arithmetic_context(goal, given, domain):
    """仅允许旧语法与公式层得到完全相同的整数多项式关系时跨入口重放。"""
    from .statement import parse_problem
    if domain not in ('integer', 'natural', 'positive') or not isinstance(goal, str):
        return False
    if isinstance(given, (list, tuple)) and all(isinstance(x, str) for x in given):
        given = '\n'.join(given)
    if not isinstance(given, str) or re.search(r'[A-Za-z]{2}|[/÷]', goal + ' ' + given):
        return False
    try:
        problem = parse_problem(goal, given, domain)
        fs = [parse_formula(goal), *parse_given(given)]
        statements = [problem.goal, *problem.given]
        return (not problem.sums and len(fs) == len(statements)
                and all(not s.nonzero and f == atom(s.fact.p, s.fact.op, s.fact.modulus)
                        for f, s in zip(fs, statements)))
    except ValueError:
        return False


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
_FUNCTIONS = {'gcd': '@GCD', 'is_prime': '@PRIME'}


def _followed_by_paren(text, end):
    i = end
    while i < len(text) and text[i].isspace():
        i += 1
    return i < len(text) and text[i] in '（('


def _compile_texts(texts):
    """在同一词法环境下编码多份文本，返回 (编码文本列表, 原名->内部字母映射)。

    单字母变量保留自身且被预留，多字符标识符按首次出现顺序分配未被预留
    的单字母；未知多字符函数（标识符后跟 ``(`` 且非 gcd/is_prime）拒绝，
    不把 ``foo(x)`` 拆成隐式乘法。映射含单字母恒等项，顺序为首次出现序。
    """
    reserved = set()
    appearances = []
    for text in texts:
        if not isinstance(text, str):
            raise ValueError('公式需要文本')
        if '@' in text:
            raise ValueError('不能直接输入内部公式记号')
        for m in _IDENT_RE.finditer(text):
            word = m.group()
            low = word.lower()
            if low in _KEYWORDS:
                continue
            if low in _FUNCTIONS and _followed_by_paren(text, m.end()):
                continue
            if len(word) > 1 and _followed_by_paren(text, m.end()):
                raise ValueError(f'未知函数“{word}”，仅支持 gcd 与 is_prime')
            if word == '_':
                raise ValueError('单独的“_”不是合法变量，请使用字母命名变量')
            if len(word) == 1:
                reserved.add(word)
            appearances.append(word)
    available = [c for c in ascii_letters if c not in reserved]
    assigned = {}
    for word in appearances:
        if len(word) > 1 and word not in assigned:
            if not available:
                raise ValueError('没有可用的单字母变量来编码多字符标识符，请减少变量')
            assigned[word] = available.pop(0)
    mapping = {}
    for word in appearances:
        if word not in mapping:
            mapping[word] = word if len(word) == 1 else assigned[word]

    def encode(text):
        def repl(m):
            word = m.group()
            low = word.lower()
            if low in _KEYWORDS:
                return word
            if low in _FUNCTIONS and _followed_by_paren(text, m.end()):
                return word
            return mapping[word]

        return _IDENT_RE.sub(repl, text)

    return [encode(t) for t in texts], mapping


def compile_context(goal, given):
    """联合编码 (goal, given)，返回 (编码goal, 编码given, 原名->内部字母)。

    given 可为字符串、字符串列表/元组（以换行连接）或 None（视为空串）。
    编码文本保留原有符号/关键字/已知函数名，可直接交给 parse_formula。
    """
    if not isinstance(goal, str):
        raise ValueError('目标公式需要文本')
    if given is None:
        given_texts = ['']
    elif isinstance(given, str):
        given_texts = [given]
    elif isinstance(given, (tuple, list)) and all(isinstance(x, str) for x in given):
        given_texts = list(given)
    else:
        raise ValueError('已知条件需要文本')
    if len(goal) > MAX_FORMULA_LEN or len('\n'.join(given_texts)) > 4096:
        raise ValueError('原始公式或条件过长')
    encoded, mapping = _compile_texts([goal] + given_texts)
    return encoded[0], '\n'.join(encoded[1:]), mapping


def compile_text(text):
    """单文本编码，返回 (编码文本, 映射)。"""
    encoded, mapping = _compile_texts([text])
    return encoded[0], mapping


def variable_mapping(text):
    """只计算单文本的标识符映射（不解析），供调用方在反解证书变量时使用。"""
    if not isinstance(text, str):
        raise ValueError('公式需要文本')
    _, mapping = _compile_texts([text])
    return dict(mapping)


identifier_mapping = variable_mapping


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
        if (c.isalpha() and c.isascii()) or c == '_':
            m = _IDENT_RE.match(text, i)
            word = m.group()
            j = m.end()
            low = word.lower()
            if low in _KEYWORDS:
                toks.append(_KEYWORDS[low])
                i = j
                continue
            if low in _FUNCTIONS and _followed_by_paren(text, j):
                toks.append(_FUNCTIONS[low])
                i = j
                continue
            if len(word) > 1:
                if _followed_by_paren(text, j):
                    raise ValueError(f'未知函数“{word}”，仅支持 gcd 与 is_prime')
                raise ValueError(f'多字符名称“{word}”未经 compile_context 编码')
            if word == '_':
                raise ValueError('单独的“_”不是合法变量，请使用字母命名变量')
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

        def is_var(t):
            return len(t) == 1 and t in ascii_letters

        # 多变量量词头：EXISTS u,v. / forall x y:（以 : 或 . 收尾才整体吞入，
        # 否则回落为单变量，后接正文，如 forall x y=x 不把正文首变量当绑定）。
        tmp = []
        pos = self.pos
        while pos < len(self.toks) and is_var(self.toks[pos]):
            tmp.append(self.toks[pos])
            pos += 1
            if (pos + 1 < len(self.toks) and self.toks[pos] == ','
                    and is_var(self.toks[pos + 1])):
                pos += 1
        if len(tmp) >= 2 and pos < len(self.toks) and self.toks[pos] in (':', '.'):
            if len(set(tmp)) != len(tmp) or any(v in self.bound for v in tmp):
                raise ValueError('量词变量在当前作用域内重复绑定（遮蔽/捕获），请改用其他字母')
            variables = tmp
            self.pos = pos + 1
        else:
            v = self.tok
            if not is_var(v):
                raise ValueError('量词后需要变量')
            self.take()
            if v in self.bound:
                raise ValueError(f'变量 {v} 在当前作用域内重复绑定（遮蔽/捕获），暂不支持，请改用其他字母')
            variables = [v]
            if self.tok in (':', '.', ','):
                self.take()
        self.bound.extend(variables)
        try:
            body = self.imp()
        finally:
            del self.bound[-len(variables):]
        result = body
        for v in reversed(variables):
            result = ForAll(v, result) if q == '@A' else Exists(v, result)
        return result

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

    _CMP_OPS = ('=', '==', '!=', '>=', '<=', '>', '<', '|')

    def _gcd_args(self):
        self.take('@GCD')
        self.take('(')
        a = self.poly_expr()
        self.take(',')
        b = self.poly_expr()
        self.take(')')
        return a, b

    def atom(self):
        if self.tok == '@PRIME':
            self.take()
            self.take('(')
            p = self.poly_expr()
            self.take(')')
            return predicate('is_prime', p)
        if self.tok == '@GCD':
            a, b = self._gcd_args()
            if self.tok == '|':
                self.take()
                rhs = self.poly_expr()
                if self.tok in self._CMP_OPS:
                    raise ValueError('gcd(a,b)|c 不能再与后续比较符链式连接')
                return _gcd_divides_formula(a, b, rhs, self.bound)
            if self.tok not in ('=', '=='):
                raise ValueError('gcd(a,b) 只能与“=”比较（如 gcd(a,b)=t）或与“|”连接（如 gcd(a,b)|c），不支持其他关系或链式比较')
            self.take()
            rhs = self.poly_expr()
            if self.tok in self._CMP_OPS:
                raise ValueError('gcd(a,b)=t 不能再与后续比较符链式连接')
            return predicate('gcd', a, b, rhs)
        operands = [self.poly_expr()]
        ops = []
        while self.tok in self._CMP_OPS:
            op = self.take()
            if self.tok == '@GCD':
                if len(ops) != 0 or op not in ('=', '=='):
                    raise ValueError('gcd(a,b) 只能单独与“=”比较（如 t=gcd(a,b)）')
                a, b = self._gcd_args()
                if self.tok in self._CMP_OPS:
                    raise ValueError('t=gcd(a,b) 不能再与后续比较符链式连接')
                return predicate('gcd', a, b, operands[0])
            if self.tok == '@PRIME':
                raise ValueError('is_prime(p) 是命题，不能与比较符连接')
            ops.append(op)
            operands.append(self.poly_expr())
        if not ops:
            raise ValueError(f'需要比较符号，得到“{self.tok or "结尾"}”')
        if '|' in ops:
            if len(ops) > 1:
                raise ValueError('整除关系不能链式连接')
            left, right = operands
            if set(left) == {''} and left[''].denominator == 1 and left[''] > 0:
                return atom(right, '|', int(left['']))
            return predicate('divides', left, right)
        parts = []
        for left, op, right in zip(operands, ops, operands[1:]):
            diff = add(left, right, -1)
            if op in ('=', '=='):
                parts.append(atom(diff, '='))
            elif op == '!=':
                parts.append(atom(diff, '!='))
            elif op == '>=':
                parts.append(atom(diff, '>='))
            elif op == '>':
                parts.append(atom(diff, '>'))
            elif op == '<=':
                parts.append(atom(scale(diff, -1), '>='))
            else:
                parts.append(atom(scale(diff, -1), '>'))
        result = parts[0]
        for part in parts[1:]:
            result = And(result, part)
        return result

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
        if t in ('@GCD', '@PRIME'):
            raise ValueError('gcd/is_prime 只能作为单独的公式关系，不能嵌入多项式表达式')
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
            raise ValueError(f'无法识别“{t or "结尾"}”，请使用变量、数字和括号')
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
    """解析单条公式（含多字符标识符，内部按本文本编码）。

    需要映射的调用方应先用 compile_context（单文本时 given 传空串）取得，
    不使用任何共享可变全局状态。
    """
    if not isinstance(text, str) or not text.strip():
        raise ValueError('公式不能为空')
    if len(text) > MAX_FORMULA_LEN:
        raise ValueError('公式过长')
    encoded, _ = _compile_texts([text])
    toks = _tokenize(encoded[0])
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
    """given 按换行或分号分隔（逗号可能作量词分隔符，故不拆逗号）。

    各条先在同一词法环境下联合编码，避免不同条的多字符名在单条解析时撞字母。
    """
    parts = split_given('' if text is None else text)
    if len(parts) > 16:
        raise ValueError('最多可输入 16 条已知条件')
    if not parts:
        return []
    encoded, _ = _compile_texts(parts)
    return [parse_formula(p) for p in encoded]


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


def expand_predicate(pred, domain, avoid=()):
    """按一阶定义把 Predicate 展开为普通公式 AST（不含 Predicate）。

    定义（值域为整数类时成立）：
    - divides(d,c)：``∃k. c=d*k``；natural/positive 域用 ``∃u,v. c=d*u-d*v``
      表示任意整数商（u,v 非负/正之差遍及全部整数），从而负商不丢失；
      d=0 时等价于 c=0。
    - is_prime(p)：``p>1 ∧ ∀u,v. (u>0 ∧ v>0 ∧ p=u*v ⇒ u=1 ∨ v=1)``。
    - gcd(a,b)=t：``(a=b=t=0) ∨ (t>=0 ∧ t|a ∧ t|b ∧ ∀d. (d|a∧d|b → |d|<=t))``，
      其中零情形单独处理（正整数域中零不可能出现，该支在该域恒假）。
    非整数系数多项式、实数域、二元 gcd、未知域名明确拒绝。
    新鲜变量避开 avoid（单字母名）与谓词的自由变量。
    """
    if not isinstance(pred, Predicate):
        raise ValueError('expand_predicate 只接受 Predicate')
    if domain not in ('integer', 'natural', 'positive'):
        raise ValueError('数论谓词展开需要选择整数、正整数或非负整数域')
    for p in pred.polys:
        if any(v.denominator != 1 for v in p.values()):
            raise ValueError('数论谓词参数必须为整数系数多项式，分数系数无法按整数值解释')
    forbidden = {a for a in (avoid or ()) if isinstance(a, str) and len(a) == 1}
    for p in pred.polys:
        forbidden.update(poly_vars(p))

    def fresh():
        for ch in ascii_letters:
            if ch not in forbidden:
                forbidden.add(ch)
                return ch
        raise ValueError('没有可用的单字母变量来展开谓词，请减少变量或传入不同的 avoid')

    def divides_expansion(d, c):
        if domain == 'integer':
            k = fresh()
            return Exists(k, atom(add(c, mul(d, mono(k)), -1), '='))
        u = fresh()
        v = fresh()
        expr = add(add(c, mul(d, mono(u)), -1), mul(d, mono(v)), 1)
        return Exists(u, Exists(v, atom(expr, '=')))

    if pred.name == 'divides':
        d, c = pred.polys
        return divides_expansion(d, c)
    if pred.name == 'is_prime':
        (p,) = pred.polys
        # 展开量词 u,v 必须避开 p 的自由变量与 avoid，否则圈内自由出现会被捕获。
        u = fresh()
        v = fresh()
        antecedent = And(atom(mono(u), '>'),
                         And(atom(mono(v), '>'),
                             atom(add(p, mul(mono(u), mono(v)), -1), '=')))
        consequent = Or(atom(add(mono(u), ONE, -1), '='),
                        atom(add(mono(v), ONE, -1), '='))
        return And(atom(add(p, ONE, -1), '>'),
                   ForAll(u, ForAll(v, Imp(antecedent, consequent))))
    # gcd：必须带结果参数 t（第三个参数）
    if len(pred.polys) != 3:
        raise ValueError('gcd 谓词展开需要第三个结果参数（如 gcd(a,b)=t）')
    a, b, t = pred.polys
    d = fresh()
    zero_case = And(atom(a, '='), And(atom(b, '='), atom(t, '=')))
    common = And(divides_expansion(mono(d), a), divides_expansion(mono(d), b))
    abs_le = And(atom(add(t, mono(d), -1), '>='), atom(add(t, mono(d), 1), '>='))
    main = And(atom(t, '>='),
               And(divides_expansion(t, a),
                   And(divides_expansion(t, b), ForAll(d, Imp(common, abs_le)))))
    return Or(zero_case, main)
