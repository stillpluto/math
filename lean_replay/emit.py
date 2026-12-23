"""从独立提供的实数命题和候选 JSON 证书生成 Lean 4 源码。

分类约定：
- ``Unsupported``：超出支持范围（题面语法、原题含前提、非 real 域、
  identity/sos 之外的规则、非 None 乘子、不合法的定理名）。
- ``Rejected``：证书结构非法或与目标不绑定（字段集合不符、goal 不一致、
  系数/权重非法、单项式含目标外变量、规则与题面关系不匹配）。

题面只经白名单解析器转写为全括号 Lean 表达式，不拼接不可信输入，
也不调用 descent 的解析或正规化。等式及平方和恒等最终由 Lean 的
``ring`` 独立核验；本模块不以多项式展开代替 Lean 核验。
"""

from __future__ import annotations

import re
from fractions import Fraction

__all__ = ["emit", "Unsupported", "Rejected"]


class Unsupported(ValueError):
    """输入超出支持范围。"""


class Rejected(ValueError):
    """证书结构非法或与目标错配。"""


_MAX_GOAL_LEN = 10_000
_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_FRACTION_RE = re.compile(r"[+-]?[0-9]+(?:/[0-9]+)?")
# Lean 硬关键字不能作定理名（前缀不足以拯救关键字本身）。
_KEYWORDS = frozenset(
    "theorem lemma def example import forall fun let match if then else by "
    "exact have where instance class structure namespace section end calc "
    "set open variable axiom sorry admit".split()
)
_ATOM_START = ("num", "var", "(")


def _int(token: str) -> int:
    try:
        return int(token)
    except ValueError as exc:
        raise Unsupported(f"整数过大：{token[:20]}…") from exc


def _tokenize(goal: str) -> list[tuple[str, str]]:
    tokens: list[tuple[str, str]] = []
    i, n = 0, len(goal)
    while i < n:
        ch = goal[i]
        if ch.isspace():
            i += 1
        elif "0" <= ch <= "9":
            j = i + 1
            while j < n and "0" <= goal[j] <= "9":
                j += 1
            if j < n and goal[j] == ".":
                raise Unsupported("不支持小数系数")
            tokens.append(("num", goal[i:j]))
            i = j
        elif ch.isascii() and ch.isalpha():
            tokens.append(("var", ch))
            i += 1
        elif ch == ">":
            if i + 1 < n and goal[i + 1] == "=":
                tokens.append(("ge", ">="))
                i += 2
            else:
                raise Unsupported("只支持 = 与 >=")
        elif ch in "+-*^()=":
            tokens.append((ch, ch))
            i += 1
        elif ch == "/":
            raise Unsupported("不支持除法")
        else:
            raise Unsupported(f"不支持的字符 {ch!r}")
    tokens.append(("eof", ""))
    return tokens


class _Parser:
    """文法：expr := term (('+'|'-') term)*；term := factor ('*' factor)*；
    factor := ('-'|'+')* power；power := atom ('^' 非负整数)?；
    atom := 整数 | 单字母变量 | '(' expr ')'。"""

    def __init__(self, tokens: list[tuple[str, str]]):
        self.tokens = tokens
        self.pos = 0

    def _peek(self) -> str:
        return self.tokens[self.pos][0]

    def _next(self) -> tuple[str, str]:
        tok = self.tokens[self.pos]
        self.pos += 1
        return tok

    def _accept(self, kind: str) -> bool:
        if self._peek() == kind:
            self.pos += 1
            return True
        return False

    def _expect(self, kind: str, what: str) -> None:
        if self._peek() in _ATOM_START:
            raise Unsupported("不支持隐式乘法，请显式写 *")
        if not self._accept(kind):
            raise Unsupported(f"语法错误：期望{what}")

    def parse_goal(self):
        lhs = self._expr()
        if self._peek() == "=":
            rel = "="
        elif self._peek() == "ge":
            rel = ">="
        elif self._peek() in _ATOM_START:
            raise Unsupported("不支持隐式乘法，请显式写 *")
        else:
            raise Unsupported("题面必须恰含一个 = 或 >=")
        self._next()
        rhs = self._expr()
        if self._peek() != "eof":
            if self._peek() in _ATOM_START:
                raise Unsupported("不支持隐式乘法，请显式写 *")
            raise Unsupported("题面在关系右侧后有多余符号")
        return rel, lhs, rhs

    def _expr(self):
        node = self._term()
        while self._peek() in ("+", "-"):
            op = self._next()[0]
            node = ("add" if op == "+" else "sub", node, self._term())
        return node

    def _term(self):
        node = self._factor()
        while self._peek() == "*":
            self._next()
            node = ("mul", node, self._factor())
        return node

    def _factor(self):
        # 一元负号低于幂：-a^2 表示 -(a^2)；渲染全括号，不依赖 Lean 优先级。
        if self._accept("-"):
            return ("neg", self._factor())
        if self._accept("+"):
            return self._factor()
        return self._power()

    def _power(self):
        base = self._atom()
        if self._accept("^"):
            if self._peek() != "num":
                raise Unsupported("幂指数必须是显式非负整数")
            exponent = _int(self._next()[1])
            if not 1 <= exponent <= 100:
                raise Unsupported("仅翻译 1 至 100 的指数，避免接受未定义的 0^0")
            return ("pow", base, exponent)
        return base

    def _atom(self):
        kind, text = self.tokens[self.pos]
        if kind == "num":
            self._next()
            return ("num", _int(text))
        if kind == "var":
            self._next()
            return ("var", text)
        if kind == "(":
            self._next()
            node = self._expr()
            self._expect(")", "右括号 )")
            return node
        raise Unsupported("语法错误：期望整数、变量或 (")


def _variables(node, out: list[str]) -> None:
    kind = node[0]
    if kind == "var":
        if node[1] not in out:
            out.append(node[1])
    elif kind == "num":
        return
    elif kind in ("neg", "pow"):
        _variables(node[1], out)
    else:
        _variables(node[1], out)
        _variables(node[2], out)


def _fraction(value, what: str) -> Fraction:
    if isinstance(value, bool):
        raise Rejected(f"{what}非法：{value!r}")
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str) and _FRACTION_RE.fullmatch(value):
        try:
            return Fraction(value)
        except (ValueError, ZeroDivisionError) as exc:
            raise Rejected(f"{what}非法：{value!r}") from exc
    raise Rejected(f"{what}非法：{value!r}")


def _render(node, typ="ℝ", var=None, expr=""):
    kind = node[0]
    if kind == "var":
        return expr if node[1] == var else f"x_{node[1]}"
    if kind == "num":
        return f"({node[1]} : {typ})"
    if kind == "neg":
        return f"(-{_render(node[1], typ, var, expr)})"
    if kind == "pow":
        return f"({_render(node[1], typ, var, expr)} ^ {node[2]})"
    op = {"add": "+", "sub": "-", "mul": "*"}[kind]
    return f"({_render(node[1], typ, var, expr)} {op} {_render(node[2], typ, var, expr)})"


def _rat(value: Fraction, typ: str) -> str:
    if value.denominator == 1:
        return f"({value.numerator} : {typ})"
    if typ == "ℤ":
        raise Unsupported("整数域不支持分数系数")
    return f"(({value.numerator} : {typ}) / ({value.denominator} : {typ}))"


def _raw_poly(data, allowed: frozenset, what: str):
    """证书多项式对象（单项式串 -> 系数）转规范多项式，只许作用域内变量。"""
    if not isinstance(data, dict):
        raise Rejected(f"{what}必须是对象")
    out = {}
    for mono, raw in data.items():
        if not isinstance(mono, str):
            raise Rejected(f"{what}单项式键非法：{mono!r}")
        for ch in mono:
            if ch not in allowed:
                raise Rejected(f"{what}单项式 {mono!r} 含作用域外变量 {ch!r}")
        coeff = _fraction(raw, what + "系数")
        if not coeff:
            continue
        key = "".join(sorted(mono))
        out[key] = out.get(key, Fraction(0)) + coeff
    return {k: v for k, v in out.items() if v}


def _poly_render(poly, variables, typ):
    terms = []
    for mono, coeff in poly.items():
        if not mono:
            terms.append(_rat(coeff, typ))
            continue
        factors = []
        for var in variables:
            exp = mono.count(var)
            if exp == 1:
                factors.append(f"x_{var}")
            elif exp > 1:
                factors.append(f"(x_{var} ^ {exp})")
        mono_expr = factors[0] if len(factors) == 1 else "(" + " * ".join(factors) + ")"
        terms.append(f"({_rat(coeff, typ)} * {mono_expr})")
    if not terms:
        return f"(0 : {typ})"
    return terms[0] if len(terms) == 1 else "(" + " + ".join(terms) + ")"


def _sos(squares, variables, var_set: frozenset, typ="ℝ"):
    """零余项 sos：返回 (平方和表达式, 非负性证明项)，恒等留待 Lean 的 ring。"""
    if not isinstance(squares, list):
        raise Rejected("squares 必须是数组")
    exprs, proofs = [], []
    for item in squares:
        if not isinstance(item, dict) or set(item) != {"poly", "weight"}:
            raise Rejected("平方项字段必须恰为 poly 与 weight")
        weight = _fraction(item["weight"], "平方项权重")
        if weight <= 0:
            raise Rejected(f"平方项权重必须为正：{item['weight']!r}")
        if typ == "ℤ" and weight.denominator != 1:
            raise Unsupported("整数域平方项权重必须为整数")
        body = _poly_render(_raw_poly(item["poly"], var_set, "平方项"), variables, typ)
        square = f"({body} ^ 2)"
        if weight == 1:
            exprs.append(square)
            proofs.append(f"(sq_nonneg {body})")
        elif weight.denominator == 1:
            exprs.append(f"({_rat(weight, typ)} * {square})")
            proofs.append(f"(mul_nonneg (by norm_num) (sq_nonneg {body}))")
        else:
            exprs.append(f"({_rat(weight, typ)} * {square})")
            proofs.append(
                f"(mul_nonneg (div_nonneg (by norm_num) (by norm_num)) (sq_nonneg {body}))"
            )
    if not exprs:
        return f"(0 : {typ})", f"(le_refl (0 : {typ}))"
    expr = exprs[0] if len(exprs) == 1 else "(" + " + ".join(exprs) + ")"
    proof = proofs[0]
    for tail in proofs[1:]:
        proof = f"(add_nonneg {proof} {tail})"
    return expr, proof


def _sos_body(proof, rel, left, right, variables, typ):
    if set(proof) != {"rule", "squares", "multiplier"} or proof["rule"] != "sos":
        raise Rejected("sos 证书字段必须恰为 rule、squares、multiplier")
    if proof["multiplier"] is not None:
        raise Unsupported("sos 只支持 multiplier=None")
    if rel != ">=":
        raise Rejected("sos 只用于 >= 目标")
    expr, nonneg = _sos(proof["squares"], variables, frozenset(variables), typ)
    return [
        f"  have h_eq : ({left} - {right}) = {expr} := by ring",
        f"  have h_nonneg : (0 : {typ}) ≤ {expr} := {nonneg}",
        "  exact sub_nonneg.mp (h_eq.symm ▸ h_nonneg)",
    ]


def _check_name(name) -> None:
    if (
        not isinstance(name, str)
        or not _NAME_RE.fullmatch(name)
        or name.strip("_") == ""
        or name in _KEYWORDS
    ):
        raise Unsupported(f"定理名非法：{name!r}")


def emit(goal: str, certificate: dict, name: str, *, domain: str, given) -> str:
    """由原题与 JSON 证书生成完整 Lean 源码（定理 + #check + #print axioms）。"""
    if domain != "real" or given not in ("", [], ()):
        raise Unsupported("仅支持无前提实数命题")
    try:
        return _emit(goal, certificate, name)
    except RecursionError as exc:
        raise Unsupported("目标嵌套过深") from exc


def _emit(goal: str, certificate: dict, name: str) -> str:
    _check_name(name)
    if not isinstance(goal, str) or not goal.strip() or len(goal) > _MAX_GOAL_LEN:
        raise Unsupported("目标必须是非空字符串")
    if not isinstance(certificate, dict) or set(certificate) != {
        "goal",
        "given",
        "domain",
        "proof",
    }:
        raise Rejected("证书外层字段必须恰为 goal、given、domain、proof")
    if not isinstance(certificate["goal"], str) or certificate["goal"] != goal:
        raise Rejected("证书 goal 与目标不一致")
    given = certificate["given"]
    if not isinstance(given, list):
        raise Rejected("证书 given 必须是数组")
    if given:
        raise Rejected("证书添加了原题没有的前提")
    domain = certificate["domain"]
    if not isinstance(domain, str):
        raise Rejected("证书 domain 必须是字符串")
    if domain != "real":
        raise Rejected(f"证书变量域与原题不符：{domain!r}")

    rel, lhs, rhs = _Parser(_tokenize(goal)).parse_goal()
    variables: list[str] = []
    _variables(lhs, variables)
    _variables(rhs, variables)
    left, right = _render(lhs), _render(rhs)

    proof = certificate["proof"]
    if not isinstance(proof, dict) or not isinstance(proof.get("rule"), str):
        raise Rejected("证书 proof 必须是含字符串 rule 的对象")
    rule = proof["rule"]
    if rule not in ("identity", "sos"):
        raise Unsupported(f"不支持的证明规则：{rule!r}")

    if rule == "identity":
        if set(proof) != {"rule"}:
            raise Rejected("identity 证书字段必须恰为 rule")
        if rel != "=":
            raise Rejected("identity 只用于等式目标")
        body = ["  ring"]
    else:
        body = _sos_body(proof, rel, left, right, variables, "ℝ")

    binders = f" ({' '.join('x_' + v for v in variables)} : ℝ)" if variables else ""
    stmt = f"{left} = {right}" if rel == "=" else f"{left} ≥ {right}"
    lines = [
        "import Mathlib.Data.Real.Basic",
        "import Mathlib.Tactic.Ring",
        "",
        f"theorem {name}{binders} : {stmt} := by",
        *body,
        "",
        f"#check {name}",
        f"#print axioms {name}",
        "",
    ]
    return "\n".join(lines)
