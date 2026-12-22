"""等式消元证书的 Lean 4 重放（恰一条等式前提、real/integer 域）。

独立生成完整陈述：变量绑定来自原目标与原前提（调用方独立传入），
证书只提供消元变量、代换多项式与子证书，且须与原题逐项绑定。
消元合法性须精确满足：已知等式多项式恒等为 ``c * (var - expr)``
（``c`` 为非零常数，即该等式中 ``var`` 线性项系数）。这排除了任取
单根的代换（如 ``x^2=1`` 取 ``x=1``）。Lean 侧先用 ``ring`` 核对该
恒等式，再由 ``mul_eq_zero`` 与 ``sub_eq_zero`` 得到代换等式并 ``rw``，
最后按子证书（``identity`` 的 ``ring`` 或零余项、无乘子 ``sos``）证明
代入后的目标。题面与代换多项式均经 ``.emit`` 白名单解析器转写，
不拼接不可信文本；不依赖 ``descent`` 的解析或核验。

限制：消元变量须出现在原目标中；整数域的代换系数、平方项系数与权重须为
整数；前提恰为一条多项式等式；子 ``sos`` 只支持 ``multiplier=None``。
"""

from __future__ import annotations
from fractions import Fraction

from .emit import (
    Rejected,
    Unsupported,
    _MAX_GOAL_LEN,
    _Parser,
    _check_name,
    _raw_poly, _poly_render, _rat, _render, _sos,
    _tokenize,
    _variables,
)

from .integer import _ast_poly, _add

__all__ = ["emit_eliminate"]

_TYPES = {"real": "ℝ", "integer": "ℤ"}


def _param_given(given):
    if isinstance(given, str):
        return [given] if given.strip() else []
    if isinstance(given, (list, tuple)):
        result = list(given)
        if any(not isinstance(s, str) for s in result):
            raise Unsupported("given 必须是字符串或字符串列表")
        return result
    raise Unsupported("given 必须是字符串或字符串列表")


def _cert_given(value):
    if isinstance(value, str):
        return [value] if value.strip() else []
    if isinstance(value, (list, tuple)):
        if any(not isinstance(s, str) for s in value):
            raise Rejected("证书 given 必须是字符串数组")
        return list(value)
    raise Rejected("证书 given 必须是字符串或字符串数组")


def emit_eliminate(goal, certificate, name, *, domain, given) -> str:
    """由原题（含一条等式前提）、域与 eliminate 证书生成完整 Lean 源码。"""
    if domain not in ("real", "integer"):
        raise Unsupported(f"仅支持 real 与 integer 域：{domain!r}")
    given_list = _param_given(given)
    if len(given_list) != 1:
        raise Unsupported("eliminate 仅支持恰一条多项式等式前提")
    try:
        return _emit(goal, certificate, name, domain, given_list[0])
    except RecursionError as exc:
        raise Unsupported("目标嵌套过深") from exc


def _emit(goal, certificate, name, domain, given: str) -> str:
    _check_name(name)
    if not isinstance(goal, str) or not goal.strip() or len(goal) > _MAX_GOAL_LEN:
        raise Unsupported("目标必须是非空字符串")
    if not given.strip() or len(given) > _MAX_GOAL_LEN:
        raise Unsupported("前提必须是非空字符串")
    if not isinstance(certificate, dict) or set(certificate) != {
        "goal",
        "given",
        "domain",
        "proof",
    }:
        raise Rejected("证书外层字段必须恰为 goal、given、domain、proof")
    if not isinstance(certificate["goal"], str) or certificate["goal"] != goal:
        raise Rejected("证书 goal 与目标不一致")
    if _cert_given(certificate["given"]) != [given]:
        raise Rejected("证书 given 与原题前提不一致")
    cert_domain = certificate["domain"]
    if not isinstance(cert_domain, str):
        raise Rejected("证书 domain 必须是字符串")
    if cert_domain != domain:
        raise Rejected(f"证书变量域与原题不符：{cert_domain!r}")

    typ = _TYPES[domain]
    rel, lhs, rhs = _Parser(_tokenize(goal)).parse_goal()
    grel, glhs, grhs = _Parser(_tokenize(given)).parse_goal()
    if grel != "=":
        raise Unsupported("前提必须是多项式等式")
    goal_vars: list[str] = []
    _variables(lhs, goal_vars)
    _variables(rhs, goal_vars)
    given_vars: list[str] = []
    _variables(glhs, given_vars)
    _variables(grhs, given_vars)
    scope_vars = goal_vars + [v for v in given_vars if v not in goal_vars]
    scope_set = frozenset(scope_vars)

    proof = certificate["proof"]
    if not isinstance(proof, dict) or not isinstance(proof.get("rule"), str):
        raise Rejected("证书 proof 必须是含字符串 rule 的对象")
    if proof["rule"] != "eliminate":
        raise Unsupported(f"顶层只支持 eliminate 规则：{proof['rule']!r}")
    if set(proof) != {"rule", "var", "expr", "child"}:
        raise Rejected("eliminate 证书字段必须恰为 rule、var、expr、child")

    var = proof["var"]
    if not isinstance(var, str) or len(var) != 1 or not var.isascii() or not var.isalpha():
        raise Rejected(f"消元变量非法：{var!r}")
    if var not in scope_set:
        raise Rejected(f"消元变量 {var!r} 不在原题作用域中")
    if var not in goal_vars:
        raise Rejected(f"消元变量 {var!r} 不出现在原目标中")
    expr = _raw_poly(proof["expr"], scope_set - {var}, "代换表达式")
    if domain == "integer" and any(c.denominator != 1 for c in expr.values()):
        raise Unsupported("整数域代换系数必须为整数")

    # 唯一判据：前提多项式恒等为非零常数 c 倍的 (var - expr)；c 即 var 线性项系数。
    given_poly = _add(_ast_poly(glhs), _ast_poly(grhs), -1)
    diff = _add({var: 1}, expr, -1)
    coeff = given_poly.get(var, Fraction(0))
    if not coeff or {k: coeff * v for k, v in diff.items()} != given_poly:
        raise Rejected("代换未被已知等式恒等蕴含（须为其非零常数倍）")

    child = proof["child"]
    if not isinstance(child, dict) or not isinstance(child.get("rule"), str):
        raise Rejected("子证书必须是含字符串 rule 的对象")
    if child["rule"] not in ("identity", "sos"):
        raise Unsupported(f"不支持的子证明规则：{child['rule']!r}")

    expr_str = _poly_render(expr, scope_vars, typ)
    left, right = _render(lhs, typ), _render(rhs, typ)
    given_l, given_r = _render(glhs, typ), _render(grhs, typ)
    sub_left = _render(lhs, typ, var, expr_str)
    sub_right = _render(rhs, typ, var, expr_str)
    coeff_str = _rat(coeff, typ)

    body = [
        f"  have h_mul : ({coeff_str} * (x_{var} - {expr_str})) = 0 := by",
        f"    have h_id : ({coeff_str} * (x_{var} - {expr_str})) = ({given_l} - {given_r}) := by ring",
        "    rw [h_id]",
        "    exact sub_eq_zero.mpr h_given",
        f"  have h_subst : x_{var} = {expr_str} := by",
        f"    have h_diff : (x_{var} - {expr_str}) = 0 :=",
        "      (mul_eq_zero.mp h_mul).resolve_left (by norm_num)",
        "    exact sub_eq_zero.mp h_diff",
        "  rw [h_subst]",
    ]
    if child["rule"] == "identity":
        if set(child) != {"rule"}:
            raise Rejected("identity 证书字段必须恰为 rule")
        if rel != "=":
            raise Rejected("identity 只用于等式目标")
        body.append("  ring")
    else:
        if set(child) != {"rule", "squares", "multiplier"}:
            raise Rejected("sos 证书字段必须恰为 rule、squares、multiplier")
        if child["multiplier"] is not None:
            raise Unsupported("sos 只支持 multiplier=None")
        if rel != ">=":
            raise Rejected("sos 只用于 >= 目标")
        expr_vars = [v for v in scope_vars if any(v in mono for mono in expr)]
        sub_vars = [v for v in goal_vars if v != var] + [
            v for v in expr_vars if v not in goal_vars
        ]
        sos_expr, nonneg = _sos(child["squares"], sub_vars, frozenset(sub_vars), typ)
        body += [
            f"  have h_eq : ({sub_left} - {sub_right}) = {sos_expr} := by ring",
            f"  have h_nonneg : (0 : {typ}) ≤ {sos_expr} := {nonneg}",
            f"  have h_goal : (0 : {typ}) ≤ ({sub_left} - {sub_right}) := h_eq ▸ h_nonneg",
            "  exact sub_nonneg.mp h_goal",
        ]

    binders = f" ({' '.join('x_' + v for v in scope_vars)} : {typ})" if scope_vars else ""
    binders += f" (h_given : {given_l} = {given_r})"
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
