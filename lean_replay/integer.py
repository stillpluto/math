"""整数分类、平移与整除证书的 Lean 4 重放。

只支持无前提的 integer/natural/positive 命题与显式多项式：Lean 中变量
均为 ℤ，natural/positive 分别以 0 ≤ x、0 < x 为假设。仅翻译真实证书
规则 identity、sos、residue_divide、case_split（zero_int/sign_int）、shift 与
coeff（multiplier=None，子节点可递归同类规则）；residue_divide 的
identity 子节点逐支化为具体商。分类、平移用 obtain 引入证书新变量并以
等式消去原变量，余数覆盖用 Int.ediv_add_emod 与 omega，系数叶由本模块
独立归一化展开、系数与域检查后生成显式非负项证明，恒等式由 ring 核验。
不复用搜索侧解析器或核验器，也不以 automation 直接求解原题。
"""

from __future__ import annotations

import re

from .emit import (
    Rejected,
    Unsupported,
    _MAX_GOAL_LEN,
    _Parser,
    _check_name,
    _tokenize,
    _sos_body,
    _variables,
)

__all__ = ["emit_integer"]

_INT_RE = re.compile(r"[+-]?[0-9]+")
_DOMAINS = {"integer": "int", "natural": "nnint", "positive": "posint"}
_NN_KINDS = frozenset(("nnint", "posint"))
_MAX_MONO = 128


def _num(value: int) -> str:
    return f"({value} : ℤ)"


# ---------------- 整数多项式（单项式为排序变量串，"" 为常数项） ----------------


def _clean(poly: dict) -> dict:
    return {m: c for m, c in poly.items() if c}


def _add(poly: dict, other: dict, scale: int = 1) -> dict:
    out = dict(poly)
    for mono, coeff in other.items():
        out[mono] = out.get(mono, 0) + scale * coeff
        if len(mono) > _MAX_MONO:
            raise Unsupported("单项式次数过大")
    return _clean(out)


def _mul(poly: dict, other: dict) -> dict:
    out: dict = {}
    for m1, c1 in poly.items():
        for m2, c2 in other.items():
            mono = "".join(sorted(m1 + m2))
            if len(mono) > _MAX_MONO:
                raise Unsupported("单项式次数过大")
            out[mono] = out.get(mono, 0) + c1 * c2
            if len(out) > 4096:
                raise Unsupported("多项式项数过大")
    return _add(out, {})


def _pow(poly: dict, exp: int) -> dict:
    if exp > _MAX_MONO:
        raise Unsupported("幂指数过大")
    out = {"": 1}
    for _ in range(exp):
        out = _mul(out, poly)
    return out


def _ast_poly(node) -> dict:
    kind = node[0]
    if kind == "num":
        return _clean({"": node[1]})
    if kind == "var":
        return {node[1]: 1}
    if kind == "neg":
        return _add({}, _ast_poly(node[1]), -1)
    if kind == "pow":
        return _pow(_ast_poly(node[1]), node[2])
    if kind == "add":
        return _add(_ast_poly(node[1]), _ast_poly(node[2]))
    if kind == "sub":
        return _add(_ast_poly(node[1]), _ast_poly(node[2]), -1)
    return _mul(_ast_poly(node[1]), _ast_poly(node[2]))


def _substitute(poly: dict, var: str, expr: dict) -> dict:
    out: dict = {}
    for mono, coeff in poly.items():
        count = mono.count(var)
        rest = mono.replace(var, "")
        term = _pow(expr, count) if count else {"": 1}
        out = _add(out, _mul(_clean({rest: coeff}), term))
    return out


def _subst_ast(node, var: str, repl):
    kind = node[0]
    if kind == "var":
        return repl if node[1] == var else node
    if kind == "num":
        return node
    if kind == "neg":
        return ("neg", _subst_ast(node[1], var, repl))
    if kind == "pow":
        return ("pow", _subst_ast(node[1], var, repl), node[2])
    return (kind, _subst_ast(node[1], var, repl), _subst_ast(node[2], var, repl))


def _render(node, lean: dict) -> str:
    kind = node[0]
    if kind == "num":
        return _num(node[1])
    if kind == "var":
        return lean[node[1]]
    if kind == "neg":
        return f"(-{_render(node[1], lean)})"
    if kind == "pow":
        return f"({_render(node[1], lean)} ^ {node[2]})"
    op = {"add": "+", "sub": "-", "mul": "*"}[kind]
    return f"({_render(node[1], lean)} {op} {_render(node[2], lean)})"


def _mono_runs(mono: str):
    runs: list = []
    for ch in mono:
        if runs and runs[-1][0] == ch:
            runs[-1][1] += 1
        else:
            runs.append([ch, 1])
    return runs


def _mono_expr(mono: str, lean: dict) -> str:
    expr = None
    for var, exp in _mono_runs(mono):
        factor = lean[var] if exp == 1 else f"({lean[var]} ^ {exp})"
        expr = factor if expr is None else f"({expr} * {factor})"
    return expr or _num(1)


def _poly_terms(poly: dict, lean: dict) -> list:
    return sorted(poly.items(), key=lambda kv: (len(kv[0]), kv[0]))


def _render_poly(poly: dict, lean: dict) -> str:
    expr = None
    for mono, coeff in _poly_terms(poly, lean):
        term = _num(coeff) if not mono else f"({_num(coeff)} * {_mono_expr(mono, lean)})"
        expr = term if expr is None else f"({expr} + {term})"
    return expr or _num(0)


def _parse_expr(text: str):
    parser = _Parser(_tokenize(text))
    node = parser._expr()
    if parser._peek() != "eof":
        raise Unsupported("表达式后有多余符号")
    return node


def _parse_goal(goal: str):
    if "|" in goal:
        parts = goal.split("|")
        if len(parts) != 2:
            raise Unsupported("整除命题必须恰含一个 |")
        left = _parse_expr(parts[0])
        if left[0] != "num" or left[1] <= 0:
            raise Unsupported("只支持正整数常数除数")
        return "|", left, _parse_expr(parts[1])
    return _Parser(_tokenize(goal)).parse_goal()


def _cert_int(value, what: str) -> int:
    if type(value) is not int:
        raise Rejected(f"{what}必须是整数：{value!r}")
    return value


def _decode_subst(data) -> dict:
    if not isinstance(data, dict):
        raise Rejected("代入 subst 必须是对象")
    out = {}
    for mono, raw in data.items():
        if not isinstance(mono, str) or any(not (c.isascii() and c.isalpha()) for c in mono):
            raise Rejected(f"代入单项式非法：{mono!r}")
        if mono != "".join(sorted(mono)):
            raise Rejected(f"代入单项式未排序：{mono!r}")
        if type(raw) is int:
            coeff = raw
        elif isinstance(raw, str) and _INT_RE.fullmatch(raw):
            try:
                coeff = int(raw)
            except ValueError as exc:
                raise Rejected(f"代入系数必须是整数：{raw[:20]!r}…") from exc
        else:
            raise Rejected(f"代入系数必须是整数：{raw!r}")
        if coeff:
            out[mono] = coeff
    return out


def _expected_poly(pattern: str, new_var, residue: int = 0, modulus: int = 0) -> dict:
    if pattern == "zero":
        return {}
    if pattern == "pos":
        return {new_var: 1}
    if pattern == "neg":
        return {new_var: -1, "": -1}
    if pattern == "shift_pos":
        return {new_var: 1, "": 1}
    if pattern == "mod":
        return _clean({new_var: modulus, "": residue})
    raise Unsupported(f"不支持分类模式：{pattern!r}")


def _expected_ast(pattern: str, new_var, residue: int = 0, modulus: int = 0):
    var = ("var", new_var)
    if pattern == "zero":
        return ("num", 0)
    if pattern == "pos":
        return var
    if pattern == "neg":
        return ("sub", ("neg", var), ("num", 1))
    if pattern == "shift_pos":
        return ("add", var, ("num", 1))
    if pattern == "mod":
        expr = ("mul", ("num", modulus), var)
        return ("add", expr, ("num", residue)) if residue else expr
    raise Unsupported(f"不支持分类模式：{pattern!r}")


class _State:
    __slots__ = ("op", "modulus", "lhs", "rhs", "poly", "domains", "lean", "nn")

    def __init__(self, op, modulus, lhs, rhs, poly, domains, lean, nn):
        self.op = op
        self.modulus = modulus
        self.lhs = lhs
        self.rhs = rhs
        self.poly = poly
        self.domains = domains
        self.lean = lean
        self.nn = nn

    def copy(self):
        return _State(self.op, self.modulus, self.lhs, self.rhs, dict(self.poly),
                      dict(self.domains), dict(self.lean), dict(self.nn))


class _Builder:
    def __init__(self):
        self.counter = 0

    def fresh(self, prefix: str) -> str:
        name = f"{prefix}{self.counter}"
        self.counter += 1
        return name

    def _scope(self, st: _State) -> set:
        scope = set(st.domains)
        for mono in st.poly:
            scope.update(mono)
        for ast in (st.lhs, st.rhs):
            found: list = []
            _variables(ast, found)
            scope.update(found)
        return scope

    def _existing_var(self, value, st: _State, what: str) -> str:
        if not isinstance(value, str) or len(value) != 1 or not (value.isascii() and value.isalpha()):
            raise Rejected(f"{what}必须是单字母变量：{value!r}")
        if value not in st.domains:
            raise Rejected(f"{what}不在当前域中：{value!r}")
        return value

    def _new_var(self, value, st: _State, what: str = "新变量") -> str:
        if not isinstance(value, str) or len(value) != 1 or not (value.isascii() and value.isalpha()):
            raise Rejected(f"{what}必须是单字母变量：{value!r}")
        if value in self._scope(st):
            raise Rejected(f"{what}不新鲜：{value!r}")
        return value

    def _fields(self, node, expected: set, what: str) -> None:
        if set(node) != expected:
            raise Rejected(f"{what}字段必须恰为 {sorted(expected)}")

    def _branch_state(self, st: _State, var: str, new_var, subst_poly: dict,
                      subst_ast, new_kind, lean_name, nn_proof) -> _State:
        ns = st.copy()
        del ns.domains[var]
        del ns.lean[var]
        ns.nn.pop(var, None)
        if new_var is not None:
            ns.domains[new_var] = new_kind
            ns.lean[new_var] = lean_name
            ns.nn[new_var] = nn_proof
        ns.poly = _substitute(st.poly, var, subst_poly)
        ns.lhs = _subst_ast(st.lhs, var, subst_ast)
        ns.rhs = _subst_ast(st.rhs, var, subst_ast)
        return ns

    def _obtain(self, st: _State, indent: int, var: str, new_var: str,
                subst_ast, subst_poly: dict, witness: str, new_kind: str,
                modulus=None, reverse_eq: bool = False):
        """生成 obtain 消去行与分支状态；子证明由调用方续接。"""
        sp, sp2 = " " * indent, " " * (indent + 2)
        cur = st.lean[var]
        t_name = self.fresh("t")
        env = dict(st.lean)
        env[new_var] = t_name
        subst_text = _render(subst_ast, env)
        if new_kind == "nnint":
            nn_hyp = self.fresh("g")
            pattern = f"⟨{t_name}, {nn_hyp}, rfl⟩"
            # pos 代入仅为新变量本身：反向等式使 rfl 消去原变量而非新变量。
            eq_text = f"{subst_text} = {cur}" if reverse_eq else f"{cur} = {subst_text}"
            typ = f"∃ {t_name} : ℤ, (0 : ℤ) ≤ {t_name} ∧ {eq_text}"
            lines = [
                f"{sp}obtain {pattern} : {typ} := by",
                f"{sp2}refine ⟨{witness}, ?_, ?_⟩",
                f"{sp2}· omega",
                f"{sp2}· ring",
            ]
            nn_proof = nn_hyp
        else:
            modulus_text = _num(modulus)
            typ = f"∃ {t_name} : ℤ, {cur} = {subst_text}"
            hde = self.fresh("g")
            lines = [
                f"{sp}obtain ⟨{t_name}, rfl⟩ : {typ} := by",
                f"{sp2}refine ⟨{witness}, ?_⟩",
                f"{sp2}have {hde} := Int.ediv_add_emod {cur} {modulus_text}",
                f"{sp2}omega",
            ]
            nn_proof = None
        ns = self._branch_state(st, var, new_var, subst_poly, subst_ast,
                                new_kind, t_name, nn_proof)
        return lines, ns

    @staticmethod
    def _bullets(branches: list, indent: int) -> list:
        out = []
        for lines in branches:
            out.append(" " * indent + "· " + lines[0].lstrip())
            out.extend(lines[1:])
        return out

    def gen(self, node, st: _State, indent: int) -> list:
        if not isinstance(node, dict) or not isinstance(node.get("rule"), str):
            raise Rejected("证书节点必须是含字符串 rule 的对象")
        rule = node["rule"]
        if rule == "coeff":
            return self._coeff(node, st, indent)
        if rule == "shift":
            return self._shift(node, st, indent)
        if rule == "case_split":
            return self._case_split(node, st, indent)
        if rule == "residue_divide":
            return self._residue(node, st, indent)
        if rule == "identity":
            self._fields(node, {"rule"}, "identity 节点")
            if st.op != "=":
                raise Rejected("identity 只用于等式目标")
            return [" " * indent + "ring"]
        raise Unsupported(f"不支持的证明规则：{rule!r}")

    def _coeff(self, node, st: _State, indent: int) -> list:
        self._fields(node, {"rule", "multiplier"}, "coeff 节点")
        if node["multiplier"] is not None:
            raise Unsupported("coeff 只支持 multiplier=None")
        if st.op != ">=":
            raise Rejected("coeff 只用于 >= 目标")
        for mono, coeff in st.poly.items():
            if coeff < 0:
                raise Rejected(f"coeff 展开系数为负：{mono}={coeff}")
            for var in set(mono):
                if st.domains.get(var) not in _NN_KINDS or st.nn.get(var) is None:
                    raise Rejected(f"coeff 单项式 {mono!r} 变量 {var!r} 无非负域依据")
        sp = " " * indent
        left, right = _render(st.lhs, st.lean), _render(st.rhs, st.lean)
        terms = _poly_terms(st.poly, st.lean)
        expanded = _render_poly(st.poly, st.lean)
        proof = None
        for mono, _coeff in terms:
            if not mono:
                term_proof = "(by norm_num)"
            else:
                mono_proof = None
                for var, exp in _mono_runs(mono):
                    base = st.nn[var] if exp == 1 else f"(pow_nonneg {st.nn[var]} {exp})"
                    mono_proof = base if mono_proof is None else f"(mul_nonneg {mono_proof} {base})"
                term_proof = f"(mul_nonneg (by norm_num) {mono_proof})"
            proof = term_proof if proof is None else f"(add_nonneg {proof} {term_proof})"
        if proof is None:
            proof = "(le_refl (0 : ℤ))"
        h_eq, h_nn, h_sub = self.fresh("g"), self.fresh("g"), self.fresh("g")
        return [
            f"{sp}have {h_eq} : ({left} - {right}) = {expanded} := by ring",
            f"{sp}have {h_nn} : (0 : ℤ) ≤ {expanded} := {proof}",
            f"{sp}have {h_sub} : (0 : ℤ) ≤ ({left} - {right}) := {h_eq} ▸ {h_nn}",
            f"{sp}exact sub_nonneg.mp {h_sub}",
        ]

    def _shift(self, node, st: _State, indent: int) -> list:
        self._fields(node, {"rule", "var", "new_var", "child"}, "shift 节点")
        var = self._existing_var(node["var"], st, "shift 变量")
        if st.domains[var] != "posint":
            raise Rejected("shift 只用于正整数变量")
        new_var = self._new_var(node["new_var"], st)
        cur = st.lean[var]
        lines, ns = self._obtain(
            st, indent, var, new_var,
            _expected_ast("shift_pos", new_var), _expected_poly("shift_pos", new_var),
            f"({cur} - {_num(1)})", "nnint")
        return lines + self.gen(node["child"], ns, indent)

    def _case_split(self, node, st: _State, indent: int) -> list:
        self._fields(node, {"rule", "split", "var", "cases"}, "case_split 节点")
        split = node["split"]
        if not isinstance(split, str):
            raise Rejected("case_split 的 split 必须是字符串")
        if split not in ("zero_int", "sign_int"):
            raise Unsupported(f"不支持分类：{split!r}")
        var = self._existing_var(node["var"], st, "case_split 变量")
        if st.domains[var] not in ("int", "nnint", "posint"):
            raise Rejected("case_split 要求整数变量")
        cases = node["cases"]
        if not isinstance(cases, list):
            raise Rejected("case_split 的 cases 必须是数组")
        patterns = ["pos", "neg"] if split == "sign_int" else ["zero", "shift_pos", "neg"]
        cur = st.lean[var]
        sp, sp2 = " " * indent, " " * (indent + 2)
        disjuncts = {
            "pos": f"((0 : ℤ) ≤ {cur})",
            "neg": f"({cur} < (0 : ℤ))",
            "zero": f"({cur} = {_num(0)})",
            "shift_pos": f"((0 : ℤ) < {cur})",
        }
        hg = self.fresh("g")
        header = [f"{sp}have {hg} : {' ∨ '.join(disjuncts[p] for p in patterns)} := by omega",
                  f"{sp}rcases {hg} with {'|'.join('h' for _ in patterns)}"]
        if [c.get("pattern") if isinstance(c, dict) else None for c in cases] != patterns:
            raise Rejected(f"{split} 必须恰含 {patterns} 两支" if len(patterns) == 2
                           else f"{split} 必须恰含 {patterns} 三支")
        witnesses = {
            "pos": cur,
            "neg": f"((-{cur}) - {_num(1)})",
            "shift_pos": f"({cur} - {_num(1)})",
        }
        branches = []
        for case, pattern in zip(cases, patterns):
            self._fields(case, {"pattern", "new_var", "subst", "domains", "child"}, "分类分支")
            if case["pattern"] != pattern:
                raise Rejected("分类分支 pattern 与覆盖顺序不符")
            if pattern == "zero":
                if case["new_var"] is not None:
                    raise Rejected("零分支不得声明新变量")
                if case["domains"] != {}:
                    raise Rejected("零分支声明域必须为空")
                if _decode_subst(case["subst"]) != {}:
                    raise Rejected("零分支代入必须为零多项式")
                subst_ast = _expected_ast("zero", None)
                ns = self._branch_state(st, var, None, {}, subst_ast, None, None, None)
                branch = [f"{sp2}subst h"] + self.gen(case["child"], ns, indent + 2)
            else:
                new_var = self._new_var(case["new_var"], st)
                if case["domains"] != {new_var: "nnint"}:
                    raise Rejected("分类分支新变量域与规则重建不一致")
                expected = _expected_poly(pattern, new_var)
                if _decode_subst(case["subst"]) != expected:
                    raise Rejected("分类代入与模式不一致")
                lines, ns = self._obtain(
                    st, indent + 2, var, new_var,
                    _expected_ast(pattern, new_var), expected,
                    witnesses[pattern], "nnint", reverse_eq=(pattern == "pos"))
                branch = lines + self.gen(case["child"], ns, indent + 2)
            branches.append(branch)
        return header + self._bullets(branches, indent)

    def _residue(self, node, st: _State, indent: int) -> list:
        self._fields(node, {"rule", "modulus", "var", "residues", "cases"}, "residue_divide 节点")
        if st.op != "|":
            raise Rejected("residue_divide 只用于整除目标")
        modulus = _cert_int(node["modulus"], "模数")
        if modulus <= 0:
            raise Rejected("模数必须为正整数")
        if modulus != st.modulus:
            raise Rejected("剩余类模数与原题除数不符")
        var = self._existing_var(node["var"], st, "residue_divide 变量")
        declared = node["residues"]
        if (not isinstance(declared, list) or len(declared) != modulus
                or any(type(r) is not int for r in declared)
                or set(declared) != set(range(modulus))):
            raise Rejected("剩余类声明不完整或重复")
        cases = node["cases"]
        if not isinstance(cases, list) or len(cases) != modulus:
            raise Rejected("剩余分类支数与模数不符")
        prepared = []
        for case in cases:
            if not isinstance(case, dict):
                raise Rejected("剩余分类分支必须是对象")
            self._fields(case, {"residue", "new_var", "subst", "child"}, "剩余分支")
            residue = _cert_int(case["residue"], "剩余")
            new_var = self._new_var(case["new_var"], st)
            expected = _expected_poly("mod", new_var, residue, modulus)
            if _decode_subst(case["subst"]) != expected:
                raise Rejected("同余代入与模式不一致")
            child = case["child"]
            if not isinstance(child, dict) or not isinstance(child.get("rule"), str):
                raise Rejected("剩余分支子节点必须是含字符串 rule 的对象")
            if child["rule"] != "identity":
                raise Unsupported("residue_divide 子节点仅支持 identity")
            self._fields(child, {"rule"}, "identity 子节点")
            substituted = _substitute(st.poly, var, expected)
            quotient = {}
            for mono, coeff in substituted.items():
                if coeff % modulus:
                    raise Rejected(f"代入后系数 {coeff} 不被 {modulus} 整除")
                quotient[mono] = coeff // modulus
            prepared.append((residue, new_var, expected, quotient))
        if sorted(r for r, *_ in prepared) != list(range(modulus)):
            raise Rejected("剩余分类实际代换不完整或重复")
        sp, sp2 = " " * indent, " " * (indent + 2)
        cur = st.lean[var]
        mod_text = _num(modulus)
        disjunction = " ∨ ".join(f"({cur} % {mod_text} = {_num(r)})" for r, *_ in prepared)
        hr, hnn, hlt = self.fresh("g"), self.fresh("g"), self.fresh("g")
        header = [
            f"{sp}have {hr} : {disjunction} := by",
            f"{sp2}have {hnn} := Int.emod_nonneg {cur} (show ({mod_text} ≠ 0) by norm_num)",
            f"{sp2}have {hlt} := Int.emod_lt_of_pos {cur} (show ((0 : ℤ) < {mod_text}) by norm_num)",
            f"{sp2}omega",
            f"{sp}rcases {hr} with {'|'.join('h' for _ in prepared)}",
        ]
        branches = []
        for residue, new_var, expected, quotient in prepared:
            lines, ns = self._obtain(
                st, indent + 2, var, new_var,
                _expected_ast("mod", new_var, residue, modulus), expected,
                f"({cur} / {mod_text})", "int", modulus=modulus)
            lines.append(f"{sp2}use {_render_poly(quotient, ns.lean)}")
            lines.append(f"{sp2}ring")
            branches.append(lines)
        return header + self._bullets(branches, indent)


def emit_integer(goal, certificate, name, *, domain, given) -> str:
    """由原题与 JSON 证书生成完整 Lean 源码（定理 + #check + #print axioms）。"""
    if not isinstance(domain, str) or domain not in _DOMAINS or given not in ("", [], ()):
        raise Unsupported("仅支持无前提 integer/natural/positive 命题")
    try:
        return _emit(goal, certificate, name, domain)
    except RecursionError as exc:
        raise Unsupported("目标嵌套过深") from exc


def _emit(goal, certificate, name, domain) -> str:
    _check_name(name)
    if not isinstance(goal, str) or not goal.strip() or len(goal) > _MAX_GOAL_LEN:
        raise Unsupported("目标必须是非空字符串")
    if not isinstance(certificate, dict) or set(certificate) != {"goal", "given", "domain", "proof"}:
        raise Rejected("证书外层字段必须恰为 goal、given、domain、proof")
    if not isinstance(certificate["goal"], str) or certificate["goal"] != goal:
        raise Rejected("证书 goal 与目标不一致")
    if not isinstance(certificate["given"], list) or certificate["given"]:
        raise Rejected("证书添加了原题没有的前提")
    if not isinstance(certificate["domain"], str) or certificate["domain"] != domain:
        raise Rejected(f"证书变量域与原题不符：{certificate['domain']!r}")

    op, lhs, rhs = _parse_goal(goal)
    variables: list = []
    _variables(lhs, variables)
    _variables(rhs, variables)
    initial = _DOMAINS[domain]
    lean = {v: f"x_{v}" for v in variables}
    nn = {}
    for var in variables:
        if initial == "nnint":
            nn[var] = f"hnn_{var}"
        elif initial == "posint":
            nn[var] = f"(le_of_lt hpos_{var})"
        else:
            nn[var] = None
    lhs_poly, rhs_poly = _ast_poly(lhs), _ast_poly(rhs)
    poly = rhs_poly if op == "|" else _add(lhs_poly, rhs_poly, -1)
    st = _State(op, lhs[1] if op == "|" else None, lhs, rhs, poly,
                {v: initial for v in variables}, lean, nn)

    left, right = _render(lhs, lean), _render(rhs, lean)
    proof = certificate["proof"]
    if isinstance(proof, dict) and proof.get("rule") == "sos":
        body = _sos_body(proof, op, left, right, variables, "ℤ")
    else:
        body = _Builder().gen(proof, st, 2)

    binders = []
    for var in variables:
        binders.append(f"(x_{var} : ℤ)")
        if domain == "natural":
            binders.append(f"(hnn_{var} : (0 : ℤ) ≤ x_{var})")
        elif domain == "positive":
            binders.append(f"(hpos_{var} : (0 : ℤ) < x_{var})")
    binder_text = (" " + " ".join(binders)) if binders else ""
    if op == "|":
        stmt = f"{left} ∣ {right}"
    elif op == "=":
        stmt = f"{left} = {right}"
    else:
        stmt = f"{left} ≥ {right}"
    lines = [
        "import Mathlib.Data.Real.Basic",
        "import Mathlib.Tactic.Ring",
        "",
        f"theorem {name}{binder_text} : {stmt} := by",
        *body,
        "",
        f"#check {name}",
        f"#print axioms {name}",
        "",
    ]
    return "\n".join(lines)
