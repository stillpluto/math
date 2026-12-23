"""通用整数构造递推分支的独立核验器（独立于搜索端）。

解析复用项目既有语法层 descent.qformula
（compile_context + parse_formula + parse_given + check_domain + free_vars），
拒绝单参数连续 Exists 等式合之外的不支持形式（谓词、不等式、整除、
非整系数等式、重复绑定捕获等），不自建 tokenizer/parser。
多项式运算复用 descent.statement 的精确有理稀疏字典运算。
本模块不导入任何搜索模块。

证书只主张：

    若已知原域中一个解 (n, w)，则 (k*n+r, F(n, w)) 是新参数下
    同一方程组在原域中的一个解。

``abs_value`` 标记（仅 natural 域）：某见证变量在每条等式的每个单项式中
均以偶次出现时，方程只依赖该变量的平方，故该分量可无损改取绝对值；
检查端独立核对原域与该变量的全部幂次，绝不凭标记本身放行，
正数域与奇次变量一律拒绝该标记。不主张所有参数均有解，
也不传播原始参数的附加前提。失败统一返回 unknown。
"""
from __future__ import annotations

from fractions import Fraction

from descent.qformula import (And, Atom, Exists, check_domain, compile_context,
                              free_vars, parse_formula, parse_given, poly_from_json,
                              poly_vars)
from descent.statement import ONE, add, mono, mul, power, scale


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _norm_given(given):
    if isinstance(given, str):
        return [ln.strip() for ln in given.splitlines() if ln.strip()]
    _req(isinstance(given, (list, tuple)) and len(given) <= 16
         and all(isinstance(g, str) and len(g) <= 512 for g in given),
         "given 不合法")
    return list(given)


_DOMAINS = ("natural", "positive")


def _norm_problem(problem):
    _req(isinstance(problem, dict) and set(problem) == {"goal", "given", "domain"},
         "问题规格字段不合法")
    _req(problem.get("domain") in _DOMAINS, "仅支持 natural/positive 域")
    return {"goal": problem["goal"], "given": _norm_given(problem["given"]),
            "domain": problem["domain"]}


def _parse_problem(spec):
    """用既有语法层识别连续 Exists 见证链、单参数与等式合取。"""
    encoded_goal, encoded_given, mapping = compile_context(
        spec["goal"], list(spec["given"]))
    goal_f = parse_formula(encoded_goal)
    given_fs = parse_given(encoded_given)
    check_domain(spec["domain"], goal_f, *given_fs)

    witnesses_int = []
    node = goal_f
    while isinstance(node, Exists):
        witnesses_int.append(node.var)
        node = node.body
    _req(1 <= len(witnesses_int) <= 8
         and len(set(witnesses_int)) == len(witnesses_int),
         "需要连续 Exists 见证链且不得重复绑定")
    body = node

    atoms = []

    def flatten(f):
        if isinstance(f, And):
            flatten(f.left)
            flatten(f.right)
        else:
            atoms.append(f)

    flatten(body)
    _req(1 <= len(atoms) <= 16, "等式条数超出上限")
    eq_polys = []
    for f in atoms:
        _req(isinstance(f, Atom) and f.op == "=" and type(f.modulus) is int
             and f.modulus == 0, "仅支持多项式等式合取")
        _req(all(v.denominator == 1 for v in f.p.values()),
             "等式必须为整系数多项式")
        eq_polys.append(dict(f.p))

    free = free_vars(goal_f)
    _req(len(free) == 1, "目标式必须恰有一个自由参数")
    param_int = free[0]
    _req(param_int not in witnesses_int, "参数与见证变量捕获冲突")
    body_free = set(free_vars(body))
    _req(param_int in body_free and not (set(witnesses_int) - body_free),
         "参数与每个见证都必须出现在等式中")

    inverse = {internal: original for original, internal in mapping.items()}
    _req(param_int in inverse and all(w in inverse for w in witnesses_int),
         "变量映射不完整")
    return {
        "param": inverse[param_int],
        "param_int": param_int,
        "witnesses": [inverse[w] for w in witnesses_int],
        "witnesses_int": witnesses_int,
        "eq_polys": eq_polys,
        "inverse": inverse,
    }


def _cert_poly(data, allowed, *, max_terms, max_degree, max_coeff):
    poly = poly_from_json(data)  # 规范字符串系数；bool/非字符串在此拒绝
    _req(len(poly) <= max_terms, "多项式项数超限")
    _req(not (set(poly_vars(poly)) - allowed), "多项式含未声明变量")
    for mono_str, coeff in poly.items():
        _req(coeff.denominator == 1, "多项式系数必须为整数（拒绝分数）")
        _req(abs(coeff) <= max_coeff, "多项式系数超限")
        _req(len(mono_str) <= max_degree, "多项式单项式次数超限")
    return poly


def _is_int(value):
    return type(value) is int  # bool 不是 int（type 严格比较）


def _verify_inner(problem, cert):
    spec = _norm_problem(problem)
    parsed = _parse_problem(spec)
    param = parsed["param"]
    param_int = parsed["param_int"]
    witnesses = parsed["witnesses"]
    witnesses_int = parsed["witnesses_int"]
    eq_polys = parsed["eq_polys"]
    allowed = set(witnesses_int) | {param_int}
    nw, ne = len(witnesses), len(eq_polys)

    _req(isinstance(cert, dict)
         and set(cert) == {"kind", "problem", "param", "witnesses", "k", "r", "F",
                           "multipliers", "positivity",
                           "external_premises_not_propagated", "conclusion"},
         "证书字段不合法")
    _req(cert["kind"] == "conditional_lift" and cert["conclusion"] == "conditional_lift",
         "证书类型不是 conditional_lift")
    _req(_norm_problem(cert["problem"]) == spec, "证书与指定的目标/前提/域不一致")
    _req(cert["param"] == param and cert["witnesses"] == witnesses,
         "证书参数或见证变量与目标式不一致")
    _req(cert["external_premises_not_propagated"] == spec["given"],
         "未传播前提清单与指定前提不一致")
    k, r = cert["k"], cert["r"]
    _req(_is_int(k) and _is_int(r) and 2 <= k <= 10 ** 6 and 0 <= r < k,
         "倍率 k 或余数 r 不合法")

    _req(isinstance(cert["F"], list) and len(cert["F"]) == nw, "F 条数不合法")
    f_polys = [_cert_poly(f, allowed, max_terms=2, max_degree=2, max_coeff=2)
               for f in cert["F"]]
    _req(all(f_polys), "F 不得为零多项式")

    _req(isinstance(cert["multipliers"], list) and len(cert["multipliers"]) == ne,
         "乘子条数不合法")
    multipliers = []
    for row in cert["multipliers"]:
        _req(isinstance(row, list) and len(row) == ne, "乘子行数不合法")
        multipliers.append([_cert_poly(m, allowed, max_terms=128, max_degree=12,
                                       max_coeff=10 ** 12) for m in row])

    # 同步代入（按单项式展开、复用 statement 运算，避免逐变量替换的捕获）：
    # E_j(k*n+r, F) == sum_t M_{j,t} * E_t(n, w)
    param_sub = scale(mono(param_int), Fraction(k))
    if r:
        param_sub = add(param_sub, scale(ONE, Fraction(r)))
    for j, eq in enumerate(eq_polys):
        substituted = {}
        for mono_str, coeff in eq.items():
            term = scale(ONE, coeff)
            e_param = mono_str.count(param_int)
            if e_param:
                term = mul(term, power(param_sub, e_param))
            for idx, w_int in enumerate(witnesses_int):
                e = mono_str.count(w_int)
                if e:
                    term = mul(term, power(f_polys[idx], e))
            substituted = add(substituted, term)
        rhs = {}
        for t in range(ne):
            if multipliers[j][t]:
                rhs = add(rhs, mul(multipliers[j][t], eq_polys[t]))
        _req(substituted == rhs, "变换后等式不是旧等式的多项式倍式组合")

    # 正性/符号对称：逐分量核对。
    _req(isinstance(cert["positivity"], list) and len(cert["positivity"]) == nw,
         "正性证明条数不合法")
    offset = 0 if spec["domain"] == "natural" else 1
    variables_int = [param_int] + witnesses_int
    for i in range(nw):
        entry = cert["positivity"][i]
        _req(isinstance(entry, dict)
             and set(entry) == {"poly", "multipliers", "abs_value"},
             "正性证明字段不合法")
        _req(type(entry["abs_value"]) is bool, "abs_value 必须是布尔标记")
        _req(isinstance(entry["multipliers"], list)
             and len(entry["multipliers"]) == ne, "正性乘子条数不合法")
        g_poly = _cert_poly(entry["poly"], allowed, max_terms=128, max_degree=12,
                            max_coeff=10 ** 12)
        qs = [_cert_poly(m, allowed, max_terms=128, max_degree=12,
                         max_coeff=10 ** 12) for m in entry["multipliers"]]
        if entry["abs_value"]:
            # 独立核对：仅 natural 域，且该见证在每条等式每个单项式中均为偶次。
            _req(spec["domain"] == "natural", "abs 标记仅适用于 natural 域")
            w_int = witnesses_int[i]
            for eq in eq_polys:
                for mono_str in eq:
                    _req(mono_str.count(w_int) % 2 == 0,
                         "abs 标记的见证在等式中出现奇次，不可无损取绝对值")
            _req(g_poly == f_polys[i] and all(not q for q in qs),
                 "abs 条目的 poly 必须等于 F 分量且乘子必须全零")
            continue  # |F_i| 在 natural 域恒非负，无需平移正性证明
        diff = add(f_polys[i], g_poly, -1)
        combo = {}
        for t in range(ne):
            if qs[t]:
                combo = add(combo, mul(qs[t], eq_polys[t]))
        _req(diff == combo, "正性改写恒等式不成立")
        shifted = {}
        for mono_str, coeff in g_poly.items():
            term = scale(ONE, coeff)
            for v in variables_int:
                e = mono_str.count(v)
                if e:
                    base = add(mono(v), ONE) if offset else mono(v)
                    term = mul(term, power(base, e))
            shifted = add(shifted, term)
        _req(all(v >= 0 for v in shifted.values()),
             "平移后系数出现负数，不能证明新见证在原域内")
        if spec["domain"] == "positive":
            _req(shifted.get("", Fraction(0)) > 0,
                 "平移后常数项不为正，不能证明新见证为正")

    return {"status": "verified", "conclusion": "conditional_lift",
            "param": param, "witnesses": list(witnesses), "k": k, "r": r,
            "statement": "若已知原域中一个解，则构造出新参数下方程的解",
            "abs_components": [witnesses[i] for i in range(nw)
                               if cert["positivity"][i]["abs_value"]],
            "external_premises_not_propagated": list(spec["given"])}


def verify(problem, certificate):
    """成功返回 verified 的 conditional_lift 结论；任何不符/篡改返回 unknown。"""
    try:
        return _verify_inner(problem, certificate)
    except Exception as exc:  # 格式、类型、规模错误统一拒绝，不抛给调用方冒充结论
        return {"status": "unknown", "reason": str(exc)[:300] or exc.__class__.__name__}
