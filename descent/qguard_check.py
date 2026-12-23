"""有条件提升的独立核验器（独立于搜索端，不导入任何搜索模块）。

解析复用既有语法层与上一轮检查器的 _parse_problem / 多项式界限工具，
多项式运算复用 descent.statement 的精确有理稀疏字典。本模块不导入
任何搜索模块。

证书只主张：

    若已知原域中一个旧解 (n, w) 满足旧等式组且满足附加仿射条件
    G(n, w) = 0，则 (K*n+r, F'(n, w)) 是新参数下同一方程组在原域中
    的一个解，其中 0<r<K，F' 相对某个已核验基变换按一个稀疏支撑
    向量逐分量平移（每分量非零小整数，绝对值上限 3，见
    _MAX_ABS_DELTA；旧版每分量 -1、0 或 1 的单分量/多分量证书仍
    兼容，其平移是新允许集的子集）。

逐方程恒等式必须形如
    E_j(K*n+r, F') = sum_t M_{j,t} E_t(n, w) + C_j * G(n, w)，
且乘子矩阵须与嵌入的基证书完全一致。G 必须是非零仿射、已规范化、
涉及至少一个旧见证、且不与任何单条旧等式成比例。正性证明允许在
旧等式组合与条件倍式之下改写；natural 域中某见证在每条等式每个
单项式均为偶次时，该分量可无损取绝对值，检查端独立核对这些条件，
正数域与奇次见证一律拒绝绝对值标记。

证书还必须给出一个非空的具体旧解例子：它须在原域内、满足全部旧
等式与 G=0、且其给定前提可逐项求值验证（量词等不可求值前提使该
例子不可验证，整张证书被拒绝）。检查端不主张条件可保持、不主张
覆盖任何一类参数、不传播未由例子验证的外部前提；失败统一返回
unknown，也不作整题结论。
"""
from __future__ import annotations

from fractions import Fraction
from math import gcd

from descent.qformula import (And, Atom, FalseF, Imp, Not, Or, compile_context,
                              parse_given, poly_to_json)
from descent.qlift_check import (_cert_poly, _is_int, _norm_problem,
                                 _parse_problem)
from descent.qlift_check import verify as _verify_base
from descent.statement import ONE, add, evaluate, mono, mul, power, scale


# 平移分量绝对值上限：基变换 F 系数绝对值上限 2（本模块按 2 校验），
# 故有条件 F 的系数绝对值上限取 2+3=5；超出任一上限一律拒绝。
_MAX_ABS_DELTA = 3
_MAX_GUARDED_F_COEFF = 5


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _normalize_affine(poly, order):
    """整数仿射多项式的规范化：除以系数 gcd，按变量序首项为正定向。

    返回 (规范化多项式, 倍数) 满足 poly == 倍数 * 规范化多项式；
    非整系数、零多项式或含序外单项式时返回 (None, 0)。
    """
    if not poly or any(v.denominator != 1 for v in poly.values()):
        return None, 0
    if any(len(m) > 1 for m in poly):
        return None, 0
    g = 0
    for v in poly.values():
        g = gcd(g, abs(int(v)))
    first = next((m for m in order if poly.get(m)), None)
    if first is None or g == 0:
        return None, 0
    sign = 1 if poly[first] > 0 else -1
    out = {m: Fraction(int(v) // g * sign) for m, v in poly.items() if v}
    return out, g * sign


def _eval_ground(f, env):
    """在具体整数赋值下求值量词无关公式；不可求值时抛 _Bad。"""
    if isinstance(f, Atom):
        for mono_str in f.p:
            for ch in mono_str:
                _req(ch in env, "给定前提不可验证：赋值缺少变量")
        val = evaluate(f.p, env)
        if f.op == "|":
            _req(type(f.modulus) is int and f.modulus > 0
                 and val.denominator == 1, "给定前提不可验证：整除值非整数")
            return int(val) % f.modulus == 0
        return {"=": val == 0, "!=": val != 0,
                ">=": val >= 0, ">": val > 0}[f.op]
    if isinstance(f, And):
        return _eval_ground(f.left, env) and _eval_ground(f.right, env)
    if isinstance(f, Or):
        return _eval_ground(f.left, env) or _eval_ground(f.right, env)
    if isinstance(f, Not):
        return not _eval_ground(f.sub, env)
    if isinstance(f, Imp):
        return (not _eval_ground(f.left, env)) or _eval_ground(f.right, env)
    if isinstance(f, FalseF):
        return False
    raise _Bad("给定前提不可验证：含不可求值结构")


def _given_formulas(spec):
    _, encoded_given, _ = compile_context(spec["goal"], list(spec["given"]))
    return parse_given(encoded_given)


def _substituted(eq, param_int, witnesses_int, k, r, f_polys):
    param_sub = scale(mono(param_int), Fraction(k))
    if r:
        param_sub = add(param_sub, scale(ONE, Fraction(r)))
    out = {}
    for mono_str, coeff in eq.items():
        term = scale(ONE, coeff)
        e_param = mono_str.count(param_int)
        if e_param:
            term = mul(term, power(param_sub, e_param))
        for idx, w_int in enumerate(witnesses_int):
            e = mono_str.count(w_int)
            if e:
                term = mul(term, power(f_polys[idx], e))
        out = add(out, term)
    return out


def _perturbation_support(pert, nw):
    """严格解析扰动描述，返回 {分量下标: 非零平移}。

    接受单分量旧式 {"index", "delta"} 与多分量式
    {"support": [[index, delta], ...]}；下标须严格递增，每项须为
    长度 2 的列表，整数须过类型严格判定（bool 不算整数），平移
    须为非零整数且绝对值不超过 _MAX_ABS_DELTA（0 只表示不在支撑
    中，不得显式出现；上限外平移即使与 F 一致也拒绝）。
    """
    def _delta_ok(delta):
        return _is_int(delta) and 1 <= abs(delta) <= _MAX_ABS_DELTA

    _req(isinstance(pert, dict), "扰动描述不合法")
    if set(pert) == {"index", "delta"}:
        _req(_is_int(pert["index"]) and _delta_ok(pert["delta"])
             and 0 <= pert["index"] < nw,
             "扰动描述不合法")
        return {pert["index"]: pert["delta"]}
    _req(set(pert) == {"support"}, "扰动描述不合法")
    support = pert["support"]
    _req(isinstance(support, list) and 1 <= len(support) <= nw,
         "扰动支撑不合法")
    out, prev = {}, -1
    for item in support:
        _req(isinstance(item, list) and len(item) == 2
             and _is_int(item[0]) and _is_int(item[1]),
             "扰动支撑项不合法")
        idx, delta = item
        _req(prev < idx < nw and _delta_ok(delta), "扰动支撑项不合法")
        out[idx] = delta
        prev = idx
    return out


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
    order = [param_int] + list(witnesses_int) + [""]

    _req(isinstance(cert, dict)
         and set(cert) == {"kind", "problem", "param", "witnesses", "k", "r",
                           "base", "perturbation", "F", "multipliers",
                           "condition", "positivity", "example",
                           "external_premises_not_propagated", "conclusion"},
         "证书字段不合法")
    _req(cert["kind"] == "guarded_lift"
         and cert["conclusion"] == "guarded_lift",
         "证书类型不是 guarded_lift")
    _req(_norm_problem(cert["problem"]) == spec,
         "证书与指定的目标/前提/域不一致")
    _req(cert["param"] == param and cert["witnesses"] == witnesses,
         "证书参数或见证变量与目标式不一致")
    _req(cert["external_premises_not_propagated"] == spec["given"],
         "未传播前提清单与指定前提不一致")
    k, r = cert["k"], cert["r"]
    _req(_is_int(k) and _is_int(r) and 2 <= k <= 10 ** 6 and 0 < r < k,
         "倍率 k 或新余数 r 不合法")

    support_map = _perturbation_support(cert["perturbation"], nw)

    base = cert["base"]
    base_res = _verify_base(spec, base)
    _req(base_res.get("status") == "verified",
         "嵌入的基证书重验失败: %s" % base_res.get("reason", ""))
    _req(base["k"] == k and base["r"] == 0, "基证书的 k/r 与有条件证书不一致")
    _req(isinstance(base["F"], list) and len(base["F"]) == nw, "基证书 F 不合法")
    base_f = [_cert_poly(f, allowed, max_terms=2, max_degree=2, max_coeff=2)
              for f in base["F"]]
    _req(all(base_f), "基证书 F 不得为零多项式")

    _req(isinstance(cert["F"], list) and len(cert["F"]) == nw, "F 条数不合法")
    f_polys = [_cert_poly(f, allowed, max_terms=3, max_degree=2,
                          max_coeff=_MAX_GUARDED_F_COEFF)
               for f in cert["F"]]
    _req(all(f_polys), "F 不得为零多项式")
    for i in range(nw):
        delta_i = support_map.get(i, 0)
        expect = add(base_f[i], scale(ONE, Fraction(delta_i))) \
            if delta_i else base_f[i]
        _req(f_polys[i] == expect, "F 与基证书及扰动描述不一致")

    def _mult_matrix(data):
        _req(isinstance(data, list) and len(data) == ne, "乘子条数不合法")
        rows = []
        for row in data:
            _req(isinstance(row, list) and len(row) == ne, "乘子行数不合法")
            rows.append([_cert_poly(m, allowed, max_terms=128, max_degree=12,
                                    max_coeff=10 ** 12) for m in row])
        return rows

    multipliers = _mult_matrix(cert["multipliers"])
    _req(multipliers == _mult_matrix(base["multipliers"]),
         "乘子矩阵须与基证书完全一致（用原乘子消旧等式）")

    cond = cert["condition"]
    _req(isinstance(cond, dict) and set(cond) == {"poly", "multipliers"},
         "条件字段不合法")
    g_poly = _cert_poly(cond["poly"], allowed, max_terms=nw + 2, max_degree=1,
                        max_coeff=10 ** 12)
    _req(g_poly, "条件不得为零多项式")
    normalized, _scale_factor = _normalize_affine(g_poly, order)
    _req(normalized == g_poly, "条件未规范化（须为本元仿射既约式）")
    _req(any(m in witnesses_int for m in g_poly),
         "条件须涉及至少一个旧见证")
    for eq in eq_polys:
        if eq and all(len(m) <= 1 for m in eq):
            eq_norm, _ = _normalize_affine(eq, order)
            _req(eq_norm != g_poly, "条件不得与单条旧等式成比例（目标重述）")
    _req(isinstance(cond["multipliers"], list)
         and len(cond["multipliers"]) == ne, "条件倍式条数不合法")
    cond_mults = [_cert_poly(m, allowed, max_terms=32, max_degree=6,
                             max_coeff=10 ** 12)
                  for m in cond["multipliers"]]
    _req(any(cond_mults), "条件倍式全零：条件与等式无关")

    for j, eq in enumerate(eq_polys):
        substituted = _substituted(eq, param_int, witnesses_int, k, r, f_polys)
        rhs = {}
        for t in range(ne):
            if multipliers[j][t]:
                rhs = add(rhs, mul(multipliers[j][t], eq_polys[t]))
        if cond_mults[j]:
            rhs = add(rhs, mul(cond_mults[j], g_poly))
        _req(substituted == rhs,
             "恒等式差不等于旧等式组合加条件倍式")

    _req(isinstance(cert["positivity"], list) and len(cert["positivity"]) == nw,
         "正性证明条数不合法")
    offset = 0 if spec["domain"] == "natural" else 1
    variables_int = [param_int] + witnesses_int
    for i in range(nw):
        entry = cert["positivity"][i]
        _req(isinstance(entry, dict)
             and set(entry) == {"poly", "multipliers", "condition_multiplier",
                                "abs_value"},
             "正性证明字段不合法")
        _req(type(entry["abs_value"]) is bool, "abs_value 必须是布尔标记")
        _req(isinstance(entry["multipliers"], list)
             and len(entry["multipliers"]) == ne, "正性乘子条数不合法")
        gp_poly = _cert_poly(entry["poly"], allowed, max_terms=128,
                             max_degree=12, max_coeff=10 ** 12)
        qs = [_cert_poly(m, allowed, max_terms=128, max_degree=12,
                         max_coeff=10 ** 12) for m in entry["multipliers"]]
        cm = _cert_poly(entry["condition_multiplier"], allowed, max_terms=32,
                        max_degree=6, max_coeff=10 ** 12)
        if entry["abs_value"]:
            _req(spec["domain"] == "natural", "abs 标记仅适用于 natural 域")
            w_int = witnesses_int[i]
            for eq in eq_polys:
                for mono_str in eq:
                    _req(mono_str.count(w_int) % 2 == 0,
                         "abs 标记的见证在等式中出现奇次，不可无损取绝对值")
            _req(gp_poly == f_polys[i] and all(not q for q in qs) and not cm,
                 "abs 条目须以 F 分量本身给出且乘子全零")
            continue
        combo = {}
        for t in range(ne):
            if qs[t]:
                combo = add(combo, mul(qs[t], eq_polys[t]))
        if cm:
            combo = add(combo, mul(cm, g_poly))
        _req(add(f_polys[i], gp_poly, -1) == combo,
             "正性改写须等于旧等式组合加条件倍式")
        shifted = {}
        for mono_str, coeff in gp_poly.items():
            term = scale(ONE, coeff)
            for v in variables_int:
                e = mono_str.count(v)
                if e:
                    base_v = add(mono(v), ONE) if offset else mono(v)
                    term = mul(term, power(base_v, e))
            shifted = add(shifted, term)
        _req(all(v >= 0 for v in shifted.values()),
             "平移后系数出现负数，不能证明新见证在原域内")
        if spec["domain"] == "positive":
            _req(shifted.get("", Fraction(0)) > 0,
                 "平移后常数项不为正，不能证明新见证为正")

    example = cert["example"]
    names = [param] + list(witnesses)
    _req(isinstance(example, dict) and set(example) == set(names),
         "例子键须恰为参数与见证")
    lo = 0 if spec["domain"] == "natural" else 1
    for name in names:
        _req(_is_int(example[name]) and abs(example[name]) <= 10 ** 6
             and example[name] >= lo, "例子取值不合法或不在原域内")
    env = {param_int: example[param]}
    for w_name, w_int in zip(witnesses, witnesses_int):
        env[w_int] = example[w_name]
    for eq in eq_polys:
        _req(evaluate(eq, env) == 0, "例子不满足旧等式")
    _req(evaluate(g_poly, env) == 0, "例子不满足附加条件")
    for f in _given_formulas(spec):
        _req(_eval_ground(f, env), "例子不满足给定前提（或前提不可验证）")

    new_param = k * example[param] + r
    env_new = {param_int: new_param}
    for i, w_int in enumerate(witnesses_int):
        val = evaluate(f_polys[i], env)
        _req(val.denominator == 1, "例子新见证值非整数")
        iv = int(val)
        if cert["positivity"][i]["abs_value"]:
            iv = abs(iv)
        _req(iv >= lo and new_param >= lo, "例子新解不在原域内")
        env_new[w_int] = iv
    for eq in eq_polys:
        _req(evaluate(eq, env_new) == 0, "例子构造出的新解不满足方程")

    return {"status": "verified", "conclusion": "guarded_lift",
            "param": param, "witnesses": list(witnesses), "k": k, "r": r,
            "condition": poly_to_json(g_poly),
            "statement": "仅当旧解在原域内满足附加条件 G=0 时，构造给出新参数下的解",
            "condition_preservation_claimed": False,
            "covers_all_parameters": False,
            "abs_components": [witnesses[i] for i in range(nw)
                               if cert["positivity"][i]["abs_value"]],
            "external_premises_not_propagated": list(spec["given"])}


def verify(problem, certificate):
    """成功返回 verified 的 guarded_lift 结论；任何不符/篡改返回 unknown。"""
    try:
        return _verify_inner(problem, certificate)
    except Exception as exc:
        return {"status": "unknown", "reason": str(exc)[:300] or exc.__class__.__name__}
