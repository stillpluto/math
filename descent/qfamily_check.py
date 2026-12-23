"""条件多项式子族的独立核验器（部分分类诊断，不冒充整题证明）。

证书只主张：对证书列出的每一条族
``n=P(t), w_i=W_i(t) (t>=0)``（差分基给出），原方程体在域内恒成立，
且原给定中的每条限制在该族上恒成立。未列出的参数不作任何主张。

轨道与域由 ``descent.qinvariant.verify_family`` 直接证明（等式恒等、
不等式/域的差分轨道证明）；本模块另验给定：无量词原子与排除分界的
严格性用非负二项式基系数充分条件（``sum_j d_j*C(t,j), d_j>=0`` 在
``t>=0`` 整数点逐项非负；严格 ``>``/``<`` 经整数值性化为 ``>=1``/
``<=-1``）。排除型给定 ``forall z: u(z)!=n``（u 只依赖 z、n 以一次项出现）用
相邻分界 ``z=B(t)`` 两侧覆盖：先证 u 在域上的单调差分符号
（移位后二项式系数非负），再证 ``u(B(t))`` 与 ``u(B(t)+1)`` 在 t 中
严格异侧夹住 ``P(t)``；单调链给出两类中 u(z) 分别被端点值界住，
故均不等于 P(t)。不以有限抽样代替证明。
"""
from __future__ import annotations

from fractions import Fraction
from string import ascii_letters

from descent.qformula import (And, Atom, Exists, ForAll, check_domain,
                              compile_context, free_vars, parse_formula,
                              parse_given, poly_vars)
from descent.qinvariant import verify_family as _verify_family
from descent.statement import ONE, add, evaluate, mono, replace, scale

_MAX_DIFF_LEN = 7
_MAX_BITS = 128
_MAX_FAMILIES = 16
_MAX_WITNESSES = 8
_MAX_ATOMS = 48
_DOMAINS = ("natural", "positive")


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


def _norm_problem(problem):
    _req(isinstance(problem, dict) and set(problem) == {"goal", "given", "domain"},
         "问题规格字段不合法")
    _req(problem.get("domain") in _DOMAINS, "仅支持 natural/positive 域")
    _req(isinstance(problem.get("goal"), str) and 0 < len(problem["goal"]) <= 2048,
         "goal 不合法")
    return {"goal": problem["goal"], "given": _norm_given(problem["given"]),
            "domain": problem["domain"]}


def _flatten_and(f):
    if isinstance(f, And):
        return _flatten_and(f.left) + _flatten_and(f.right)
    return [f]


def _int_poly(p):
    out = {}
    for mon, coeff in p.items():
        _req(not isinstance(coeff, bool) and isinstance(coeff, (int, Fraction)),
             "多项式系数类型不合法")
        v = Fraction(coeff)
        _req(v.denominator == 1, "多项式必须为整系数")
        if v:
            out[mon] = v
    return out


def _parse_problem(spec):
    encoded_goal, encoded_given, mapping = compile_context(
        spec["goal"], list(spec["given"]))
    goal_f = parse_formula(encoded_goal)
    given_fs = parse_given(encoded_given)
    check_domain(spec["domain"], goal_f, *given_fs)

    explicit_forall = isinstance(goal_f, ForAll)
    if explicit_forall:
        param_int = goal_f.var
        node = goal_f.body
    else:
        free = free_vars(goal_f)
        _req(len(free) == 1, "目标式必须恰有一个自由参数")
        param_int = free[0]
        node = goal_f
    witnesses_int = []
    while isinstance(node, Exists):
        witnesses_int.append(node.var)
        node = node.body
    _req(1 <= len(witnesses_int) <= _MAX_WITNESSES
         and len(set(witnesses_int)) == len(witnesses_int)
         and param_int not in witnesses_int,
         "需要互异的连续 Exists 见证链且参数不得与之冲突")
    atoms = []
    for f in _flatten_and(node):
        _req(isinstance(f, Atom) and type(f.modulus) is int and f.modulus == 0
             and f.op in ("=", ">=", ">"), "方程体必须是 =,>=,> 原子合取")
        p = _int_poly(f.p)
        _req(set(poly_vars(p)) <= {param_int} | set(witnesses_int),
             "方程体含作用域外自由变量")
        atoms.append((p, f.op))
    _req(1 <= len(atoms) <= _MAX_ATOMS, "方程体原子个数不合法")
    body_free = set(free_vars(node))
    _req(param_int in body_free and set(witnesses_int) <= body_free,
         "参数与每个见证都必须出现在方程体中")

    qf_atoms, exclusions = [], []
    for gf in given_fs:
        # 目标已显式 ForAll 绑定参数时，给定中再出现同名自由参数有
        # 绑定歧义（意指被绑定参数，还是另一个同名外部参数？）：
        # 连同以该参数为自由变量的排除给定一并拒绝；隐式自由参数
        # 目标的给定约束参数本身不在此列。
        _req(not (explicit_forall and param_int in free_vars(gf)),
             "显式 ForAll 目标与给定同名自由参数存在绑定歧义，拒绝")
        _req(set(free_vars(gf)) <= {param_int}, "给定含参数之外的自由变量")
        for part in _flatten_and(gf):
            if isinstance(part, Atom):
                _req(type(part.modulus) is int and part.modulus == 0
                     and part.op in ("=", ">=", ">", "!="),
                     "无量词给定原子不支持该关系")
                p = _int_poly(part.p)
                _req(set(poly_vars(p)) <= {param_int},
                     "无量词给定只能约束参数本身")
                qf_atoms.append((p, part.op))
            elif isinstance(part, ForAll):
                z = part.var
                _req(z != param_int, "排除量词不得重新绑定参数")
                for sub in _flatten_and(part.body):
                    _req(isinstance(sub, Atom) and sub.op == "!="
                         and type(sub.modulus) is int and sub.modulus == 0,
                         "全称给定只支持 != 原子合取")
                    p = _int_poly(sub.p)
                    _req(p.get(param_int) in (Fraction(1), Fraction(-1))
                         and param_int not in poly_vars({k: v for k, v in p.items()
                                                          if k != param_int}),
                         "排除原子中参数必须以一次项单独出现")
                    rest = {k: v for k, v in p.items() if k != param_int}
                    _req(set(poly_vars(rest)) <= {z},
                         "排除原子中其余项只能依赖被排除变量")
                    u = rest if p[param_int] == -1 else scale(rest, -1)
                    exclusions.append({"z": z, "u": u})
            else:
                raise _Bad("不支持该给定形式")

    inverse = {internal: original for original, internal in mapping.items()}
    _req(param_int in inverse and all(w in inverse for w in witnesses_int),
         "变量映射不完整")
    wrapped = node
    for w in reversed(witnesses_int):
        wrapped = Exists(w, wrapped)
    wrapped = ForAll(param_int, wrapped)
    avoid = {param_int} | set(witnesses_int)
    for p, _op in atoms + qf_atoms:
        avoid.update(poly_vars(p))
    for ex in exclusions:
        avoid.update(poly_vars(ex["u"]))
        avoid.add(ex["z"])
    fresh = [c for c in ascii_letters if c not in avoid]
    _req(len(fresh) >= 2, "没有可用的新鲜变量")
    return {"param": inverse[param_int], "param_int": param_int,
            "witnesses": [inverse[w] for w in witnesses_int],
            "witnesses_int": witnesses_int, "atoms": atoms,
            "qf_atoms": qf_atoms, "exclusions": exclusions,
            "wrapped_goal": wrapped, "t_var": fresh[0], "s_var": fresh[1]}


def _check_diff(x, what):
    _req(isinstance(x, list) and 1 <= len(x) <= _MAX_DIFF_LEN,
         "%s 必须是 1..%d 项差分列表" % (what, _MAX_DIFF_LEN))
    _req(all(type(v) is int and abs(v).bit_length() <= _MAX_BITS for v in x),
         "%s 必须是真整数（拒绝 bool）且 abs 位宽<=128" % what)
    _req(len(x) == 1 or x[-1] != 0, "%s 末尾零项未删，不规范" % what)
    return list(x)


def _binom_poly(var, j):
    out = dict(ONE)
    for i in range(j):
        # 逐项乘 (var-i)
        nxt = {}
        for mon, c in out.items():
            nxt["".join(sorted(mon + var))] = nxt.get("".join(sorted(mon + var)), Fraction(0)) + c
            nxt[mon] = nxt.get(mon, Fraction(0)) - i * c
        out = {k: v for k, v in nxt.items() if v}
    return scale(out, Fraction(1, _fact(j)))


def _fact(j):
    r = 1
    for i in range(2, j + 1):
        r *= i
    return r


def _diff_poly(coeffs, var):
    out = {}
    for j, c in enumerate(coeffs):
        if c:
            out = add(out, _binom_poly(var, j), Fraction(c))
    return out


def _binom_coeffs(poly, var):
    _req(all(set(mon) <= {var} for mon in poly), "多项式不只含目标变量")
    deg = max((len(mon) for mon in poly), default=-1)
    vals = [evaluate(poly, {var: Fraction(i)}) for i in range(deg + 1)]
    coeffs = []
    cur = vals
    while cur:
        coeffs.append(cur[0])
        cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
    return coeffs or [Fraction(0)]


def _nonneg_binom(poly, var):
    return all(v >= 0 for v in _binom_coeffs(poly, var))


def _subst_diff(p, mapping):
    out = dict(p)
    for var, term in mapping.items():
        if var in "".join(out):
            out = replace(out, var, term)
    return out


def _mono_direction(u, z, l, s_var):
    shifted0 = replace(u, z, add(mono(s_var), ONE, l)) if l else replace(u, z, mono(s_var))
    shifted1 = replace(u, z, add(mono(s_var), ONE, l + 1))
    delta = add(shifted1, shifted0, -1)
    if _nonneg_binom(delta, s_var):
        return "up"
    if _nonneg_binom(scale(delta, -1), s_var):
        return "down"
    return None


def _straddle_ok(ex, direction, index, bdiff, l, t_var):
    """分界两侧严格夹逼在一切 t>=0 成立（按单调方向取异号两式）。"""
    if direction not in ("up", "down"):
        return False
    p_poly = _diff_poly(index, t_var)
    b_poly = _diff_poly(bdiff, t_var)
    if not _nonneg_binom(add(b_poly, ONE, -l), t_var):
        return False
    u_b = replace(ex["u"], ex["z"], b_poly)
    u_b1 = replace(ex["u"], ex["z"], add(b_poly, ONE))
    if direction == "up":
        return (_nonneg_binom(add(add(p_poly, u_b, -1), ONE, -1), t_var)
                and _nonneg_binom(add(add(u_b1, p_poly, -1), ONE, -1), t_var))
    return (_nonneg_binom(add(add(u_b, p_poly, -1), ONE, -1), t_var)
            and _nonneg_binom(add(add(p_poly, u_b1, -1), ONE, -1), t_var))


def _qf_ok(parsed, index, l):
    """无量词给定原子在 n=P(t) 上对一切 t>=0 成立（精确符号证明）。"""
    t_var = parsed["t_var"]
    p_poly = _diff_poly(index, t_var)
    for p, op in parsed["qf_atoms"]:
        q = _subst_diff(p, {parsed["param_int"]: p_poly})
        if op == "=":
            if q:
                return False
        elif op == ">=":
            if not _nonneg_binom(q, t_var):
                return False
        elif op == ">":
            if not _nonneg_binom(add(q, ONE, -1), t_var):
                return False
        elif not (_nonneg_binom(add(q, ONE, -1), t_var)
                  or _nonneg_binom(add(scale(q, -1), ONE, -1), t_var)):
            return False
    return True


def _verify_inner(problem, cert):
    spec = _norm_problem(problem)
    parsed = _parse_problem(spec)
    witnesses_int = parsed["witnesses_int"]
    l = 1 if spec["domain"] == "positive" else 0

    _req(isinstance(cert, dict)
         and set(cert) == {"kind", "problem", "param", "witnesses",
                           "families", "conclusion"}, "证书字段不合法")
    _req(cert["kind"] == "conditional_family"
         and cert["conclusion"] == "conditional_family", "证书类型不符")
    _req(_norm_problem(cert["problem"]) == spec, "证书与指定问题不一致")
    _req(cert["param"] == parsed["param"]
         and cert["witnesses"] == parsed["witnesses"],
         "证书参数/见证绑定与目标式不一致")
    families = cert["families"]
    _req(isinstance(families, list) and 1 <= len(families) <= _MAX_FAMILIES,
         "families 必须为非空列表")

    t_var, s_var = parsed["t_var"], parsed["s_var"]

    for fam in families:
        _req(isinstance(fam, dict) and set(fam) == {"index", "rows", "guards"},
             "族字段不合法")
        index = _check_diff(fam["index"], "index")
        _req(len(index) >= 2, "index 必须非常数")
        _req(isinstance(fam["rows"], list) and len(fam["rows"]) == len(witnesses_int),
             "rows 条数不等于见证个数")
        rows = [_check_diff(r, "rows[i]") for r in fam["rows"]]
        guards = fam["guards"]
        _req(isinstance(guards, list) and len(guards) == len(parsed["exclusions"]),
             "guards 条数与排除给定条数不一致")
        boundaries = []
        for g in guards:
            _req(isinstance(g, dict) and set(g) == {"boundary"}, "guard 字段不合法")
            boundaries.append(_check_diff(g["boundary"], "boundary"))

        # 轨道、域、严格递增与原方程体由约定核验器直接证明（True 或 ValueError）。
        _req(_verify_family(parsed["wrapped_goal"], spec["domain"],
                            list(index), rows) is True,
             "qinvariant.verify_family 未通过")
        _req(_qf_ok(parsed, index, l), "无量词给定在族上证明失败")
        for ex, bdiff in zip(parsed["exclusions"], boundaries):
            direction = _mono_direction(ex["u"], ex["z"], l, s_var)
            _req(direction is not None, "u 在域上不是单调的")
            _req(_straddle_ok(ex, direction, index, bdiff, l, t_var),
                 "分界严格夹逼证明失败（方向=%s）" % direction)

    return {"status": "verified", "conclusion": "conditional_family",
            "param": parsed["param"], "witnesses": list(parsed["witnesses"]),
            "families_count": len(families),
            "guards_count": len(parsed["exclusions"]),
            "statement": "已列族满足原方程体、域与全部给定；未列参数不作主张"}


def verify(problem, certificate):
    """成功返回 verified 的 conditional_family 结论；ValueError 不符返回 unknown。

    合同外异常（编程错误等）不吞，向上暴露。
    """
    try:
        return _verify_inner(problem, certificate)
    except ValueError as exc:
        return {"status": "unknown",
                "reason": (str(exc)[:300] or exc.__class__.__name__)}


# 供提议端复用的纯解析与给定检查函数（同一实现，不重复证明逻辑）。
parse_problem = _parse_problem
norm_problem = _norm_problem
mono_direction = _mono_direction
straddle_ok = _straddle_ok
qf_ok = _qf_ok
