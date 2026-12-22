"""通用韦达跳跃（Vieta jumping）无穷递降的独立核验器。

只重算、不导入任何搜索模块。证书节点形如::

    {'rule': 'well_order', 'eq_source': 'gamma'|'goal',
     'eq_ref': int (仅 gamma 来源), 'eq_path': ['left'|'right', ...] (可选),
     'vars': [u, v], 'measure': 'sum', 'kept_refs': [int, ...],
     'branches': [{'larger': u, 'smaller': v, 'other_root': {...},
                   'd_var': 'd',
                   'rest_combination': {...} (可选),
                   'combination': {...} (可选),
                   'other_root_order': {...} (可选, product_order 节点)}, ... 共两分支]}

可选 other_root_order（仅 positive 域）证明另一根 L'>0：核验器先由 plain 判定
或 rest_combination 证明 Rest(S)>0，再把 Rest>0 作为该分支的已证事实，
与保留约束、方程 F=0、分支序 L>=S 一起构成 qorder 的 gamma 重放该节点；
Rest 未证时不得添加该原子。无此字段的旧证书走原 plain 路径，格式兼容。

证明结构（对归一化后的二元对称二次方程 F(u,v)=0，u^2+v^2 系数为 1）：
假设存在满足 eq 与全部 gamma 的正/非负整数解。取在保留约束
（kept_refs，其自由变量不含 u、v，故跳跃下保持）加 eq 加域下
u+v 最小的解（良序原理，非空自然数集有最小元）。两分支
u>=v、v>=u 覆盖全部序；跳大的变量：另一根 L' 由展开恒等式
F(L',S)=F(L,S) 且 L*L'=Rest(S)-F(L,S) 给出，故 (L',S) 仍满足 eq、
域与保留约束。由最小性 L'>=L，于是 L^2<=L*L'=Rest(S)。基例核验：
断言 eq+分支序+该最小性不等式+域+保留约束无解——无参数时由
核验器自身对差 d=L-S 的有限枚举决定（并证明界的正当性），有参数
时由显式非负组合恒等式复核。无关前提可不保留（只会扩大最小化集合，
论证对子集仍成立）；含跳跃变量的约束不得保留。
"""
from __future__ import annotations

from fractions import Fraction
from math import gcd, isqrt
from string import ascii_letters

from .statement import DOMAINS, add, checked, mono, mul, power, replace, scale
from .qformula import (Atom, And, FalseF, Not, atom, check_domain, free_vars,
                       poly_from_json, poly_to_json, poly_vars)

_MAX_TERMS = 32


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _num(raw):
    _req(isinstance(raw, str) and len(raw) <= 2048, '应为有理数字符串')
    try:
        v = Fraction(raw)
    except (ValueError, ZeroDivisionError):
        raise _Bad('应为有理数字符串') from None
    _req(str(v) == raw, '有理数应为既约分数形式')
    return v


def _poly_node(data, allowed, what='多项式'):
    p = poly_from_json(data)
    _req(set(poly_vars(p)) <= set(allowed), f'{what}含有作用域外的变量')
    return p


def _lb(domain):
    return 1 if domain == 'positive' else 0


# ---------------- 方程归一化与二元对称二次分解 ----------------

def normalize_int_poly(p):
    """有理多项式 -> 等价的整系数本原多项式（乘正的最小公倍分母、除内容、A 项定号在分解时处理）。"""
    if not p:
        return {}
    lcm = 1
    for v in p.values():
        lcm = lcm * v.denominator // gcd(lcm, v.denominator)
    out = {k: Fraction(int(v * lcm)) for k, v in p.items()}
    g = 0
    for v in out.values():
        g = gcd(g, abs(int(v)))
    if g > 1:
        out = {k: v / g for k, v in out.items()}
    return out


def _rest_of_mono(mon, u, v):
    return ''.join(ch for ch in mon if ch != u and ch != v)


def decompose(F, u, v):
    """F = A(u^2+v^2) + B(p)*uv + D(p)(u+v) + E(p) 时返回四元组，否则 None。

    B/D/E 是仅含参数（u、v 以外变量）的多项式字典；系数须为整数。
    """
    if not F or not isinstance(F, dict):
        return None
    if any(c.denominator != 1 for c in F.values()):
        return None
    A = A2 = None
    B, D, D2, E = {}, {}, {}, {}
    for mon, c in F.items():
        eu, ev, rp = mon.count(u), mon.count(v), _rest_of_mono(mon, u, v)
        if eu == 2 and ev == 0 and not rp:
            if A is not None:
                return None
            A = c
        elif eu == 0 and ev == 2 and not rp:
            if A2 is not None:
                return None
            A2 = c
        elif eu == 1 and ev == 1:
            B[rp] = B.get(rp, Fraction(0)) + c
        elif eu == 1 and ev == 0:
            D[rp] = D.get(rp, Fraction(0)) + c
        elif eu == 0 and ev == 1:
            D2[rp] = D2.get(rp, Fraction(0)) + c
        elif eu == 0 and ev == 0:
            E[rp] = E.get(rp, Fraction(0)) + c
        else:
            return None
    if A is None or A2 is None or A != A2 or A == 0:
        return None
    B = {k: c for k, c in B.items() if c}
    D = {k: c for k, c in D.items() if c}
    D2 = {k: c for k, c in D2.items() if c}
    E = {k: c for k, c in E.items() if c}
    if D != D2:
        return None
    return A, B, D, E


def build_symmetric(A, B, D, E, u, v):
    out = {}
    out = add(out, power(mono(u), 2), A)
    out = add(out, power(mono(v), 2), A)
    out = add(out, mul(B, mono(''.join(sorted(u + v)))), 1)
    out = add(out, mul(D, mono(u)), 1)
    out = add(out, mul(D, mono(v)), 1)
    out = add(out, E, 1)
    return out


def other_root_poly(B, Dpoly, L, S):
    """A=1 时另一根：L' = -(B(p)*S + D(p)) - L（整系数多项式）。"""
    return add(scale(add(mul(B, mono(S)), Dpoly), -1), mono(L), -1)


def rest_poly(Dpoly, Epoly, S):
    """Rest(S) = S^2 + D(p)*S + E(p)；A=1 时 L*L' = Rest(S) 在 F=0 下成立。"""
    return add(add(power(mono(S), 2), mul(Dpoly, mono(S))), Epoly)


def swap_vars(p, u, v):
    out = {}
    for mon, c in p.items():
        swapped = ''.join(sorted(v if ch == u else u if ch == v else ch for ch in mon))
        out[swapped] = out.get(swapped, Fraction(0)) + c
    return {k: c for k, c in out.items() if c}


# ---------------- 参数消元（保留约束中的单变量等式） ----------------

def _holds_const_atom(at):
    v = at.p.get('', Fraction(0)) if set(at.p) <= {''} else None
    _req(v is not None, '非常量原子')
    if at.op == '|':
        return v.denominator == 1 and int(v) % at.modulus == 0
    return {'=': v == 0, '!=': v != 0, '>=': v >= 0, '>': v > 0}[at.op]


def eliminate_params(F, kept_pairs, domain):
    """kept_pairs: [(idx, Atom)]。用单变量等式消元参数。

    返回 (F2, kept2, unsat)。unsat 为真表示保留约束+域本身不相容
    （强制参数非整数或越界，或地面原子为假），此时基例系统无解。
    """
    lb = _lb(domain)
    Fcur = dict(F)
    kept = [(i, a) for i, a in kept_pairs]
    unsat = False
    changed = True
    while changed and not unsat:
        changed = False
        for idx, at in list(kept):
            if at.op != '=' or at.modulus:
                continue
            vs = set(poly_vars(at.p))
            if len(vs) != 1:
                continue
            (var,) = tuple(vs)
            terms = set(at.p)
            if not terms <= {var, ''}:
                continue
            a = at.p.get(var, Fraction(0))
            if a == 0:
                continue
            value = -at.p.get('', Fraction(0)) / a
            if domain != 'real' and (value.denominator != 1 or value < lb):
                unsat = True
                break
            repl = {'': value} if value else {}
            Fcur = replace(Fcur, var, repl)
            kept = [(i, atom(replace(x.p, var, repl), x.op, x.modulus)) for i, x in kept]
            changed = True
            break
    if not unsat:
        kept2 = []
        for idx, at in kept:
            if not poly_vars(at.p):
                if not _holds_const_atom(at):
                    unsat = True
                    break
            else:
                kept2.append((idx, at))
        kept = kept2
    return Fcur, kept, unsat


# ---------------- 符号保证（全域正/非负） ----------------

def _guaranteed_positive(p, domain, lb0_vars=frozenset()):
    """对域内全部整数赋值可证 >0。

    正域的域变量下界为 1、自然域为 0；lb0_vars 中的变量（如差
    变量 d=L-S，其下界恒为 0，即使在正域）按 0 计。系数非负时，
    须存在一个正系数单项式，其每个变量下界都 >=1（常数项亦然）。
    """
    if not p:
        return False
    if all(c >= 0 for c in p.values()):
        for mon, c in p.items():
            if c > 0 and all(domain == 'positive' and ch not in lb0_vars for ch in mon):
                return True
    shifted = add(p, {'': Fraction(1)}, -1)
    if shifted and all(c >= 0 for c in shifted.values()):
        return True
    return False


def _guaranteed_nonnegative(p, domain):
    if not p:
        return True
    if all(c >= 0 for c in p.values()):
        return True
    return False


def _univariate_min(p, var, lb):
    """p 仅含 var（次数<=2）时在整数 >=lb 上的精确最小值；无下界/不适用返回 None。"""
    if set(poly_vars(p)) - {var}:
        return None
    a = b = c0 = Fraction(0)
    for mon, cf in p.items():
        e = mon.count(var)
        if set(mon) - {var}:
            return None
        if e == 0:
            c0 += cf
        elif e == 1:
            b += cf
        elif e == 2:
            a += cf
        else:
            return None
    if a < 0:
        return None
    if a == 0:
        return None if b < 0 else a * lb * lb + b * lb + c0
    vertex = -b / (2 * a)
    cand = {lb}
    fl = vertex.numerator // vertex.denominator
    for t in (fl, fl + 1, fl - 1, fl + 2):
        if t >= lb:
            cand.add(t)
    return min(a * t * t + b * t + c0 for t in cand)


def _rest_plain_ok(Rest, kept_pairs, domain, S):
    lb = _lb(domain)
    R2, _, unsat = eliminate_params(Rest, kept_pairs, domain)
    if unsat:
        return True
    if domain == 'positive':
        if _guaranteed_positive(R2, domain):
            return True
    else:
        if _guaranteed_nonnegative(R2, domain):
            return True
    m = _univariate_min(R2, S, lb)
    if m is not None:
        return m > 0 if domain == 'positive' else m >= 0
    return False


# ---------------- 组合生成元 ----------------

def _gen_poly(term, kept_map, domain, allowed, allow_eq_ref=True, lb0_vars=frozenset()):
    """返回 (generator_poly, coeff_ok_kind)。kind: 'free'|'nonneg'。"""
    _req(isinstance(term, dict), '组合项格式不合法')
    kind = term.get('kind')
    coeff = _num(term.get('coeff'))
    if kind == 'ref':
        _req(set(term) == {'kind', 'index', 'coeff'}, '组合 ref 项字段不合法')
        i = term['index']
        _req(type(i) is int and i in kept_map, '组合引用不在保留约束内')
        at = kept_map[i]
        _req(isinstance(at, Atom), '组合引用必须是原子')
        if at.op == '=' and allow_eq_ref:
            return at.p, 'free', coeff
        _req(at.op in ('>=', '>'), '该保留约束不能作非负生成元')
        _req(coeff >= 0, '不等式生成元系数必须非负')
        return at.p, 'nonneg', coeff
    if kind == 'domain':
        _req(set(term) == {'kind', 'var', 'shift', 'coeff'}, '组合 domain 项字段不合法')
        var = term['var']
        _req(isinstance(var, str) and len(var) == 1 and var in allowed, '域生成元变量不在作用域内')
        shift = term['shift']
        _req(type(shift) is int and shift in (0, 1), '域生成元 shift 不合法')
        if shift == 1:
            _req(domain == 'positive', 'var-1 生成元只适用于正整数域')
            _req(var not in lb0_vars, '下界为 0 的变量（如差变量 d）禁止 var-1 生成元')
        _req(coeff >= 0, '域生成元系数必须非负')
        gen = add(mono(var), {'': Fraction(1)}, -shift)
        return gen, 'nonneg', coeff
    if kind == 'square':
        _req(set(term) == {'kind', 'poly', 'coeff'}, '组合 square 项字段不合法')
        _req(coeff >= 0, '平方生成元系数必须非负')
        base = _poly_node(term['poly'], allowed, '平方底多项式')
        return power(base, 2), 'nonneg', coeff
    raise _Bad('未知组合项类型')


def _check_rest_combination(comb, Rest, kept_map, domain, allowed, lb0_vars=frozenset()):
    _req(isinstance(comb, dict) and set(comb) == {'target', 'terms'}, 'rest_combination 字段不合法')
    want = 'rest_minus1' if domain == 'positive' else 'rest'
    _req(comb['target'] == want, 'rest_combination 目标与域不匹配')
    _req(isinstance(comb['terms'], list) and len(comb['terms']) <= _MAX_TERMS, 'rest_combination 项数不合法')
    total = {}
    for term in comb['terms']:
        gen, _k, coeff = _gen_poly(term, kept_map, domain, allowed, lb0_vars=lb0_vars)
        total = add(total, gen, coeff)
    target = add(Rest, {'': Fraction(1)}, -1) if want == 'rest_minus1' else Rest
    _req(total == target, 'rest_combination 恒等式不成立')


def _check_base_combination(comb, Eqd, Ip, kept_map, domain, allowed, lb0_vars=frozenset()):
    _req(isinstance(comb, dict) and set(comb) == {'eq_coeff', 'ipoly_coeff', 'terms'},
         'combination 字段不合法')
    aeq = _num(comb['eq_coeff'])
    bip = _num(comb['ipoly_coeff'])
    _req(bip >= 0, 'ipoly 系数必须非负')
    _req(isinstance(comb['terms'], list) and len(comb['terms']) <= _MAX_TERMS, '组合项数过多')
    total = add(scale(Eqd, aeq), Ip, bip)
    for term in comb['terms']:
        gen, _k, coeff = _gen_poly(term, kept_map, domain, allowed, lb0_vars=lb0_vars)
        total = add(total, gen, coeff)
    _req(total == {'': Fraction(-1)}, '基例组合恒等式不成立（应为常数 -1）')


# ---------------- 常系数基例核验 ----------------

def _const_frac(poly):
    if set(poly) - {''}:
        return None
    return poly.get('', Fraction(0))


def _concrete_unsat(B, Dc, Ec, lb):
    """无参数时决定 eq+分支+最小性不等式在 S>=lb, d>=0 整数上是否无解。

    B/Dc/Ec 为除以 A 后的（有理）系数。d 界的正当性：(I) (2d-D)*S <= E-d^2。
      若 2d<=D 则 d<=floor(D/2)；若 2d>D（即 i1=D-2d<0）则由 (I) 在 S>=0 处
      E-d^2 >= (2d-D)*S >= 0，故 d<=sqrt(E)。两情形并集即枚举范围，完备。
    每个固定 d，Eq 是 S 的二次多项式，用精确判别式判定其全部整数根：
    a2!=0 时 Δ=a1^2-4*a2*a0，Δ<0 无实根，Δ>=0 时须为有理平方
    （分子、分母同为整数平方），两根（含 Δ=0 的等根）逐一验
    S>=lb 与线性不等式；i1*S+i0>=0（i0=E-d^2）。a2=0 时退化为线性
    或常数：a1!=0 时唯一有理根 -a0/a1 同样逐一验；a2=a1=0 且 a0!=0
    无解，a0=0 时 Eq 恒成立，只剩线性不等式可满足性（i1>0 大 S 可满足；
    i1=0 看 i0；i1<0 在最小 S=lb 处最大，条件 i1*lb+i0>=0）。
    每 d 成本为常数次 isqrt（规模随系数位数），不再线性扫描 S。
    """
    B, Dc, Ec = Fraction(B), Fraction(Dc), Fraction(Ec)
    dcap2 = int(Dc // 2) if Dc >= 0 else -1
    dcap1 = isqrt(Ec.numerator // Ec.denominator) if Ec >= 0 else -1
    dcap = max(dcap2, dcap1)
    if dcap < 0:
        return True
    _req(dcap <= 200000, '基例枚举范围过大，拒绝核验')
    for d in range(dcap + 1):
        a2 = B + 2
        a1 = (B + 2) * d + 2 * Dc
        a0 = d * d + Dc * d + Ec
        i1 = Dc - 2 * d
        i0 = Ec - d * d
        if a2 == 0 and a1 == 0:
            if a0 != 0:
                continue  # 该 d 下 Eq 为非零常数，无解
            # Eq 恒成立，只剩线性不等式是否可满足
            if i1 > 0:
                return False
            if i1 == 0 and i0 >= 0:
                return False
            if i1 < 0 and i1 * lb + i0 >= 0:
                return False
            continue
        if a2 == 0:
            candidates = [-a0 / a1]
        else:
            disc = a1 * a1 - 4 * a2 * a0
            if disc < 0:
                continue
            rn = isqrt(disc.numerator)
            if rn * rn != disc.numerator:
                continue
            rd = isqrt(disc.denominator)
            if rd * rd != disc.denominator:
                continue
            sq = Fraction(rn, rd)
            candidates = [(-a1 + sq) / (2 * a2), (-a1 - sq) / (2 * a2)]
        for root in candidates:
            if root.denominator != 1:
                continue
            si = int(root)
            if si >= lb and i1 * si + i0 >= 0:
                return False
    return True


# ---------------- 主核验 ----------------

def _resolve_eq(node, gamma, goal):
    _req(node['eq_source'] in ('gamma', 'goal'), 'eq_source 不合法')
    if node['eq_source'] == 'goal':
        _req(not (set(node) & {'eq_ref', 'eq_path'}), 'goal 来源不应带 eq_ref')
        if isinstance(goal, Atom) and goal.op == '!=':
            return goal.p, None
        if isinstance(goal, Not) and isinstance(goal.sub, Atom) and goal.sub.op == '=':
            return goal.sub.p, None
        raise _Bad('goal 来源仅适用于 != 目标或 ¬(=) 目标')
    i = node.get('eq_ref')
    _req(type(i) is int and 0 <= i < len(gamma), 'eq_ref 不合法')
    cur = gamma[i]
    path = node.get('eq_path', [])
    _req(isinstance(path, list) and len(path) <= 16 and all(p in ('left', 'right') for p in path),
         'eq_path 不合法')
    for step in path:
        _req(isinstance(cur, And), 'eq_path 穿越了非合取公式')
        cur = cur.left if step == 'left' else cur.right
    _req(isinstance(cur, Atom) and cur.op == '=', 'eq_ref 不是等式原子')
    return cur.p, i


def _proportional(p, q):
    if not p or not q or set(p) != set(q):
        return False
    k = None
    for key in q:
        r = p[key] / q[key]
        if k is None:
            k = r
        elif r != k:
            return False
    return k != 0


def _check_goal(goal, source, F):
    if isinstance(goal, FalseF):
        _req(source == 'gamma', 'FalseF 目标的方程必须来自 gamma')
        return
    if isinstance(goal, Atom) and goal.op == '!=':
        _req(source == 'goal' and _proportional(F, goal.p),
             '!= 目标必须与方程来源及多项式一致')
        return
    if isinstance(goal, Not) and isinstance(goal.sub, Atom) and goal.sub.op == '=':
        _req(source == 'goal' and _proportional(F, goal.sub.p),
             '¬(=) 目标必须与方程来源及多项式一致')
        return
    raise _Bad('well_order 仅支持 FalseF、Atom != 或 ¬(Atom =) 目标')


def verify(node, gamma, domain, goal):
    """独立重算：成功返回 True，否则抛 ValueError。不调用搜索。"""
    try:
        return _verify_inner(node, gamma, domain, goal)
    except _Bad as e:
        raise ValueError(str(e)) from None
    except ValueError:
        raise
    except Exception as e:  # 格式/类型错误统一拒绝
        raise ValueError(f'证书无法核验：{e}') from None


def _verify_inner(node, gamma, domain, goal):
    _req(isinstance(domain, str) and domain in DOMAINS, '未知变量范围')
    _req(domain in ('positive', 'natural'), '韦达递降只适用于正整数/非负整数域')
    _req(isinstance(gamma, (tuple, list)) and len(gamma) <= 64, 'gamma 应为公式元组')
    gamma = tuple(gamma)
    _req(isinstance(node, dict) and node.get('rule') == 'well_order', '证明节点必须是 well_order')
    req = {'rule', 'eq_source', 'vars', 'measure', 'kept_refs', 'branches'}
    _req(req <= set(node) <= req | {'eq_ref', 'eq_path'}, 'well_order 节点字段不合法')
    _req(node['measure'] == 'sum', 'measure 必须是 sum')
    vs = node['vars']
    _req(isinstance(vs, list) and len(vs) == 2 and len(set(vs)) == 2
         and all(isinstance(x, str) and len(x) == 1 and x in ascii_letters for x in vs),
         'vars 必须是两个不同单字母变量')
    u, v = vs
    check_domain(domain, goal, *gamma) if gamma else check_domain(domain, goal)
    Fraw, eq_ref = _resolve_eq(node, gamma, goal)
    F = normalize_int_poly(Fraw)
    _check_goal(goal, node['eq_source'], F)
    _req(bool(F), '方程是恒等式 0=0，不能作递降')
    dec = decompose(F, u, v)
    _req(dec is not None, '方程不是二元对称二次形式')
    A, B, Dpoly, Epoly = dec
    if A < 0:
        F = scale(F, -1)
        A, B, Dpoly, Epoly = decompose(F, u, v)
    _req(build_symmetric(A, B, Dpoly, Epoly, u, v) == F, '对称分解与原方程不一致')
    _req(swap_vars(F, u, v) == F, '方程不关于两变量对称')
    _req(u in poly_vars(F) and v in poly_vars(F), '两跳跃变量必须出现在方程中')
    # A>1 时要求 B、D、E 的系数皆被 A 整除，否则另一根可能不是整多项式
    _req(all((c / A).denominator == 1 for p in (B, Dpoly, Epoly) for c in p.values()),
         '二次系数 A 不整除其余系数，另一根不自动为整多项式，拒绝')
    Aorig = A
    B, Dpoly, Epoly = scale(B, 1 / A), scale(Dpoly, 1 / A), scale(Epoly, 1 / A)

    kept_refs = node['kept_refs']
    _req(isinstance(kept_refs, list) and len(kept_refs) <= 64
         and all(type(i) is int for i in kept_refs) and len(set(kept_refs)) == len(kept_refs),
         'kept_refs 不合法')
    kept_pairs = []
    kept_map = {}
    for i in kept_refs:
        _req(0 <= i < len(gamma), 'kept_refs 引用越界')
        _req(i != eq_ref, 'eq 本身不列入 kept_refs')
        at = gamma[i]
        _req(isinstance(at, Atom), '保留约束必须是原子公式')
        _req(not (set(free_vars(at)) & {u, v}), '保留约束含跳跃变量，跳跃下不保持，拒绝')
        kept_pairs.append((i, at))
        kept_map[i] = at

    scope = set()
    for g in gamma:
        scope |= set(free_vars(g))
    scope |= set(free_vars(goal)) | set(poly_vars(F)) | {u, v}

    branches = node['branches']
    _req(isinstance(branches, list) and len(branches) == 2, 'branches 必须恰含两分支（序覆盖）')
    pairs = set()
    for br in branches:
        _req(isinstance(br, dict), '分支格式不合法')
        _req({'larger', 'smaller', 'other_root', 'd_var'} <= set(br)
             <= {'larger', 'smaller', 'other_root', 'd_var', 'rest_combination', 'combination',
                 'other_root_order'},
             '分支字段不合法')
        L, S = br['larger'], br['smaller']
        _req({L, S} == {u, v} and L != S, '分支变量对不覆盖对称两变量')
        pairs.add((L, S))
        _verify_branch(br, F, Aorig, B, Dpoly, Epoly, kept_pairs, kept_map, domain, scope)
    _req(pairs == {(u, v), (v, u)}, '两分支必须恰为 (u>=v) 与 (v>=u)，覆盖全序')
    return True


def _verify_branch(br, F, Aorig, B, Dpoly, Epoly, kept_pairs, kept_map, domain, scope):
    L, S = br['larger'], br['smaller']
    d_var = br['d_var']
    _req(isinstance(d_var, str) and len(d_var) == 1 and d_var in ascii_letters
         and d_var not in scope, 'd_var 必须是不在作用域内的单字母变量')
    allowed = set(scope) | {d_var}
    other = _poly_node(br['other_root'], allowed - {d_var}, '另一根')
    expect = other_root_poly(B, Dpoly, L, S)
    _req(other == expect, '另一根与系数重算不一致（展开恒等式不成立）')
    _req(all(c.denominator == 1 for c in other.values()), '另一根必须是整系数多项式')
    # 展开恒等式：F(L',S) 与 F(L,S) 是同一多项式；且 L*L' + F - Rest = 0
    _req(replace(F, L, other) == F, 'F(L\',S) != F(L,S)，另一根代入不保持方程')
    Rest = rest_poly(Dpoly, Epoly, S)
    _req(add(add(mul(mono(L), other), scale(F, Fraction(1, 1) / Aorig)), Rest, -1) == {},
         '乘积恒等式 L*L\'=Rest-F/A 不成立')

    if 'rest_combination' in br:
        _check_rest_combination(br['rest_combination'], Rest, kept_map, domain, scope)
    else:
        _req(_rest_plain_ok(Rest, kept_pairs, domain, S), 'Rest(S) 正性无法证明（跳跃根可能出域）')

    if 'other_root_order' in br:
        # 乘积序消去另一根正性: 上面已证明 Rest>0 (positive 时), 才可把 Rest>0
        # 作为该分支已证事实加入 qorder 的 gamma (未证时上方 _req 已拒绝);
        # 方程 F=0 与分支序 L>=S 分别是最小解条件与 case 前提, 同在该分支上下文内。
        # 不存在由 Rest<L^2 之类未证上界得到的节点: 基例里 Ip>=0 是最小性的
        # 后果而非可在此引用的上界, 故此处只消去正性, 不声称 L'<L。
        _req(domain == 'positive', '另一根乘积序证书只适用于正整数域')
        from .qorder import verify as _product_verify
        gamma_q = tuple(at for _i, at in kept_pairs) + (
            atom(F, '='), atom(Rest, '>'),
            atom(add(mono(L), mono(S), -1), '>='))
        _req(_product_verify(br['other_root_order'], gamma_q, domain, atom(other, '>')) is True,
             '另一根乘积序证书无法核验')
    if domain == 'natural':
        # L=0 时乘积论证失效；须另证 (0,0) 处 L' 非负（分支迫使 S=0）
        at00 = replace(replace(other, L, {}), S, {})
        _req(_guaranteed_nonnegative(at00, domain),
             '自然域边界 (0,0) 处新根非负性无法证明')

    # 基例系统：Eq_d=0, Ipoly>=0, S>=lb, d>=0, 参数满足保留约束
    Sd = add(mono(S), mono(d_var))
    Eqd = replace(F, L, Sd)
    Ip = replace(add(Rest, power(mono(L), 2), -1), L, Sd)

    if 'combination' in br:
        _check_base_combination(br['combination'], Eqd, Ip, kept_map, domain, allowed,
                                  lb0_vars=frozenset({d_var}))

    F2, kept2, unsat = eliminate_params(F, kept_pairs, domain)
    if unsat:
        return
    dec2 = decompose(F2, L, S) if set(poly_vars(F2)) <= {L, S} else None
    if dec2 is not None:
        A2, B2, D2, E2 = dec2
        if A2 > 0:
            Bc = _const_frac(scale(B2, Fraction(1, 1) / A2))
            Dc = _const_frac(scale(D2, Fraction(1, 1) / A2))
            Ec = _const_frac(scale(E2, Fraction(1, 1) / A2))
            if Bc is not None and Dc is not None and Ec is not None:
                if _concrete_unsat(Bc, Dc, Ec, _lb(domain)):
                    return
                raise _Bad('基例系统有解，极小解未被排除（可能本身有解）')
    # 有参数：符号法或已验组合
    F2d = replace(F2, L, Sd)
    # F2d 含差变量 d（下界 0，与正域无关），正性判定须按逐变量下界
    if (_guaranteed_positive(F2d, domain, frozenset({d_var}))
            or _guaranteed_positive(scale(F2d, -1), domain, frozenset({d_var}))):
        return
    if 'combination' in br:
        return  # 已复核的组合恒等式即基例证明
    raise _Bad('基例无法证明：无参数枚举不适用且无有效组合')
