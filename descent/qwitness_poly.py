"""discovery 专用多项式见证提议（只生成候选，不证明）。

在当前 ``Exists`` 子目标处，从正文必需（或析取可选）位置的等式
``A2(params)*v^2 + A1(params)*v + A0(params) = 0`` 提候选：

- 一次式（A2 为零多项式）：``v = -A0/A1``，须精确整除；
- 二次式：判别式 ``A1^2-4*A2*A0`` 为多项式平方 ``S^2`` 时，
  ``v = (-A1 +/- S)/(2*A2)`` 两根分别提议（各须精确整除）。

等式须只含当前见证变量与当前参数；含内层绑定变量（或其它自由
变量）的等式在当前层跳过，留待其自身引入点处理。候选逐条复核
代入恒等式、参数作用域与整数域系数条件后才返回；本模块不调用
搜索、不计费、不作任何证明结论。调用方（qsearch 的 ``_Prover``）
须把候选放入原有候选池，经 ``_try_witness`` 的全义务、域证明与
最终 ``qcheck`` 重放后才可能成为证明。

遍历按符号与必然性传播：``And`` 两支同必然性，``Or`` 分支为
可选，``Imp`` 前件翻转符号极性（命题前提不是待证等式），
``Not`` 翻转极性，量词正文沿用外层标记。由此，前件与否定位置
的“伪目标”等式不提候选，而合取、蕴涵后件与嵌套量词中的真
正义务等式可以提出。规模与项数均有硬上限，超限只跳过该等式，
以控制 discovery 常规路径的额外开销。默认关闭 discovery 时
qsearch 不调用本模块，行为逐项不变。
"""
from __future__ import annotations

import time
from collections import Counter
from fractions import Fraction
from math import isqrt

from .qformula import And, Atom, Exists, ForAll, Imp, Not, Or, poly_vars
from .statement import add, mul, scale

_MAX_ATOM_TERMS = 64
_MAX_COEFF_TERMS = 64
_MAX_CANDIDATES = 8
_MAX_REQUIRED_ATOMS = 12
_MAX_OPTIONAL_ATOMS = 6
_MAX_PARAMS = 8
_MAX_SQRT_TERMS = 80
_MAX_SQRT_STEPS = 96
_MAX_PRODUCT_TERMS = 512
_MAX_MONO_LEN = 64
_MAX_DIVIDE_STEPS = 256
_MAX_DIVIDE_TERMS = 128


def _norm(p):
    return {k: Fraction(v) for k, v in dict(p).items() if v}


def _key(p):
    return tuple(sorted((k, Fraction(v)) for k, v in p.items() if v))


def _expired(deadline):
    return deadline is not None and time.monotonic() > deadline


def _lead_term(p):
    return max(p.items(), key=lambda kv: (len(kv[0]), kv[0]))


def _mono_divides(a, b):
    ca, cb = Counter(a), Counter(b)
    return all(cb[c] >= n for c, n in ca.items())


def _divide_exact(num, den, deadline=None):
    """精确商（单除式长除，乘法复核）；失败 None。

    长除序与 qshift_search._divide 相同（总次数-字典序），但每步
    检查协作截止，并以步数、中间项数与单项式长度硬限工作量：
    高次非整除输入在截止内中止返回 None，不把发现层提议的耗时
    泄漏到总预算之外。Statement 的 mul/add 规模守护异常同样只
    使本次整除失败。
    """
    num, den = _norm(num), _norm(den)
    if not den or len(num) > _MAX_COEFF_TERMS or len(den) > _MAX_COEFF_TERMS:
        return None
    if any(len(m) > _MAX_MONO_LEN for m in num) \
            or any(len(m) > _MAX_MONO_LEN for m in den):
        return None
    rem, quo = dict(num), {}
    lm, lc = _lead_term(den)
    try:
        for _step in range(_MAX_DIVIDE_STEPS):
            if _expired(deadline):
                return None
            if not rem:
                break
            if len(rem) > _MAX_DIVIDE_TERMS or len(quo) > _MAX_DIVIDE_TERMS:
                return None
            rm, rc = _lead_term(rem)
            if not _mono_divides(lm, rm):
                return None
            qm = ''.join(sorted((Counter(rm) - Counter(lm)).elements()))
            qterm = {qm: rc / lc} if qm else {'': rc / lc}
            quo = add(quo, qterm)
            rem = add(rem, scale(mul(qterm, den), -1))
        else:
            return None
        if rem:
            return None
        quo = _norm(quo)
        if mul(den, quo) != num:
            return None
    except (ValueError, ArithmeticError):
        return None
    return quo


def _sqrt_frac(c):
    """有理数 c 的平方根（c>=0 且分子分母均为完全平方时），否则 None。"""
    if c < 0:
        return None
    rn, rd = isqrt(c.numerator), isqrt(c.denominator)
    if rn * rn != c.numerator or rd * rd != c.denominator:
        return None
    return Fraction(rn, rd)


def _exp_of(mono_key, var_list):
    cnt = Counter(mono_key)
    return tuple(cnt.get(v, 0) for v in var_list)


def _mono_of(exp, var_list):
    return ''.join(v * n for v, n in zip(var_list, exp))


def poly_square_root(poly, deadline=None):
    """若 poly 是多项式平方返回其底（首项系数取正），否则 None。

    分级字典序下逐项恢复：当前部分底 ``S`` 的平方与 poly 之差的
    首项必为 ``2*(S 首项)*(下一个真项)``，据此定下一项系数与
    单项式；每步以完整残差重算。最后以 ``mul(S,S)==poly`` 复核，
    故失败只丢弃候选、绝不产生伪根。规模有界，超限返回 None。
    """
    poly = _norm(poly)
    if not poly:
        return {}
    if len(poly) > _MAX_SQRT_TERMS:
        return None
    if max(len(m) for m in poly) > 64:
        return None
    var_list = sorted({ch for m in poly for ch in m})

    def order_key(m):
        return (len(m), _exp_of(m, var_list))

    lead = max(poly, key=order_key)
    lead_exp = _exp_of(lead, var_list)
    if any(n % 2 for n in lead_exp):
        return None
    lead_root_coeff = _sqrt_frac(poly[lead])
    if lead_root_coeff is None or lead_root_coeff == 0:
        return None
    lead_half = tuple(n // 2 for n in lead_exp)
    lead_mono = _mono_of(lead_half, var_list)
    root = {lead_mono: lead_root_coeff}
    for _ in range(_MAX_SQRT_STEPS):
        if _expired(deadline):
            return None
        try:
            residual = add(poly, mul(root, root), -1)
        except (ValueError, ArithmeticError):
            return None
        if not residual:
            return root
        if len(root) >= _MAX_SQRT_TERMS:
            return None
        t_mono = max(residual, key=order_key)
        t_exp = _exp_of(t_mono, var_list)
        nxt_exp = tuple(t - h for t, h in zip(t_exp, lead_half))
        if any(n < 0 for n in nxt_exp):
            return None
        nxt_mono = _mono_of(nxt_exp, var_list)
        if nxt_mono in root:
            return None
        nxt_coeff = residual[t_mono] / (2 * lead_root_coeff)
        if not nxt_coeff:
            return None
        root[nxt_mono] = nxt_coeff
    return None


def _collect_atoms(body, var, params_set):
    """按符号/必然性收集等式原子：(必需, 可选)，伪目标位置不收。"""
    required, optional = [], []
    budget = [1024]

    def walk(f, polarity, necessary):
        if budget[0] <= 0:
            return
        budget[0] -= 1
        if isinstance(f, Atom):
            if f.op == '=' and f.modulus == 0 and polarity > 0:
                if necessary and len(required) < _MAX_REQUIRED_ATOMS:
                    required.append(f)
                elif not necessary and len(optional) < _MAX_OPTIONAL_ATOMS:
                    optional.append(f)
            return
        if isinstance(f, And):
            if polarity > 0:
                walk(f.left, polarity, necessary)
                walk(f.right, polarity, necessary)
            else:
                walk(f.left, polarity, False)
                walk(f.right, polarity, False)
            return
        if isinstance(f, Or):
            if polarity > 0:
                walk(f.left, polarity, False)
                walk(f.right, polarity, False)
            else:
                walk(f.left, polarity, necessary)
                walk(f.right, polarity, necessary)
            return
        if isinstance(f, Imp):
            if polarity > 0:
                walk(f.left, -polarity, False)
                walk(f.right, polarity, necessary)
            else:
                walk(f.left, -polarity, necessary)
                walk(f.right, polarity, necessary)
            return
        if isinstance(f, Not):
            walk(f.sub, -polarity, necessary)
            return
        if isinstance(f, (Exists, ForAll)):
            walk(f.body, polarity, necessary)
            return
        # Predicate/FalseF 等无等式原子可提，不下钻。

    walk(body, 1, True)
    return required, optional


def _coeffs(poly, var):
    """按 var 的 0/1/2 次分组为 (A2,A1,A0)；次数>2 或含其它约束外变量由调用方先筛。"""
    a2, a1, a0 = {}, {}, {}
    for mono_key, coeff in poly.items():
        n = mono_key.count(var)
        rest = mono_key.replace(var, '')
        if n == 2:
            a2[rest] = a2.get(rest, Fraction(0)) + coeff
        elif n == 1:
            a1[rest] = a1.get(rest, Fraction(0)) + coeff
        elif n == 0:
            a0[rest] = a0.get(rest, Fraction(0)) + coeff
        else:
            return None
    clean = lambda d: {k: v for k, v in d.items() if v}
    return clean(a2), clean(a1), clean(a0)


def _substitutes_zero(a2, a1, a0, w, deadline=None):
    try:
        if len(w) > _MAX_COEFF_TERMS or _expired(deadline):
            return False
        total = add(mul(a1, w), a0) if a1 or a0 else dict(a0)
        if a2:
            if _expired(deadline):
                return False
            total = add(total, mul(a2, mul(w, w)))
        return total == {}
    except (ValueError, ArithmeticError):
        return False


def _domain_ok(w, gamma, domain):
    if domain == 'real':
        return True
    if all(v.denominator == 1 for v in w.values()):
        return True
    # 与 _try_witness 的分数见证引用条件逐字一致：须有 gamma 中
    # 偿为 | 原子使 modulus*w 恰等于其多项式，否则不提议。
    for g in gamma:
        if isinstance(g, Atom) and g.op == '|' and g.modulus:
            try:
                if scale(w, g.modulus) == g.p:
                    return True
            except (ValueError, ArithmeticError):
                continue
    return False


def _candidates_from_atom(atom_f, var, params_set, gamma, domain, deadline):
    poly = _norm(atom_f.p)
    if not poly or len(poly) > _MAX_ATOM_TERMS:
        return []
    if not set(poly_vars(poly)) <= (params_set | {var}):
        return []
    if var not in ''.join(poly):
        return []
    grouped = _coeffs(poly, var)
    if grouped is None:
        return []
    a2, a1, a0 = grouped
    if not a2 and not a1:
        return []
    out = []

    def push(w):
        w = _norm(w)
        if len(w) > _MAX_COEFF_TERMS:
            return
        if not set(poly_vars(w)) <= params_set:
            return
        if not _domain_ok(w, gamma, domain):
            return
        if not _substitutes_zero(a2, a1, a0, w, deadline):
            return
        if _key(w) not in {_key(x) for x in out}:
            out.append(w)

    try:
        if not a2:
            quo = _divide_exact(scale(a0, -1), a1, deadline)
            if quo is not None:
                push(quo)
            return out
        if len(a1) * len(a1) > _MAX_PRODUCT_TERMS \
                or len(a2) * len(a0) > _MAX_PRODUCT_TERMS:
            return []
        disc = add(mul(a1, a1), scale(mul(a2, a0), -4))
    except (ValueError, ArithmeticError):
        return []
    if _expired(deadline):
        return []
    root = poly_square_root(disc, deadline=deadline)
    if root is None:
        return []
    denom = scale(a2, 2)
    for sign in (1, -1):
        num = add(scale(a1, -1), root, sign)
        quo = _divide_exact(num, denom, deadline)
        if quo is not None:
            push(quo)
        if _expired(deadline):
            break
    return out


def poly_witnesses(body, var, params, gamma=(), domain='integer',
                   deadline=None):
    """从 body 的真子目标等式为当前见证变量提议多项式候选（纯提议）。

    params 为当前参数（全称特征变量）；gamma 仅用于分数候选的
    整数引用复核（与 _try_witness 同条件）。返回去重候选至多
    _MAX_CANDIDATES 个（必需等式在前、析取可选等式次之），
    每个均已复核代入该来源等式为零恒等式。
    """
    params = tuple(params)
    if not isinstance(var, str) or len(var) != 1:
        return []
    if len(params) > _MAX_PARAMS or var in params:
        return []
    if _expired(deadline):
        return []
    params_set = set(params)
    gamma = tuple(gamma)
    required, optional = _collect_atoms(body, var, params_set)
    out, seen = [], set()
    for atom_f in required + optional:
        if _expired(deadline) or len(out) >= _MAX_CANDIDATES:
            break
        for w in _candidates_from_atom(atom_f, var, params_set, gamma,
                                       domain, deadline):
            k = _key(w)
            if k not in seen and len(out) < _MAX_CANDIDATES:
                seen.add(k)
                out.append(w)
    return out
