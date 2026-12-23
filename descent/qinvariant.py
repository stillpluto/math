"""辅助差分不变量的独立核验（``difference_induction``）。

本模块只重放证书，不生成轨道、不调用任何搜索模块，也不针对题目、
变量名或系数。目标形状沿用 ``qrecurrence._parse_goal``：
``ForAll(n, Exists(w1, ... Exists(wm, body)))``，``m>=1``、变量互异，
``body`` 为整系数 ``=``、``>=``、``>`` 原子的合取，无作用域外自由
变量；域仅 ``natural``（记下界 ``l=0``）或 ``positive``（``l=1``）。
主证明只接受 ``gamma``、``params`` 均为空（无额外假设）。

差分轨道。辅助变量 ``t`` 取非负整数。对整值序列 ``f`` 记
``Δf(t)=f(t+1)-f(t)``，逐次迭代得 ``Δ^j``。由定义恒有深度保持式

    Δ^j f(t+1) = Δ^j f(t) + Δ^{j+1} f(t).

证书每行给出初差分 ``c_j = Δ^j f(0)``（``j=0..d``）；最高差分是
常数 ``c_d``、再差分为零。由上式对 ``t`` 归纳（或等价地由二项式
恒等式 ``binom(t+1,j)=binom(t,j)+binom(t,j-1)``）得 Newton 有限
差分展开

    f(t) = sum_j c_j * binom(t, j)          (对一切整数 t>=0).

反过来，任意这样的整数列表定义的 ``f`` 满足同一深度保持式，
故「代入该多项式」与「沿差分轨道归纳」是同一条轨道，无抽样外推。

分类覆盖。节点带 ``1<=k<=12`` 与恰 ``k`` 个分支（``r=0..k-1``）：
分支 ``r`` 表示 ``n = l + k*t + r``。任一域内 ``N>=l`` 有
``N-l>=0``，由带余除法唯一写成 ``N-l=k*t+r``，故全部 ``N`` 被
恰一个分支覆盖、无遗漏无重叠；分支内 ``t>=0`` 与 ``n>=l`` 自动。

轨道推出目标。对每个分支把 ``n(t)`` 与每个 ``w_i(t)`` 的多项式
精确代入每个原子（有理系数单变量多项式，次数/系数受下述上限）:

- 等式须为零多项式：系数逐项比较即多项式恒等判定（在严格次数
  上界内系数全零等价于前 ``deg+1`` 阶差分在 0 处全零），不是
  在有限点上比对数值。
- 不等式 ``Q>=0``、域条件 ``w_i-l>=0`` 用下述充分条件证明对一切
  整数 ``t>=0`` 成立。严格 ``Q>0`` 化为 ``Q-1>=0``：``Q`` 在整数点
  取整数值（整系数原子代入整值轨道），故 ``>0`` 与 ``>=1`` 等价。

非负性证明（平移二项式基）。引理：任一多项式 ``Q`` 与定点
``S>=0`` 有恒等式 ``Q(S+u)=sum_j (Δ^j Q(S))*binom(u,j)``（有限
Newton 展开，适用于 ``Q`` 的次数上界）。整数 ``u>=0`` 时
``binom(u,j)`` 是非负整数（``u<j`` 时为 0，否则为正）。所以若对
某 ``S`` 全部 ``Δ^j Q(S)>=0``，则 ``Q(t)>=0`` 对一切整数
``t>=S`` 成立。核验器在有界候选 ``S`` 集合中搜索（``S=0`` 是直接
的二项式系数非负条件），并同时逐项精确检查 ``0<=t<S`` 的全部点：
该有限前缀是证明的一部（穷尽，不是抽样外推），尾部由上述恒等式
对无穷多个 ``t`` 给出。找到合格的 ``S`` 才接受；检查中出现负值
是真实反例；候选耗尽（或资源超界）保守拒绝。故接受必是证明，
拒绝可以只是不完全/资源不足。

证书形状。节点恰
``{'rule': 'difference_induction', 'k': k, 'branches': [...]}``，
``branches`` 恰 ``k`` 项（次序即 ``r``），每个分支恰 ``m`` 行，每行
为非空初差分列表：1..7 项、真整数（``type is int``，排除 ``bool``、
``float``、``Fraction``、字符串）、``abs(c).bit_length()<=128``；
规范形要求非平凡列表末项非零（末项为零须删零，全零只留 ``[0]``）。
畸形结构、漏/多分支、换序（由代入后果拒绝）、错误域、非空
``gamma``/``params``、资源超界一律拒绝。

家族核验。``verify_family`` 只核验一族 ``n=P(t)`` 及见证轨道：
同一形状与初差分规范，强制 ``P`` 非常数。序列严格递增即
``ΔP(t)>=1`` 对一切整数 ``t>=0``；由二项式展开
``ΔP(t)=sum_{j>=1} c_j*binom(t,j-1)`` 且其值是整数，故化为
``ΔP-1>=0`` 用同一非负性证明。``P`` 与诸见证的域条件、原原子
对一切 ``t`` 成立都逐项核验。此函数绝非全称证明：它只说明这一
族（一个轨道）满足方程体与域，不覆盖任何其他 ``n``。
"""
from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction

from .qrecurrence import _parse_goal

_MAX_DIFF_LEN = 7
_MAX_ENTRY_BITS = 128
_MAX_K = 12
_MAX_T_DEGREE = 64
_MAX_POLY_COEFF_BITS = 4096
_MAX_EVAL_BITS = 8192
_ZERO = Fraction(0)
# 平移候选：Δ^j Q(S)>=0 在某 S 成立时由 Δ^j Q(S+1)=Δ^j Q(S)+Δ^{j+1} Q(S)
# 对更大 S 保持，故稀疏候选（2 的幂）不降低「找到即证明」的完备性方向，
# 只受最后一项的资源上界限制。
_SHIFTS = (0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024)


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _check_diff_list(value, what):
    """初差分列表的规范校验：长度、真整数、位宽、末项非零规范形。"""
    _req(isinstance(value, list), f'{what}必须是列表')
    _req(1 <= len(value) <= _MAX_DIFF_LEN, f'{what}长度须在 1..{_MAX_DIFF_LEN}')
    for c in value:
        _req(type(c) is int and abs(c).bit_length() <= _MAX_ENTRY_BITS,
             f'{what}必须是 bit_length<={_MAX_ENTRY_BITS} 的真整数')
    _req(len(value) == 1 or value[-1] != 0,
         f'{what}末项为零须删零至规范形（全零只留 [0]）')
    return list(value)


def _finish(p):
    """修剪尾零并检查次数/系数资源上界（p 为幂基单变量多项式列表）。"""
    _req(len(p) - 1 <= _MAX_T_DEGREE, '代入多项式次数过大，拒绝核验')
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    for c in out:
        _req(abs(c.numerator).bit_length() <= _MAX_POLY_COEFF_BITS
             and c.denominator.bit_length() <= _MAX_POLY_COEFF_BITS,
             '代入多项式系数过大，拒绝核验')
    return out


def _mul(a, b):
    if a == [_ZERO] or b == [_ZERO]:
        return [_ZERO]
    _req(len(a) - 1 + len(b) - 1 <= _MAX_T_DEGREE,
         '代入多项式次数过大，拒绝核验')
    out = [_ZERO] * (len(a) + len(b) - 1)
    for i, av in enumerate(a):
        if not av:
            continue
        for j, bv in enumerate(b):
            if bv:
                out[i + j] += av * bv
    return _finish(out)


def _add_scaled(total, p, scale):
    if not scale:
        return list(total)
    out = [_ZERO] * max(len(total), len(p))
    for i in range(len(out)):
        v = total[i] if i < len(total) else _ZERO
        if i < len(p):
            v += scale * p[i]
        out[i] = v
    return _finish(out)


def _add_const(p, delta):
    out = list(p) if p else [_ZERO]
    out[0] += Fraction(delta)
    return _finish(out)


def _binom_poly(j):
    """binom(t, j) 的幂基系数：连乘 (t-s)/j! 的精确有理展开。"""
    out = [Fraction(1)]
    for s in range(j):
        out = _mul(out, [Fraction(-s), Fraction(1)])
    fact = math.factorial(j)
    return _finish([c / fact for c in out])


_BINOM_POLYS = tuple(_binom_poly(j) for j in range(_MAX_DIFF_LEN))


def _diff_to_power(cs):
    """初差分列表 -> f(t)=sum_j c_j*binom(t,j) 的幂基多项式。"""
    total = [_ZERO]
    for j, c in enumerate(cs):
        if c:
            total = _add_scaled(total, _BINOM_POLYS[j], Fraction(c))
    return total


def _evaluate(p, t):
    v = _ZERO
    for c in reversed(p):
        v = v * t + c
    _req(abs(v.numerator).bit_length() <= _MAX_EVAL_BITS
         and v.denominator.bit_length() <= _MAX_EVAL_BITS,
         '代入求值规模过大，拒绝核验')
    return v


def _prove_nonneg(q):
    """证明（充分条件）Q(t)>=0 对一切整数 t>=0：见模块 docstring 引理。

    先试 S=0（Q 本身的二项式系数 Δ^j Q(0) 全非负），再试有界平移
    候选 S：验证 ``t<S`` 全部点非负且 ``Δ^j Q(S)`` 全非负。求值中
    出现负值即真实反例，直接拒绝；候选耗尽保守拒绝。
    """
    q = _finish(list(q))
    if q == [_ZERO]:
        return True
    deg = len(q) - 1
    values = []

    def ensure(upto):
        while len(values) <= upto:
            v = _evaluate(q, len(values))
            if v < 0:
                return False
            values.append(v)
        return True

    for shift in _SHIFTS:
        if not ensure(shift + deg):
            return False
        row = values[shift:shift + deg + 1]
        ok = True
        while row:
            if row[0] < 0:
                ok = False
                break
            row = [row[i + 1] - row[i] for i in range(len(row) - 1)]
        if ok:
            return True
    return False


def _subst_atom(p, mapping):
    """原子多项式 p 在变量 -> t 多项式映射下同时代入（计数幂次展开）。"""
    powers = {}

    def var_power(var, exp):
        if var not in powers:
            _req(var in mapping, '原子含有作用域外的自由变量')
            powers[var] = [[Fraction(1)]]
        lst = powers[var]
        while len(lst) <= exp:
            lst.append(_mul(lst[-1], mapping[var]))
        return lst[exp]

    total = [_ZERO]
    for mon, coeff in p.items():
        term = [Fraction(coeff)]
        for var, exp in Counter(mon).items():
            term = _mul(term, var_power(var, exp))
        total = _add_scaled(total, term, Fraction(1))
    return total


def _check_orbit(atoms, mapping, l, witness_polys):
    """域条件与每个原子在该轨道上对一切 t>=0 成立。"""
    for wp in witness_polys:
        _req(_prove_nonneg(_add_const(wp, -l)),
             '轨道见证不在域内（无法证明对一切 t>=l 在域内）')
    for p, op in atoms:
        q = _subst_atom(p, mapping)
        if op == '=':
            _req(all(c == 0 for c in q), '轨道等式不是多项式恒等式')
        elif op == '>=':
            _req(_prove_nonneg(q), '轨道不等式无法证明（须对一切 t 成立）')
        else:  # op == '>'：Q 整值，>0 化为 Q-1>=0
            _req(_prove_nonneg(_add_const(q, -1)),
                 '轨道严格不等式无法证明（须对一切 t 成立）')


def _parse(goal, domain):
    _req(isinstance(domain, str) and domain in ('natural', 'positive'),
         '差分不变量只适用于自然数域或正整数域')
    return _parse_goal(goal, domain)


def _verify_inner(node, gamma, params, goal, domain):
    _req(isinstance(domain, str) and domain in ('natural', 'positive'),
         '差分不变量只适用于自然数域或正整数域')
    l = 1 if domain == 'positive' else 0
    _req(isinstance(gamma, (tuple, list)) and len(gamma) == 0,
         '差分不变量不接受额外前提（gamma 必须为空）')
    _req(isinstance(params, (tuple, list)) and len(params) == 0,
         '差分不变量不接受自由参数（params 必须为空）')
    _req(isinstance(node, dict)
         and set(node) == {'rule', 'k', 'branches'},
         '差分不变量节点字段不合法')
    _req(node['rule'] == 'difference_induction', '规则名不符')
    k = node['k']
    _req(type(k) is int and 1 <= k <= _MAX_K, 'k 必须是 1..12 的真整数')
    n, ws, atoms = _parse(goal, domain)
    branches = node['branches']
    _req(isinstance(branches, list) and len(branches) == k,
         '分支必须恰 k 个（对应 r=0..k-1 全覆盖）')
    for r, branch in enumerate(branches):
        _req(isinstance(branch, list) and len(branch) == len(ws),
             '每个分支必须恰 m 行（对应 w1..wm）')
        rows = [_check_diff_list(row, f'分支 r={r} 的行') for row in branch]
        # n = l + k*t + r >= l 自动成立；t 从 0 起的轨道见下。
        n_poly = _finish([Fraction(l + r), Fraction(k)])
        w_polys = [_diff_to_power(row) for row in rows]
        mapping = {n: n_poly}
        mapping.update(zip(ws, w_polys))
        _check_orbit(atoms, mapping, l, w_polys)
    return True


def _family_inner(goal, domain, index, rows):
    _req(isinstance(domain, str) and domain in ('natural', 'positive'),
         '差分家族只适用于自然数域或正整数域')
    l = 1 if domain == 'positive' else 0
    n, ws, atoms = _parse(goal, domain)
    index = _check_diff_list(index, '家族索引')
    _req(len(index) >= 2, '常数族拒绝：n=P(t) 必须非常数')
    _req(isinstance(rows, list) and len(rows) == len(ws),
         '家族行数必须恰等于见证个数 m')
    rows = [_check_diff_list(row, '家族见证行') for row in rows]
    n_poly = _diff_to_power(index)
    _req(_prove_nonneg(_add_const(n_poly, -l)),
         '家族 n=P(t) 不在域内（无法证明对一切 t>=0 在域内）')
    # ΔP 的二项式系数即移位初差分 [c1, c2, ...]；严格递增化为 ΔP-1>=0。
    delta_poly = _diff_to_power(index[1:])
    _req(_prove_nonneg(_add_const(delta_poly, -1)),
         '家族 n=P(t) 非严格递增（无法证明对一切 t>=0 有 ΔP>=1）')
    w_polys = [_diff_to_power(row) for row in rows]
    mapping = {n: n_poly}
    mapping.update(zip(ws, w_polys))
    _check_orbit(atoms, mapping, l, w_polys)
    return True


def verify(node, gamma, params, goal, domain):
    """重放 difference_induction 节点；成功返回 True，否则抛 ValueError。"""
    try:
        return _verify_inner(node, gamma, params, goal, domain) is True
    except _Bad as e:
        raise ValueError(str(e)) from None
    except ValueError:
        raise
    except Exception as e:  # 格式/类型错误统一拒绝
        raise ValueError(f'证书无法核验：{e}') from None


def verify_family(goal, domain, index, rows):
    """只核验一族 n=P(t) 的原原子与域（非全称证明）；成功 True，否则拒绝。"""
    try:
        return _family_inner(goal, domain, index, rows) is True
    except _Bad as e:
        raise ValueError(str(e)) from None
    except ValueError:
        raise
    except Exception as e:  # 格式/类型错误统一拒绝
        raise ValueError(f'证书无法核验：{e}') from None
