"""非负引理锥的精确组合：求 ``x>=0`` 使 ``sum(x_j*g_j)=target``。

返回 ``None`` 表示在期限与 pivot 预算内未找到已验证组合，
包括确已不可行、超时与超限；不得把超时或超限的 ``None``
解释为无解证明。除 ``deadline`` 本身是 ``time.monotonic()``
读数外，本模块不使用浮点数：系数一律是 ``Fraction``，
各行按正的整数因子缩放为整数行以减小中间数大小。
"""
from __future__ import annotations

import time
from fractions import Fraction
from math import gcd, lcm

__all__ = ["solve_cone"]


def _clean(poly):
    """把多项式系数精确转为 Fraction 并删去零项。"""
    out = {}
    for key, value in poly.items():
        coef = Fraction(value)
        if coef:
            out[key] = coef
    return out


def _verify(target, polys, xs):
    """按原始输入精确复算，不信任单纯形的中间状态。"""
    if len(xs) != len(polys) or any(x < 0 for x in xs):
        return False
    total = {}
    for x, poly in zip(xs, polys):
        if not x:
            continue
        for key, value in poly.items():
            total[key] = total.get(key, Fraction(0)) + x * value
    return {k: v for k, v in total.items() if v} == target


def solve_cone(target, generators, *, deadline, max_pivots=256, diag=None):
    """求非负系数列表 ``x`` 使 ``sum(x_j*g_j)-target`` 恒为零。

    ``target`` 与每个生成元都是 ``dict[str, Fraction]``，
    空串键表示常数项。成功时返回与 ``generators`` 等长的
    非负 ``Fraction`` 列表；失败统一返回 ``None``。
    超时（``deadline`` 为 ``time.monotonic()`` 绝对读数）
    或 pivot 数超过 ``max_pivots`` 时返回 ``None``。

    可选 ``diag`` 为调用方传入的 dict 时，只记录诊断
    （reason/pivots 等），不改变求解路径与返回值；不传则与旧调用兼容。
    reason 取 success/missing_monomial/
    phase1_optimum_positive_artificial/pivot_limit/deadline/other。
    """
    if diag is not None:
        diag.clear()

    def _diag(reason, **extra):
        if diag is not None:
            diag.update({'reason': reason}, **extra)

    if time.monotonic() > deadline:
        _diag('deadline', pivots=0, stage='initial')
        return None

    target_poly = _clean(target)
    gens = [_clean(g) for g in generators]
    count = len(gens)

    # 零目标由全零系数成立，不需要任何 pivot。
    if not target_poly:
        if time.monotonic() > deadline:
            _diag('deadline', pivots=0, stage='zero_target')
            return None
        _diag('success', pivots=0, zero_target=True)
        return [Fraction(0)] * count

    # 单项式顺序：先目标后各生成元，完全确定性。
    monomials = dict.fromkeys(target_poly)
    for poly in gens:
        monomials.update(dict.fromkeys(poly))
    position = {key: i for i, key in enumerate(monomials)}

    # 转置成行：row_entries[i] 是该单项式在各生成元中的系数。
    row_entries = [{} for _ in monomials]
    for j, poly in enumerate(gens):
        for key, value in poly.items():
            row_entries[position[key]][j] = value

    # 化简方程行：整行缩放为本原整数行，使右端非负；
    # 全零生成元列不进入矩阵（其系数必为 0），全零行若右端
    # 非零则无解、若右端为零则冗余；完全相同的行只保留一行。
    rows = []
    seen_rows = set()
    for i, key in enumerate(monomials):
        entries = row_entries[i]
        rhs = target_poly.get(key, Fraction(0))
        if not entries:
            if rhs:
                _diag('missing_monomial', pivots=0, monomial=key)
                return None  # 该单项式无任何生成元能产生
            continue
        scale = 1
        for value in entries.values():
            scale = lcm(scale, value.denominator)
        scale = lcm(scale, rhs.denominator)
        entries = {j: value * scale for j, value in entries.items()}
        rhs = rhs * scale
        common = abs(rhs.numerator)
        for value in entries.values():
            common = gcd(common, abs(value.numerator))
        if common > 1:
            entries = {j: value / common for j, value in entries.items()}
            rhs = rhs / common
        if rhs < 0:
            entries = {j: -value for j, value in entries.items()}
            rhs = -rhs
        signature = (rhs, tuple(sorted(entries.items())))
        if signature not in seen_rows:
            seen_rows.add(signature)
            rows.append((rhs, entries))

    height = len(rows)
    if height == 0:
        _diag('other', pivots=0, detail='no_rows')
        return None  # 目标非零但已无方程行（防御性）

    # 稀疏列：结构列按原生成元顺序，之后是每行一个人工变量。
    columns_by_gen = [dict() for _ in range(count)]
    rhs_list = []
    for i, (rhs, entries) in enumerate(rows):
        rhs_list.append(rhs)
        for j, value in entries.items():
            columns_by_gen[j][i] = value
    kept_gens = []
    columns = []
    for j in range(count):
        if columns_by_gen[j]:
            kept_gens.append(j)
            columns.append(tuple(sorted(columns_by_gen[j].items())))
    structural = len(columns)
    total_vars = structural + height
    columns.extend(((i, Fraction(1)),) for i in range(height))
    costs = [0] * structural + [1] * height  # Phase I：最小化人工变量和

    # 人工变量初始基：B=I，B^{-1}=I，基本解即缩放后的右端。
    basis = list(range(structural, total_vars))
    is_basic = [False] * total_vars
    for var in basis:
        is_basic[var] = True
    inverse = [[Fraction(1) if i == k else Fraction(0)
                for k in range(height)] for i in range(height)]
    basic_values = [Fraction(v) for v in rhs_list]

    pivots = 0
    while True:
        if time.monotonic() > deadline:
            _diag('deadline', pivots=pivots, height=height, structural=structural)
            return None

        # 对偶向量 y^T = c_B^T B^{-1}（只有基本人工变量贡献）。
        dual = [Fraction(0)] * height
        for row, var in enumerate(basis):
            if var >= structural:
                inv_row = inverse[row]
                for k in range(height):
                    if inv_row[k]:
                        dual[k] += inv_row[k]

        # Bland 进基：最小下标的负约化费用变量（最小化问题）。
        entering = None
        for j in range(total_vars):
            if is_basic[j]:
                continue
            reduced = Fraction(costs[j])
            for i, value in columns[j]:
                if dual[i]:
                    reduced -= dual[i] * value
            if reduced < 0:
                entering = j
                break
        if entering is None:
            break  # Phase I 最优

        # 方向 d = B^{-1} A_j（用稀疏列计算）。
        direction = [Fraction(0)] * height
        for i, value in columns[entering]:
            for k in range(height):
                entry = inverse[k][i]
                if entry:
                    direction[k] += value * entry

        # Bland 出基：最小比值；平局取基本变量下标最小者，
        # 与 Bland 进基规则一起保证不循环（含退化情形）。
        leaving = None
        best_ratio = None
        best_var = None
        for i in range(height):
            if direction[i] > 0:
                ratio = basic_values[i] / direction[i]
                if (best_ratio is None or ratio < best_ratio
                        or (ratio == best_ratio and basis[i] < best_var)):
                    best_ratio = ratio
                    best_var = basis[i]
                    leaving = i
        if leaving is None:
            _diag('other', pivots=pivots, detail='phase1_no_leaving',
                  height=height, structural=structural)
            return None  # Phase I 有下界，不应发生；按未知返回

        if pivots >= max_pivots:
            _diag('pivot_limit', pivots=pivots, max_pivots=max_pivots,
                  height=height, structural=structural)
            return None
        pivots += 1

        # Eta 更新 B^{-1} 与基本解（精确算术，无数值漂移）。
        pivot = direction[leaving]
        theta = basic_values[leaving] / pivot
        new_row = [value / pivot for value in inverse[leaving]]
        for i in range(height):
            if i == leaving or not direction[i]:
                continue
            factor = direction[i]
            basic_values[i] -= factor * theta
            inv_row = inverse[i]
            for k in range(height):
                if new_row[k]:
                    inv_row[k] -= factor * new_row[k]
        inverse[leaving] = new_row
        basic_values[leaving] = theta
        is_basic[basis[leaving]] = False
        basis[leaving] = entering
        is_basic[entering] = True

    # 最优值大于零即原方程无非负解；人工变量在基中取零值
    # 对应冗余行，不影响结构变量给出可行解。
    if any(var >= structural and basic_values[row] > 0
           for row, var in enumerate(basis)):
        if diag is not None:
            positive = [basic_values[row] for row, var in enumerate(basis)
                        if var >= structural and basic_values[row] > 0]
            _diag('phase1_optimum_positive_artificial', pivots=pivots,
                  height=height, structural=structural,
                  artificial_positive_count=len(positive),
                  artificial_sum=str(sum(positive, Fraction(0))))
        return None

    result = [Fraction(0)] * count
    for row, var in enumerate(basis):
        if var < structural:
            result[kept_gens[var]] = Fraction(basic_values[row])

    if time.monotonic() > deadline:
        _diag('deadline', pivots=pivots, stage='before_verify',
              height=height, structural=structural)
        return None
    if not _verify(target_poly, gens, result):
        _diag('other', pivots=pivots, detail='verify_failed',
              height=height, structural=structural)
        return None
    _diag('success', pivots=pivots, height=height, structural=structural,
          artificial_positive_count=0)
    return result
