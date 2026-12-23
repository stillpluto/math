"""通用递归见证的独立归纳核验（``recursive_witness``）。

本模块只重放证书，不生成矩阵、不调用搜索器，也不针对任何题目、
变量名、系数或递推答案：对任意按契约给出的仿射矩阵，逐项用形式
多项式恒等式与非负系数组合重放。机器不得在有限样本上推断。

契约。节点恰为::

    {'rule': 'recursive_witness', 'mode': 'stride'|'radix', 'k': 正整数,
     'base': [[整数, ...], ...], 'steps': [矩阵, ...]}

其中每个矩阵恰 ``m`` 行、每行恰 ``m+2`` 项
``[常数, 旧 n 系数, 旧 w1 系数, ..., 旧 wm 系数]``，生成新见证分量。
适用目标恰为 ``ForAll(n, Exists(w1, ... Exists(wm, body)))``
（``m>=1``，全部绑定变量互异），``body`` 仅含整系数 ``=``、``>=``、
``>`` 原子的合取且无作用域外自由变量；仅 ``natural``/``positive`` 域，
且首版只接受 ``gamma=()``、``params=()``（不给依赖 ``n`` 的额外假设，
不准引入额外归纳不变量）。矩阵与基例条目必须是真整数（``type is int``，
排除 ``bool``、浮点与字符串）。资源边界见各上限常量，超限拒绝。

记 ``l=0``（自然域）或 ``l=1``（正数域），并记
``P(n)`` 为「存在满足域 ``>=l`` 且 ``body`` 的见证」。基例用精确代入逐项
核验（正数域见证须 ``>=1``，不得以 ``0`` 冒充）。

覆盖与良序。

- ``stride``（``1<=k<=12``）：基例恰 ``k`` 个，覆盖
  ``n=l,...,l+k-1``；单个步矩阵传播 ``n -> n+k``。任一 ``N>=l`` 写
  ``N-l=qk+r``（``0<=r<k``），从基例 ``r`` 出发沿步进 ``q`` 次到达 ``N``，
  中间点均 ``>=l``。这是以 ``N-l`` 为度量的步长归纳。
- ``radix``（``2<=k<=8``）：基例恰一个，覆盖 ``n=l``；``k`` 个步矩阵按
  序 ``r=0,...,k-1`` 传播 ``n -> l+k*(n-l)+r``，全部步都须对一切
  ``n>=l`` 及一切满足 ``body`` 的旧见证成立。任一 ``N>l`` 令
  ``t=N-l>0``，带余除法 ``t=ks+r`` 给出前驱 ``n0=l+s<N``
  （``s<=t/k<t``）；而 ``n0>=l``。故对 ``N`` 用关于 ``N``（自然数良序）
  的强归纳：前驱 ``<N`` 已有见证，步传播给出 ``N`` 的见证。
  ``r=0,n=l`` 是自环 ``f(l)=l``：该步本身是同一 ``n`` 上「旧见证
  给出矩阵新见证」的初等蕴涵，形式证明时假设的只是任意旧见证，
  不假设结论本身；覆盖 ``n=l`` 由基例给出而不依赖该自环，故自环
  无损且不构成循环。``N>l`` 时 ``r=0`` 的前驱 ``l+(N-l)/k<N``，
  同样严格下降。

步传播的形式证明（充分条件，精确有理算术）。把旧变量平移到
``u_v=v-l>=0``：``shift`` 即以 ``u_v+l`` 同时代入。旧 ``>=`` 原子给出
``I>=0``、旧 ``>`` 原子经整值性给出 ``I=p-1>=0``、旧 ``=`` 原子给出
``E=0``（均在平移坐标下）。新见证、新 ``n`` 与各矩阵行同时代入后：

- 每个新见证须 ``>=l``，化为平移后 ``>=0``；
- 新等式 ``Q=0`` 须在平移坐标下是旧等式平移像的常数倍线性组合。
  ``qlinear.solve`` 只作系数候选：随后按原多项式独立复算组合并逐项
  比对 ``Q``，候选错误或类型异常即拒绝；
- 新不等式 ``Q>=0``（严格 ``>`` 化为平移后 ``Q-1>=0``，用到多项式在
  整数点取整值的初等事实）须有形如
  ``Q = sum_j lambda_j*I_j + sum_e mu_e*E_e + R``
  的证明，其中 ``lambda_j>=0``、``mu_e`` 任意有理常数、``R`` 的平移
  系数逐项非负（域 ``u_v>=0`` 的非负单项式）。等价为逐单项式
  ``sum lambda_j*I_j + sum mu_e*E_e <= Q`` 的精确有理线性可行性。
  单纯形（Bland 规则）只作候选搜索：最优时从基变量抽出有理点，
  再用输入原始行列直接验证非负性与逐行约束，异常拒绝——核验
  不只信 LP 布尔值。旧上界原子（如 ``C-w>=0``）本身即 ``I_j``，
  可被保留并参与该组合——这是 ``body`` 内部的已知事实，不是额外假设。

步假设恰为「旧见证在域内且满足 ``body``」：不得使用 ``body`` 与域
之外的任何 ``n`` 相关假设、预设上界或不变式（``gamma``/``params``
必须为空正是为此）。变量名、原子次序与等式左右方向均不影响结论：
``n`` 与 ``w_i`` 从目标绑定中读出，原子先展平为集合后处理。同时
代入用不冲突的新鲜字母作中介，避免变量捕获；非法假设、漏分支、
错误基例、非整系数、错误域或步不成立都拒绝。
"""
from __future__ import annotations

from fractions import Fraction
from string import ascii_letters

from .statement import ONE, add, evaluate, mono, replace
from .qformula import Atom, And, Exists, ForAll, check_domain, poly_vars
from .qlinear import solve as _qlinear_solve

_MAX_ATOMS = 48
_MAX_TOTAL_VARS = 12
_MAX_ENTRY_BITS = 128
_MAX_MONOMIAL_LEN = 64
_MAX_POLY_TERMS = 1024
_MAX_COEFF_BITS = 1024
_MAX_UNIVERSE = 1024
_MAX_LP_PRODUCT = 60000
_MAX_SIMPLEX_ITER = 10000
_MODES = ('stride', 'radix')


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _is_bounded_int(x):
    return type(x) is int and abs(x).bit_length() <= _MAX_ENTRY_BITS


def _subst_many(p, mapping):
    """同时代入：先把待替换变量改到新鲜字母，再换成目标多项式。

    新鲜字母不属于原多项式、映射键与映射值的变量，故不会捕获，
    也不会把已代入的目标式再次替换。
    """
    present = [v for v in mapping if v in ''.join(p)]
    if not present:
        return dict(p)
    forbidden = set(mapping) | set(poly_vars(p))
    for q in mapping.values():
        forbidden.update(poly_vars(q))
    fresh = [c for c in ascii_letters if c not in forbidden]
    _req(len(fresh) >= len(present), '没有可用的新鲜字母避免变量捕获')
    out = dict(p)
    for v, f in zip(present, fresh):
        out = replace(out, v, mono(f))
    for v, f in zip(present, fresh):
        out = replace(out, f, mapping[v])
    return out


def _shift(p, variables, l):
    """把变量 v 换为 u_v + l（同一字母在结果中表示平移变量）。"""
    if l == 0:
        return dict(p)
    mapping = {v: add(mono(v), ONE, l) for v in variables}
    return _subst_many(p, mapping)


def _in_span(target, basis):
    """target 是否为 basis 的常数倍线性组合。

    ``qlinear.solve`` 只给候选系数；随后按原 basis 多项式独立复算
    组合并与 target 逐项比对。候选缺失、长度/类型异常或复算不符
    一律 False（拒绝），不信任候选求解器本身。
    """
    if not target:
        return True
    if not basis:
        return False
    universe = set(target)
    for b in basis:
        universe.update(b)
    universe = sorted(universe)
    _req(len(universe) <= 4096, '单项式规模过大，拒绝核验')
    rows = [[b.get(mon, Fraction(0)) for b in basis] for mon in universe]
    rhs = [target.get(mon, Fraction(0)) for mon in universe]
    sol = _qlinear_solve(rows, rhs)
    if sol is None or len(sol) != len(basis):
        return False
    if any(type(c) is not Fraction for c in sol):
        return False
    total = {}
    for coeff, poly in zip(sol, basis):
        if coeff:
            total = add(total, poly, coeff)
    return total == target


def _lp_point_ok(point, rows, rhs):
    """用原始行列直接验证候选点：逐项 Fraction 非负且逐行满足约束。"""
    if len(rows) != len(rhs):
        return False
    ncols = len(rows[0]) if rows else len(point)
    if len(point) != ncols:
        return False
    if any(type(v) is not Fraction or v < 0 for v in point):
        return False
    for row, b in zip(rows, rhs):
        if len(row) != ncols:
            return False
        if sum((Fraction(c) * v for c, v in zip(row, point)),
               Fraction(0)) > Fraction(b):
            return False
    return True


def _lp_feasible(rows, rhs):
    """找 A x <= rhs, x>=0 的候选点并以原件验证（单纯形只作提议）。

    Phase I 字典法（Bland 进基/出基规则防循环），全程 Fraction。
    最优（人工变量和为 0）时从基变量抽出有理点，再用输入原始
    行列经 ``_lp_point_ok`` 验证；验证失败、不可行或迭代超限一律
    False（保守拒绝，不冒充）。接受只依据验证通过的点，不信布尔值。
    """
    if len(rows) != len(rhs):
        return False
    orig_rows = [[Fraction(v) for v in row] for row in rows]
    orig_rhs = [Fraction(b) for b in rhs]
    ncols = len(orig_rows[0]) if orig_rows else 0
    if any(len(r) != ncols for r in orig_rows):
        return False
    clean = []
    for row, b in zip(orig_rows, orig_rhs):
        if all(v == 0 for v in row):
            if b < 0:
                return False
            continue
        clean.append((row, b))
    if not clean:
        return _lp_point_ok([Fraction(0)] * ncols, orig_rows, orig_rhs)
    nvars = len(clean[0][0])
    nrows = len(clean)
    # 等式 M z = b2：z = (x, slack)，slack 系数随 b 符号取 ±1。
    mat, b2 = [], []
    for i, (row, b) in enumerate(clean):
        slack = [Fraction(0)] * nrows
        if b >= 0:
            slack[i] = Fraction(1)
            mat.append(list(row) + slack)
            b2.append(b)
        else:
            slack[i] = Fraction(-1)
            mat.append([-v for v in row] + slack)
            b2.append(-b)
    nz = nvars + nrows
    basis = list(range(nz, nz + nrows))      # 人工变量为初始基
    nonbasic = list(range(nz))
    abar = [list(r) for r in mat]            # x_B = bbar - Abar x_N
    bbar = list(b2)
    cbar = [-sum(mat[r][i] for r in range(nrows)) for i in range(nz)]
    f0 = sum(b2)                             # Phase I 目标：最小化人工变量和
    for _ in range(_MAX_SIMPLEX_ITER):
        entering_pos, entering_var = None, None
        for pos, var in enumerate(nonbasic):
            if cbar[pos] < 0 and (entering_var is None or var < entering_var):
                entering_pos, entering_var = pos, var
        if entering_pos is None:
            if f0 != 0:
                return False
            # 从基变量抽点（非基变量取 0），再用原始行列直接验证。
            point = [Fraction(0)] * nvars
            for var, val in zip(basis, bbar):
                if var < nvars:
                    point[var] = val
            return _lp_point_ok(point, orig_rows, orig_rhs)
        pivot_row, best_ratio, best_basic = None, None, None
        for r in range(nrows):
            a = abar[r][entering_pos]
            if a > 0:
                ratio = bbar[r] / a
                if (best_ratio is None or ratio < best_ratio
                        or (ratio == best_ratio and basis[r] < best_basic)):
                    pivot_row, best_ratio, best_basic = r, ratio, basis[r]
        if pivot_row is None:
            return False  # Phase I 目标下界为 0，不应无界；保守拒绝
        p = pivot_row
        apj = abar[p][entering_pos]
        bp = bbar[p]
        cj = cbar[entering_pos]
        leaving = basis[p]
        old_p_row = list(abar[p])
        new_abar = [list(r) for r in abar]
        new_bbar = list(bbar)
        new_bbar[p] = bp / apj
        for kk in range(len(nonbasic)):
            new_abar[p][kk] = (Fraction(1) / apj if kk == entering_pos
                               else old_p_row[kk] / apj)
        for r in range(nrows):
            if r == p:
                continue
            factor = abar[r][entering_pos]
            if factor:
                new_bbar[r] = bbar[r] - factor * bp / apj
                for kk in range(len(nonbasic)):
                    new_abar[r][kk] = (-factor / apj if kk == entering_pos
                                       else abar[r][kk]
                                       - factor * old_p_row[kk] / apj)
        f0 = f0 + cj * bp / apj
        new_cbar = list(cbar)
        for kk in range(len(nonbasic)):
            new_cbar[kk] = (-cj / apj if kk == entering_pos
                            else cbar[kk] - cj * old_p_row[kk] / apj)
        basis[p] = entering_var
        nonbasic[entering_pos] = leaving
        abar, bbar, cbar = new_abar, new_bbar, new_cbar
    return False


def _prove_nonneg(q, eqs, ineqs):
    """平移坐标下证 Q>=0：系数非负，或旧等式/不等式常数倍加非负余量。"""
    if not q:
        return True
    if all(v >= 0 for v in q.values()):
        return True
    eqs = [e for e in eqs if e]
    ineqs = [i for i in ineqs if i]
    if not eqs and not ineqs:
        return False
    universe = set(q)
    for p in eqs + ineqs:
        universe.update(p)
    universe = sorted(universe)
    _req(len(universe) <= _MAX_UNIVERSE, '单项式规模过大，拒绝核验')
    nvars = len(ineqs) + 2 * len(eqs)
    _req(len(universe) * (nvars + len(universe)) <= _MAX_LP_PRODUCT,
         '线性组合规模过大，拒绝核验')
    rows, rhs = [], []
    for mon in universe:
        rows.append([p.get(mon, Fraction(0)) for p in ineqs]
                    + [p.get(mon, Fraction(0)) for p in eqs]
                    + [-p.get(mon, Fraction(0)) for p in eqs])
        rhs.append(q.get(mon, Fraction(0)))
    return _lp_feasible(rows, rhs)


def _parse_goal(goal, domain):
    _req(isinstance(goal, ForAll), '目标必须是 ForAll(n, Exists(...))')
    n = goal.var
    _req(isinstance(n, str) and len(n) == 1 and n in ascii_letters,
         '全称变量必须是单个字母')
    ws = []
    cur = goal.body
    while isinstance(cur, Exists):
        ws.append(cur.var)
        cur = cur.body
    _req(1 <= len(ws) and len(ws) + 1 <= _MAX_TOTAL_VARS,
         '见证变量个数不合法')
    _req(all(isinstance(w, str) and len(w) == 1 and w in ascii_letters
             for w in ws), '见证变量必须是单个字母')
    _req(len(set(ws)) == len(ws) and n not in ws,
         '绑定变量必须互异（遮蔽/捕获拒绝）')
    atoms = []

    def collect(f):
        if isinstance(f, And):
            collect(f.left)
            collect(f.right)
        else:
            atoms.append(f)

    collect(cur)
    _req(1 <= len(atoms) <= _MAX_ATOMS, 'body 原子个数不合法')
    allowed = {n} | set(ws)
    out = []
    for at in atoms:
        _req(isinstance(at, Atom), 'body 只能含原子命题的合取')
        _req(type(at.modulus) is int and at.modulus == 0,
             'body 原子模数不合法')
        _req(at.op in ('=', '>=', '>'), 'body 只允许 =、>=、> 原子')
        raw = at.p
        _req(isinstance(raw, dict) and len(raw) <= _MAX_POLY_TERMS,
             'body 原子项数过大，拒绝核验')
        p = {}
        for mon, coeff in raw.items():
            _req(not isinstance(coeff, bool)
                 and isinstance(coeff, (int, Fraction)),
                 'body 原子系数类型不合法')
            v = Fraction(coeff)
            _req(v.denominator == 1
                 and abs(v.numerator).bit_length() <= _MAX_COEFF_BITS,
                 'body 原子必须为整系数多项式')
            if v:
                p[mon] = v
        _req(set(poly_vars(p)) <= allowed,
             'body 含有作用域外的自由变量')
        _req(all(len(mon) <= _MAX_MONOMIAL_LEN for mon in p),
             'body 单项式过长，拒绝核验')
        out.append((p, at.op))
    check_domain(domain, goal)
    return n, ws, out


def _check_base(row, nval, n, ws, atoms, l):
    _req(isinstance(row, list) and len(row) == len(ws),
         '基例向量长度不等于见证个数')
    env = {n: Fraction(nval)}
    for w, val in zip(ws, row):
        _req(_is_bounded_int(val), '基例见证必须是真整数')
        _req(val >= l, '基例见证不在变量域内')
        env[w] = Fraction(val)
    for p, op in atoms:
        v = evaluate(p, env)
        holds = v == 0 if op == '=' else (v >= 0 if op == '>=' else v > 0)
        _req(holds, '基例不满足 body（精确代入失败）')


def _matrix_polys(matrix, n, ws):
    _req(isinstance(matrix, list) and len(matrix) == len(ws),
         '步矩阵行数不等于见证个数')
    out = []
    for row in matrix:
        _req(isinstance(row, list) and len(row) == len(ws) + 2,
             '步矩阵行长不等于见证个数加二')
        _req(all(_is_bounded_int(x) for x in row),
             '步矩阵条目必须是真整数')
        p = {}
        if row[0]:
            p[''] = Fraction(row[0])
        if row[1]:
            p[n] = Fraction(row[1])
        for w, c in zip(ws, row[2:]):
            if c:
                p[w] = Fraction(c)
        out.append(p)
    return out


def _verify_inner(node, gamma, params, goal, domain):
    _req(isinstance(domain, str) and domain in ('natural', 'positive'),
         '递归见证只适用于自然数域或正整数域')
    l = 1 if domain == 'positive' else 0
    _req(isinstance(gamma, (tuple, list)) and len(gamma) == 0,
         '递归见证不接受额外前提（gamma 必须为空）')
    _req(isinstance(params, (tuple, list)) and len(params) == 0,
         '递归见证不接受自由参数（params 必须为空）')
    _req(isinstance(node, dict)
         and set(node) == {'rule', 'mode', 'k', 'base', 'steps'},
         '递归见证节点字段不合法')
    _req(node['rule'] == 'recursive_witness', '规则名不符')
    mode = node['mode']
    _req(mode in _MODES, 'mode 必须是 stride 或 radix')
    k = node['k']
    _req(type(k) is int, 'k 必须是真整数')
    if mode == 'stride':
        _req(1 <= k <= 12, 'stride 的 k 须在 1..12')
    else:
        _req(2 <= k <= 8, 'radix 的 k 须在 2..8')
    n, ws, atoms = _parse_goal(goal, domain)
    all_vars = [n] + list(ws)
    base = node['base']
    steps = node['steps']
    _req(isinstance(base, list) and isinstance(steps, list),
         'base 与 steps 必须是列表')
    if mode == 'stride':
        _req(len(base) == k, 'stride 基例必须恰覆盖 k 个起始值')
        _req(len(steps) == 1, 'stride 步矩阵必须恰一个')
        base_ns = [l + i for i in range(k)]
    else:
        _req(len(base) == 1, 'radix 基例必须恰一个（n=l）')
        _req(len(steps) == k, 'radix 步矩阵须按 r=0..k-1 恰 k 个')
        base_ns = [l]
    for row, nval in zip(base, base_ns):
        _check_base(row, nval, n, ws, atoms, l)

    # 旧假设（平移坐标）：等式 E=0、不等式 I>=0。body 上界原子亦在此列。
    eqs, ineqs = [], []
    for p, op in atoms:
        sp = _shift(p, all_vars, l)
        if op == '=':
            eqs.append(sp)
        elif op == '>=':
            ineqs.append(sp)
        else:
            ineqs.append(add(sp, ONE, -1))

    for idx, matrix in enumerate(steps):
        new_ws = _matrix_polys(matrix, n, ws)
        if mode == 'stride':
            n_new = add(mono(n), ONE, k)
        else:
            n_new = {}
            if k:
                n_new[n] = Fraction(k)
            const = l * (1 - k) + idx
            if const:
                n_new[''] = Fraction(const)
        # 每新见证 >= l。
        for pw in new_ws:
            goal_poly = add(pw, ONE, -l) if l else dict(pw)
            _req(_prove_nonneg(_shift(goal_poly, all_vars, l), eqs, ineqs),
                 '新见证的域下界无法形式证明')
        mapping = {n: n_new}
        mapping.update(zip(ws, new_ws))
        for p, op in atoms:
            q = _shift(_subst_many(p, mapping), all_vars, l)
            if op == '=':
                _req(_in_span(q, eqs),
                     '新等式不是旧等式的常数倍线性组合')
            elif op == '>=':
                _req(_prove_nonneg(q, eqs, ineqs),
                     '新不等式无法形式证明')
            else:
                _req(_prove_nonneg(add(q, ONE, -1), eqs, ineqs),
                     '新严格不等式无法形式证明')
    return True


def verify(node, gamma, params, goal, domain):
    """重放 recursive_witness 节点；成功返回 True，否则抛 ValueError。"""
    try:
        return _verify_inner(node, gamma, params, goal, domain) is True
    except _Bad as e:
        raise ValueError(str(e)) from None
    except ValueError:
        raise
    except Exception as e:  # 格式/类型错误统一拒绝
        raise ValueError(f'证书无法核验：{e}') from None
