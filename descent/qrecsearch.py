"""递归见证搜索（搜索侧）：从一般多项式约束自主推断递推矩阵。

契约与核验端 ``descent/qrecurrence.py`` 一致：目标恰为
``ForAll(n, Exists(w1, ..., Exists(wm, body)))``，body 为整系数
``=``/``>=``/``>`` 原子合取、无自由参数，域 natural/positive，
且仅 ``gamma=()``、``params=()``。节点恰为
``{'rule': 'recursive_witness', 'mode', 'k', 'base', 'steps'}``，
stride 基例覆盖 l..l+k-1 且单步 n->n+k，radix 基例仅 l 且 k 步
按序 r=0..k-1 映射 n->l+k*(n-l)+r；矩阵每行
``[常数, 旧n系数, 旧w1系数, ...]``。

本模块只负责生成候选，不重复实现核验：候选矩阵先用具体元组对
做精确剪枝（矩阵须把每个旧元组映到对应新元组），再组装完整节点
调用可信 ``qrecurrence.verify`` 严格核验，通过才返回。线性求解
复用 qjoint 的参数化解；逐点见证由 w-仿射等式参数化或有界盒
枚举得到。无题目名/变量名/预置矩阵依赖；搜索失败只是 UNKNOWN
侧信息，绝不构成反例。

已核验证书的前向构造入口为 ``evaluate_certificate(cert, n_value)``：
cert 可为 qcheck 证书 dict 或其 JSON 文件路径，内部以 cert 的
goal/given/domain 经 compile_context + qformula.prepare 得到
wrapped ForAll 目标，并用 qcheck.verify 绑定原题复核后调用
``evaluate``；``evaluate`` 本身的 goal_f 仍须是 prepare 后的
ForAll（含隐式全称的原题不可直接传未包装的 Exists）。
"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from itertools import product
from pathlib import Path

from .qformula import (Atom, And, Exists, ForAll, compile_context,
                       parse_formula, parse_given, poly_vars, prepare)
from .qjoint import _solve_parametric
from .statement import TooLarge
from .statement import evaluate as _poly_eval

MAX_WITNESSES = 4
MAX_ATOMS = 8
MAX_COEFF_ABS = 16
STRIDE_KS = tuple(range(1, 13))
RADIX_KS = tuple(range(2, 9))
_BASE_LIMIT = 80000
_FIT_CHECK_LIMIT = 250
_DIRECT_CHECK_LIMIT = 1000
_CANDIDATES_PER_STEP = 12
_VERIFY_COMBO_LIMIT = 200
_RELATION_LIMIT = 4000


class _RecTimeout(Exception):
    pass


class _RecCap(Exception):
    pass


class _FitExhausted(Exception):
    pass


def _check_deadline(deadline):
    if deadline is not None and time.monotonic() > deadline:
        raise _RecTimeout()


def lower_bound(domain):
    return 1 if domain == 'positive' else 0


# ----------------------------------------------------------------------
# 目标形状（搜索侧推断用；结构合法性由可信核验端裁决）
# ----------------------------------------------------------------------

class _Shape:
    __slots__ = ('n_var', 'w_vars', 'atoms', 'eqs')

    def __init__(self, n_var, w_vars, atoms):
        self.n_var = n_var
        self.w_vars = tuple(w_vars)
        self.atoms = tuple(atoms)
        self.eqs = [a.p for a in atoms if a.op == '=']

    @property
    def m(self):
        return len(self.w_vars)


def parse_shape(goal_f):
    """返回 (_Shape, None) 或 (None, 原因)，原因区分不适用情形。"""
    if not isinstance(goal_f, ForAll):
        return None, 'shape_not_forall_exists'
    n_var, body, w_vars = goal_f.var, goal_f.body, []
    while isinstance(body, Exists):
        w_vars.append(body.var)
        body = body.body
    if not w_vars:
        return None, 'no_witness_vars'
    if len(set([n_var] + w_vars)) != 1 + len(w_vars):
        return None, 'rebound_vars'
    if len(w_vars) > MAX_WITNESSES:
        return None, 'too_many_witnesses'
    atoms = []

    def collect(f):
        if isinstance(f, And):
            return collect(f.left) and collect(f.right)
        if isinstance(f, Atom):
            atoms.append(f)
            return True
        return False

    if not collect(body):
        return None, 'body_not_conjunction'
    if not atoms or len(atoms) > MAX_ATOMS:
        return None, 'atom_count'
    allowed = {n_var} | set(w_vars)
    for a in atoms:
        if a.op not in ('=', '>=', '>') or a.modulus != 0:
            return None, 'unsupported_atom'
        if any(v.denominator != 1 for v in a.p.values()):
            return None, 'noninteger_coeff'
        if not set(poly_vars(a.p)) <= allowed:
            return None, 'params_present'
    return _Shape(n_var, w_vars, atoms), None


def _holds_at(shape, n_val, tup, domain):
    if any(v < lower_bound(domain) for v in tup):
        return False
    env = {shape.n_var: Fraction(n_val)}
    for v, val in zip(shape.w_vars, tup):
        env[v] = Fraction(val)
    for a in shape.atoms:
        val = _poly_eval(a.p, env)
        if a.op == '=' and val != 0:
            return False
        if a.op == '>=' and val < 0:
            return False
        if a.op == '>' and val <= 0:
            return False
    return True


def _trusted_verify(node, goal_f, domain):
    """调用核验端 qrecurrence.verify；导入失败直接暴露，不静默忽略。"""
    from . import qrecurrence
    return qrecurrence.verify(node, (), (), goal_f, domain) is True


def _apply(matrix, n_val, tup):
    vals = (n_val,) + tuple(tup)
    return tuple(row[0] + sum(c * v for c, v in zip(row[1:], vals))
                 for row in matrix)


def _matches(matrix, pairs):
    """具体点对剪枝：矩阵须把每个旧元组精确映到对应新元组。"""
    return all(_apply(matrix, n_old, old) == new
               for n_old, old, new in pairs)


# ----------------------------------------------------------------------
# 逐点见证元组（缓存为每次搜索调用的局部字典）
# ----------------------------------------------------------------------

def _box_bound(m):
    return {1: 80, 2: 24, 3: 12, 4: 8}.get(m, 6)


def _solutions_at(shape, domain, n_val, cnt, cache, deadline, keep=6):
    if n_val in cache:
        return cache[n_val]
    _check_deadline(deadline)
    l = lower_bound(domain)
    w_vars = list(shape.w_vars)
    wset = set(w_vars)
    sols = []
    affine = bool(shape.eqs)
    rows_eq, rhs_eq = [], []
    if affine:
        for p in shape.eqs:
            row = [Fraction(0)] * shape.m
            const = Fraction(0)
            for mono_key, coeff in p.items():
                wpart = ''.join(ch for ch in mono_key if ch in wset)
                base = coeff * Fraction(n_val) ** mono_key.count(shape.n_var)
                if len(wpart) > 1:
                    affine = False
                    break
                if wpart:
                    row[w_vars.index(wpart)] += base
                else:
                    const += base
            if not affine:
                break
            rows_eq.append(row)
            rhs_eq.append(-const)
    if affine and shape.eqs:
        got = _solve_parametric(rows_eq, rhs_eq, shape.m)
        if got is None:
            cache[n_val] = []
            return []
        particular, null_basis = got
        if len(null_basis) <= 3:
            pool = (0, 1, -1, 2, -2, 3, -3, 4, 5, 6, 7, 8)
            combos = list(product(pool, repeat=len(null_basis))) if null_basis else [()]
            combos.sort(key=lambda t: (sum(abs(x) for x in t), t))
            for combo in combos[:1500]:
                _check_deadline(deadline)
                if cnt['base_attempts'] >= _BASE_LIMIT:
                    raise _RecCap()
                cnt['base_attempts'] += 1
                vec = list(particular)
                for t, basis in zip(combo, null_basis):
                    if t:
                        vec = [a + t * b for a, b in zip(vec, basis)]
                if any(v.denominator != 1 for v in vec):
                    continue
                tup = tuple(int(v) for v in vec)
                if _holds_at(shape, n_val, tup, domain):
                    sols.append(tup)
            if sols:
                sols.sort(key=lambda t: (max((abs(v - l) for v in t), default=0),
                                         sum(abs(v - l) for v in t), t))
                cache[n_val] = sols[:keep]
                return cache[n_val]
    bound = _box_bound(shape.m)
    cands = list(product(*[range(l, l + bound + 1)] * shape.m))
    if len(cands) <= 20000:
        cands.sort(key=lambda t: (max((v - l for v in t), default=0),
                                  sum(v - l for v in t), t))
    for tup in cands:
        _check_deadline(deadline)
        if cnt['base_attempts'] >= _BASE_LIMIT:
            raise _RecCap()
        cnt['base_attempts'] += 1
        if _holds_at(shape, n_val, tup, domain):
            sols.append(tup)
            if len(sols) >= keep and len(cands) > 20000:
                break
    sols.sort(key=lambda t: (max((abs(v - l) for v in t), default=0),
                             sum(abs(v - l) for v in t), t))
    cache[n_val] = sols[:keep]
    return cache[n_val]


def _solution_pairs(shape, domain, cnt, cache, deadline, trans):
    """trans: [(n_old, n_new)]；用各点首个见证元组组成的剪枝点对。"""
    pairs = []
    for n_old, n_new in trans:
        old = _solutions_at(shape, domain, n_old, cnt, cache, deadline)
        new = _solutions_at(shape, domain, n_new, cnt, cache, deadline)
        if not old or not new:
            continue
        pairs.append((n_old, old[0], new[0]))
    return pairs


# ----------------------------------------------------------------------
# 由元组对拟合候选矩阵（仅剪枝通过；严格核验在组装节点后统一调用）
# ----------------------------------------------------------------------

def _row_candidates(pairs, row_idx, cap=4):
    rows = [[Fraction(1), Fraction(n_old)] + [Fraction(v) for v in t]
            for n_old, t, _ in pairs]
    rhs = [Fraction(new[row_idx]) for _, _, new in pairs]
    got = _solve_parametric(rows, rhs, 2 + len(pairs[0][1]))
    if got is None:
        return []
    particular, null_basis = got
    if not null_basis:
        combos = [()]
    else:
        pool = (0, 1, -1, 2, -2, 3, -3) if len(null_basis) <= 2 else (0, 1, -1, 2, -2)
        combos = list(product(pool, repeat=len(null_basis)))
        combos.sort(key=lambda t: (sum(abs(x) for x in t), t))
        combos = combos[:300]
    out, seen = [], set()
    for combo in combos:
        vec = list(particular)
        for t, basis in zip(combo, null_basis):
            if t:
                vec = [a + t * b for a, b in zip(vec, basis)]
        if any(v.denominator != 1 or abs(v) > MAX_COEFF_ABS for v in vec):
            continue
        cand = tuple(int(v) for v in vec)
        if cand not in seen:
            seen.add(cand)
            out.append(cand)
    out.sort(key=lambda r: (sum(abs(x) for x in r), r))
    return out[:cap]


def _fit_candidates(shape, domain, deadline, cnt, cache, positions,
                    fit_pairs, all_pairs):
    """DFS 指派各位置元组、拟合矩阵，返回通过全部具体点对剪枝的矩阵列表。

    两道独立硬上限（均按本次调用计、超限抛内部 _FitExhausted 后
    返回已找到部分，故不阻断关系/直接枚举等后备来源）：
    其一，每进入一个赋值组合叶（idx==len(positions)）先计一次
    fit_attempt 并与 _FIT_CHECK_LIMIT 比较，此计数不受该叶行候选
    为空影响，避免无 deadline 时对多余采样点指数重复拟合；
    其二，枚举矩阵组合前另行计 transforms 并与同一数值界比较
    （保留原有组合界）。相同 fit_pairs 的行候选结果（含空结果）
    缓存复用，不同赋值仅在额外采样位置不同亦不重复求解，
    逐点解与已找到矩阵均去重。
    """
    sol_lists = {}
    for pos in positions:
        sols = _solutions_at(shape, domain, pos, cnt, cache, deadline)
        if not sols:
            return []
        uniq = []
        for tup in sols:
            if tup not in uniq:
                uniq.append(tup)
        sol_lists[pos] = uniq[:3]
    assign, found, checked, combo_checked = {}, [], [0], [0]
    fit_cache = {}

    def rec(idx):
        _check_deadline(deadline)
        if len(found) >= _CANDIDATES_PER_STEP:
            return
        if idx == len(positions):
            if checked[0] >= _FIT_CHECK_LIMIT:
                raise _FitExhausted()
            checked[0] += 1
            cnt['fit_attempts'] += 1
            fit_key = tuple(fit_pairs(assign))
            per_row = fit_cache.get(fit_key)
            if per_row is None:
                per_row = [_row_candidates(list(fit_key), i)
                           for i in range(shape.m)]
                fit_cache[fit_key] = per_row
            if any(not r for r in per_row):
                return
            pairs_all = all_pairs(assign)
            for combo in product(*per_row):
                if len(found) >= _CANDIDATES_PER_STEP:
                    return
                if combo_checked[0] >= _FIT_CHECK_LIMIT:
                    raise _FitExhausted()
                combo_checked[0] += 1
                cnt['transforms'] += 1
                matrix = [list(r) for r in combo]
                if _matches(matrix, pairs_all) and matrix not in found:
                    found.append(matrix)
            return
        pos = positions[idx]
        for tup in sol_lists[pos]:
            assign[pos] = tup
            rec(idx + 1)
            del assign[pos]
            if len(found) >= _CANDIDATES_PER_STEP:
                return

    try:
        rec(0)
    except _FitExhausted:
        pass
    return found


def _direct_candidates(shape, deadline, cnt, prune_pairs):
    """稀疏仿射行枚举兜底：行池按贴近单旧分量变换排序，限界收集。"""
    m = shape.m
    pools = []
    for i in range(m):
        pool = set()
        for j in range(m):
            for a_n in (0, 1, -1, 2):
                for c in (0, 1, -1, 2, 3):
                    row = [0] * (m + 2)
                    row[0], row[1] = c, a_n
                    row[2 + j] = 1
                    pool.add(tuple(row))
        for a_n in (0, 1, -1, 2, 3):
            for c in range(-2, 6):
                row = [0] * (m + 2)
                row[0], row[1] = c, a_n
                pool.add(tuple(row))
        for j1 in range(m):
            for j2 in range(j1 + 1, m):
                for s in ((1, 1), (1, -1), (-1, 1)):
                    for a_n in (0, 1, -1):
                        for c in (0, 1, 2):
                            row = [0] * (m + 2)
                            row[0], row[1] = c, a_n
                            row[2 + j1], row[2 + j2] = s
                            pool.add(tuple(row))
        pools.append(sorted(pool, key=lambda r, i=i: (
            0 if r[2 + i] == 1 and sum(1 for x in r[2:] if x) == 1 else 1,
            sum(abs(x) for x in r), r)))
    chosen, found, checked = [], [], [0]

    def rec(idx):
        _check_deadline(deadline)
        if len(found) >= _CANDIDATES_PER_STEP:
            return
        if idx == m:
            if checked[0] >= _DIRECT_CHECK_LIMIT:
                raise _FitExhausted()
            checked[0] += 1
            cnt['transforms'] += 1
            matrix = [list(r) for r in chosen]
            if _matches(matrix, prune_pairs):
                found.append(matrix)
            return
        for row in pools[idx]:
            chosen.append(row)
            rec(idx + 1)
            chosen.pop()
            if len(found) >= _CANDIDATES_PER_STEP:
                return

    try:
        rec(0)
    except _FitExhausted:
        pass
    return found


def _verified_node(node, goal_f, domain):
    return _trusted_verify(node, goal_f, domain)


def _relation_candidates(shape, domain, cnt, cache, deadline):
    """保持纯见证关系的小整数线性变换候选（另行来源，原拟合失败才用）。

    纯见证关系指多项式不含外层变量 n 的原子。枚举不提高总上限
    _RELATION_LIMIT，按维数自适应两阶段：
    A) 非负稀疏矩阵按总和递增（非负系数在域内直接保下界），总和
       上限由「和<=S 的非负矩阵数 C(S+d,d) 不超过阶段额度」定出，
       即按最大项递增覆盖、额度用满为止；
    B) 剩余额度补有符号小系数矩阵（元素 -2..2，总和<=2m+3）。
    两阶段去重共享同一检查计数；只保留在已求样本上保持全部纯
    见证关系、域内且至少一样本严格增长的矩阵，返回完整步矩阵
    行 [0, 0, A 行...]。这只是候选剪枝，仍由 qrecurrence 核验。
    """
    from math import comb
    rel = [a for a in shape.atoms if shape.n_var not in poly_vars(a.p)]
    if not rel:
        return [], 'no_witness_only_relation'
    l = lower_bound(domain)
    samples = []
    for nv in range(l, l + 5):
        for tup in _solutions_at(shape, domain, nv, cnt, cache, deadline)[:2]:
            if tup not in samples:
                samples.append(tup)
    if not samples:
        return [], 'no_samples'
    m = shape.m
    d = m * m
    found, seen, checked = [], set(), [0]
    exhausted = [False]
    flat = [0] * d

    def try_flat():
        key = tuple(flat)
        if key in seen:
            return
        if checked[0] >= _RELATION_LIMIT:
            exhausted[0] = True
            return
        if (checked[0] + 1) % 64 == 0:
            _check_deadline(deadline)
        seen.add(key)
        checked[0] += 1
        cnt['relation_attempts'] += 1
        cnt['transforms'] += 1
        rows = [flat[i * m:(i + 1) * m] for i in range(m)]
        growth = False
        for tup in samples:
            new = tuple(sum(rows[i][j] * tup[j] for j in range(m))
                        for i in range(m))
            if any(v < l for v in new):
                return
            env = {v: Fraction(x) for v, x in zip(shape.w_vars, new)}
            for a in rel:
                val = _poly_eval(a.p, env)
                if a.op == '=' and val != 0:
                    return
                if a.op == '>=' and val < 0:
                    return
                if a.op == '>' and val <= 0:
                    return
            if sum(v - l for v in new) > sum(v - l for v in tup):
                growth = True
        if growth:
            found.append([[0, 0] + list(r) for r in rows])

    def done():
        return len(found) >= _CANDIDATES_PER_STEP or exhausted[0]

    def gen_nonneg(pos, remaining):
        if done():
            return
        if pos == d:
            if remaining == 0:
                try_flat()
            return
        for v in range(remaining + 1):
            flat[pos] = v
            gen_nonneg(pos + 1, remaining - v)
            if done():
                return

    budget_a = (3 * _RELATION_LIMIT) // 5
    smax_a = 0
    while comb(smax_a + 1 + d, d) <= budget_a:
        smax_a += 1
    for total in range(smax_a + 1):
        gen_nonneg(0, total)
        if done() or checked[0] >= budget_a:
            break

    def gen_signed(pos, remaining):
        if done():
            return
        if pos == d:
            if remaining == 0:
                try_flat()
            return
        for v in (0, 1, -1, 2, -2):
            if abs(v) > remaining:
                continue
            flat[pos] = v
            gen_signed(pos + 1, remaining - abs(v))
            if done():
                return

    if not done():
        for total in range(2 * m + 4):
            gen_signed(0, total)
            if done():
                break
    return found, ('searched_limit' if exhausted[0] else 'searched')


# ----------------------------------------------------------------------
# 求值入口：先调用可信核验，再按 max_steps 向前构造
# ----------------------------------------------------------------------

def evaluate(node, goal_f, domain, n_value, max_steps=10000):
    """先经 qrecurrence.verify 核验节点，再构造 n 处的见证元组。

    goal_f 必须是 qformula.prepare 后的 wrapped_goal（ForAll 形状，
    见 parse_shape）；含隐式全称的原题文本先经 compile_context +
    prepare 包装，或直接使用 evaluate_certificate 从证书读取。
    多项式数值求值用 statement.evaluate 的别名 _poly_eval，本函数名
    不遮蔽它。步数超过上限、n 不在域内或核验不通过抛 ValueError。
    """
    if type(n_value) is not int or type(max_steps) is not int or max_steps < 0:
        raise ValueError('n_value/max_steps 须为整数')
    shape, reason = parse_shape(goal_f)
    if shape is None:
        raise ValueError(f'目标形状不适用：{reason}')
    _trusted_verify(node, goal_f, domain)
    l = lower_bound(domain)
    if n_value < l:
        raise ValueError('n 不在变量域内')
    k, mode = node['k'], node['mode']
    if mode == 'stride':
        idx = (n_value - l) % k
        steps = (n_value - l) // k
        if steps > max_steps:
            raise ValueError('步数超过上限')
        tup, n_cur = tuple(node['base'][idx]), l + idx
        for _ in range(steps):
            tup = _apply(node['steps'][0], n_cur, tup)
            n_cur += k
    else:
        tup = tuple(node['base'][0])
        if n_value == l:
            return tup
        digits, x = [], n_value - l
        while x:
            digits.append(x % k)
            x //= k
        digits.reverse()
        if len(digits) > max_steps:
            raise ValueError('步数超过上限')
        n_cur = l
        for r in digits:
            tup = _apply(node['steps'][r], n_cur, tup)
            n_cur = l + k * (n_cur - l) + r
    if not _holds_at(shape, n_value, tup, domain):
        raise ValueError('构造结果不满足正文')
    return tup


def evaluate_certificate(cert, n_value, max_steps=10000):
    """从已核验全证书前向构造 n 处的见证元组（公开简易入口）。

    cert 为 qcheck 证书 dict（字段恰 goal/given/domain/proof，
    proof 恰 kind='proved' 且树为 rule='recursive_witness' 的节点），
    或指向该 JSON 的路径。内部以 cert 的 goal/given/domain 为原题，
    经 compile_context 解析、prepare 包装出 ForAll 的 wrapped_goal，
    并以 qcheck.verify(goal, cert, given, domain) 绑定原题复核；
    前提/自由参数非空、非递归证书、篡改证书均抛 ValueError。
    通过后委托 evaluate(tree, wrapped, domain, n_value)。
    """
    if isinstance(cert, (str, Path)):
        try:
            cert = json.loads(Path(cert).read_text(encoding='utf-8'))
        except (OSError, ValueError) as e:
            raise ValueError(f'证书文件无法读取：{e}') from None
    if not isinstance(cert, dict) or set(cert) != {'goal', 'given', 'domain', 'proof'}:
        raise ValueError('证书字段不合法，须为 goal/given/domain/proof')
    goal, given, domain = cert['goal'], cert['given'], cert['domain']
    if not isinstance(goal, str) or not isinstance(given, str) \
            or not isinstance(domain, str):
        raise ValueError('证书 goal/given/domain 应为文本')
    proof = cert['proof']
    if not isinstance(proof, dict) or set(proof) != {'kind', 'tree'} \
            or proof.get('kind') != 'proved':
        raise ValueError('须为 proved 证明证书')
    tree = proof['tree']
    if not isinstance(tree, dict) or tree.get('rule') != 'recursive_witness':
        raise ValueError('非递归见证证书：proof.tree.rule 须为 recursive_witness')
    encoded, premises, _ = compile_context(goal, given)
    gamma, wrapped, params, _wrapped_vars = prepare(
        parse_formula(encoded), parse_given(premises))
    if gamma or params:
        raise ValueError('递归见证不接受额外前提或自由参数')
    from . import qcheck
    if qcheck.verify(goal, cert, given=given, domain=domain) is not True:
        raise ValueError('证书核验未通过')
    return evaluate(tree, wrapped, domain, n_value, max_steps=max_steps)


# ----------------------------------------------------------------------
# 主搜索入口
# ----------------------------------------------------------------------

def search(goal_f, domain='natural', deadline=None, stats=None,
           modes=('stride', 'radix')):
    """返回经可信核验的 recursive_witness 节点或 None。

    stats 字典写入 attempted/reason/mode/k 与计数
    (transforms/base_attempts/fit_attempts)。modes 仅供消融。
    失败只是当前限额内未找到，不构成任何否定结论。
    """
    info = stats if isinstance(stats, dict) else {}
    cnt = {'transforms': 0, 'base_attempts': 0, 'fit_attempts': 0,
           'relation_attempts': 0}
    rel_state = {'status': 'not_run'}

    def finish(node, reason, attempted, mode=None, k=None):
        info.update(attempted=attempted, reason=reason, mode=mode, k=k,
                    transforms=cnt['transforms'],
                    base_attempts=cnt['base_attempts'],
                    fit_attempts=cnt['fit_attempts'],
                    relation_attempts=cnt['relation_attempts'],
                    relation_status=rel_state['status'])
        return node

    if domain not in ('natural', 'positive'):
        return finish(None, 'inapplicable:domain', False)
    shape, reason = parse_shape(goal_f)
    if shape is None:
        return finish(None, f'inapplicable:{reason}', False)
    l, n_pairs, extra = lower_bound(domain), max(shape.m + 2, 3), 2
    cache = {}   # 逐点解缓存严格局部于本次调用

    def stride_node(k, matrix):
        bases = []
        for i in range(k):
            sols = _solutions_at(shape, domain, l + i, cnt, cache, deadline)
            if not sols:
                return None
            bases.append(list(sols[0]))
        return {'rule': 'recursive_witness', 'mode': 'stride', 'k': k,
                'base': bases, 'steps': [matrix]}

    def radix_node(k, matrices):
        sols = _solutions_at(shape, domain, l, cnt, cache, deadline)
        if not sols:
            return None
        return {'rule': 'recursive_witness', 'mode': 'radix', 'k': k,
                'base': [list(sols[0])], 'steps': matrices}

    def try_nodes(make_nodes):
        """惰性拉取候选节点：每次可信核验前检查截止与实际核验次数，
        至多构造 _VERIFY_COMBO_LIMIT 个待验节点，不预建整个笛卡尔积。"""
        it = iter(make_nodes)
        tried = 0
        while tried < _VERIFY_COMBO_LIMIT:
            _check_deadline(deadline)
            try:
                node = next(it)
            except StopIteration:
                return None
            if node is None:
                continue
            tried += 1
            _check_deadline(deadline)
            try:
                if _verified_node(node, goal_f, domain):
                    return node
            except TooLarge:
                # 真实超界（statement.TooLarge 为 ValueError 子类）保守
                # 上抛至 search 外层记 resource_limit，不作普通候选拒绝
                # 静默吞没后重复试探。
                raise
            except ValueError:
                continue
        return None

    try:
        if 'stride' in modes:
            for k in STRIDE_KS:
                _check_deadline(deadline)

                def fit_pairs(assign, k=k):
                    return [(nv, assign[nv], assign[nv + k])
                            for nv in range(l, l + n_pairs)]

                def all_pairs(assign, k=k):
                    return [(nv, assign[nv], assign[nv + k])
                            for nv in range(l, l + n_pairs + extra)]

                starts = list(range(l, l + n_pairs + extra))
                positions = sorted(set(starts) | {nv + k for nv in starts})
                mats = _fit_candidates(shape, domain, deadline, cnt, cache,
                                       positions, fit_pairs, all_pairs)
                node = try_nodes(stride_node(k, m) for m in mats)
                if node is not None:
                    return finish(node, 'found', True, 'stride', k)
        if 'radix' in modes:
            for k in RADIX_KS:
                _check_deadline(deadline)
                per_r = []
                for r in range(k):
                    def fit_pairs(assign, k=k, r=r):
                        return [(nv, assign[nv], assign[l + k * (nv - l) + r])
                                for nv in range(l, l + n_pairs)]

                    def all_pairs(assign, k=k, r=r):
                        return [(nv, assign[nv], assign[l + k * (nv - l) + r])
                                for nv in range(l, l + n_pairs + extra)]

                    positions = sorted(
                        set(range(l, l + n_pairs + extra))
                        | {l + k * (nv - l) + r
                           for nv in range(l, l + n_pairs + extra)})
                    mats = _fit_candidates(shape, domain, deadline, cnt,
                                           cache, positions, fit_pairs,
                                           all_pairs)
                    if not mats:
                        per_r = None
                        break
                    per_r.append(mats[:4])
                if per_r is None:
                    continue
                node = try_nodes(radix_node(k, [list(c) for c in combo])
                               for combo in product(*per_r))
                if node is not None:
                    return finish(node, 'found', True, 'radix', k)
        # 关系保持来源（原拟合失败才用）：保持纯见证关系的小耦合
        # 线性变换在样本上剪枝后，组装 stride 节点交可信核验。
        if 'stride' in modes:
            mats, rel_state['status'] = _relation_candidates(
                shape, domain, cnt, cache, deadline)
            if mats:
                for k in STRIDE_KS:
                    _check_deadline(deadline)
                    node = try_nodes(stride_node(k, m) for m in mats)
                    if node is not None:
                        rel_state['status'] = 'found'
                        return finish(node, 'found', True, 'stride', k)
        # 稀疏枚举兜底：小 n 点对先剪枝，再组装节点可信核验
        if 'stride' in modes:
            for k in STRIDE_KS:
                _check_deadline(deadline)
                pairs = _solution_pairs(
                    shape, domain, cnt, cache, deadline,
                    [(nv, nv + k) for nv in range(l, l + 3)])
                mats = _direct_candidates(shape, deadline, cnt, pairs)
                node = try_nodes(stride_node(k, m) for m in mats)
                if node is not None:
                    return finish(node, 'found', True, 'stride', k)
        if 'radix' in modes:
            for k in RADIX_KS:
                _check_deadline(deadline)
                per_r = []
                for r in range(k):
                    pairs = _solution_pairs(
                        shape, domain, cnt, cache, deadline,
                        [(nv, l + k * (nv - l) + r) for nv in range(l, l + 3)])
                    mats = _direct_candidates(shape, deadline, cnt, pairs)
                    if not mats:
                        per_r = None
                        break
                    per_r.append(mats[:4])
                if per_r is None:
                    continue
                node = try_nodes(radix_node(k, [list(c) for c in combo])
                               for combo in product(*per_r))
                if node is not None:
                    return finish(node, 'found', True, 'radix', k)
    except _RecTimeout:
        return finish(None, 'timeout', True)
    except _RecCap:
        return finish(None, 'resource_limit', True)
    except TooLarge:
        # 求解/求值真实超界：保守回退为未找到（UNKNOWN 侧），不吞
        # 普通 ValueError/RuntimeError 等逻辑错误。
        return finish(None, 'resource_limit:TooLarge', True)
    return finish(None, 'no_recurrence_found', True)
