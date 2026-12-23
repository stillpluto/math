"""嵌套存在量词的地面必要条件剪枝（搜索侧，只排除已计费候选，不产证明）。

背景：外层见证候选计费后，其实例若仍含内层存在量词，旧搜索会进入
笛卡尔枚举；错误的外层候选可能在（内层）候选耗尽全局 witness 预算
之前从未轮到后面的正确候选。本模块只在已确认可行的赋值上做检查：

- 调用方必须传入精确确认满足 gamma 的 envs（满足原变量域、覆盖
  gamma 全部前提自由变量，并以既有 _truth 只肯定证成口径逐个确认；
  严格/不可判定情形 _truth 不返回 True，该 env 不可用）。在某个
  这样的 env 下，内层合取义务的仿射等式系统不一致、由等式唯一
  确定的内层变量代回后某义务为假/越域、或单变量上下界矛盾，则该
  外层候选在这一点上无任何（有理）内层解，排除候选本身。它不是
  对原命题的否证，也不把目标上的存在量当作全称量。
- 无确认可行 env 时一律不排除、保留原搜索：不以样本不存在、
  也不以 gamma 原子两两不矛盾推断整组前提可行（符号层剪枝曾在
  前提无可行点时误剪正确候选，已删除）。有限样本只用于排除
  候选，从不作真值依据。

形状不符（无受支持合取原子、变量越界、规模超限、超时等）同样
保留原搜索。本模块不调用核验器、不生成证书节点、不改变任何
预算口径；成功/失败的最终结论仍由 qcheck 对原题重放。
"""
from __future__ import annotations

import time
from fractions import Fraction

from .qcheck import _holds_const
from .qformula import And, Atom, Exists, poly_vars

_MAX_CHAIN = 4
_MAX_LEAVES = 8
_MAX_TERMS = 40
_MAX_DEGREE = 12
_MAX_COEFF_BITS = 1024
_OPS = ('=', '>=', '>')


def _expired(deadline):
    return deadline is not None and time.monotonic() > deadline


def _clean(p):
    return {k: Fraction(v) for k, v in p.items() if v}


def _vars(p):
    return set(poly_vars(p))


def _bcount(mono_key, bset):
    return sum(1 for ch in mono_key if ch in bset)


def _affine(p, bset):
    return all(_bcount(m, bset) <= 1 for m in p)


def _too_big(p):
    if len(p) > _MAX_TERMS:
        return True
    for m, c in p.items():
        if len(m) > _MAX_DEGREE:
            return True
        c = Fraction(c)
        if c.numerator.bit_length() > _MAX_COEFF_BITS \
                or c.denominator.bit_length() > _MAX_COEFF_BITS:
            return True
    return False


def _flatten_and(f, out):
    if isinstance(f, And):
        _flatten_and(f.left, out)
        _flatten_and(f.right, out)
    else:
        out.append(f)


def _exists_conjuncts(f, out):
    """顶层合取（穿过 And）中的 Exists 公式；不进入其它联结词内部。"""
    if isinstance(f, And):
        _exists_conjuncts(f.left, out)
        _exists_conjuncts(f.right, out)
    elif isinstance(f, Exists):
        out.append(f)


def has_exists_conjunct(inst):
    out = []
    _exists_conjuncts(inst, out)
    return bool(out)


def collect_units(inst, params):
    """收集通过初步形状门控的内层存在合取单元。

    返回 [(chain, [(poly, op), ...]), ...]。正文按顶层 And 展平后
    只收录受支持的合取原子（op 仅 =/>/>=、无模数，变量只在 params
    与链变量内，规模有界），至多 _MAX_LEAVES 条；其余合取分量
    （析取/谓词/整除/不等式原子等）被忽略——受支持子集的必要条件
    对整个合取仍成立，故忽略是保守的（不扩大排除）。没有任何受
    支持原子的单元直接跳过（不排除候选）。
    """
    pset = set(params)
    found = []
    _exists_conjuncts(inst, found)
    units = []
    for node in found:
        chain, cur = [], node
        while isinstance(cur, Exists):
            chain.append(cur.var)
            cur = cur.body
        if not (1 <= len(chain) <= _MAX_CHAIN) or len(set(chain)) != len(chain):
            continue
        bset = set(chain)
        if bset & pset:
            continue
        leaves = []
        _flatten_and(cur, leaves)
        atoms = []
        for leaf in leaves:
            if len(atoms) >= _MAX_LEAVES:
                break
            if not isinstance(leaf, Atom) or leaf.modulus \
                    or leaf.op not in _OPS:
                continue
            p = _clean(leaf.p)
            if _too_big(p) or not _vars(p) <= (pset | bset):
                continue
            atoms.append((p, leaf.op))
        if atoms:
            units.append((tuple(chain), atoms))
    return units


def _rref(rows, rhs, ncols):
    """小规模精确 RREF：返回 (一致, {唯一确定列: 值})。"""
    aug = [list(rows[i]) + [rhs[i]] for i in range(len(rows))]
    pivots = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(aug)) if aug[i][c]), None)
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        pv = aug[r][c]
        if pv != 1:
            aug[r] = [x / pv for x in aug[r]]
        for i in range(len(aug)):
            if i != r and aug[i][c]:
                fac = aug[i][c]
                aug[i] = [a - fac * b for a, b in zip(aug[i], aug[r])]
        pivots.append(c)
        r += 1
        if r >= len(aug):
            break
    for i in range(r, len(aug)):
        if aug[i][ncols]:
            return False, {}
    determined = {}
    pivot_set = set(pivots)
    for c in pivots:
        i = pivots.index(c)
        if all(not aug[i][f] for f in range(ncols) if f not in pivot_set):
            determined[c] = aug[i][ncols]
    return True, determined


def _ground_poly(p, env, bset):
    out = {}
    for m, c in p.items():
        coeff = Fraction(c)
        rest = []
        for ch in m:
            if ch in bset:
                rest.append(ch)
            elif ch in env:
                coeff *= env[ch]
            else:
                return None
        key = ''.join(sorted(rest))
        out[key] = out.get(key, Fraction(0)) + coeff
    return {k: v for k, v in out.items() if v}


def _ground_unit(atoms, chain, env, domain):
    """单个已确认 env 下的必要条件检查；矛盾返回原因，否则 None。"""
    bset = set(chain)
    ground = []
    for p, op in atoms:
        gp = _ground_poly(p, env, bset)
        if gp is None:
            return None
        ground.append((gp, op))
    remaining = list(chain)
    current = ground
    for _round in range(len(chain) + 1):
        for gp, op in current:
            if not _vars(gp) and _holds_const(gp, op, 0) is False:
                return 'ground_const_false'
        rows, rhs = [], []
        for gp, op in current:
            if op != '=' or not _affine(gp, set(remaining)):
                continue
            rows.append([gp.get(v, Fraction(0)) for v in remaining])
            rhs.append(-gp.get('', Fraction(0)))
        consistent, determined = _rref(rows, rhs, len(remaining)) \
            if rows else (True, {})
        if not consistent:
            return 'ground_eq_inconsistent'
        if not determined:
            break
        det_names = {}
        for idx, val in determined.items():
            v = remaining[idx]
            det_names[v] = val
            if domain == 'natural' and val < 0:
                return 'ground_forced_domain'
            if domain == 'positive' and val <= 0:
                return 'ground_forced_domain'
        nxt = []
        for gp, op in current:
            ngp = {}
            for m, c in gp.items():
                coeff = Fraction(c)
                rest = []
                for ch in m:
                    if ch in det_names:
                        coeff *= det_names[ch]
                    else:
                        rest.append(ch)
                key = ''.join(sorted(rest))
                ngp[key] = ngp.get(key, Fraction(0)) + coeff
            nxt.append(({k: v for k, v in ngp.items() if v}, op))
        current = nxt
        remaining = [v for v in remaining if v not in det_names]
        # 继续循环: 全变量代回后先在下一轮顶部检查地面常数义务。
    # 单变量界（含域下界）：下界/上界矛盾即无解。
    for v in remaining:
        lowers, uppers = [], []
        if domain == 'natural':
            lowers.append((Fraction(0), False))
        elif domain == 'positive':
            lowers.append((Fraction(0), True))
        for gp, op in current:
            if _vars(gp) != {v} or not _affine(gp, {v}):
                continue
            a = gp.get(v, Fraction(0))
            if not a:
                continue
            bound = -gp.get('', Fraction(0)) / a
            strict = op == '>'
            (lowers if a > 0 else uppers).append((bound, strict))
        for lo, ls in lowers:
            for hi, hs in uppers:
                if lo > hi or (lo == hi and (ls or hs)):
                    return 'ground_bounds'
    return None


def necessary_reject_units(gamma, params, units, domain, deadline, envs):
    """对已计费候选的内层单元做地面必要条件检查。

    envs 必须全部精确确认满足 gamma 且覆盖其自由变量（调用方以
    _quick_envs/_truth 确认）；无 env 时不排除任何候选。返回
    (是否排除, 原因)；任一单元在某个确认 env 上的确定性矛盾
    即排除该候选，形状外/不确定一律不排除。gamma/params 参数
    仅保留调用契约，地面检查本身只依赖 env 与单元原子。
    """
    for chain, atoms in units:
        if _expired(deadline):
            return False, 'skip:deadline'
        for env in envs:
            if _expired(deadline):
                return False, 'skip:deadline'
            reason = _ground_unit(atoms, chain, env, domain)
            if reason:
                return True, reason
    return False, 'pass'
