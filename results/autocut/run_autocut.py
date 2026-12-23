"""P1 隔离实验：失败目标多项式自动提炼可复用一元表达式 → 广义中间命题 → 跨题复用。

方法（无目标替换提示、无预设引理）：
  对形如 forall u. exists v. (Atom 合取) 的一元全称命题，把每个原子多项式
  按存在变量 v 的次数分组得系数多项式 C_k(u)。两条提取路径：
  (a) 平方路径：某等式原子 C_2 为非零常数 c2、C_1 非零且
  C_0 == c2 * E(u)^2（E = -C_1/(2 c2)，整系数），即 c2*(v-E(u))^2；
  (b) 系数路径（无平方锚）：某原子仿射于 v 时取其 v 一次系数 C_1(u)
  去内容（gcd）与符号后的非恒定整多项式为 E（E 是系数，见证未必是 E）。
  随后对每个原子在线性基 {v^i t^j}（i<=4, j<=6）上
  精确求解 Q(v,t) 使 Q(v,E(u)) 与原原子恒等（恢复失败即弃权）；以新全称变量
  替换 E(u) 得到中间命题（存在变量沿用原题名），用 qsearch.prove(qrep=False)
  自主证明，再用 qsearch.instantiate 以 E 的系数代入完成原题。
  库键为域 + Alpha 归一化原子序列；命中后若存在变量异名，对证书 goal 串
  做独立替换并对 proof 做严格限定的同名遍历（eigen/var 字段与值可解析为
  Fraction 的多项式键），再以显式判 True 的 qcheck.verify(qrep=False)
  复核（不用可禁用断言），通过才复用。引理证书仅在空库臂整体 proved、
  引理重放通过且未超统一预算时才入库。

对照：原入口 prove(qrep=False) / 空库自动提炼 / 跨题复用。人工自拟公开
开发例，不是盲测。运行（在工作树根）: python3 results/autocut/run_autocut.py
"""
from __future__ import annotations

import copy
import json
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from descent import qcheck, qsearch  # noqa: E402
from descent.qformula import (  # noqa: E402
    And, Atom, Exists, ForAll, parse_formula, poly_vars)
from descent.qlinear import solve as lin_solve  # noqa: E402
from descent.statement import add, mono, mul, power, scale  # noqa: E402

UNIFIED_BUDGET = 4.0  # 三臂统一上限：原入口整段；自动提炼臂含提取+验库+证明+代入
LONG_BUDGET = 15.0  # 仅 P2 原入口长预算诊断对照（不计入统一比较）

# 人工自拟公开开发例（非盲测）。脚本只读取 goal/domain，E 全部从多项式提取。
PROBLEMS = [
    dict(id='P1', role='control_deg6_and_S_source', template='S',
         domain='natural',
         goal=('forall n. exists m. (m-(n^6+2*n^3+3*n+1))^2=0 '
               'and m*m=(n^6+2*n^3+3*n+1)^2')),
    dict(id='P2', role='S_reuse_target', template='S', domain='natural',
         goal=('forall a. exists b. (b-(a^8+2*a^2+3*a+1))^2=0 '
               'and b*b=(a^8+2*a^2+3*a+1)^2')),
    dict(id='P3', role='T_source', template='T', domain='integer',
         goal=('forall x. exists y. 3*(y-(3*x^8-2*x^7+5*x^2+1))^2=0 '
               'and y^3=(3*x^8-2*x^7+5*x^2+1)^3')),
    dict(id='P4', role='T_reuse_target', template='T', domain='integer',
         goal=('forall u. exists v. 3*(v-(-2*u^7+u^5+7))^2=0 '
               'and v^3=(-2*u^7+u^5+7)^3')),
    dict(id='P5', role='U_source', template='U', domain='natural',
         goal=('forall n. exists m. (m-(n^7+6*n^2+3))^2=0 '
               'and m*m>=(n^7+6*n^2+3)^2 and m*m<=(n^7+6*n^2+3)^2')),
    dict(id='P6', role='U_reuse_target', template='U', domain='natural',
         goal=('forall n. exists k. (k-(n^8+4*n^4+2*n+5))^2=0 '
               'and k*k>=(n^8+4*n^4+2*n+5)^2 '
               'and k*k<=(n^8+4*n^4+2*n+5)^2')),
    dict(id='P7', role='false_control', template='S', domain='natural',
         goal=('forall n. exists m. (m-(2*n^2+3*n+1))^2+1=0 '
               'and m*m=(2*n^2+3*n+1)^2')),
    dict(id='P8', role='recovery_fail', template='S', domain='natural',
         goal=('forall n. exists m. (m-(n^7+2*n+1))^2=0 '
               'and m*m=n^2*(n^7+2*n+1)^2')),
    # L 配对（无平方锚）：E 是仿射原子的 v 一次系数（去内容/公因子后提取），
    # 见证为 E^2 而非 E 本身；原入口拟合次数被见证次数压过。
    dict(id='P9', role='L_source', template='L', domain='natural',
         goal=('forall n. exists m. (n^4+2*n^2+3*n+1)*m'
               '-(n^4+2*n^2+3*n+1)^3=0 '
               'and m*m=(n^4+2*n^2+3*n+1)^4')),
    dict(id='P10', role='L_reuse_target', template='L', domain='natural',
         goal=('forall a. exists b. (a^4+3*a^3+2*a+1)*b'
               '-(a^4+3*a^3+2*a+1)^3=0 '
               'and b*b=(a^4+3*a^3+2*a+1)^4')),
]


def flatten_and(f):
    if isinstance(f, And):
        left = flatten_and(f.left)
        right = flatten_and(f.right)
        if left is None or right is None:
            return None
        return left + right
    if isinstance(f, Atom):
        return [f]
    return None


def group_by_v(poly, u, v):
    """按 v 次数分组：{deg: {umono: coeff}}。要求变量子集 {u, v}。"""
    groups = {}
    for mn, c in poly.items():
        deg = mn.count(v)
        rest = mn.replace(v, '')
        if set(rest) - {u}:
            return None
        groups.setdefault(deg, {})[rest] = groups.get(deg, {}).get(rest, Fraction(0)) + c
        if not groups[deg][rest]:
            del groups[deg][rest]
    return groups


def find_anchor(atoms, u, v):
    """找一致平方锚原子：返回 (status, E 或 None, anchor_idx 或 None)。"""
    candidates = []  # (idx, E, c2)
    for i, a in enumerate(atoms):
        p = a.p
        if set(poly_vars(p)) - {u, v} or a.modulus or a.op != '=':
            continue
        groups = group_by_v(p, u, v)
        if groups is None or max(groups, default=-1) != 2:
            continue
        c2poly, c1, c0 = groups.get(2, {}), groups.get(1, {}), groups.get(0, {})
        if set(c2poly) - {''} or not c1:
            continue
        c2 = c2poly.get('', Fraction(0))
        if not c2:
            continue
        E = scale(c1, Fraction(-1, 1) / (2 * c2))
        E = {k: val for k, val in E.items() if val}
        candidates.append((i, E, c2, c0))
    consistent = []
    for i, E, c2, c0 in candidates:
        if not all(val.denominator == 1 for val in E.values()):
            continue
        if scale(mul(E, E), c2) == c0:
            consistent.append((i, E))
    if not consistent:
        if candidates:
            return 'inconsistent_square', None, None
        return 'no_square_anchor', None, None
    distinct = {}
    for i, E in consistent:
        key = tuple(sorted(E.items()))
        distinct.setdefault(key, (i, E))
    if len(distinct) > 1:
        return 'ambiguous_anchor', None, None
    idx, E = next(iter(distinct.values()))
    deg_e = max((mn.count(u) for mn in E), default=-1)
    if deg_e < 1:
        return 'constant_E_not_supported', None, None
    return 'ok', E, idx


def find_lincoef(atoms, u, v):
    """系数路径（无平方锚）：仿射于 v 的原子其 v 一次系数 C_1(u) 去内容
    （gcd）与符号后为候选 E。E 是系数本身，见证不必是 E。"""
    from math import gcd
    found = {}
    for i, a in enumerate(atoms):
        p = a.p
        if a.modulus or set(poly_vars(p)) - {u, v}:
            continue
        groups = group_by_v(p, u, v)
        if groups is None or max(groups, default=-1) != 1:
            continue
        c1 = groups.get(1, {})
        if not c1 or any(val.denominator != 1 for val in c1.values()):
            continue
        content = 0
        for val in c1.values():
            content = gcd(content, abs(int(val)))
        if not content:
            continue
        prim = {k: val / content for k, val in c1.items()}
        lead = max(prim, key=len)
        if prim[lead] < 0:
            prim = {k: -val for k, val in prim.items()}
        if max((mn.count(u) for mn in prim), default=0) < 1:
            continue
        found.setdefault(tuple(sorted(prim.items())), (i, prim))
    if not found:
        return 'no_lincoef', None, None
    if len(found) > 1:
        return 'ambiguous_lincoef', None, None
    idx, E = next(iter(found.values()))
    return 'ok', E, idx


def recover_atom(poly, E, u, v, uname):
    """求 Q(v,uname)（基 v^i uname^j, i<=4, j<=6）使 Q(v,E(u)) == poly。"""
    max_i = max((mn.count(v) for mn in poly), default=0)
    if max_i > 4:
        return None, 'v_degree_over_4'
    if (max_i + 1) * 7 > 40:
        return None, 'basis_too_large'
    basis = [(i, j) for i in range(max_i + 1) for j in range(7)]
    exps = []
    for i, j in basis:
        exps.append(mul({v * i: Fraction(1)} if i else {'': Fraction(1)},
                        power(E, j)))
    universe = set()
    for e in exps:
        universe.update(e)
    universe.update(poly)
    keys = sorted(universe)
    rows = [[e.get(k, Fraction(0)) for e in exps] for k in keys]
    rhs = [poly.get(k, Fraction(0)) for k in keys]
    sol = lin_solve(rows, rhs)
    if sol is None:
        return None, 'no_template_solution'
    Q = {}
    for (i, j), coeff in zip(basis, sol):
        if not coeff:
            continue
        if coeff.denominator != 1:
            return None, 'noninteger_lemma_coeff'
        mn = ''.join(sorted(uname * j + v * i))
        Q[mn] = Q.get(mn, Fraction(0)) + coeff
    Q = {k: val for k, val in Q.items() if val}
    # 直接代入复核
    total = {}
    for (i, j), coeff in zip(basis, sol):
        if coeff:
            total = add(total, mul({v * i: Fraction(1)} if i else {'': Fraction(1)},
                                   power(E, j)), coeff)
    if total != poly:
        return None, 'substitution_mismatch'
    return Q, 'ok'


def render_poly(Q, uname, v):
    def deg(mn, ch):
        return mn.count(ch)
    terms = sorted(Q.items(),
                   key=lambda kv: (-deg(kv[0], v), -deg(kv[0], uname), kv[0]))
    parts = []
    for mn, coeff in terms:
        dv, dt = deg(mn, v), deg(mn, uname)
        factors = []
        if dv:
            factors.append(v if dv == 1 else f'{v}^{dv}')
        if dt:
            factors.append(uname if dt == 1 else f'{uname}^{dt}')
        body = '*'.join(factors)
        a = abs(coeff)
        if body:
            text = body if a == 1 else f'{int(a)}*{body}'
        else:
            text = str(int(a))
        parts.append(('-' if coeff < 0 else '+', text))
    if not parts:
        return '0'
    out = ('-' if parts[0][0] == '-' else '') + parts[0][1]
    for sign, text in parts[1:]:
        out += ('-' if sign == '-' else '+') + text
    return out


def extract(goal):
    """自动提炼：返回 dict（ok 时含 E/coeffs/lemma_goal/alpha_key 等）。"""
    t0 = time.monotonic()
    res = {'wall': 0.0}
    try:
        f = parse_formula(goal)
    except Exception as e:  # 解析失败即弃权
        res.update(ok=False, reason=f'parse_failed:{type(e).__name__}')
        res['wall'] = time.monotonic() - t0
        return res
    if not (isinstance(f, ForAll) and isinstance(f.body, Exists)):
        res.update(ok=False, reason='unsupported_shape')
        res['wall'] = time.monotonic() - t0
        return res
    u, v, body = f.var, f.body.var, f.body.body
    atoms = flatten_and(body)
    if atoms is None or not atoms:
        res.update(ok=False, reason='unsupported_shape')
        res['wall'] = time.monotonic() - t0
        return res
    status, E, anchor_idx = find_anchor(atoms, u, v)
    path = 'square'
    if status != 'ok':
        lstatus, E2, lidx = find_lincoef(atoms, u, v)
        if lstatus == 'ok':
            status, E, anchor_idx, path = 'ok', E2, lidx, 'lincoef'
        else:
            reason = status if status == 'inconsistent_square' else lstatus
            res.update(ok=False, reason=reason)
            res['wall'] = time.monotonic() - t0
            return res
    uname = next(c for c in 'tqzx' if c not in (u, v))
    Qs, ops = [], []
    for i, a in enumerate(atoms):
        Q, why = recover_atom(a.p, E, u, v, uname)
        if Q is None:
            res.update(ok=False, reason=f'recovery_failed_atom_{i}:{why}')
            res['wall'] = time.monotonic() - t0
            return res
        Qs.append(Q)
        ops.append(a.op)
    lemma = (f'forall {uname}. exists {v}. '
             + ' and '.join(f'{render_poly(Q, uname, v)}{op}0'
                            for Q, op in zip(Qs, ops)))
    # Alpha 归一化库键：全称→T、存在→Y，保留原子顺序与域无关部分
    key_atoms = []
    for Q, op in zip(Qs, ops):
        # 替换后单项式字符必须重新排序：原字母序与占位符 T/Y 序不同，
        # 否则同结构异名（如 exists b→z）键不一致而漏命中。
        norm = tuple(sorted(
            (''.join(sorted(mn.replace(uname, 'T').replace(v, 'Y'))), str(c))
            for mn, c in Q.items()))
        key_atoms.append((op, norm))
    deg_e = max(mn.count(u) for mn in E)
    coeffs = [int(E.get(u * i, Fraction(0))) for i in range(deg_e + 1)]
    res.update(ok=True, u=u, v=v, uname=uname, path=path, coeff_E={
        k: str(val) for k, val in sorted(E.items())}, coeffs=coeffs,
        anchor_atom=anchor_idx, lemma_goal=lemma,
        alpha_key_atoms=[list(k) for k in key_atoms])
    res['wall'] = time.monotonic() - t0
    return res


def replay(goal, cert, domain):
    """全证书 JSON 往返后独立重放（qrep=False）；耗时单列，不计入臂总预算。"""
    t0 = time.monotonic()
    try:
        cert2 = json.loads(json.dumps(cert))
        ok = qcheck.verify(goal, cert2, given='', domain=domain,
                           qrep=False) is True
        return {'ok': bool(ok), 'error': '',
                'wall': round(time.monotonic() - t0, 4)}
    except Exception as e:
        return {'ok': False, 'error': f'{type(e).__name__}: {e}'[:300],
                'wall': round(time.monotonic() - t0, 4)}


def run_baseline(prob, budget):
    t0 = time.monotonic()
    r = qsearch.prove(prob['goal'], domain=prob['domain'],
                      time_budget=budget, qrep=False)
    wall = time.monotonic() - t0
    st = r['stats']
    cert = r.get('certificate')
    out = {'status': r['status'], 'wall': round(wall, 4),
           'budget': budget, 'nodes': st['nodes'],
           'candidates': st['candidates'], 'reason': st['reason'],
           'invariants_reason': st['invariants']['reason'],
           'recurrence_reason': st['recurrence']['reason'],
           'replay': None}
    if r['status'] == 'proved' and cert is not None:
        out['replay'] = replay(prob['goal'], cert, prob['domain'])
    return out, cert


def exists_var_of(goal):
    f = parse_formula(goal)
    if isinstance(f, ForAll) and isinstance(f.body, Exists):
        return f.body.var
    return f.var if isinstance(f, Exists) else None


def rename_cert_exists(cert, old, new):
    """仅改写证书 goal 串中的独立旧名 + 树内严格同名字段（多项式键限
    Fraction 值字典）；调用方必须以 qcheck.verify 复核后才可使用。"""
    c = copy.deepcopy(cert)
    c['goal'] = re.sub(r'(?<![A-Za-z])' + re.escape(old) + r'(?![A-Za-z])',
                       new, c['goal'])

    def is_frac_str(x):
        try:
            Fraction(x)
            return True
        except Exception:
            return False

    def walk(x):
        if isinstance(x, dict):
            if (x and all(isinstance(k, str) and len(k) <= 8
                          and all(ch.isalpha() for ch in k) for k in x)
                    and all(isinstance(val, str) and is_frac_str(val)
                            for val in x.values())):
                items = list(x.items())
                x.clear()
                for k, val in items:
                    x[k.replace(old, new)] = val
                return
            for k in list(x.keys()):
                val = x[k]
                if k in ('eigen', 'var') and val == old:
                    x[k] = new
                else:
                    walk(val)
        elif isinstance(x, list):
            for val in x:
                walk(val)

    walk(c['proof'])
    return c


def run_empty(prob, ext):
    out = {'status': '', 'wall': 0.0, 'lemma': None, 'replay': None,
           'lemma_replay': None, 'instantiate_error': '', 'components': None}
    if not ext['ok']:
        out['status'] = 'extraction_failed'
        out['reason'] = ext['reason']
        out['components'] = {'extraction': round(ext['wall'], 4),
                             'lemma_prove': 0.0, 'instantiate': 0.0,
                             'total_excl_replay': round(ext['wall'], 4)}
        out['wall'] = round(ext['wall'], 4)
        return out, None, None
    ext_wall = ext['wall']
    lemma_budget = UNIFIED_BUDGET - ext_wall
    if lemma_budget <= 0.05:
        out['status'] = 'budget_exceeded'
        out['components'] = {'extraction': round(ext_wall, 4),
                             'lemma_prove': 0.0, 'instantiate': 0.0,
                             'total_excl_replay': round(ext_wall, 4)}
        out['wall'] = round(ext_wall, 4)
        return out, None, None
    t0 = time.monotonic()
    r = qsearch.prove(ext['lemma_goal'], domain=prob['domain'],
                      time_budget=lemma_budget, qrep=False)
    lemma_wall = time.monotonic() - t0
    out['lemma'] = {'status': r['status'], 'wall': round(lemma_wall, 4),
                    'budget': round(lemma_budget, 4),
                    'nodes': r['stats']['nodes'],
                    'candidates': r['stats']['candidates'],
                    'reason': r['stats']['reason']}
    if r['status'] != 'proved' or not r.get('certificate'):
        out['status'] = 'lemma_not_proved'
        out['components'] = {'extraction': round(ext_wall, 4),
                             'lemma_prove': round(lemma_wall, 4),
                             'instantiate': 0.0,
                             'total_excl_replay': round(ext_wall + lemma_wall, 4)}
        out['wall'] = out['components']['total_excl_replay']
        return out, None, None
    lemma_cert = r['certificate']
    out['lemma_replay'] = replay(ext['lemma_goal'], lemma_cert,
                                 prob['domain'])
    t1 = time.monotonic()
    try:
        cert = qsearch.instantiate(lemma_cert, prob['goal'], ext['coeffs'],
                                   domain=prob['domain'])
    except Exception as e:
        inst_wall = time.monotonic() - t1
        out['status'] = 'instantiate_failed'
        out['instantiate_error'] = f'{type(e).__name__}: {e}'[:300]
        out['components'] = {'extraction': round(ext_wall, 4),
                             'lemma_prove': round(lemma_wall, 4),
                             'instantiate': round(inst_wall, 4),
                             'total_excl_replay': round(ext_wall + lemma_wall + inst_wall, 4)}
        out['wall'] = out['components']['total_excl_replay']
        return out, lemma_cert, None
    inst_wall = time.monotonic() - t1
    total = ext_wall + lemma_wall + inst_wall
    out['components'] = {'extraction': round(ext_wall, 4),
                         'lemma_prove': round(lemma_wall, 4),
                         'instantiate': round(inst_wall, 4),
                         'total_excl_replay': round(total, 4)}
    out['wall'] = round(total, 4)
    out['replay'] = replay(prob['goal'], cert, prob['domain'])
    if total > UNIFIED_BUDGET:
        out['status'] = 'proved_over_unified_budget'
    else:
        out['status'] = 'proved' if out['replay']['ok'] else 'replay_failed'
    return out, lemma_cert, cert


def run_reuse(prob, ext, library):
    out = {'status': '', 'wall': 0.0, 'source_id': None, 'renamed': False,
           'replay': None, 'error': '', 'components': None}
    ext_wall = ext['wall']

    def finish(lib_wall, inst_wall):
        total = ext_wall + lib_wall + inst_wall
        out['components'] = {'extraction': round(ext_wall, 4),
                             'library_lookup_and_rename': round(lib_wall, 4),
                             'instantiate': round(inst_wall, 4),
                             'total_excl_replay': round(total, 4)}
        out['wall'] = round(total, 4)
        return total

    if not ext['ok']:
        out['status'] = 'extraction_failed'
        out['reason'] = ext['reason']
        finish(0.0, 0.0)
        return out, None
    t_lookup = time.monotonic()
    key = json.dumps([prob['domain'], ext['alpha_key_atoms']],
                     sort_keys=True)
    entry = library.get(key)
    lookup_wall = time.monotonic() - t_lookup
    if entry is None:
        out['status'] = 'library_miss'
        finish(lookup_wall, 0.0)
        return out, None
    t0 = time.monotonic()
    out['source_id'] = entry['source_id']
    lemma_cert = copy.deepcopy(entry['cert'])
    old_v = exists_var_of(entry['lemma_goal'])
    if old_v != ext['v']:
        new_goal = re.sub(r'(?<![A-Za-z])' + re.escape(old_v) +
                          r'(?![A-Za-z])', ext['v'], entry['lemma_goal'])
        renamed = rename_cert_exists(lemma_cert, old_v, ext['v'])
        if renamed['goal'] != new_goal:
            out['status'] = 'rename_failed'
            out['error'] = 'goal_rewrite_mismatch'
            finish(lookup_wall + time.monotonic() - t0, 0.0)
            return out, None
        try:
            # 不用可禁用断言（-O 可关）：非 True 即明确拒绝
            if qcheck.verify(new_goal, renamed, domain=prob['domain'],
                             qrep=False) is not True:
                raise ValueError('renamed lemma verify returned non-True')
        except Exception as e:
            out['status'] = 'rename_rejected'
            out['error'] = f'{type(e).__name__}: {e}'[:300]
            finish(lookup_wall + time.monotonic() - t0, 0.0)
            return out, None
        lemma_cert = renamed
        out['renamed'] = True
    lib_wall = lookup_wall + time.monotonic() - t0
    t1 = time.monotonic()
    try:
        cert = qsearch.instantiate(lemma_cert, prob['goal'], ext['coeffs'],
                                   domain=prob['domain'])
    except Exception as e:
        out['status'] = 'instantiate_failed'
        out['error'] = f'{type(e).__name__}: {e}'[:300]
        finish(lib_wall, time.monotonic() - t1)
        return out, None
    total = finish(lib_wall, time.monotonic() - t1)
    out['replay'] = replay(prob['goal'], cert, prob['domain'])
    if total > UNIFIED_BUDGET:
        out['status'] = 'proved_over_unified_budget'
    else:
        out['status'] = 'proved' if out['replay']['ok'] else 'replay_failed'
    return out, cert


def library_admissible(empty_out):
    """入库门控：空库臂整体 proved、引理重放 ok 且未超统一预算才可入库。
    核验失败（lemma_replay 非 True）、超预算、仅引理可证但代入失败
    （status != proved）一律不得入库。"""
    if not empty_out or empty_out.get('status') != 'proved':
        return False
    lr = empty_out.get('lemma_replay') or {}
    if lr.get('ok') is not True:
        return False
    comp = empty_out.get('components') or {}
    total = comp.get('total_excl_replay')
    if total is None or total > UNIFIED_BUDGET:
        return False
    return True


def admission_regressions(library, ext_by_id):
    """入库门控与改名拒绝回归（期望全部通过）。"""
    checks = []

    def chk(name, cond, detail=''):
        checks.append({'name': name, 'ok': bool(cond), 'detail': detail})

    chk('adm_replay_failed_not_admitted', not library_admissible(
        {'status': 'proved', 'lemma_replay': {'ok': False},
         'components': {'total_excl_replay': 0.1}}))
    chk('adm_over_budget_not_admitted', not library_admissible(
        {'status': 'proved', 'lemma_replay': {'ok': True},
         'components': {'total_excl_replay': UNIFIED_BUDGET + 1}}))
    chk('adm_instantiate_failed_not_admitted', not library_admissible(
        {'status': 'instantiate_failed', 'lemma_replay': {'ok': True},
         'components': {'total_excl_replay': 0.1}}))
    chk('adm_valid_admitted', library_admissible(
        {'status': 'proved', 'lemma_replay': {'ok': True},
         'components': {'total_excl_replay': 0.1}}))
    sources = sorted(e['source_id'] for e in library.values())
    chk('library_sources_expected', sources == ['P1', 'P3', 'P5', 'P9'],
        ','.join(sources))
    try:
        ext = ext_by_id['P2']
        prob = next(p for p in PROBLEMS if p['id'] == 'P2')
        src = next(e for e in library.values() if e['source_id'] == 'P1')
        bad = copy.deepcopy(src['cert'])
        bad['proof']['tree'] = {'rule': 'atom',
                                'evidence': {'method': 'identity'}}
        key = json.dumps([prob['domain'], ext['alpha_key_atoms']],
                         sort_keys=True)
        fake = {key: {'source_id': 'P1', 'domain': prob['domain'],
                      'lemma_goal': src['lemma_goal'], 'cert': bad}}
        out, _ = run_reuse(prob, ext, fake)
        chk('rename_tampered_rejected',
            out['status'] in ('rename_rejected', 'rename_failed'),
            out['status'])
    except Exception as e:
        chk('rename_tampered_rejected', False,
            f'{type(e).__name__}: {e}'[:200])
    # Alpha 键重排回归：P2 仅把存在变量 b→z 应命中 S 库并复用重放
    try:
        variant_goal = ("forall a. exists z. (z-(a^8+2*a^2+3*a+1))^2=0 "
                        "and z*z=(a^8+2*a^2+3*a+1)^2")
        vprob = {'id': 'P2z', 'goal': variant_goal, 'domain': 'natural'}
        vext = extract(variant_goal)
        vkey = json.dumps([vprob['domain'], vext['alpha_key_atoms']],
                          sort_keys=True)
        chk('alpha_key_resorted_b_to_z_in_library',
            bool(vext['ok'] and vkey in library), vkey[:60])
        vout, _ = run_reuse(vprob, vext, library)
        chk('b_to_z_reuse_hit_and_replay', vout['status'] == 'proved',
            vout['status'])
    except Exception as e:
        chk('alpha_key_resorted_b_to_z_in_library', False,
            f'{type(e).__name__}: {e}'[:200])
        chk('b_to_z_reuse_hit_and_replay', False,
            f'{type(e).__name__}: {e}'[:200])
    return checks


def rejection_tests(library, problems_out, ext_by_id):
    """使用已核验引理证书构造非法/错域/错配用例；期望全部被拒。"""
    results = []

    def expect_reject(name, fn):
        try:
            fn()
        except Exception as e:
            results.append({'name': name, 'expected': 'rejected', 'ok': True,
                            'error': f'{type(e).__name__}: {e}'[:300]})
            return
        results.append({'name': name, 'expected': 'rejected', 'ok': False,
                        'error': 'no exception raised'})

    # 取 S 模板（natural）与 T 模板（integer）已核验引理证书
    nat_entry = next((e for e in library.values()
                      if e['domain'] == 'natural'), None)
    int_entry = next((e for e in library.values()
                      if e['domain'] == 'integer'), None)
    p2 = next(p for p in PROBLEMS if p['id'] == 'P2')
    p3 = next(p for p in PROBLEMS if p['id'] == 'P3')
    if nat_entry is None or int_entry is None:
        return [{'name': 'setup', 'expected': 'rejected', 'ok': False,
                 'error': 'missing library lemmas'}]
    lemma_nat = nat_entry['cert']
    # R1 篡改证书树
    tampered = copy.deepcopy(lemma_nat)
    tampered['proof']['tree'] = {'rule': 'atom',
                                 'evidence': {'method': 'identity'}}
    expect_reject('R1_tampered_lemma_tree',
                  lambda: qsearch.instantiate(tampered, p2['goal'],
                                              ext_by_id['P2']['coeffs'],
                                              domain='natural'))
    # R2 错域：integer 引理用于 natural
    expect_reject('R2_wrong_domain_integer_lemma_as_natural',
                  lambda: qsearch.instantiate(int_entry['cert'], p3['goal'],
                                              ext_by_id['P3']['coeffs'],
                                              domain='natural'))
    # R3 非整系数
    expect_reject('R3_noninteger_coeffs',
                  lambda: qsearch.instantiate(lemma_nat, p2['goal'],
                                              [Fraction(1, 2), 1],
                                              domain='natural'))
    # R4 带前提的“引理”
    with_given = copy.deepcopy(lemma_nat)
    with_given['given'] = 'n>=0'
    expect_reject('R4_lemma_with_given',
                  lambda: qsearch.instantiate(with_given, p2['goal'],
                                              ext_by_id['P2']['coeffs'],
                                              domain='natural'))
    # R5 系数错配：旧版未改名直接代入即使系数正确也失败（存在变量名
    # 不匹配混杂因素）。正确顺序：先改名 m→b 并以正确系数证明成功
    # （阳性对照），仅改系数（P1 的 E）后才应被拒。
    renamed = None
    try:
        old_v = exists_var_of(lemma_nat['goal'])
        cand = rename_cert_exists(lemma_nat, old_v, 'b')
        if qcheck.verify(cand['goal'], cand, domain='natural',
                         qrep=False) is not True:
            raise ValueError('renamed lemma verify returned non-True')
        cert_ok = qsearch.instantiate(cand, p2['goal'],
                                      ext_by_id['P2']['coeffs'],
                                      domain='natural')
        ok_pos = replay(p2['goal'], cert_ok, 'natural')['ok']
        renamed = cand
        results.append({'name': 'R5pos_renamed_correct_coeffs',
                        'expected': 'proved', 'ok': bool(ok_pos),
                        'error': '' if ok_pos else 'replay failed'})
    except Exception as e:
        results.append({'name': 'R5pos_renamed_correct_coeffs',
                        'expected': 'proved', 'ok': False,
                        'error': f'{type(e).__name__}: {e}'[:300]})
    if renamed is not None:
        expect_reject('R5_mismatched_coeffs_after_rename',
                      lambda: qsearch.instantiate(
                          renamed, p2['goal'], ext_by_id['P1']['coeffs'],
                          domain='natural'))
    else:
        results.append({'name': 'R5_mismatched_coeffs_after_rename',
                        'expected': 'rejected', 'ok': False,
                        'error': 'setup failed: rename step failed'})
    return results


def main():
    base = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=ROOT,
                          capture_output=True, text=True).stdout.strip()
    library = {}
    ext_by_id = {}
    problems_out = []
    for prob in PROBLEMS:
        print(f"== {prob['id']} ({prob['role']}) baseline ...", flush=True)
        ext = extract(prob['goal'])
        ext_by_id[prob['id']] = ext
        base_out, base_cert = run_baseline(prob, UNIFIED_BUDGET)
        print(f"   baseline: {base_out['status']} {base_out['wall']}s",
              flush=True)
        reuse_out, reuse_cert = run_reuse(prob, ext, library)
        print(f"   reuse: {reuse_out['status']} {reuse_out['wall']}s",
              flush=True)
        empty_out, lemma_cert, empty_cert = run_empty(prob, ext)
        print(f"   empty-lib: {empty_out['status']} "
              f"{empty_out.get('wall', 0)}s", flush=True)
        consumed = {}
        # 入库门控：仅整体 proved 且引理重放通过、未超预算的证书可入库；
        # 核验失败/超预算/代入失败的引理一律不入库（见 library_admissible）。
        if (lemma_cert is not None and ext['ok']
                and library_admissible(empty_out)):
            key = json.dumps([prob['domain'], ext['alpha_key_atoms']],
                             sort_keys=True)
            if key not in library:
                library[key] = {'source_id': prob['id'],
                                'domain': prob['domain'],
                                'lemma_goal': ext['lemma_goal'],
                                'cert': copy.deepcopy(lemma_cert)}
                consumed['added_to_library'] = prob['id']
        rec = {'id': prob['id'], 'role': prob['role'],
               'template': prob['template'], 'goal': prob['goal'],
               'domain': prob['domain'],
               'extraction': {'ok': ext['ok'], 'path': ext.get('path'),
                              'reason': ext.get('reason', 'ok'),
                              'wall': round(ext['wall'], 4),
                              'E': ext.get('coeff_E'), 'coeffs': ext.get('coeffs'),
                              'lemma_goal': ext.get('lemma_goal'),
                              'anchor_atom': ext.get('anchor_atom')},
               'baseline': base_out, 'reuse': reuse_out, 'empty': empty_out,
               **({'library': consumed} if consumed else {}),
               'certificates': {'baseline': base_cert, 'empty': empty_cert,
                                'reuse': reuse_cert,
                                'lemma_proved_in_empty': lemma_cert}}
        problems_out.append(rec)
    # P2 长预算原入口对照（结构性失败 vs 预算不足的区分）
    p2 = next(p for p in PROBLEMS if p['id'] == 'P2')
    print('== P2 baseline long budget ...', flush=True)
    long_out, _ = run_baseline(p2, LONG_BUDGET)
    print(f"   P2-long: {long_out['status']} {long_out['wall']}s", flush=True)

    rejections = rejection_tests(library, problems_out, ext_by_id)
    regressions = admission_regressions(library, ext_by_id)

    def proved_ids(arm):
        return [r['id'] for r in problems_out if r[arm]['status'] == 'proved']

    doc = {
        'meta': {'base_commit': base,
                 'generated_utc': datetime.now(timezone.utc).isoformat(),
                 'budgets': {'unified_s': UNIFIED_BUDGET,
                             'p2_long_diagnostic_s': LONG_BUDGET},
                 'budget_note': ('三臂为各自独立尝试、各从零计时，统一上限 '
                                 'UNIFIED_BUDGET 秒/臂（非原入口失败后在同一 '
                                 '4s 管线内续跑，跨臂总耗时可超过 4s）：原入口'
                                 '整段 prove；自动提炼臂总账含提取+（验库/改名'
                                 '核验）+引理证明+代入，独立重放耗时单列不计入；'
                                 'P2 长预算为额外诊断对照，不计统一比较。'),
                 'note': ('人工自拟公开开发例，非盲测；禁止读取其它树/盲题；'
                          'qrep=False 全程；全证书 JSON 往返独立重放。')},
        'p2_long_baseline': long_out,
        'problems': problems_out,
        'rejections': rejections,
        'regressions': regressions,
        'summary': {
            'baseline_proved': proved_ids('baseline'),
            'empty_proved': proved_ids('empty'),
            'reuse_proved': proved_ids('reuse'),
            'added_by_empty_over_baseline':
                sorted(set(proved_ids('empty')) - set(proved_ids('baseline'))),
            'reuse_success': proved_ids('reuse'),
            'reuse_unique_gain':
                sorted(set(proved_ids('reuse')) - set(proved_ids('empty'))),
            'empty_proved_by_path': {
                path: [r['id'] for r in problems_out
                       if r['extraction'].get('path') == path
                       and r['empty']['status'] == 'proved']
                for path in ('square', 'lincoef')},
            'extraction_failed': [r['id'] for r in problems_out
                                  if not r['extraction']['ok']],
            'library_keys': sorted(library.keys()),
            'rejections_passed': sum(
                1 for r in rejections
                if r['expected'] == 'rejected' and r['ok']),
            'rejections_total': sum(
                1 for r in rejections if r['expected'] == 'rejected'),
            'positive_controls_passed': sum(
                1 for r in rejections
                if r['expected'] == 'proved' and r['ok']),
            'positive_controls_total': sum(
                1 for r in rejections if r['expected'] == 'proved'),
            'regressions_passed': sum(1 for r in regressions if r['ok']),
            'regressions_total': len(regressions),
        },
    }
    # 输出到独立新目录（默认 run2/，可用 argv[1] 覆盖），历史 results.json 保留
    out_dir = (Path(sys.argv[1]) if len(sys.argv) > 1
               else Path(__file__).resolve().parent / 'run2')
    out_path = out_dir / 'results.json'
    out_path.parent.mkdir(parents=True, exist_ok=True)
    doc['meta']['output'] = str(out_path)
    out_path.write_text(json.dumps(doc, ensure_ascii=False, indent=1),
                        encoding='utf-8')
    print('summary:', json.dumps(doc['summary'], ensure_ascii=False))
    print('wrote', out_path)


if __name__ == '__main__':
    main()
