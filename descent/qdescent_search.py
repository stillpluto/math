"""通用韦达跳跃递降搜索：propose(gamma, goal, domain) -> well_order 节点或 None。

不按题目/变量名/常数分派：对每个候选等式（goal 的 != 多项式或 gamma 中的
等式合取分量）枚举变量对，归一化后按二元对称二次形式分解，A=1 时构造
另一根与两条序分支（大变量跳跃）；保留约束只取自由变量不含跳跃变量对的
gamma 原子。候选节点先经 qdescent.verify 独立重放，失败才尝试寻找
Rest 正性/基例的非负组合证书，仍不通过即返回 None（搜索失败，不是反例）。
positive 域分支在 Rest 已由 plain 判定或 rest_combination 证明后，附带
product_order 节点消去另一根正性（见 _attach_other_root_order）；附件失败
时剥离后仍可返回 plain 节点，不改变原搜索能力与旧证书格式。
"""
from __future__ import annotations

import json
from fractions import Fraction
from itertools import combinations
from string import ascii_letters

from .qlinear import solve as _solve
from .statement import DOMAINS, add, mono, power, replace, scale
from .qformula import Atom, And, FalseF, Not, atom, free_vars, poly_to_json, poly_vars
from . import qdescent as qd


def _conjuncts(f, path=()):
    if isinstance(f, And):
        yield from _conjuncts(f.left, path + ('left',))
        yield from _conjuncts(f.right, path + ('right',))
    else:
        yield path, f


def _fresh_letter(forbidden):
    for ch in ascii_letters:
        if ch not in forbidden:
            return ch
    return None


def _generators(scope_vars, d_var, kept_pairs, domain, simple_squares=True):
    """非负生成元候选：(term_template_without_coeff, poly)。"""
    gens = []
    vs = sorted(set(scope_vars) | ({d_var} if d_var else set()))
    for var in vs:
        gens.append(({'kind': 'domain', 'var': var, 'shift': 0}, mono(var)))
        # 差变量 d=L-S 下界为 0（可为 0），即使正域也禁止 d-1 生成元，与核验侧同步
        if domain == 'positive' and var != d_var:
            gens.append(({'kind': 'domain', 'var': var, 'shift': 1},
                         add(mono(var), {'': Fraction(1)}, -1)))
    for idx, at in kept_pairs:
        if at.op in ('>=', '>'):
            gens.append(({'kind': 'ref', 'index': idx}, at.p))
    if simple_squares:
        for var in vs:
            gens.append(({'kind': 'square', 'poly': poly_to_json(mono(var))}, power(mono(var), 2)))
        gens.append(({'kind': 'square', 'poly': {'': '1'}}, {'': Fraction(1)}))
    return gens


def _solve_identity(target, cols):
    """求 coeff 使 sum coeff_i*cols_i == target；返回系数列表或 None。"""
    universe = sorted(set(target) | {k for c in cols for k in c} | {''})
    rows = [[c.get(u, Fraction(0)) for c in cols] for u in universe]
    rhs = [target.get(u, Fraction(0)) for u in universe]
    return _solve(rows, rhs)


def _find_rest_combination(Rest, kept_pairs, domain, scope_vars, S):
    want_minus1 = domain == 'positive'
    target = add(Rest, {'': Fraction(1)}, -1) if want_minus1 else Rest
    domain_gens = _generators(scope_vars, None, kept_pairs, domain)
    eq_gens = [({'kind': 'ref', 'index': i}, at.p) for i, at in kept_pairs if at.op == '=']
    all_gens = domain_gens + eq_gens
    # 非负子集大小 1..3（等式生成元自由系数至多另选 1 个）
    eq_only = [g for g in all_gens if g[0]['kind'] == 'ref' and dict(kept_pairs).get(g[0]['index']) is not None
               and [a for i, a in kept_pairs if i == g[0]['index']][0].op == '=']
    nonneg = [g for g in all_gens if g not in eq_only]
    tried = 0
    for extra_eq in [None] + eq_only:
        pool = nonneg
        colsets = [pool]
        for size in (1, 2, 3):
            for subset in combinations(range(len(pool)), size):
                tried += 1
                if tried > 6000:
                    return None
                cols_gens = [pool[i] for i in subset]
                if extra_eq:
                    cols_gens = cols_gens + [extra_eq]
                sol = _solve_identity(target, [g for _t, g in cols_gens])
                if sol is None:
                    continue
                ok = True
                terms = []
                for j, (tmpl, _g) in enumerate(cols_gens):
                    is_eq = (tmpl['kind'] == 'ref' and [a for i, a in kept_pairs if i == tmpl['index']][0].op == '=')
                    if not is_eq and sol[j] < 0:
                        ok = False
                        break
                    if sol[j]:
                        terms.append({**tmpl, 'coeff': str(sol[j])})
                if ok:
                    return {'target': 'rest_minus1' if want_minus1 else 'rest', 'terms': terms}
    return None


def _find_base_combination(Eqd, Ip, kept_pairs, domain, scope_vars, d_var):
    gens = _generators(scope_vars, d_var, kept_pairs, domain)
    eq_templates = [({'kind': 'ref', 'index': i}, at.p) for i, at in kept_pairs if at.op == '=']
    tried = 0
    target = {'': Fraction(-1)}
    for use_ip in (True, False):
        for extra_eq in [None] + eq_templates:
            for size in (0, 1, 2, 3):
                for subset in combinations(range(len(gens)), size):
                    tried += 1
                    if tried > 8000:
                        return None
                    cols = []
                    if use_ip:
                        cols.append(('__ip__', Ip))
                    cols.append(('__eq__', Eqd))
                    cols.extend(gens[i] for i in subset)
                    if extra_eq:
                        cols.append(extra_eq)
                    sol = _solve_identity(target, [g for _t, g in cols])
                    if sol is None:
                        continue
                    bip = Fraction(0)
                    aeq = Fraction(0)
                    terms, ok = [], True
                    for (tmpl, _g), cf in zip(cols, sol):
                        if tmpl == '__ip__':
                            bip = cf
                            if cf < 0:
                                ok = False
                                break
                        elif tmpl == '__eq__':
                            aeq = cf
                        else:
                            is_free = (tmpl['kind'] == 'ref'
                                       and [a for i, a in kept_pairs if i == tmpl['index']][0].op == '=')
                            if not is_free and cf < 0:
                                ok = False
                                break
                            if cf:
                                terms.append({**tmpl, 'coeff': str(cf)})
                    if not ok:
                        continue
                    return {'eq_coeff': str(aeq), 'ipoly_coeff': str(bip), 'terms': terms}
    return None


def _candidate_eqs(gamma, goal):
    """(source, eq_ref, eq_path, Fpoly) 列表；goal 来源优先。"""
    out = []
    if isinstance(goal, Atom) and goal.op == '!=':
        out.append(('goal', None, None, goal.p))
    elif isinstance(goal, Not) and isinstance(goal.sub, Atom) and goal.sub.op == '=':
        out.append(('goal', None, None, goal.sub.p))
    for idx, g in enumerate(gamma):
        for path, comp in _conjuncts(g):
            if isinstance(comp, Atom) and comp.op == '=':
                out.append(('gamma', idx, list(path), comp.p))
    return out


def _try_build(gamma, goal, domain, source, eq_ref, eq_path, Fraw):
    F = qd.normalize_int_poly(Fraw)
    if not F:
        return None
    fvars = poly_vars(F)
    if len(fvars) < 2:
        return None
    scope = set()
    for g in gamma:
        scope |= set(free_vars(g))
    scope |= set(free_vars(goal)) | set(fvars)
    for u, v in combinations(sorted(fvars), 2):
        dec = qd.decompose(F, u, v)
        if dec is None:
            continue
        A, B, Dpoly, Epoly = dec
        Fnorm = F
        if A < 0:
            Fnorm = scale(F, -1)
            dec = qd.decompose(Fnorm, u, v)
            if dec is None:
                continue
            A, B, Dpoly, Epoly = dec
        if qd.build_symmetric(A, B, Dpoly, Epoly, u, v) != Fnorm:
            continue
        if not all((c / A).denominator == 1 for p in (B, Dpoly, Epoly) for c in p.values()):
            continue
        B, Dpoly, Epoly = scale(B, 1 / A), scale(Dpoly, 1 / A), scale(Epoly, 1 / A)
        kept_pairs = []
        for idx, g in enumerate(gamma):
            if not isinstance(g, Atom):
                continue
            if source == 'gamma' and not eq_path and idx == eq_ref:
                continue
            if set(free_vars(g)) & {u, v}:
                continue
            kept_pairs.append((idx, g))
        d_var = _fresh_letter(scope)
        if d_var is None:
            continue
        branches = []
        for L, S in ((u, v), (v, u)):
            other = qd.other_root_poly(B, Dpoly, L, S)
            branches.append({'larger': L, 'smaller': S,
                             'other_root': poly_to_json(other), 'd_var': d_var})
        node = {'rule': 'well_order', 'eq_source': source,
                'vars': [u, v], 'measure': 'sum',
                'kept_refs': [i for i, _a in kept_pairs], 'branches': branches}
        if source == 'gamma':
            node['eq_ref'] = eq_ref
            if eq_path:
                node['eq_path'] = list(eq_path)
        # Rest 已由 plain 证明的分支附另一根正性乘积序节点; 附件不可用时
        # 剥离附件仍返回原 plain 节点 (搜索能力不回退)。
        for br, (L, S) in zip(branches, ((u, v), (v, u))):
            Rest = qd.rest_poly(Dpoly, Epoly, S)
            if qd._rest_plain_ok(Rest, kept_pairs, domain, S):
                _attach_other_root_order(br, kept_pairs, Fnorm, B, Dpoly, Epoly, L, S, domain)
        if _accepts(node, gamma, domain, goal):
            return node
        for br in branches:
            br.pop('other_root_order', None)
        if _accepts(node, gamma, domain, goal):
            return node
        # 尝试补 Rest 正性 / 含参基例组合后再验收
        node2 = dict(node)
        node2['branches'] = [dict(b) for b in branches]
        improved = False
        for br, (L, S) in zip(node2['branches'], ((u, v), (v, u))):
            Rest = qd.rest_poly(Dpoly, Epoly, S)
            if not qd._rest_plain_ok(Rest, kept_pairs, domain, S):
                comb = _find_rest_combination(Rest, kept_pairs, domain, scope, S)
                if comb is not None:
                    br['rest_combination'] = comb
                    improved = True
            Sd = add(mono(S), mono(d_var))
            Eqd = replace(Fnorm, L, Sd)
            F2, _k2, unsat = qd.eliminate_params(Fnorm, kept_pairs, domain)
            if not unsat and not set(poly_vars(F2)) <= {u, v}:
                Ip = replace(add(Rest, power(mono(L), 2), -1), L, Sd)
                comb = _find_base_combination(Eqd, Ip, kept_pairs, domain, scope, d_var)
                if comb is not None:
                    br['combination'] = comb
                    improved = True
        # rest_combination 已证 Rest>0 的分支同样可附乘积序附件
        for br, (L, S) in zip(node2['branches'], ((u, v), (v, u))):
            Rest = qd.rest_poly(Dpoly, Epoly, S)
            if ('rest_combination' in br
                    or qd._rest_plain_ok(Rest, kept_pairs, domain, S)):
                _attach_other_root_order(br, kept_pairs, Fnorm, B, Dpoly, Epoly, L, S, domain)
        if improved and _accepts(node2, gamma, domain, goal):
            return node2
        for br in node2['branches']:
            br.pop('other_root_order', None)
        if improved and _accepts(node2, gamma, domain, goal):
            return node2
    return None


def _accepts(node, gamma, domain, goal):
    try:
        json.dumps(node)
        return qd.verify(node, gamma, domain, goal) is True
    except Exception:
        return False


def _attach_other_root_order(br, kept_pairs, Fnorm, B, Dpoly, Epoly, L, S, domain):
    """positive 域分支附件: 以乘积序消去另一根正性, 成功时写入 br 并返回 True。

    调用方必须已证明 Rest(S)>0 (plain 判定或 rest_combination 已附在分支),
    且本附件在 qdescent.verify 中同样先重演该证明、后把 Rest>0 加入
    qorder 的 gamma。gamma_q 布局与核验侧逐字一致: kept 原子 (按
    kept_refs 顺序) + 方程 Fnorm=0 + Rest>0 + 分支序 L>=S。
    数学: L*L'=Rest-F/A (A 为归一化前二次系数), F=0 且 L>0、Rest>0 时
    由 qorder_search.propose_composite 给出 L'>0 的 product_order 节点。
    不声称 L'<L: 其上界 Rest<L^2 在分支内未证 (Ip>=0 恰是其反面),
    只在基例 case 系统内由 Ip>=0 参与矛盾, 不在此附件中引用。
    构造失败返回 False 且不改分支, 调用方回退原 plain 节点。
    """
    if domain != 'positive':
        return False
    try:
        from .qorder_search import propose_composite
        other = qd.other_root_poly(B, Dpoly, L, S)
        Rest = qd.rest_poly(Dpoly, Epoly, S)
        gamma_q = tuple(at for _i, at in kept_pairs) + (
            atom(Fnorm, '='), atom(Rest, '>'),
            atom(add(mono(L), mono(S), -1), '>='))
        node = propose_composite(gamma_q, atom(other, '>'), domain)
        if node is None:
            return False
        br['other_root_order'] = node
        return True
    except Exception:
        return False


def propose(gamma, goal, domain):
    """返回带 rule='well_order' 的单个 JSON 证明节点，或 None。"""
    try:
        if not isinstance(domain, str) or domain not in DOMAINS:
            return None
        if domain not in ('positive', 'natural'):
            return None
        if not isinstance(gamma, (tuple, list)):
            return None
        gamma = tuple(gamma)
        if len(gamma) > 64:
            return None
        for source, eq_ref, eq_path, Fraw in _candidate_eqs(gamma, goal):
            node = _try_build(gamma, goal, domain, source, eq_ref, eq_path, Fraw)
            if node is not None:
                return node
        return None
    except Exception:
        return None
