"""通用乘积序推理搜索（rule='product_order'）。

接口：propose(gamma, goal, domain, *, deadline=None) -> 单个 JSON 证明节点或 None；
prove_positive(target, gamma, domain, *, deadline=None) -> 证明 Atom(target,'>')
的 product_order 节点或 None（严格下界正性接口）；find_sign_evidence 返回 qorder 符号证据。
deadline 为 time.monotonic() 绝对截止时刻，内部组合/递归到期即返回 None。
候选因子来自目标/前提的项、变量与原子多项式（有界池），积项由等式前提的
常数系数组合生成；正性/下界证据由 qorder 的组合/积同号/偶单项式重放。
返回前调用 qorder.verify 自检，搜索器不拥有证明权限。
"""
from __future__ import annotations

import math
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations

from .qlinear import solve as _solve
from .statement import DOMAINS, add, mono, mul, power, scale
from .qformula import Atom, atom, poly_to_json, poly_vars
from .qorder import formula_params, verify as _verify_node

_MAX_GAMMA = 512
_MAX_Y = 72
_MAX_Z = 28
_MAX_COMBO_SOLVES = 4000


def _norm(p):
    return {k: Fraction(v) for k, v in p.items() if v}


def _degree(p):
    return max((len(k) for k in p), default=0)


def _key(p):
    return tuple(sorted(p.items()))


def _normalize_deadline(deadline):
    """None 或有限 int/float 绝对 monotonic 时刻；其余返回 False 标记不合法。"""
    if deadline is None:
        return None
    if isinstance(deadline, bool) or not isinstance(deadline, (int, float)):
        return False
    value = float(deadline)
    return value if math.isfinite(value) else False


def _expired(deadline):
    return deadline is not None and time.monotonic() >= deadline


class _SignFinder:
    def __init__(self, gamma, domain, params, deadline=None):
        self.gamma = gamma
        self.domain = domain
        self.params = tuple(params)
        self.deadline = deadline
        self.cache = {}
        self.solves = 0
        self.specs = []
        for i, g in enumerate(gamma):
            if not isinstance(g, Atom) or g.op == '|' or g.op == '!=':
                continue
            strict = g.op == '>'
            self.specs.append({
                'kind': 'ref', 'payload': i, 'poly': dict(g.p),
                'cls': 'free' if g.op == '=' else 'nonneg', 'strict': strict,
            })
        if domain == 'natural':
            for v in self.params:
                self.specs.append({'kind': 'domain', 'payload': v, 'poly': mono(v),
                                   'cls': 'nonneg', 'strict': False})
        elif domain == 'positive':
            for v in self.params:
                self.specs.append({'kind': 'domain', 'payload': v, 'poly': mono(v),
                                   'cls': 'nonneg', 'strict': True})
                self.specs.append({'kind': 'domain1', 'payload': v,
                                   'poly': add(mono(v), {'': Fraction(1)}, -1),
                                   'cls': 'nonneg', 'strict': False})
        for base in self._square_bases():
            self.specs.append({'kind': 'square', 'payload': base,
                               'poly': power(base, 2), 'cls': 'nonneg', 'strict': False})
        self._factor_pool_cache = None

    def _expired(self):
        return _expired(self.deadline)

    # ----- 候选底/因子池 -----
    def _square_bases(self):
        out, seen = [], set()

        def push(p):
            p = _norm(p)
            if not p or len(p) > 3 or _key(p) in seen or len(out) >= 16:
                return
            seen.add(_key(p))
            out.append(p)

        for v in self.params:
            push(mono(v))
        for g in self.gamma:
            if isinstance(g, Atom):
                for m, c in g.p.items():
                    if m and all(n % 2 == 0 for n in Counter(m).values()):
                        half = ''.join(ch * (m.count(ch) // 2) for ch in sorted(set(m)))
                        push(mono(half))
        for a, b in combinations(self.params, 2):
            push(add(mono(a), mono(b)))
            push(add(mono(a), mono(b), -1))
            if len(out) >= 16:
                break
        for g in self.gamma:
            if isinstance(g, Atom) and len(g.p) <= 3:
                push(dict(g.p))
        return out

    def _factor_pool(self):
        if self._factor_pool_cache is not None:
            return self._factor_pool_cache
        out, seen = [], set()

        def push(p):
            p = _norm(p)
            if not p or len(p) > 4 or _degree(p) > 4 or _key(p) in seen or len(out) >= 48:
                return
            seen.add(_key(p))
            out.append(p)

        for v in self.params:
            push(mono(v))
        for g in self.gamma:
            if isinstance(g, Atom):
                for m, c in g.p.items():
                    push({m: Fraction(1)})
                    if c not in (Fraction(1),):
                        push({m: c})
                if len(g.p) <= 4:
                    push(dict(g.p))
        for a, b in combinations(self.params, 2):
            push(add(mono(a), mono(b)))
            push(add(mono(a), mono(b), -1))
            push({''.join(sorted(a + b)): Fraction(1)})
        self._factor_pool_cache = out
        return out

    # ----- 线性组合证据 -----
    def _combination(self, signed, strict_needed, effort):
        free_idx = [i for i, s in enumerate(self.specs) if s['cls'] == 'free']
        other_idx = [i for i, s in enumerate(self.specs) if s['cls'] != 'free']
        max_other = 2 if effort == 0 else 3
        max_eq = 1 if effort == 0 else min(3, len(free_idx))
        universe = sorted(set(signed) | {k for s in self.specs for k in s['poly']} | {''})
        if len(universe) > 40:
            keep = [s for s in self.specs if s['cls'] == 'free' or set(s['poly']) & set(signed)]
            if len(keep) < len(self.specs):
                self.specs = keep
                universe = sorted(set(signed) | {k for s in self.specs for k in s['poly']} | {''})
                free_idx = [i for i, s in enumerate(self.specs) if s['cls'] == 'free']
                other_idx = [i for i, s in enumerate(self.specs) if s['cls'] != 'free']
        max_attempts = 300 if effort == 0 else 900
        attempts = 0

        def try_subset(idxs):
            nonlocal attempts
            attempts += 1
            self.solves += 1
            if attempts > max_attempts or self.solves > _MAX_COMBO_SOLVES or self._expired():
                return None
            cols = [self.specs[i]['poly'] for i in idxs] + [{ '': Fraction(1)}]
            rows = [[c.get(u, Fraction(0)) for c in cols] for u in universe]
            rhs = [signed.get(u, Fraction(0)) for u in universe]
            sol = _solve(rows, rhs)
            if sol is None:
                return None
            for j, i in enumerate(idxs):
                if self.specs[i]['cls'] != 'free' and sol[j] < 0:
                    return None
            if sol[-1] < 0:
                return None
            terms, squares = [], []
            strict, weak = False, False
            for j, i in enumerate(idxs):
                if not sol[j]:
                    continue
                spec = self.specs[i]
                if spec['kind'] == 'ref':
                    terms.append({'ref': spec['payload'], 'coeff': str(sol[j])})
                    if spec['cls'] != 'free':
                        weak = True
                        if spec['strict']:
                            strict = True
                elif spec['kind'] in ('domain', 'domain1'):
                    terms.append({spec['kind']: spec['payload'], 'coeff': str(sol[j])})
                    weak = True
                    if spec['strict']:
                        strict = True
                else:
                    squares.append({'poly': poly_to_json(spec['payload']), 'coeff': str(sol[j])})
                    weak = True
            offset = sol[-1]
            if offset:
                strict = True
            op_ev = '>' if strict else ('>=' if weak else '=')
            if strict_needed and op_ev != '>':
                return None
            return ({'method': 'combination', 'terms': terms, 'squares': squares,
                     'offset': str(offset)}, op_ev)

        for total in range(max_eq + max_other + 1):
            for eq_size in range(min(max_eq, total) + 1):
                other_size = total - eq_size
                if other_size < 0 or other_size > max_other:
                    continue
                for eqs in combinations(free_idx, eq_size):
                    for sub in combinations(other_idx, other_size):
                        got = try_subset(eqs + sub)
                        if got is not None:
                            return got
                        if attempts > max_attempts or self.solves > _MAX_COMBO_SOLVES or self._expired():
                            return None
        return None

    def _wrap_combination(self, target, orientation, payload, op_ev):
        if op_ev == '>':
            op = '>' if orientation > 0 else '<'
        elif op_ev == '>=':
            op = '>=' if orientation > 0 else '<='
        else:  # '=' 蕴含弱符号
            op = '>=' if orientation > 0 else '<='
        # _combination 的 payload 证明 signed=orientation*target，核验器以
        # evidence['poly']==target 且组合多项式==signed/相应符号为准：
        # 这里把组合载荷直接挂在 target 上，op 为 target 的符号关系。
        return {'poly': poly_to_json(target), 'op': op,
                'evidence': {'kind': 'combination', 'terms': payload['terms'],
                             'squares': payload['squares'], 'offset': payload['offset']}}

    # ----- 积同号证据 -----
    def _product_evidence(self, target, orientation, strict_needed, effort, depth):
        deg = _degree(target)
        if deg < 2 or depth >= 2:
            return None
        pool = list(self._factor_pool())
        # 目标单项式的因子拆分
        if len(target) == 1:
            (m, c), = target.items()
            if 0 < len(m) <= 6:
                for mask in range(1, (1 << len(m)) - 1):
                    left = ''.join(sorted(m[i] for i in range(len(m)) if mask >> i & 1))
                    right = ''.join(sorted(m[i] for i in range(len(m)) if not (mask >> i & 1)))
                    for cand in ({left: Fraction(1)}, {right: Fraction(1)},
                                 {left: c}, {right: c}):
                        if cand not in pool:
                            pool.append(cand)
        for t in target:
            if {t: target[t]} not in pool:
                pool.append({t: target[t]})
        if orientation > 0:
            strict_patterns = [(1, 1), (-1, -1)]
        else:
            strict_patterns = [(1, -1), (-1, 1)]
        patterns = []
        if strict_needed:
            patterns = [(sp, sq, True, True) for sp, sq in strict_patterns]
        else:
            patterns = ([(sp, sq, True, True) for sp, sq in strict_patterns]
                        + [(sp, sq, True, False) for sp, sq in strict_patterns]
                        + [(sp, sq, False, True) for sp, sq in strict_patterns])
        for i, p in enumerate(pool):
            if self._expired():
                return None
            if not (1 <= _degree(p) < deg):
                continue
            for q in pool[i:]:
                if not (1 <= _degree(q) < deg):
                    continue
                try:
                    if mul(p, q) != target:
                        continue
                except Exception:
                    continue
                for sp, sq, p_strict, q_strict in patterns:
                    if self._expired():
                        return None
                    lev = self.find(p, p_strict, sp, effort, depth + 1)
                    if lev is None:
                        continue
                    qev = self.find(q, q_strict, sq, effort, depth + 1)
                    if qev is None:
                        continue
                    strict_prod = p_strict and q_strict
                    if strict_prod:
                        op = '>' if orientation > 0 else '<'
                    else:
                        op = '>=' if orientation > 0 else '<='
                    return {'poly': poly_to_json(target), 'op': op,
                            'evidence': {'kind': 'product', 'left': lev, 'right': qev}}
        return None

    # ----- 主符号查找 -----
    def find(self, target, strict_needed, orientation, effort=0, depth=0):
        if self._expired():
            return None
        target = _norm(target)
        key = (_key(target), bool(strict_needed), int(orientation), int(effort), depth >= 2)
        if key in self.cache:
            return self.cache[key]
        result = self._find_inner(target, bool(strict_needed), int(orientation), effort, depth)
        if not self._expired():
            self.cache[key] = result
        return result

    def _find_inner(self, target, strict_needed, orientation, effort, depth):
        if self._expired():
            return None
        signed = scale(target, orientation)
        # 常数 / 零
        if not signed:
            if strict_needed:
                return None
            payload = {'terms': [], 'squares': [], 'offset': '0'}
            return self._wrap_combination(target, orientation, payload, '=')
        if set(signed) <= {''}:
            val = signed.get('', Fraction(0))
            if val > 0:
                payload = {'terms': [], 'squares': [], 'offset': str(val)}
                return self._wrap_combination(target, orientation, payload, '>')
            if val == 0 and not strict_needed:
                payload = {'terms': [], 'squares': [], 'offset': '0'}
                return self._wrap_combination(target, orientation, payload, '=')
            return None
        # 偶次单项式
        if len(signed) == 1:
            (m, c), = signed.items()
            if c > 0 and all(n % 2 == 0 for n in Counter(m).values()):
                strict_proven = self.domain == 'positive'
                if not strict_needed or strict_proven:
                    op = ('>' if strict_proven else '>=') if orientation > 0 else ('<' if strict_proven else '<=')
                    return {'poly': poly_to_json(target), 'op': op, 'evidence': {'kind': 'even'}}
        got = self._combination(signed, strict_needed, effort)
        if got is not None:
            payload, op_ev = got
            return self._wrap_combination(target, orientation, payload, op_ev)
        prod = self._product_evidence(target, orientation, strict_needed, effort, depth)
        if prod is not None:
            return prod
        return None


def find_sign_evidence(target, gamma, domain, strict=True, positive=True, *, deadline=None):
    """通用正性/下界符号证据搜索：证明 target>0（或 <0）/>=0（或 <=0），失败 None。

    返回 qorder 符号证据 {'poly': poly_json(target), 'op': '>'/'>='/'<'/'<=',
    'evidence': {'kind':'combination'|'product'|'even', ...}}，格式见 qorder.sign_set。
    deadline 为 time.monotonic() 绝对截止时刻；到期返回 None。
    """
    try:
        deadline = _normalize_deadline(deadline)
        if deadline is False or _expired(deadline):
            return None
        if not isinstance(domain, str) or domain not in DOMAINS:
            return None
        if not isinstance(gamma, (tuple, list)) or isinstance(gamma, (str, bytes)):
            return None
        if len(gamma) > _MAX_GAMMA:
            return None
        target = _norm(target)
        params = list(formula_params(tuple(gamma)))
        for v in poly_vars(target):
            if v not in params:
                params.append(v)
        finder = _SignFinder(tuple(gamma), domain, tuple(params), deadline=deadline)
        return finder.find(target, bool(strict), 1 if positive else -1, effort=1)
    except Exception:
        return None


def _eq_combo(diff, eq_refs):
    if not diff:
        return []
    if not eq_refs:
        return None
    universe = sorted(set(diff) | {k for _, p in eq_refs for k in p})
    cols = [p for _, p in eq_refs]
    rows = [[c.get(u, Fraction(0)) for c in cols] for u in universe]
    rhs = [diff.get(u, Fraction(0)) for u in universe]
    sol = _solve(rows, rhs)
    if sol is None:
        return None
    return [{'ref': eq_refs[j][0], 'coeff': str(sol[j])} for j in range(len(cols)) if sol[j]]


def _z_candidates(xy, gamma, eq_refs, effort, deadline=None):
    out, seen = [], set()

    def push(z, terms):
        z = _norm(z)
        if len(z) > 20 or _key(z) in seen or len(out) >= _MAX_Z:
            return
        seen.add(_key(z))
        out.append((z, terms))

    push(xy, [])
    for ref, e in eq_refs:
        push(add(xy, e, -1), [{'ref': ref, 'coeff': '1'}])
        push(add(xy, e, 1), [{'ref': ref, 'coeff': '-1'}])
        for m in sorted(set(xy) & set(e)):
            k = xy[m] / e[m]
            if k in (Fraction(1), Fraction(-1)) or abs(k) > 20:
                continue
            push(add(xy, e, -k), [{'ref': ref, 'coeff': str(k)}])
    for g in gamma:
        if _expired(deadline):
            return out
        if isinstance(g, Atom) and g.op != '|':
            for z in (dict(g.p), scale(g.p, -1)):
                terms = _eq_combo(add(xy, z, -1), eq_refs)
                if terms is not None:
                    push(z, terms)
    if effort >= 1 and len(eq_refs) >= 2 and not _expired(deadline):
        for (r1, e1), (r2, e2) in combinations(eq_refs[:6], 2):
            for s1 in (Fraction(1), Fraction(-1)):
                for s2 in (Fraction(1), Fraction(-1)):
                    z = add(add(xy, e1, -s1), e2, -s2)
                    push(z, [{'ref': r1, 'coeff': str(s1)}, {'ref': r2, 'coeff': str(s2)}])
    return out


def _y_candidates(gamma, goal, params):
    out, seen = [], set()

    def push(p):
        p = _norm(p)
        if not p or len(p) > 8 or _degree(p) > 6 or _key(p) in seen or len(out) >= _MAX_Y:
            return
        if any(abs(c.numerator) > 1000 or c.denominator > 1000 for c in p.values()):
            return
        seen.add(_key(p))
        out.append(p)

    for v in params:
        push(mono(v))
    for m, c in goal.p.items():
        push({m: c})
        push({m: Fraction(1) if c > 0 else Fraction(-1)})
    for a, b in combinations(params, 2):
        push({''.join(sorted(a + b)): Fraction(1)})
    for g in gamma:
        if isinstance(g, Atom):
            for m, c in g.p.items():
                push({m: Fraction(1)})
                push({m: Fraction(-1)})
            push(dict(g.p))
            push(scale(g.p, -1))
    for a, b in combinations(params, 2):
        push(add(mono(a), mono(b)))
        push(add(mono(a), mono(b), -1))
        push(add(mono(b), mono(a), -1))
        push({''.join(sorted(a + b)): Fraction(1)})
    for v in params:
        push(scale(mono(v), -1))
        push({v * 2: Fraction(1)})
    for c in (Fraction(1), Fraction(-1), Fraction(2), Fraction(-2)):
        push({'': c})
    return out


def propose(gamma, goal, domain, *, deadline=None):
    """搜索 product_order 节点；成功返回 JSON 节点 dict，失败返回 None。

    deadline 为可选 keyword-only 的 time.monotonic() 绝对截止时刻；内部候选
    组合/递归符号查找到期即返回 None。节点格式见 qorder 模块 docstring。
    """
    try:
        deadline = _normalize_deadline(deadline)
        if deadline is False or _expired(deadline):
            return None
        if not isinstance(domain, str) or domain not in DOMAINS:
            return None
        if not isinstance(gamma, (tuple, list)) or isinstance(gamma, (str, bytes)):
            return None
        gamma = tuple(gamma)
        if len(gamma) > _MAX_GAMMA:
            return None
        if not isinstance(goal, Atom) or goal.op not in ('>', '>=') or goal.modulus != 0:
            return None
        if not goal.p:
            return None
        params = formula_params(gamma, goal)
        if len(params) > 12:
            return None
        eq_refs = [(i, dict(g.p)) for i, g in enumerate(gamma)
                   if isinstance(g, Atom) and g.op == '=' and g.modulus == 0]
        finder = _SignFinder(gamma, domain, params, deadline=deadline)
        x = dict(goal.p)
        strict_goal = goal.op == '>'
        for effort in (0, 1):
            if _expired(deadline):
                return None
            for y in _y_candidates(gamma, goal, params):
                if _expired(deadline):
                    return None
                y_sign = y_orient = None
                for orient in (1, -1):
                    y_sign = finder.find(y, True, orient, effort)
                    if y_sign is not None:
                        y_orient = orient
                        break
                if y_sign is None:
                    continue
                try:
                    xy = mul(x, y)
                except Exception:
                    continue
                if len(xy) > 64:
                    continue
                if _expired(deadline):
                    return None
                for z, terms in _z_candidates(xy, gamma, eq_refs, effort, deadline):
                    if _expired(deadline):
                        return None
                    z_sign = finder.find(z, strict_goal, y_orient, effort)
                    if z_sign is None or _expired(deadline):
                        if _expired(deadline):
                            return None
                        continue
                    node = {'rule': 'product_order', 'y': poly_to_json(y),
                            'z': poly_to_json(z), 'product_terms': terms,
                            'y_sign': y_sign, 'z_sign': z_sign}
                    try:
                        if _verify_node(node, gamma, domain, goal) is True:
                            return node
                    except Exception:
                        continue
        return None
    except Exception:
        return None


def prove_positive(target, gamma, domain, *, deadline=None):
    """严格下界正性接口：搜索证明 Atom(target,'>') 的 product_order 节点。

    target 为多项式 dict，或 op='>' 的 Atom（op='>=' 不满足严格性，返回 None）。
    返回的节点可直接作为该严格原子目标的证明树节点，并满足
    qorder.verify(node, gamma, domain, atom(target,'>')) is True；
    找不到或 deadline 到期返回 None。需要裸符号证据时用 find_sign_evidence。
    """
    try:
        deadline = _normalize_deadline(deadline)
        if deadline is False or _expired(deadline):
            return None
        if isinstance(target, Atom):
            if target.op != '>' or target.modulus != 0 or not target.p:
                return None
            goal = target
        else:
            poly = _norm(target)
            if not poly:
                return None
            goal = atom(poly, '>')
        return propose(gamma, goal, domain, deadline=deadline)
    except Exception:
        return None
