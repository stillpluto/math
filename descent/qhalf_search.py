"""half_obstruction 的有界搜索：返回单个 JSON 证明节点或 None。

不按题目/变量名/常数分派：对每个候选等式（gamma 等式或 !=/¬(=) 目标
的等式假设）枚举变量对 (x,y) 与剩余变量 z，构造新鲜有符号坐标
u=(x+y)/2、v=(x-y)/2（v 不当作正数），展开并约去内容得到正规化
乘积，再寻找同奇偶证据（显式差/余数前提优先，否则小模数枚举）、
互质前提 gcd(x,y)=1 与下游同余模数（枚举无合法赋值）。候选必须
通过 qhalf 独立核验后才返回；找不到只返回 None（搜索失败，不是反例）。
"""
from __future__ import annotations

import math
import time
from copy import deepcopy
from math import gcd

from .qformula import Atom, FalseF, Not, all_vars, atom, poly_to_json, poly_vars
from . import qhalf as qh

_MAX_GAMMA = 64
_MAX_ASSIGNMENTS = 250000
_BASE_MODULI = (4, 8, 16, 32, 3, 9, 5, 7, 11, 13)


def _expired(deadline):
    return deadline is not None and time.monotonic() >= deadline


def _effective(gamma, goal):
    """(eff_gamma, assumed) 或 None（目标形状不支持）。"""
    eff = list(gamma)
    if isinstance(goal, FalseF):
        return tuple(eff), False
    if isinstance(goal, Atom) and goal.op == '!=' and goal.modulus == 0:
        eff.append(atom(goal.p, '='))
        return tuple(eff), True
    if isinstance(goal, Not) and isinstance(goal.sub, Atom) and goal.sub.op == '=':
        eff.append(atom(goal.sub.p, '='))
        return tuple(eff), True
    return None


def _parity_candidates(eff, source, pat):
    out = []
    explicit = qh._explicit_parity(eff, pat['x'], pat['y'])
    if explicit is not None:
        out.append(explicit)
    srcvars = set(qh._parity_vars(pat))
    for modulus in (2, 4, 8):
        premises = []
        for i, g in enumerate(eff):
            if i == source:
                continue
            if isinstance(g, Atom) and g.op == '=' \
                    and set(poly_vars(g.p)) <= srcvars:
                premises.append(i)
            elif isinstance(g, Atom) and g.op == '|' and g.modulus > 0 \
                    and modulus % g.modulus == 0 \
                    and set(poly_vars(g.p)) <= srcvars:
                premises.append(i)
            elif qh._is_gcd_xy(g, pat['x'], pat['y']):
                premises.append(i)
        parity = {'method': 'enum', 'modulus': modulus,
                  'vars': qh._parity_vars(pat), 'premises': premises}
        try:
            qh._check_parity(parity, eff, source, pat)
        except ValueError:
            continue
        out.append(parity)
        break
    return out


def _extra_premises(eff, source, srcvars):
    out = []
    for i, g in enumerate(eff):
        if i == source or not isinstance(g, Atom):
            continue
        if g.op == '=' and set(poly_vars(g.p)) <= srcvars:
            out.append(i)
        elif g.op == '|' and g.modulus > 0 and set(poly_vars(g.p)) <= srcvars:
            out.append(i)
    return out


def _modulus_candidates(eff, extra, nvars):
    cand = set(_BASE_MODULI)
    divisors = {eff[i].modulus for i in extra
                if isinstance(eff[i], Atom) and eff[i].op == '|'}
    for d in divisors:
        for b in _BASE_MODULI:
            m = b * d // gcd(b, d)
            if m <= qh._MAX_MODULUS:
                cand.add(m)
    return sorted(cand, key=lambda m: (m ** nvars, m))


def propose(gamma, goal, domain, deadline=None, *, params=()):
    """返回带 rule='half_obstruction' 的单个 JSON 证明节点，或 None。"""
    try:
        return _propose(gamma, goal, domain, deadline, params)
    except Exception:
        return None


def _propose(gamma, goal, domain, deadline, params):
    if deadline is not None:
        if isinstance(deadline, bool) or not isinstance(deadline, (int, float)) \
                or not math.isfinite(deadline):
            return None
        if _expired(deadline):
            return None
    if domain not in ('integer', 'natural', 'positive'):
        return None
    if not isinstance(gamma, (tuple, list)) or len(gamma) > _MAX_GAMMA:
        return None
    gamma = tuple(gamma)
    got = _effective(gamma, goal)
    if got is None:
        return None
    eff, assumed = got
    sources = []
    if assumed:
        sources.append(len(eff) - 1)
    sources.extend(i for i, g in enumerate(eff)
                   if isinstance(g, Atom) and g.op == '=' and i not in sources)
    scope = set(params)
    for f in list(eff) + [goal]:
        scope.update(all_vars(f))
    fresh = qh._fresh_pair(scope)
    if fresh is None:
        return None
    u, v = fresh
    spent = 0
    for source in sources:
        if _expired(deadline):
            return None
        src = eff[source]
        for pat in qh._patterns(src.p):
            if _expired(deadline):
                return None
            norm = qh._normalize(pat, u, v)
            if norm is None:
                continue
            cop_ref = qh._coprime_ref(eff, pat['x'], pat['y'])
            coprime = ({'method': 'none'} if cop_ref is None
                       else {'method': 'ref', 'ref': cop_ref})
            parity_cands = _parity_candidates(eff, source, pat)
            if not parity_cands:
                continue
            srcvars = set(qh._parity_vars(pat))
            extra = _extra_premises(eff, source, srcvars)
            nvars = 2 + (1 if pat['z'] is not None else 0)
            for parity in parity_cands:
                for modulus in _modulus_candidates(eff, extra, nvars):
                    if _expired(deadline):
                        return None
                    spent += modulus ** nvars
                    if spent > _MAX_ASSIGNMENTS:
                        return None
                    premises = [i for i in extra
                                if eff[i].op == '='
                                or modulus % eff[i].modulus == 0]
                    try:
                        legal = qh._downstream_legal_exists(
                            norm, pat, u, v, eff, modulus, premises, cop_ref)
                    except ValueError:
                        continue
                    if legal:
                        continue
                    down = {'kind': 'congruence', 'modulus': modulus,
                            'premises': premises}
                    node = {
                        'rule': 'half_obstruction',
                        'source': source,
                        'assumed_goal': assumed,
                        'x': pat['x'], 'y': pat['y'], 'z': pat['z'],
                        'k': pat['k'], 'm': pat['m'],
                        'coeffs': [str(pat['ax']), str(pat['ay']), str(pat['az'])],
                        'u': u, 'v': v, 'v_signed': True,
                        'parity': deepcopy(parity),
                        'coprime': deepcopy(coprime),
                        'content': str(norm['content']),
                        'factors': [poly_to_json(norm['P']), poly_to_json(norm['Q'])],
                        'downstream': down,
                        'basis': qh._basis_text(
                            source, assumed, pat, u, v, parity, coprime,
                            norm['content'], norm['P'], norm['Q'],
                            norm['az_norm'], down),
                    }
                    try:
                        if qh.verify(node, gamma, domain, goal) is True:
                            return node
                    except ValueError:
                        continue
    return None
