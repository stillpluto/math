"""素指数证明搜索：p|f 时用全部互素邻居消去指数，在剩余组合上取 H=gcd(c_i*t_i)
（t_i 为已证目标倍数，否则 1）；H=0 时 v_f=0，否则 k|(H/gcd(c_f,H)) 时得 k|v_f。"""
from math import gcd
import re

_NAME = re.compile(r'[A-Za-z][A-Za-z0-9_]*\Z')


def _name(x):
    return isinstance(x, str) and _NAME.match(x) is not None


def _ok_inputs(balance, coprime, goals):
    if not isinstance(balance, dict) or not balance:
        return None
    for s, c in balance.items():
        if not _name(s) or type(c) is not int or abs(c) > 10 ** 6:
            return None
    if not isinstance(coprime, (list, tuple)):
        return None
    edges, neighbours = set(), {}
    for e in coprime:
        if not isinstance(e, (list, tuple)) or len(e) != 2:
            return None
        a, b = e
        if not _name(a) or not _name(b) or a == b:
            return None
        key = tuple(sorted((a, b)))
        if key in edges:
            return None
        edges.add(key)
        neighbours.setdefault(a, set()).add(b)
        neighbours.setdefault(b, set()).add(a)
    if not isinstance(goals, dict) or not goals:
        return None
    roots = set()
    for f, spec in goals.items():
        if not _name(f) or f not in balance or balance[f] == 0:
            return None
        if not isinstance(spec, (list, tuple)) or len(spec) != 2:
            return None
        k, root = spec
        if type(k) is not int or not 1 <= k <= 10 ** 6 or not _name(root):
            return None
        if root in balance or root in goals or root in roots:
            return None
        roots.add(root)
    return neighbours


def _attempt(f, balance, neighbours, goals, proven):
    # 用 f 的全部互素邻居消去，剩余系数取 gcd 判定。
    k, root = goals[f]
    elim = sorted(g for g in neighbours.get(f, ())
                  if g in balance and balance[g] != 0)
    elim_set = set(elim)
    remaining = []
    h = 0
    for s in sorted(balance):
        if balance[s] == 0 or s == f or s in elim_set:
            continue
        t = proven[s] if s in proven else 1
        remaining.append({'symbol': s, 'coefficient': balance[s],
                          'known_multiple': t,
                          'depends_on': s if s in proven else None})
        h = gcd(h, abs(balance[s] * t))
    g = gcd(abs(balance[f]), h)
    q = h // g if h else 0
    if h and q % k:
        return None
    return {
        'k': k,
        'root': root,
        'coefficient': balance[f],
        'cases': [
            {'case': 'not_divides', 'symbol': f, 'valuation': 0, 'divisor': k},
            {'case': 'divides', 'symbol': f,
             'eliminated': [{'symbol': x, 'edge': sorted((f, x))} for x in elim],
             'remaining': remaining,
             'modulus': h, 'gcd': g, 'quotient': q, 'divisor': k},
        ],
        'construction': {
            'root': root,
            'base': f,
            'exponent': k,
            'exponent_rule': {'numerator': 'v_p(base)', 'denominator': k},
            'empty_product': 1,
        },
    }


def build(balance, coprime, goals):
    """搜索素指数子证明；成功返回 JSON 字典，否则 None（不抛异常）。"""
    try:
        neighbours = _ok_inputs(balance, coprime, goals)
        if neighbours is None:
            return None
        proven, proofs, order = {}, {}, []
        pending = list(goals)
        while pending:
            progressed = False
            for f in list(pending):
                proof = _attempt(f, balance, neighbours, goals, proven)
                if proof is not None:
                    proofs[f] = proof
                    proven[f] = goals[f][0]
                    order.append(f)
                    pending.remove(f)
                    progressed = True
            if not progressed:
                return None
        return {'version': 1, 'order': order, 'goals': proofs}
    except (TypeError, ValueError, ArithmeticError):
        return None
