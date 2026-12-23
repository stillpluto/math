"""数论搜索和独立核验共同使用的事实表示。"""
from fractions import Fraction


def _canon(fact):
    import json
    return json.dumps(fact, sort_keys=True)


def _normalize_poly(poly):
    return {''.join(sorted(k)): v for k, v in poly.items() if Fraction(v)}


def _normalize_fact(fact):
    out = {}
    for key, value in fact.items():
        if key in ('poly', 'expr', 'a', 'b', 'c', 'd', 'bound', 'divisor', 'value', 'modpoly') \
                and isinstance(value, dict):
            out[key] = _normalize_poly(value)
        elif key in ('factors', 'exprs') and isinstance(value, list):
            out[key] = [_normalize_poly(p) for p in value]
        else:
            out[key] = value
    return out
