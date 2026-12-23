"""在一条或两条半轴上搜索整数多项式非负证书。"""
import time

from .qnonneg import MAX_SHIFT, RULES, check_coeffs, coefficients, shifted, trim


def _search_side(coeffs, max_shift, deadline):
    """逐点增大移位 S：前缀全非负且移位展开系数全非负即成证书。

    若 R(S)<0 而当前 S 的尾部尚未成立，则任何更大 S 的前缀都会含该
    负点、当前 S 的尾部常数项即 R(S) 为负，故非负性确已不成立，
    以诊断 reason 终止（不冒充正式反例证书）。"""
    prefix = []
    for shift in range(max_shift + 1):
        if time.monotonic() >= deadline:
            return None, 'time_budget_exceeded'
        expect = shifted(coeffs, shift)
        if all(v >= 0 for v in expect):
            return {'shift': shift, 'prefix': prefix, 'tail': expect}, None
        prefix.append(expect[0])
        if expect[0] < 0:
            return None, f'poly_negative_at_{shift}'
    return None, 'shift_budget_exceeded'


def discover(coeffs, domain, *, deadline, max_shift=256, stats=None):
    """搜索一元非负证书。失败或超时返回 None，不给出否定结论。"""
    if (type(domain) is not str or domain not in RULES or type(max_shift) is not int
            or not 0 <= max_shift <= MAX_SHIFT):
        raise ValueError('非负证书的域或移位上限不合法')
    coeffs = check_coeffs(coeffs)
    if stats is None:
        stats = {}
    sides = []
    pos, reason = _search_side(coeffs, max_shift, deadline)
    if pos is None:
        stats['poly_reason'] = f'pos:{reason}'
        return None
    sides.append({'side': 'pos', **pos})
    if domain == 'integer':
        neg_coeffs = trim([c if i % 2 == 0 else -c
                            for i, c in enumerate(coeffs)])
        neg, reason = _search_side(neg_coeffs, max_shift, deadline)
        if neg is None:
            stats['poly_reason'] = f'neg:{reason}'
            return None
        sides.append({'side': 'neg', **neg})
    stats['shifts'] = [s['shift'] for s in sides]
    return {'kind': RULES[domain], 'version': 1, 'coeffs': list(coeffs),
            'domain': domain, 'sides': sides}


def propose(goal, params, domain, deadline):
    coeffs = coefficients(goal, params)
    if coeffs is None or coeffs[-1] < 0:
        return None
    cert = discover(coeffs, domain, deadline=deadline)
    if cert is not None:
        return {'rule': cert['kind'], 'cert': cert}
    return None
