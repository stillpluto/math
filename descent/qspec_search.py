"""通用全称实例化搜索：从原式自动抽取 (W, P)，搜索非负证书，
并经 qrep_search 规划基引理 ``forall t in N, exists w, Q(w)=t``。

搜索侧只产出候选 ``qspec_plan``（见 qspec_check）；返回前经
qspec_check.verify 独立重放（基图、原式绑定、有限前缀 + 移位尾部系
数）才可交付。搜索失败只是 UNKNOWN 侧信息：``P`` 在某点取负是
搜索终止的诊断（stats reason），不冒充反例；基引理无路线同样只记
原因。程序自主选择的部分：解析原式确定权重与目标多项式、为每条
半轴逐点增大移位 ``S`` 直到移位展开系数全非负、基引理的证明路线
（直接/嵌入等由 qrep 规划器按能力回溯选择）。预设边界：实例化规
则模板、非负证书模式、次数/移位搜索界与基引理请求类型（见
reports/form-specialize.md）。不按题号/数值硬编码路线。
"""
from __future__ import annotations

import math
import time
from math import comb

from .qformula import (compile_context, formula_from_json, formula_to_json,
                       parse_formula, parse_given)
from .qspec_check import (MAX_SHIFT, _check_coeffs, _eval, _shifted,
                          _trim, parse_spec_goal_ast, verify)
from .qrep_check import validate_weights
from . import qrep_search as _qrep_search


def _is_int(v):
    return type(v) is int


def _check_time(v, name='time_budget_s'):
    if isinstance(v, bool) or not isinstance(v, (int, float)) \
            or not math.isfinite(float(v)) or not (0 < float(v) <= 600):
        raise ValueError(f'{name} 不合法')
    return float(v)


def _prepare_statement(goal, given, goal_ast, given_ast, domain, ws, stats):
    if goal_ast is not None:
        f = goal_ast
        if isinstance(f, dict):
            try:
                f = formula_from_json(f)
            except Exception:
                stats['reason'] = 'goal_ast_decode_failed'
                return None
        given_fs = []
        if given_ast is not None:
            if not isinstance(given_ast, (list, tuple)):
                raise ValueError('given_ast 须为列表或 None')
            for g in given_ast:
                if isinstance(g, dict):
                    try:
                        g = formula_from_json(g)
                    except Exception:
                        stats['reason'] = 'given_ast_decode_failed'
                        return None
                given_fs.append(g)
        elif given:
            if not isinstance(given, str):
                raise ValueError('given 须为文本')
            try:
                given_fs = parse_given(given)
            except Exception:
                stats['reason'] = 'given_parse_failed'
                return None
    elif goal is not None:
        if not isinstance(goal, str):
            raise ValueError('goal 须为文本')
        if given is not None and not isinstance(given, str):
            raise ValueError('given 须为文本')
        try:
            encoded, enc_given, _ = compile_context(goal, given or '')
            f = parse_formula(encoded)
            given_fs = parse_given(enc_given) if (enc_given or '').strip() else []
        except Exception:
            stats['reason'] = 'goal_parse_failed'
            return None
    else:
        return None
    try:
        ex = parse_spec_goal_ast(f, given_fs, domain)
    except Exception:
        stats['reason'] = 'statement_shape_not_recognized'
        return None
    if ex['weights'] != list(ws):
        stats['reason'] = 'statement_weights_mismatch'
        return None
    stats['extracted'] = {'weights': ex['weights'], 'poly': ex['poly'],
                          'param': ex['param']}
    from_text = goal_ast is None and goal is not None
    return {'goal_ast': formula_to_json(f),
            'given_ast': [formula_to_json(g) for g in given_fs],
            'domain': domain,
            'goal_text': goal if from_text else None,
            'given_text': (given or '') if from_text else None}


def _search_side(coeffs, max_shift, deadline):
    """逐点增大移位 S：前缀全非负且移位展开系数全非负即成证书。

    若 R(S)<0 而当前 S 的尾部尚未成立，则任何更大 S 的前缀都会含该
    负点、当前 S 的尾部常数项即 R(S) 为负，故非负性确已不成立，
    以诊断 reason 终止（不冒充正式反例证书）。"""
    for shift in range(max_shift + 1):
        if shift and time.monotonic() >= deadline:
            return None, 'time_budget_exceeded'
        expect = _shifted(list(coeffs), shift)
        if all(v >= 0 for v in expect):
            prefix = [_eval(list(coeffs), i) for i in range(shift)]
            return {'shift': shift, 'prefix': prefix, 'tail': expect}, None
        if _eval(list(coeffs), shift) < 0:
            return None, f'poly_negative_at_{shift}'
    return None, 'shift_budget_exceeded'


def _poly_cert(coeffs, domain, max_shift, deadline, stats):
    sides = []
    pos, reason = _search_side(coeffs, max_shift, deadline)
    if pos is None:
        stats['poly_reason'] = f'pos:{reason}'
        return None
    sides.append({'side': 'pos', **pos})
    if domain == 'integer':
        neg_coeffs = _trim([c if i % 2 == 0 else -c
                            for i, c in enumerate(coeffs)])
        neg, reason = _search_side(neg_coeffs, max_shift, deadline)
        if neg is None:
            stats['poly_reason'] = f'neg:{reason}'
            return None
        sides.append({'side': 'neg', **neg})
    stats['shifts'] = [s['shift'] for s in sides]
    kind = 'poly_nonneg_nat' if domain == 'natural' else 'poly_nonneg_int'
    return {'kind': kind, 'version': 1, 'coeffs': list(coeffs),
            'domain': domain, 'sides': sides}


def _base_lemma_text(ws):
    letters = 'abcdef'[:len(ws)]
    terms = '+'.join(f'{a}^2' if w == 1 else f'{w}*{a}^2'
                     for a, w in zip(letters, ws))
    return f"forall n exists {' '.join(letters)}. {terms}=n"


def discover(weights, goal=None, *, given='', given_ast=None, goal_ast=None,
             domain='natural', supplied=None, capabilities=None,
             time_budget_s=30.0, max_shift=256, stats=None):
    """搜索 ``forall n exists w. Q(w)=P(n)`` 的实例化证书或 None。

    weights/预算/domain 畸形抛 ValueError（positive 域明确拒绝）；
    原式不认、P 非负证书搜不到、基引理无路线返回 None 并在 stats
    记 reason（poly_reason/base_reason）。基引理经 qrep_search 规划：
    自然域请求整题结论 all_rep_nat（其内部含整数版 + 符号返回），
    整数域请求 all_rep_int；``supplied``/``capabilities`` 透传基规划器。
    """
    ws = validate_weights(weights)
    if type(domain) is not str or domain not in ('natural', 'integer'):
        raise ValueError('specialize 只支持 natural/integer 域（positive 拒绝）')
    tb = _check_time(time_budget_s)
    if not _is_int(max_shift) or not (0 <= max_shift <= MAX_SHIFT):
        raise ValueError('max_shift 不合法')
    if stats is None:
        stats = {}
    stats.pop('reason', None)
    stats['weights'] = list(ws)
    stats['domain'] = domain
    deadline = time.monotonic() + tb

    if goal is None and goal_ast is None:
        stats['reason'] = 'full_statement_required'
        return None
    statement = _prepare_statement(goal, given, goal_ast, given_ast,
                                   domain, ws, stats)
    if statement is None:
        return None
    poly = _check_coeffs(stats['extracted']['poly'])
    stats['poly'] = list(poly)

    poly_cert = _poly_cert(poly, domain, max_shift, deadline, stats)
    if poly_cert is None:
        stats['reason'] = 'poly_nonneg_not_found'
        return None

    remaining = deadline - time.monotonic()
    if remaining <= 0:
        stats['reason'] = 'time_budget_exceeded'
        return None
    base_stats = {}
    if domain == 'natural':
        base = _qrep_search.discover(
            ws, goal=_base_lemma_text(ws), domain='natural',
            request='all_rep_nat', supplied=supplied,
            capabilities=capabilities, time_budget_s=remaining,
            stats=base_stats)
    else:
        base = _qrep_search.discover(
            ws, domain='natural', request='all_rep_int',
            supplied=supplied, capabilities=capabilities,
            time_budget_s=remaining, stats=base_stats)
    stats['base'] = {k: base_stats[k] for k in
                     ('reason', 'failed_branch_reason', 'nodes',
                      'final_rules') if k in base_stats}
    if base is None:
        stats['reason'] = 'base_fact_missing'
        return None
    cert = {'kind': 'qspec_plan', 'version': 1, 'weights': list(ws),
            'domain': domain, 'poly': list(poly), 'statement': statement,
            'base_cert': base, 'poly_cert': poly_cert}
    if not verify(ws, cert):
        stats['reason'] = 'self_check_failed'
        return None
    stats['base_request'] = list(base['request'])
    return cert
