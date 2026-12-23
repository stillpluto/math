"""实例化一份全称表示引理。调用方提供基证书或显式指定其来源。

本模块不规划引理，也不查找磁盘上的答案。它只确定目标多项式、构造
非负证书并组装可独立重放的代换。基础证明必须与目标权重、见证域及
全称结论匹配。缺少或损坏的引理不会触发其它求解器。
"""
from __future__ import annotations

import math
import time

from .qformula import (compile_context, formula_from_json, formula_to_json,
                       parse_formula, parse_given)
from .qnonneg import MAX_SHIFT, check_coeffs
from .qnonneg_search import discover as prove_nonnegative
from .qspec_check import parse_spec_goal_ast, verify
from .qrep_check import validate_weights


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


def discover(weights, goal=None, *, given='', given_ast=None, goal_ast=None,
             domain='natural', base_cert=None, base_search=None,
             time_budget_s=30.0, max_shift=256, stats=None):
    """代换已证的 Q(w)=t，返回自包含的 qspec_plan，不能闭合时返回 None。

    base_cert 是 qrep_plan 完整证明图。base_search 是可选的外部提供者，
    接收 weights, domain, time_budget_s, stats。两种输入均须重放。
    """
    if base_cert is not None and base_search is not None:
        raise ValueError('只能指定一种基引理来源')
    ws = validate_weights(weights)
    if type(domain) is not str or domain not in ('natural', 'integer'):
        raise ValueError('specialize 只支持 natural/integer 域（positive 拒绝）')
    tb = _check_time(time_budget_s)
    if not _is_int(max_shift) or not (0 <= max_shift <= MAX_SHIFT):
        raise ValueError('max_shift 不合法')
    if stats is None:
        stats = {}
    for field in ('reason', 'base_source', 'base', 'base_request', 'poly_reason', 'shifts'):
        stats.pop(field, None)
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
    poly = check_coeffs(stats['extracted']['poly'])
    stats['poly'] = list(poly)

    poly_cert = prove_nonnegative(poly, domain, deadline=deadline,
                                  max_shift=max_shift, stats=stats)
    if poly_cert is None:
        stats['reason'] = 'poly_nonneg_not_found'
        return None

    remaining = deadline - time.monotonic()
    if remaining <= 0:
        stats['reason'] = 'time_budget_exceeded'
        return None
    base = base_cert
    if base_search is not None:
        base_stats = {}
        base = base_search(ws, domain=domain, time_budget_s=remaining, stats=base_stats)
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
    stats['base_source'] = 'supplied' if base_cert is not None else 'provider'
    return cert
