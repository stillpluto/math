"""显式启用的表示法实验。预设证明图和依赖该图的代换共用时间上限。

这里是两种搜索的唯一接线处。独立的代换工具不读取题库，也不自行
启动表示法规划器。最终判定由 qsearch 调用原题核验器完成。
"""
from __future__ import annotations

import time
from functools import partial

from .qformula import ForAll, Imp
from .statement import TooLarge


def _plan_base(weights, *, domain, **options):
    from .qrep_search import discover
    if domain == 'integer':
        return discover(weights, request='all_rep_int', **options)

    # 旧版自然数域证书还需绑定全称原式。
    letters = 'abcdef'[:len(weights)]
    terms = '+'.join(f'{a}^2' if w == 1 else f'{w}*{a}^2'
                     for a, w in zip(letters, weights))
    goal = f"forall n exists {' '.join(letters)}. {terms}=n"
    return discover(weights, goal=goal, request='all_rep_nat', **options)


def discover_specialization(weights, goal=None, *, supplied=None, capabilities=None, **options):
    """实验对照入口，显式选择预设路线来生成代换所需的基础引理。"""
    from .qspec_search import discover
    provider = partial(_plan_base, supplied=supplied, capabilities=capabilities)
    return discover(weights, goal, base_search=provider, **options)


def _try_plan(route, goal, given, domain, deadline, stats):
    log = stats[route]
    if route == 'qrep':
        from .qrep_check import parse_universal_goal_ast as parse, validate_weights
        from .qrep_search import discover
        options = {'request': 'all_rep_nat'}
        fields = ('reason', 'failed_branch_reason', 'nodes', 'final_rules')
    else:
        from .qspec_check import parse_spec_goal_ast as parse, validate_weights
        discover = discover_specialization
        options = {}
        fields = ('reason', 'poly_reason', 'shifts', 'base_request')

    try:
        form = parse(goal, given, domain)
    except ValueError as err:
        log['reason'] = f'inapplicable:statement_shape:{err}'[:500]
        return None
    try:
        weights = validate_weights(form['weights'])
    except ValueError as err:
        size = len(form['weights'])
        log['reason'] = f'inapplicable:weights_not_supported(dim={size}):{err}'[:500]
        return None

    if (route == 'qspec' and domain == 'natural' and form['poly'] == [0, 1]
            and stats['qrep']['attempted']):
        log['reason'] = 'duplicate_of_qrep_identity'
        return None
    remaining = deadline - time.monotonic()
    if remaining <= 0:
        log['reason'] = 'no_time_remaining'
        return None
    log['attempted'] = True
    details = {}
    cert = discover(weights, goal_ast=goal, given_ast=given, domain=domain,
                    time_budget_s=remaining, stats=details, **options)
    log['discover'] = {key: details[key] for key in fields if key in details}
    if cert is None:
        log['reason'] = 'not_found'
        return None
    if isinstance(cert, dict) and cert.get('rule') == route + '_goal':
        return cert
    return {'rule': route + '_goal', 'cert': cert}


def candidates(goal, gamma, domain, deadline, stats):
    """按顺序尝试直接表示与代换，后者只能使用前者剩下的预算。"""
    head = goal
    while isinstance(head, Imp):
        head = head.right
    for route in ('qrep', 'qspec'):
        log = stats[route]
        start = time.monotonic()
        if start >= deadline:
            log['reason'] = 'no_time_remaining'
        elif domain != 'natural' and not (route == 'qspec' and domain == 'integer'):
            log['reason'] = 'inapplicable:domain'
        elif not isinstance(head, ForAll):
            log['reason'] = 'inapplicable:not_universal'
        else:
            node = None
            try:
                node = _try_plan(route, goal, list(gamma), domain, deadline, stats)
            except ImportError:
                log['reason'] = f'unavailable:{route}_module_missing'
            except TooLarge as err:
                log['reason'] = f'resource_limit:TooLarge:{err}'[:500]
            except TypeError as err:
                log['reason'] = f'unavailable:discover_call_failed:{err}'[:500]
            log['time'] = time.monotonic() - start
            if node is not None:
                yield route, node
