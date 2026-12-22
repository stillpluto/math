"""比较四种多项式欧几里得调度方式，输出 JSON 到 stdout。

从仓库根目录运行 python3 -m benchmarks.poly_euclid_ablation。
所有组使用同一批原始题面、模式 C、时间预算与事实上限。
"""
import argparse
import copy
import json
import os
import sys
import time
from contextlib import ExitStack
from unittest.mock import patch

from descent import ntcheck, ntkernel
from descent.proofcheck import decode_poly, encode_poly
from descent.statement import add, mul_unchecked
from tests.ntdata import P, congruent, coprime, efactored, eq, gcd_dvd, perfect_power
from tests.ntdata2 import alloc


APPLICATORS = (
    '_apply_poly_euclid', '_apply_cong_poly',
    '_apply_coprime_euclid', '_apply_gcd_elim',
)
VARIANTS = ('all_disabled', 'cong_disabled', 'default', 'all_enabled')


def cases():
    a = {'x': 1, 'y': 1}
    b = {'xxxx': 1, 'xxxy': -1, 'xxyy': 1, 'xyyy': -1, 'yyyy': 1}
    dm_givens = [eq({'xxxxx': 1, 'yyyyy': 1, 'zzz': -1}),
                 coprime({'x': 1}, {'y': 1}),
                 {'kind': 'nonzero', 'poly': P({'xyz': 1, '': -1})}]
    pos3 = {'x': 'posint', 'y': 'posint', 'z': 'posint'}
    s_plus_t = P({'s': 1, 't': 1})
    q = P({'ss': 1, 'tt': 3, 'st': 2, 's': 5, 't': -7})
    remainder = P({'sss': 6})
    composite = encode_poly(add(mul_unchecked(decode_poly(q), decode_poly(s_plus_t)),
                                decode_poly(remainder)))
    composite_givens = [
        {'kind': 'eq_factored', 'factors': [s_plus_t, composite],
         'expr': encode_poly(mul_unchecked(decode_poly(s_plus_t), decode_poly(composite)))},
        coprime({'s': 1}, {'t': 1}),
    ]
    mod = P({'x': 1, 'y': 1})
    cong_givens = [
        {'kind': 'cong_poly', 'a': P({'xx': 1}), 'b': P({'': 1}), 'modpoly': mod},
        {'kind': 'cong_poly', 'a': P({'y': 1}), 'b': P({'x': 1}), 'modpoly': mod},
    ]
    int2 = {'x': 'int', 'y': 'int'}
    ordinary_givens = [eq({'y': 1, 'x': -2, '': -1})]
    return [
        ('n5_gcd_bound', gcd_dvd(a, b, {'': 5}), dm_givens, pos3),
        ('n5_gcd_eq', {'kind': 'gcd_eq_pair', 'a': P(a), 'b': P(b),
                       'c': P(a), 'd': P({'': 5})}, dm_givens, pos3),
        ('non_power_sum', {'kind': 'gcd_eq_pair', 'a': s_plus_t, 'b': composite,
                           'c': s_plus_t, 'd': P({'': 6})},
         composite_givens, {'s': 'posint', 't': 'posint'}),
        ('coprime_cube_allocation', alloc(a, 3, 1),
         [efactored([a, {'xx': 1, 'xy': 1, 'yy': 1}], {'zzz': 1}),
          coprime({'x': 1}, {'y': 1}), perfect_power({'zzz': 1}, 3)],
         dict.fromkeys('xyz', 'int')),
        ('symbolic_congruence_add',
         {'kind': 'cong_poly', 'a': P({'xx': 1, 'y': 1}),
          'b': P({'x': 1, '': 1}), 'modpoly': mod}, cong_givens, int2),
        ('ordinary_congruence', congruent({'y': 1}, 2, 1), ordinary_givens, int2),
        ('unrelated_target', congruent({'x': 1}, 2, 1), ordinary_givens, int2),
        ('n5_full_false', {'kind': 'false'}, dm_givens, pos3),
    ]


def disabled_applicator(name):
    def disabled(state):
        return 0

    # 调度器以 __name__ 索引效用与优先级，保留原名才能隔离规则贡献。
    disabled.__name__ = name
    return disabled


def configure_variant(stack, variant):
    disabled = {
        'all_disabled': APPLICATORS,
        'cong_disabled': ('_apply_cong_poly',),
    }.get(variant, ())
    for name in disabled:
        stack.enter_context(patch.object(ntkernel, name, disabled_applicator(name)))
    if variant == 'all_enabled':
        stack.enter_context(patch.object(ntkernel, '_euclid_enabled', return_value=True))
        stack.enter_context(patch.object(ntkernel, '_cong_enabled', return_value=True))


def run_case(case, variant, time_budget, max_facts):
    name, target, givens, domains = copy.deepcopy(case)
    row = {'case': name, 'variant': variant, 'target': target, 'givens': givens,
           'domains': domains, 'status': 'error', 'replayed': None,
           'target_match': None, 'givens_match': None, 'domains_match': None,
           'certificate_rules': None}
    started = time.monotonic()
    try:
        with ExitStack() as stack:
            configure_variant(stack, variant)
            result = ntkernel.prove_fact(target, givens, domains, mode='C',
                                         time_budget=time_budget, max_facts=max_facts)
        row.update(status=result['status'], stats=result['stats'])
        certificate = result['certificate']
        if certificate is not None:
            replay_started = time.monotonic()
            try:
                idx = ntcheck.verify(certificate, expected_domains=domains)
                facts = certificate['givens'] + [step['fact'] for step in certificate['steps']]
                row.update(certificate=certificate, replayed=True, target_match=facts[idx] == target,
                           givens_match=certificate['givens'] == givens,
                           domains_match=all(certificate['domains'].get(var) == kind
                                             for var, kind in domains.items()),
                           certificate_rules=[step['rule'] for step in certificate['steps']])
            except Exception as error:
                row.update(replayed=False, replay_error=f'{type(error).__name__}: {error}')
            row['replay_s'] = round(time.monotonic() - replay_started, 6)
        if result['status'] == 'proved' and not all(
                row[k] is True for k in ('replayed', 'target_match', 'givens_match',
                                          'domains_match')):
            row['status'] = 'verify_failed'
    except Exception as error:
        row['error'] = f'{type(error).__name__}: {error}'
    row['elapsed_s'] = round(time.monotonic() - started, 6)
    return row


def run(time_budget, max_facts):
    started = time.monotonic()
    rows = [run_case(case, variant, time_budget, max_facts)
            for case in cases() for variant in VARIANTS]
    return {'mode': 'C', 'python': sys.version.split()[0],
            'python_hash_seed': os.environ.get('PYTHONHASHSEED'),
            'time_budget_s': time_budget, 'max_facts': max_facts,
            'elapsed_s': round(time.monotonic() - started, 3), 'rows': rows}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--time-budget', type=float, default=1.0)
    parser.add_argument('--max-facts', type=int, default=800)
    args = parser.parse_args()
    report = run(args.time_budget, args.max_facts)
    print(json.dumps(report, ensure_ascii=False, indent=2))
    if any(row['status'] not in ('proved', 'unknown')
           or row['stats']['applicator_errors'] or 'reason' in row['stats']
           for row in report['rows']):
        raise SystemExit('有未核验的结果或搜索异常，详见 JSON')
