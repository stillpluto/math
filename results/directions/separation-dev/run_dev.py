"""分离反馈开发对照（复核 #4 修订版）：自拟合成命题，无题库。

仓库根执行：python3 -B results/directions/separation-dev/run_dev.py
两层对照：
 A 强共享池：静态底取自 static_square_bases(target, 前提信息)，
   两臂共享同一基础池；静态臂按相同批次加 static_expansion。
 B 机制层：共享池仅单项式平方 + 简单比例二项平方（两臂相同），
   用于检验合同分解方向是否产生池外新事实（不冒充超越已有
   目标系数比例猜测的证明）。
结果写同目录 results.json。
"""
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))

from descent import qcheck, qsearch
from descent.qseparate import (attempt, ray_key, static_expansion_bases,
                               static_square_bases)
from descent.statement import mul_unchecked


def P(d):
    return {k: Fraction(v) for k, v in d.items() if v}


def sq(p):
    return mul_unchecked(p, p)


def pj(p):
    return {k: str(Fraction(v)) for k, v in sorted(p.items()) if Fraction(v)}


def _dedup_polys(polys):
    out, seen = [], set()
    for p in polys:
        k = ray_key(p)
        if k is not None and k not in seen:
            seen.add(k)
            out.append(p)
    return out


def _arm_records(target, base_gens, gamma_polys, params):
    extra_bases = static_expansion_bases(
        target, gamma_polys, params, deadline=time.monotonic() + 2.0,
        existing_polys=base_gens, limit=9)
    extra = [sq(p) for p in extra_bases]
    arms = {}
    for name, fb in (('static', False), ('feedback', True)):
        start = time.monotonic()
        res = attempt(target, base_gens, deadline=start + 2.0, feedback=fb,
                      static_candidates=extra if not fb else ())
        used_new = []
        if res['solution'] is not None:
            if fb:
                used_new = [pj(res['new_bases'][i])
                            for i, c in enumerate(res['solution'][len(base_gens):])
                            if c > 0]
            else:
                used_new = [pj(extra_bases[i])
                            for i, c in enumerate(res['solution'][len(base_gens):])
                            if c > 0]
        gen_funcs = sum(1 for r in res['rounds'] if r.get('gen_reason'))
        arms[name] = {
            'solved': bool(res['solved']), 'reason': res['reason'],
            'cone_solves': res.get('cone_solves', 0),
            'pivots_total': res['pivots_total'],
            'rounds': gen_funcs, 'new_count': len(res['new_polys']),
            'used_new_bases': used_new,
            'diag_reasons': [r.get('diag_reason', '') for r in res['rounds']],
            'time': round(time.monotonic() - start, 6),
        }
    return arms


def tier_b_cases():
    base = [P({'xx': 1}), P({'yy': 1}), P({'': 1})]
    base += [sq(P({'x': 1, 'y': r}))
             for r in (1, -1, 2, -2, Fraction(1, 2), Fraction(-1, 2))]
    out = []
    for a, b in [(1, Fraction(1, 3)), (3, 2), (1, 3)]:
        target = sq(P({'x': a, 'y': b}))
        out.append({'case': 'tierB_square_%s_%s' % (a, b),
                    'arms': _arm_records(target, base, [], ('x', 'y'))})
    return out


def tier_a_case():
    h = P({'xx': -3, 'xy': -5, 'yy': 3})
    target = P({'xx': 6, 'xy': -11, 'yy': 4})
    bases = static_square_bases(target, [h], ('x', 'y'),
                                deadline=time.monotonic() + 2.0, eq_polys=[h])
    base_gens = _dedup_polys([h, {k: -v for k, v in h.items()},
                              P({'': 1})] + [sq(p) for p in bases])
    return {'case': 'tierA_qcase_cone', 'base_generators': len(base_gens),
            'arms': _arm_records(target, base_gens, [h], ('x', 'y'))}


def q_cases():
    cases = [
        ('real_eq', '6*x^2-11*x*y+4*y^2>=0', '-3*x^2-5*x*y+3*y^2=0', 'real'),
        ('real_nogiven', '9*x^2+6*x*y+y^2>=0', '', 'real'),
        ('natural_nogiven', '9*x^2+6*x*y+y^2>=0', '', 'natural'),
    ]
    out = []
    for label, goal, given, domain in cases:
        entry = {'case': label, 'arms': {}}
        for name, kw in [('off', {}),
                         ('static', dict(separation=True,
                                         separation_feedback=False)),
                         ('feedback', dict(separation=True,
                                           separation_feedback=True))]:
            start = time.monotonic()
            res = qsearch.prove(goal, given=given, domain=domain,
                                time_budget=8.0, **kw)
            sep = res['stats']['separation']
            verified = None
            if res['certificate'] is not None:
                try:
                    verified = qcheck.verify(
                        goal, res['certificate'], given=given, domain=domain,
                        qrep=False) is True
                except ValueError:
                    verified = False
            entry['arms'][name] = {
                'status': res['status'], 'verified_qrep_false': verified,
                'reason': sep['reason'], 'mode': sep['mode'],
                'attempted': sep['attempted'], 'rounds': sep['rounds'],
                'cone_solves': sep['cone_solves'],
                'pivots_total': sep['pivots_total'],
                'generated': sep['generated'],
                'dynamic_generated': sep['dynamic_generated'],
                'dynamic_used': sep['dynamic_used'],
                'static_generated': sep['static_generated'],
                'static_used': sep['static_used'],
                'static_offered': sep['static_offered'],
                'diag_reason': sep['diag_reason'],
                'functional_used': sep['functional_used'],
                'time': round(time.monotonic() - start, 6),
            }
        out.append(entry)
    return out


def legacy_check():
    # 原主例 2x-y 与归一化简单比例底 (1,-1/2) 同射线：静态枚举必含。
    target_ray = ray_key(sq(P({'x': 2, 'y': -1})))
    present = any(
        target_ray == ray_key(sq(P({'x': 1, 'y': r})))
        for r in (1, -1, 2, -2, Fraction(1, 2), Fraction(-1, 2)))
    return {'simple_ratio_ray_present': present,
            'normalized_base': {'x': '1', 'y': '-1/2'},
            'note': 'review4: old-pool dedup index 24; ray presence is the invariant'}


def main():
    record = {'legacy_check': legacy_check(), 'tierB': tier_b_cases(),
              'tierA': tier_a_case(), 'q_cases': q_cases()}
    record['summary'] = {
        'tierB_feedback_solved': sum(
            1 for c in record['tierB'] if c['arms']['feedback']['solved']),
        'tierB_static_solved': sum(
            1 for c in record['tierB'] if c['arms']['static']['solved']),
        'tierA_feedback_solved': record['tierA']['arms']['feedback']['solved'],
        'tierA_static_solved': record['tierA']['arms']['static']['solved'],
        'q_statuses': {c['case']: {a: c['arms'][a]['status']
                                   for a in c['arms']}
                       for c in record['q_cases']},
    }
    path = Path(__file__).with_name('results.json')
    path.write_text(json.dumps(record, ensure_ascii=False, indent=1) + '\n',
                    encoding='utf-8')
    print(json.dumps(record['summary'], ensure_ascii=False))


if __name__ == '__main__':
    main()
