"""合成多事实开发对比：旧单事实 / 新关闭 / 新朴素 / 新导引（同 5s、共享 4000）。

运行：python3 -B results/directions/synthesis-dev/run_synthesis_dev.py
结果写入同目录 dev_results.json。所有 proved 均经 qcheck(qrep=False) 重放。
"""
import copy
import json
import pathlib
import sys
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[3]))

from descent import qcheck, qsearch

M1 = 'forall a,b: 2 - 3*a + a^2 + a^4 + 2*a^2*b - 2*a*b + 2*a*b^2 - b - b^2 + b^4>=0'
M2 = ('forall a,b,c: 2 - 3*a^2 + a^4 + 2*a^2*b - 3*b + b^2 + b^4 + 2*b^2*c '
      '- 2*b*c - c + 2*c^2>=0')
M3 = ('forall a,b: -a + 2*a^2 - 2*a^4 + a^6 + 3*a^4*b - 4*a^2*b + 3*a^2*b^2 '
      '+ 2*a*b^2 + b - 3*b^2 + b^3 + b^4>=0')
EXTRA = ('forall a,b: 2 - 3*a + 2*a^2 + a^4 + 2*a^2*b - 2*a*b + 2*a*b^2 '
         '- b - b^2 + b^4>=0')
POS = ('forall a,b: a^4 + 2*a^2*b + 2*a*b^2 + b^4 + a^2 - 2*a*b + b^2 '
       '- a - b>=0')
RENAME = ('forall x,y: 2 - 3*x + x^2 + x^4 + 2*x^2*y - 2*x*y + 2*x*y^2 '
          '- y - y^2 + y^4>=0')
C01 = 'forall a,b: a^4 + 2*a^2*b - 2*a*b + 2*b^2 - b>=0'
C04 = 'forall a,b: b^4 - 2*a*b^2 + a^2 - 3*b^2 + 3*a + 2>=0'
FALSE_M1 = ('forall a,b: 1 - 3*a + a^2 - a^4 + 2*a^2*b - 2*a*b + 2*a*b^2 '
            '- b - b^2 + b^4>=0')
UNI_PAD = 'forall a,b: a^2 - 3*a + 2 + b^2>=0'
UNI2 = 'forall a,b: 2*a^2 + 2*b^2 - 2*a*b - 3*a - b + 2>=0'
DUAL = ('forall a,b: (a^2*b^2 - 2*a*b^2 + a^2 - 5*a*b + 2*b^2 + 3*b + 2>=0) '
        'and (b^4 - 2*a*b^2 + a^2 - 3*b^2 + 3*a + 2>=0)')

MAIN = [
    ('M1_overlap_R1', M1, 'natural'),
    ('M2_chain3_R1', M2, 'natural'),
    ('M3_mixeddeg_R0', M3, 'natural'),
    ('EXTRA_phase2', EXTRA, 'natural'),
    ('POS_both_t2mt', POS, 'positive'),
    ('RENAME_M1', RENAME, 'natural'),
    ('C01_old_regression', C01, 'natural'),
    ('C04_old_regression', C04, 'integer'),
    ('UNI2_independent_local', UNI2, 'natural'),
    ('DUAL_C02_C04', DUAL, 'integer'),
]
SQ_SHIFTED = 'forall a,b: a^4 + b^4 + 2*a^2*b + 2*a*b^2 + a^2 - a + 1>=0'
CONJ_NAMES = ('(forall a,b: a^4 + 2*a^2*b - 2*a*b + 2*b^2 - b>=0) and '
              '(forall t,u: 2 - 3*t + t^2 + t^4 + 2*t^2*u - 2*t*u '
              '+ 2*t*u^2 - u - u^2 + u^4>=0)')
CONTROLS = [
    ('FALSE_M1', FALSE_M1, 'natural'),
    ('M3_wrong_domain_integer', M3, 'integer'),
    ('UNI_PAD', UNI_PAD, 'natural'),
    ('SQ_SHIFTED_SQUARE', SQ_SHIFTED, 'natural'),
    ('CONJ_BRANCH_NAMES', CONJ_NAMES, 'natural'),
]
MODES = {
    'old_single_guided': dict(abstractions=True, synthesis=False),
    'new_off': dict(),
    'new_naive': dict(abstractions=True, synthesis=True, abstraction_guidance=False),
    'new_guided': dict(abstractions=True, synthesis=True),
}


def run_one(name, goal, domain, mode, kw):
    t0 = time.monotonic()
    r = qsearch.prove(goal, domain=domain, time_budget=5.0, **kw)
    dt = time.monotonic() - t0
    verified = None
    if r['status'] == 'proved':
        try:
            verified = qcheck.verify(goal, r['certificate'], '', domain, qrep=False)
        except ValueError:
            verified = False
    sy, ab = r['stats']['synthesis'], r['stats']['abstractions']
    return {
        'case': name, 'domain': domain, 'mode': mode, 'status': r['status'],
        'seconds': round(dt, 3), 'verified_qcheck_qrepFalse': verified,
        'synthesis': {
            'reason': sy.get('reason'), 'solves_consumed': sy.get('solves_consumed'),
            'solves_cumulative': sy.get('solves'), 'pairs_tried': sy.get('pairs_tried'),
            'pairs_pruned': sy.get('pairs_pruned'),
            'pairs_phase2_tried': sy.get('pairs_phase2_tried', 0),
            'backtracks': sy.get('backtracks'), 'filtered': sy.get('units_filtered'),
            'used': sy.get('used'), 'used_facts': sy.get('used_facts', []),
            'used_composite_facts': sy.get('used_composite_facts', 0),
            'used_local_facts': sy.get('used_local_facts', 0),
            'proved_candidates': sy.get('proved_candidates', 0),
            'calls': sy.get('calls', 0), 'proved_stage': sy.get('proved_stage'),
            'candidate_stage': sy.get('candidate_stage'),
        },
        'abstractions': {
            'reason': ab.get('reason'), 'solves': ab.get('solves'),
            'used': ab.get('used'), 'used_kind': ab.get('used_kind'),
        },
    }


def nodes(obj, out=None):
    out = [] if out is None else out
    if isinstance(obj, dict):
        if 'rule' in obj:
            out.append(obj)
        for v in obj.values():
            nodes(v, out)
    elif isinstance(obj, list):
        for v in obj:
            nodes(v, out)
    return out


def tamper_checks():
    cert = qsearch.prove(M1, domain='natural', time_budget=5.0,
                         abstractions=True, synthesis=True)['certificate']
    out = {}

    def attempt(label, fn):
        c = copy.deepcopy(cert)
        fn(c)
        try:
            qcheck.verify(M1, c, '', 'natural', qrep=False)
            out[label] = 'ACCEPTED'
        except ValueError:
            out[label] = 'rejected'

    def bad_U(c):
        n = next(n for n in nodes(c) if n.get('rule') == 'forall_elim')
        k = next(iter(n['term']))
        n['term'][k] = '2'
    attempt('forall_elim_U_coeff_plus1', bad_U)

    def bad_F(c):
        n = next(n for n in nodes(c) if n.get('rule') == 'poly_nonneg_nat')
        n['cert']['coeffs'][0] = int(n['cert']['coeffs'][0]) + 1
    attempt('lemma_F_const_plus1', bad_F)

    def bad_R(c):
        n = [x for x in nodes(c) if x.get('rule') == 'atom'
             and x['evidence'].get('squares')][-1]
        n['evidence']['squares'][0]['coeff'] = '2'
    attempt('residual_square_coeff_plus1', bad_R)

    def bad_swap(c):
        es = [n for n in nodes(c) if n.get('rule') == 'forall_elim']
        es[0]['term'], es[1]['term'] = es[1]['term'], es[0]['term']
    attempt('swap_fact_terms', bad_swap)
    return out


def main():
    results = []
    for name, goal, domain in MAIN:
        for mode, kw in MODES.items():
            row = run_one(name, goal, domain, mode, kw)
            results.append(row)
            print(row['case'], row['mode'], row['status'],
                  row['synthesis']['solves_consumed'], row['synthesis']['used'],
                  row['seconds'])
    for name, goal, domain in CONTROLS:
        row = run_one(name, goal, domain, 'new_guided', MODES['new_guided'])
        results.append(row)
        print(row['case'], row['mode'], row['status'],
              row['synthesis']['solves_consumed'], row['synthesis']['used'],
              row['seconds'])
    summary = {}
    for mode in MODES:
        rows = [r for r in results if r['mode'] == mode and r['case'] in
                {n for n, _, _ in MAIN}]
        summary[mode] = {
            'proved': sum(r['status'] == 'proved' for r in rows),
            'multi_fact_used': sum(r['synthesis']['used_composite_facts'] >= 2 for r in rows),
            'local_multi_used': sum(r['synthesis']['used_local_facts'] >= 2 and r['synthesis']['used_composite_facts'] == 0 for r in rows),
            'total': len(rows),
        }
    payload = {'protocol': '5s per case, shared max 4000 solves, qrep=False verify',
               'summary_main': summary, 'tamper': tamper_checks(),
               'results': results}
    out = pathlib.Path(__file__).with_name('dev_results.json')
    out.write_text(json.dumps(payload, ensure_ascii=False, indent=1) + '\n')
    print('summary', summary)
    print('tamper', payload['tamper'])
    print('wrote', out)


if __name__ == '__main__':
    main()
