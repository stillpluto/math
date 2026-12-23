"""logic 四模式开发对照（自拟命题；默认结果写同目录 results-r3.json，
保留首轮 results.json 与 results-r2.json 为历史记录，不覆盖）。

实验组统一 discovery=True（local_direct 两行除外，单独标注）：
off=logic=False；local=+cases=False；ablation=+cases+无反馈；
on=三项 True。所有 proved 证书在脚本内经 qcheck.verify(qrep=False)
复验，verified 字段如实记录。
"""
import json
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', '..', '..'))

from descent import qcheck, qsearch  # noqa: E402

CASES = [
    ('direct_cover_weak', 'u-v>=0 or v-u>=0', '', 'real', 5.0),
    ('direct_cover_scale', '2*u>=0 or -3*u>=0', '', 'real', 5.0),
    ('direct_cover_extra_premise', 'x>=0 or -x>=0', 'z>=0', 'real', 5.0),
    ('direct_cover_product', 'a*c>=b*c or b*c>=a*c', 'c>=0', 'integer', 5.0),
    ('noncover_dichotomy', 'x>=0 or -x>=0 or y>=0', '', 'real', 5.0),
    ('trichotomy_zero', '(x>0 and y>=0) or (x=0 and y>=0) or (-x>0 and y>=0)',
     'y>=0', 'real', 5.0),
    ('known_condition', '(w>=0 and x>=0) or (w>=0 and -x>0)', 'w>=0', 'real', 5.0),
    ('and_inside_or', '(x>=0 and x*x>=0) or (-x>0 and x*x>=0)', '', 'real', 5.0),
    ('or_inside_and', '(x>=0 or -x>=0) and (y>=0 or -y>=0)', '', 'real', 5.0),
    ('two_level_quadrants',
     '(x>=0 and y>=0) or (x>=0 and -y>0) or (-x>0 and y>=0) or (-x>0 and -y>0)',
     '', 'real', 5.0),
    ('decoy_feedback',
     '(w*w>=0 and z*z>=0 and x>=0 and y>=0) or '
     '(w*w>=0 and z*z>=0 and x>=0 and -y>0) or '
     '(w*w>=0 and z*z>=0 and -x>0 and y>=0) or '
     '(w*w>=0 and z*z>=0 and -x>0 and -y>0)', '', 'real', 8.0),
    ('false_disjunction', 'x>0 or -x>0', '', 'real', 5.0),
    ('true_by_square', '(a-b)*(a-b)>=0 or (b-a)*(a-b)>=0', '', 'real', 5.0),
]

MODES = {
    'off': dict(logic=False),
    'local': dict(logic=True, logic_cases=False),
    'ablation': dict(logic=True, logic_cases=True, logic_feedback=False),
    'on': dict(logic=True, logic_cases=True, logic_feedback=True),
}


def one(label, goal, given, domain, tb, discovery, mode_kw):
    kw = dict(discovery=discovery)
    kw.update(mode_kw)
    start = time.monotonic()
    r = qsearch.prove(goal, given, domain, tb, **kw)
    elapsed = time.monotonic() - start
    verified = None
    if r['certificate'] is not None:
        try:
            verified = qcheck.verify(goal, r['certificate'], given=given,
                                     domain=domain, qrep=False) is True
        except ValueError:
            verified = False
    lg = r['stats'].get('logic', {})
    recs = []
    for rec in lg.get('records', []):
        used = rec.get('used') or {}
        recs.append({
            'kind': rec.get('kind'), 'reason': rec.get('reason'),
            'checked': rec.get('checked'),
            'paid_callbacks': rec.get('paid_callbacks'),
            'tree_paid_callbacks': rec.get('tree_paid_callbacks'),
            'attribution': (used.get('attribution') or {}).get('class'),
            'ticks': rec.get('ticks'),
            'attempted_condition_keys': rec.get('attempted_condition_keys'),
            'condition': used.get('condition'), 'mode': used.get('mode'),
            'source': used.get('source'),
            'branches': {k: v.get('via') for k, v in
                         (used.get('branches') or {}).items()},
        })
    return {
        'case': label, 'goal': goal, 'given': given, 'domain': domain,
        'discovery': discovery, 'status': r['status'],
        'reason': r['stats'].get('reason'), 'verified': verified,
        'nodes': r['stats'].get('nodes'), 'candidates': r['stats'].get('candidates'),
        'elapsed_s': round(elapsed, 4),
        'logic': {
            'status': lg.get('status'), 'case_actions': lg.get('case_actions'),
            'local_actions': lg.get('local_actions'),
            'branch_callbacks': lg.get('branch_callbacks'),
            'gated': lg.get('gated'), 'errors': lg.get('errors'),
            'time': lg.get('time'),
            'final_case_contributions': lg.get('final_case_contributions'),
            'final_dependent_nodes': lg.get('final_dependent_nodes'),
            'final_dependent_conditions': lg.get('final_dependent_conditions'),
            'truncated_actions': lg.get('truncated_actions'),
            'final_uncertain': lg.get('final_uncertain'),
            'final_direct_covers': lg.get('final_direct_covers'),
            'final_local_used': lg.get('final_local_used'),
            'records': recs,
        },
    }


def main():
    rows = []
    for label, goal, given, domain, tb in CASES:
        for mode, kw in MODES.items():
            row = one(label, goal, given, domain, tb, True, kw)
            row['mode'] = mode
            rows.append(row)
            print('%-24s %-9s %-9s nodes=%s contrib=%s verified=%s' % (
                label, mode, row['status'], row['nodes'],
                row['logic']['final_case_contributions'], row['verified']))
    # 局部工具直连例：discovery 关时普通路未证、局部 qcombine 直连可证。
    for mode, kw in (('off_nodisc', dict(logic=False)),
                     ('local_nodisc', dict(logic=True, logic_cases=False))):
        row = one('local_direct_nodisc', '(a*a>=b*b) or (b>=a)',
                  'a>=b\nb>=0', 'real', 5.0, False, kw)
        row['mode'] = mode
        rows.append(row)
        print('%-24s %-9s %-9s nodes=%s local=%s verified=%s' % (
            row['case'], mode, row['status'], row['nodes'],
            row['logic']['final_local_used'], row['verified']))
    out = os.path.join(os.path.dirname(__file__),
                       sys.argv[1] if len(sys.argv) > 1 else 'results-r3.json')
    with open(out, 'w', encoding='utf-8') as fh:
        json.dump({'rows': rows}, fh, ensure_ascii=False, indent=1, sort_keys=True)
    print('wrote', out)


if __name__ == '__main__':
    main()
