"""第十阶段专项诊断运行器：对 flt3diagdata 每例分别跑
prove_fact(mode=C) 与 prove_bidir(mode=C)，记录状态/耗时/关键中间事实。
不修改任何搜索规则；结论由各引擎独立核验（proved 时证书经 ntcheck.verify）。
"""
import argparse
import json
import time

from descent import ntcheck
from descent.bidir import prove_bidir
from descent.ntkernel import prove_fact
from tests.flt3diagdata import CASES


def _run(engine, case, fact_budget, bidir_budget):
    t0 = time.monotonic()
    if engine == 'factC':
        result = prove_fact(case['target'], case['givens'], case['domains'],
                            time_budget=fact_budget, mode='C')
    else:
        result = prove_bidir(case['target'], case['givens'], case['domains'],
                             time_budget=bidir_budget, mode='C')
    verified = None
    if result['status'] == 'proved':
        ntcheck.verify(result['certificate'])
        verified = True
    kinds = {}
    for f in result.get('derived_facts', []) or []:
        kinds[f['kind']] = kinds.get(f['kind'], 0) + 1
    return {'engine': engine, 'status': result['status'],
            'ok': result['status'] == case['expect'], 'verified': verified,
            'elapsed_s': round(time.monotonic() - t0, 3),
            'stats': {k: v for k, v in result.get('stats', {}).items()
                      if k not in ('open_goals',)},
            'open_goals': result.get('stats', {}).get('open_goals', [])[:5],
            'derived_kinds': kinds,
            'derived_facts': result.get('derived_facts') if engine == 'factC' else None}


def main():
    parser = argparse.ArgumentParser(description='第十阶段 FLT3 子目标分层诊断')
    parser.add_argument('--out', required=True)
    parser.add_argument('--fact-budget', type=float, default=8.0)
    parser.add_argument('--bidir-budget', type=float, default=8.0)
    parser.add_argument('--only', default=None, help='逗号分隔的用例名前缀')
    args = parser.parse_args()
    cases = CASES
    if args.only:
        prefixes = args.only.split(',')
        cases = [c for c in cases if any(c['name'].startswith(p) for p in prefixes)]
    rows = []
    for case in cases:
        for engine in ('factC', 'bidirC'):
            row = _run(engine, case, args.fact_budget, args.bidir_budget)
            row.update({'item': case['item'], 'level': case['level'],
                        'name': case['name'], 'expect': case['expect']})
            rows.append(row)
            print(f"{case['name']:22s} {engine:8s} expect={case['expect']:7s} "
                  f"got={row['status']:7s} {'OK' if row['ok'] else 'MISS'} "
                  f"{row['elapsed_s']}s", flush=True)
    summary = {}
    for r in rows:
        key = f"{r['item']}-{r['level']}-{r['engine']}"
        summary.setdefault(key, {'ok': 0, 'total': 0})
        summary[key]['total'] += 1
        summary[key]['ok'] += bool(r['ok'])
    out = {'cases': rows, 'summary': summary,
           'fact_budget': args.fact_budget, 'bidir_budget': args.bidir_budget}
    with open(args.out, 'w', encoding='utf-8') as fh:
        json.dump(out, fh, ensure_ascii=False, indent=1, default=str)
    print(json.dumps(summary, ensure_ascii=False, indent=1))


if __name__ == '__main__':
    main()
