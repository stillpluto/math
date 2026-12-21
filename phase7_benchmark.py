"""第七阶段基准：迁移变形、盲测、费马 n=3 尝试（只记录，不按结果改策略）。"""
import argparse
import json
import resource
import sys
import time

from descent.proofcheck import verify
from descent.unified import prove_unified
from tests.phase7_data import BLIND_CASES, MIGRATION_CASES


def _run_case(case, level, budget=25.0):
    t0 = time.monotonic()
    result = prove_unified(case['goal'], case.get('given', ''), case['domain'],
                           time_budget=budget, level=level)
    verify_s = 0.0
    if result['status'] in ('proved', 'disproved'):
        tv = time.monotonic()
        verify(case['goal'], result['certificate'], case.get('given', ''), case['domain'])
        verify_s = round(time.monotonic() - tv, 4)
    return {'name': case['name'], 'expect': case['expect'], 'status': result['status'],
            'ok': result['status'] == case['expect'],
            'tactic': result['stats'].get('tactic'),
            'cache_hit': bool(result['stats'].get('cache_hit')),
            'elapsed_s': round(time.monotonic() - t0, 3), 'verify_s': verify_s,
            'cert_bytes': result['stats'].get('cert_bytes')}


def run_benchmark():
    started = time.monotonic()
    migration = [_run_case(case, 'B') for case in MIGRATION_CASES]
    blind = []
    for case in BLIND_CASES:
        row = {'name': case['name'], 'expect': case['expect'], 'modes': {}}
        for mode in ('A', 'B', 'C'):
            row['modes'][mode] = _run_case(case, mode)
        blind.append(row)
        print(f"{case['name']}: " + ' '.join(
            f"{m}={row['modes'][m]['status']}/{row['modes'][m].get('tactic')}"
            for m in ('A', 'B', 'C')), flush=True)
    flt3 = _run_case({'name': 'flt3', 'goal': 'x^3+y^3!=z^3', 'given': '',
                      'domain': 'positive', 'expect': 'unknown'}, 'C', budget=60.0)
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_mb = peak / 1e6 if sys.platform == 'darwin' else peak / 1024
    return {
        'migration': migration,
        'blind': blind,
        'flt3': flt3,
        'summary': {
            'migration_correct': sum(r['ok'] for r in migration),
            'blind_by_mode': {
                mode: sum(1 for r in blind if r['modes'][mode]['ok'])
                for mode in ('A', 'B', 'C')},
            'elapsed_s': round(time.monotonic() - started, 3),
            'peak_mb': round(peak_mb, 1),
        },
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='第七阶段基准')
    parser.add_argument('--out', default='results/phase7-benchmark.json')
    args = parser.parse_args()
    result = run_benchmark()
    print(json.dumps(result['summary'], ensure_ascii=False, indent=1))
    with open(args.out, 'w', encoding='utf-8') as fh:
        json.dump(result, fh, ensure_ascii=False, indent=1)
