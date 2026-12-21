"""第五阶段验收运行器：只把原始命题交给 proofengine，并用 proofcheck 独立复核。"""
import argparse
import json
import resource
import sys
import time

from descent.proofcheck import verify
from descent.proofengine import prove_proposition
from tests.phase5_data import CASES


def run_benchmark():
    started = time.monotonic()
    rows = []
    for case in CASES:
        t0 = time.monotonic()
        result = prove_proposition(case['goal'], case.get('given', ''), case['domain'],
                                   time_budget=case.get('budget', 20.0))
        verify_s = 0.0
        verified = None
        if result['status'] in ('proved', 'disproved'):
            tv = time.monotonic()
            verify(case['goal'], result['certificate'], case.get('given', ''), case['domain'])
            verify_s = round(time.monotonic() - tv, 4)
            verified = True
        row = {'name': case['name'], 'expect': case['expect'], 'status': result['status'],
               'ok': result['status'] == case['expect'],
               'elapsed_s': round(time.monotonic() - t0, 3),
               'verify_s': verify_s, 'verified': verified,
               'cert_bytes': result['stats'].get('cert_bytes'),
               'stats': {k: v for k, v in result['stats'].items()
                         if k not in ('cert_bytes', 'elapsed_s')}}
        rows.append(row)
        print(f"{row['name']}: expect={row['expect']} status={row['status']} "
              f"ok={row['ok']} {row['elapsed_s']}s verify={verify_s}s", flush=True)
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_mb = peak / 1e6 if sys.platform == 'darwin' else peak / 1024
    summary = {
        'total': len(rows),
        'proved_correct': sum(1 for r in rows if r['expect'] == 'proved' and r['status'] == 'proved'),
        'disproved_correct': sum(1 for r in rows if r['expect'] == 'disproved' and r['status'] == 'disproved'),
        'unknown_correct': sum(1 for r in rows if r['expect'] == 'unknown' and r['status'] == 'unknown'),
        'wrong': [r['name'] for r in rows if not r['ok']],
        'elapsed_s': round(time.monotonic() - started, 3),
        'peak_mb': round(peak_mb, 1),
        'max_cert_bytes': max((r['cert_bytes'] or 0) for r in rows),
    }
    return {'cases': rows, 'summary': summary}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='第五阶段验收基准')
    parser.add_argument('--out', default='results/phase5-benchmark.json')
    args = parser.parse_args()
    result = run_benchmark()
    print(json.dumps(result['summary'], ensure_ascii=False, indent=1))
    with open(args.out, 'w', encoding='utf-8') as fh:
        json.dump(result, fh, ensure_ascii=False, indent=1)
