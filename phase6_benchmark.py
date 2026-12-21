"""第六阶段消融基准：A=仅第五阶段引擎，B=多战术组合，C=B+自动辅助引理。

同一总预算（每题每模式 25 秒）；已确证结果按命题签名缓存，
B/C 中命中缓存的用时近零，stats.cache_hit 记录。所有证书用
proofcheck 独立复核。
"""
import argparse
import json
import resource
import sys
import time

from descent.proofcheck import verify
from descent.unified import prove_unified
from tests.phase5_data import CASES as PHASE5_CASES
from tests.phase6_data import COMBO_CASES

ALL_CASES = PHASE5_CASES + COMBO_CASES
BUDGET = 25.0


def run_range(start, end):
    rows = []
    for index, case in enumerate(ALL_CASES[start:end], start):
        row = {'index': index, 'name': case['name'], 'expect': case['expect'], 'modes': {}}
        for mode in ('A', 'B', 'C'):
            t0 = time.monotonic()
            result = prove_unified(case['goal'], case.get('given', ''), case['domain'],
                                   time_budget=BUDGET, level=mode)
            verify_s = 0.0
            if result['status'] in ('proved', 'disproved'):
                tv = time.monotonic()
                verify(case['goal'], result['certificate'],
                       case.get('given', ''), case['domain'])
                verify_s = round(time.monotonic() - tv, 4)
            row['modes'][mode] = {
                'status': result['status'],
                'ok': result['status'] == case['expect'],
                'tactic': result['stats'].get('tactic'),
                'elapsed_s': round(time.monotonic() - t0, 3),
                'verify_s': verify_s,
                'cert_bytes': result['stats'].get('cert_bytes'),
                'cache_hit': bool(result['stats'].get('cache_hit')),
                'lemmas_proved': result['stats'].get('lemmas_proved', 0),
            }
        rows.append(row)
        print(f"{index} {case['name']}: "
              + ' '.join(f"{m}={row['modes'][m]['status']}/{row['modes'][m].get('tactic')}"
                         for m in ('A', 'B', 'C')), flush=True)
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_mb = peak / 1e6 if sys.platform == 'darwin' else peak / 1024
    return {'rows': rows, 'peak_mb': round(peak_mb, 1)}


def summarize(all_rows):
    summary = {}
    for mode in ('A', 'B', 'C'):
        summary[mode] = {
            'correct': sum(1 for r in all_rows if r['modes'][mode]['ok']),
            'proved': sum(1 for r in all_rows if r['modes'][mode]['status'] == 'proved'),
            'disproved': sum(1 for r in all_rows if r['modes'][mode]['status'] == 'disproved'),
            'unknown': sum(1 for r in all_rows if r['modes'][mode]['status'] == 'unknown'),
            'elapsed_s': round(sum(r['modes'][mode]['elapsed_s'] for r in all_rows), 1),
            'max_cert_bytes': max((r['modes'][mode]['cert_bytes'] or 0) for r in all_rows),
        }
    return summary


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='第六阶段消融基准')
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--end', type=int, default=len(ALL_CASES))
    parser.add_argument('--out', default='results/phase6-benchmark.json')
    parser.add_argument('--merge-only', action='store_true')
    args = parser.parse_args()
    if args.merge_only:
        import glob
        rows = []
        for path in sorted(glob.glob('results/phase6-part-*.json')):
            with open(path, encoding='utf-8') as fh:
                rows.extend(json.load(fh)['rows'])
        rows.sort(key=lambda r: r['index'])
        result = {'cases': rows, 'summary': summarize(rows)}
        print(json.dumps(result['summary'], ensure_ascii=False, indent=1))
        with open(args.out, 'w', encoding='utf-8') as fh:
            json.dump(result, fh, ensure_ascii=False, indent=1)
    else:
        result = run_range(args.start, args.end)
        with open(args.out, 'w', encoding='utf-8') as fh:
            json.dump(result, fh, ensure_ascii=False, indent=1)
        print(json.dumps(summarize(result['rows']), ensure_ascii=False, indent=1))
