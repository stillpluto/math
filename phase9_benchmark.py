"""第九阶段消融基准：A 原始饱和 / B 增量目标导向 / C B+新规则（单模式进程）。"""
import argparse
import json
import resource
import sys
import time

from descent import ntcheck
from descent.ntkernel import prove_fact
from tests.ntdata import CASES as NT_CASES
from tests.ntdata2 import ALLOC_CASES


def _run_case(case, mode):
    t0 = time.monotonic()
    result = prove_fact(case['target'], case['givens'], case['domains'],
                        time_budget=20, mode=mode)
    verify_s = 0.0
    useful = 0
    if result['status'] == 'proved':
        tv = time.monotonic()
        ntcheck.verify(result['certificate'])
        verify_s = round(time.monotonic() - tv, 4)
        useful = len(result['certificate']['steps'])
    return {'name': case['name'], 'expect': case['expect'], 'status': result['status'],
            'ok': result['status'] == case['expect'],
            'elapsed_s': round(time.monotonic() - t0, 3), 'verify_s': verify_s,
            'facts_generated': result['stats']['facts'], 'useful_facts': useful,
            'cert_bytes': len(json.dumps(result['certificate']).encode())
            if result['certificate'] else None}


def _flt3_trace(mode):
    def P(d):
        return {k: str(v) for k, v in d.items()}

    givens = [{'kind': 'eq', 'poly': P({'xxx': 1, 'yyy': 1, 'zzz': -1})}]
    domains = {'x': 'posint', 'y': 'posint', 'z': 'posint'}
    result = prove_fact({'kind': 'false'}, givens, domains, time_budget=30, mode=mode)
    key = []
    for fact in result.get('derived_facts', []):
        if fact['kind'] == 'eq_factored' and fact['expr'] == P({'zzz': 1}):
            key.append('cube_factorization')
        if fact['kind'] == 'gcd_dvd' and fact['bound'] == P({'xy': 3}) \
                and fact['a'] == P({'x': 1, 'y': 1}):
            key.append('gcd_bound_3xy')
    return {'mode': mode, 'status': result['status'], 'stats': result['stats'],
            'key_facts': sorted(set(key))}


def run(mode):
    started = time.monotonic()
    rows = [_run_case(case, mode) for case in NT_CASES + ALLOC_CASES]
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_mb = peak / 1e6 if sys.platform == 'darwin' else peak / 1024
    proved_rows = [r for r in rows if r['status'] == 'proved']
    generated = sum(r['facts_generated'] for r in proved_rows)
    useful = sum(r['useful_facts'] for r in proved_rows)
    summary = {
        'mode': mode,
        'total': len(rows),
        'correct': sum(1 for r in rows if r['ok']),
        'proved': sum(1 for r in rows if r['status'] == 'proved'),
        'unknown': sum(1 for r in rows if r['status'] == 'unknown'),
        'wrong': [r['name'] for r in rows if not r['ok']],
        'elapsed_s': round(time.monotonic() - started, 3),
        'peak_mb': round(peak_mb, 1),
        'useful_ratio_proved': round(useful / generated, 3) if generated else 0,
        'max_cert_bytes': max((r['cert_bytes'] or 0) for r in rows),
    }
    return {'cases': rows, 'summary': summary}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='第九阶段消融基准（单模式进程）')
    parser.add_argument('--mode', choices=('A', 'B', 'C'), required=True)
    parser.add_argument('--out', required=True)
    parser.add_argument('--flt3', action='store_true')
    args = parser.parse_args()
    result = run(args.mode)
    if args.flt3:
        result['flt3'] = _flt3_trace(args.mode)
    print(json.dumps(result['summary'], ensure_ascii=False, indent=1))
    with open(args.out, 'w', encoding='utf-8') as fh:
        json.dump(result, fh, ensure_ascii=False, indent=1)
