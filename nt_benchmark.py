"""第八阶段基准：数论题集运行 + 费马 n=3 饱和轨迹（只记录，不按结果改策略）。"""
import argparse
import json
import resource
import sys
import time

from descent import ntcheck
from descent.ntkernel import prove_fact
from tests.ntdata import CASES


def _run_case(case):
    t0 = time.monotonic()
    result = prove_fact(case['target'], case['givens'], case['domains'], time_budget=20)
    verify_s = 0.0
    target_rule = None
    if result['status'] == 'proved':
        tv = time.monotonic()
        ntcheck.verify(result['certificate'])
        verify_s = round(time.monotonic() - tv, 4)
        steps = result['certificate']['steps']
        target_rule = steps[-1]['rule'] if steps else None
    return {'name': case['name'], 'expect': case['expect'], 'status': result['status'],
            'ok': result['status'] == case['expect'],
            'target_rule': target_rule,
            'elapsed_s': round(time.monotonic() - t0, 3), 'verify_s': verify_s,
            'facts': result['stats']['facts'],
            'cert_bytes': len(json.dumps(result['certificate']).encode())
            if result['certificate'] else None}


def _flt3_trace(with_coprime):
    def P(d):
        return {k: str(v) for k, v in d.items()}

    givens = [{'kind': 'eq', 'poly': P({'xxx': 1, 'yyy': 1, 'zzz': -1})}]
    if with_coprime:
        givens.append({'kind': 'coprime', 'a': P({'x': 1}), 'b': P({'y': 1})})
    target = {'kind': 'perfect_power', 'expr': P({'x': 1, 'y': 1}), 'power': 3}
    domains = {'x': 'posint', 'y': 'posint', 'z': 'posint'}
    result = prove_fact(target, givens, domains, time_budget=30)
    key_facts = []
    for fact in result.get('derived_facts', []):
        if fact['kind'] == 'eq_factored' and fact['expr'] == P({'zzz': 1}):
            key_facts.append({'kind': 'eq_factored_cube_sum'})
        if fact['kind'] == 'gcd_dvd' and fact['bound'] in (P({'xy': 3}), P({'': 3})):
            key_facts.append({'kind': 'gcd_dvd', 'a': fact['a'], 'bound': fact['bound']})
        if fact['kind'] == 'congruent' and fact.get('modulus') == 3:
            key_facts.append(fact)
    return {'with_coprime_premise': with_coprime, 'status': result['status'],
            'stats': result['stats'], 'key_facts': key_facts[:12]}


def run_benchmark():
    started = time.monotonic()
    rows = [_run_case(case) for case in CASES]
    flt3 = [_flt3_trace(False), _flt3_trace(True)]
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_mb = peak / 1e6 if sys.platform == 'darwin' else peak / 1024
    summary = {
        'total': len(rows),
        'proved_correct': sum(1 for r in rows if r['expect'] == 'proved' and r['status'] == 'proved'),
        'unknown_correct': sum(1 for r in rows if r['expect'] == 'unknown' and r['status'] == 'unknown'),
        'wrong': [r['name'] for r in rows if not r['ok']],
        'elapsed_s': round(time.monotonic() - started, 3),
        'peak_mb': round(peak_mb, 1),
        'max_cert_bytes': max((r['cert_bytes'] or 0) for r in rows),
    }
    return {'cases': rows, 'flt3_saturation': flt3, 'summary': summary}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='第八阶段数论内核基准')
    parser.add_argument('--out', default='results/nt-benchmark.json')
    args = parser.parse_args()
    result = run_benchmark()
    print(json.dumps(result['summary'], ensure_ascii=False, indent=1))
    with open(args.out, 'w', encoding='utf-8') as fh:
        json.dump(result, fh, ensure_ascii=False, indent=1)
