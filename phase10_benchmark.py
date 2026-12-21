"""第十阶段消融基准：A 前向饱和 / B 增量+相关性过滤 / C 双向 / D 双向+分类。

所有模式使用相同数学规则集，仅搜索策略不同；每模式独立进程运行。
注意 prove_fact 的 mode='A' 是第八阶段历史对照（仅相位8规则），
故 A 模式改用 mode='F'（全部当前规则、无相关性过滤的纯前向策略）。
"""
import argparse
import json
import resource
import sys
import time

from descent import ntcheck
from descent.bidir import prove_bidir
from descent.ntkernel import prove_fact
from tests.ntdata import CASES as NT_CASES
from tests.ntdata2 import ALLOC_CASES

ALL_CASES = NT_CASES + ALLOC_CASES


def _depth(cert):
    depth = {}
    givens_n = len(cert['givens'])
    for i, step in enumerate(cert['steps']):
        depth[givens_n + i] = 1 + max([depth.get(p, 0) for p in step['premises']], default=0)
    return depth.get(cert['target'], 0)


def _run_case(case, mode):
    t0 = time.monotonic()
    if mode == 'A':
        result = prove_fact(case['target'], case['givens'], case['domains'],
                            time_budget=20, mode='F')
    elif mode == 'B':
        result = prove_fact(case['target'], case['givens'], case['domains'],
                            time_budget=20, mode='C')
    elif mode == 'C':
        result = prove_bidir(case['target'], case['givens'], case['domains'],
                             time_budget=25, mode='C')
    else:
        result = prove_bidir(case['target'], case['givens'], case['domains'],
                             time_budget=25, mode='D')
    verify_s = 0.0
    useful = 0
    cert_depth = 0
    if result['status'] == 'proved':
        tv = time.monotonic()
        ntcheck.verify(result['certificate'])
        verify_s = round(time.monotonic() - tv, 4)
        useful = len(result['certificate']['steps'])
        cert_depth = _depth(result['certificate'])
    return {'name': case['name'], 'expect': case['expect'], 'status': result['status'],
            'ok': result['status'] == case['expect'],
            'elapsed_s': round(time.monotonic() - t0, 3), 'verify_s': verify_s,
            'facts_generated': result['stats'].get('facts', 0),
            'useful_facts': useful, 'cert_depth': cert_depth,
            'nodes': result['stats'].get('nodes', 0),
            'cert_bytes': len(json.dumps(result['certificate']).encode())
            if result['certificate'] else None}


def _flt3_trace(mode):
    def P(d):
        return {k: str(v) for k, v in d.items()}

    givens = [{'kind': 'eq', 'poly': P({'xxx': 1, 'yyy': 1, 'zzz': -1})}]
    domains = {'x': 'posint', 'y': 'posint', 'z': 'posint'}
    if mode in ('A', 'B'):
        result = prove_fact({'kind': 'false'}, givens, domains,
                            time_budget=25, mode='F' if mode == 'A' else mode)
        facts = result.get('derived_facts', [])
        return {'mode': mode, 'status': result['status'], 'stats': result['stats'],
                'key_facts': _key_facts(facts), 'case_attempts': []}
    result = prove_bidir({'kind': 'false'}, givens, domains, time_budget=45, mode=mode)
    return {'mode': mode, 'status': result['status'], 'stats': result['stats'],
            'key_facts': _key_facts(result.get('derived_facts', []))}


def _key_facts(facts):
    out = []
    for fact in facts:
        if fact['kind'] == 'eq_factored' and fact['expr'] == {'zzz': '1'}:
            out.append('cube_factorization')
        if fact['kind'] == 'gcd_dvd' and fact['bound'] == {'xy': '3'} \
                and fact['a'] == {'x': '1', 'y': '1'}:
            out.append('gcd_bound_3xy')
        if fact['kind'] == 'gcd_dvd' and fact['bound'] == {'': '3'} \
                and fact['a'] == {'x': '1', 'y': '1'}:
            out.append('gcd_bound_3')
        if fact['kind'] == 'alloc_power':
            out.append(f"alloc_power:{fact.get('constant')}")
    return sorted(set(out))


def run(mode):
    started = time.monotonic()
    rows = [_run_case(case, mode) for case in ALL_CASES]
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_mb = peak / 1e6 if sys.platform == 'darwin' else peak / 1024
    proved_rows = [r for r in rows if r['status'] == 'proved']
    generated = sum(r['facts_generated'] for r in proved_rows)
    useful = sum(r['useful_facts'] for r in proved_rows)
    summary = {
        'mode': mode, 'total': len(rows),
        'correct': sum(1 for r in rows if r['ok']),
        'proved': sum(1 for r in rows if r['status'] == 'proved'),
        'unknown': sum(1 for r in rows if r['status'] == 'unknown'),
        'wrong': [r['name'] for r in rows if not r['ok']],
        'elapsed_s': round(time.monotonic() - started, 3),
        'peak_mb': round(peak_mb, 1),
        'useful_ratio_proved': round(useful / generated, 4) if generated else 0,
        'max_cert_bytes': max((r['cert_bytes'] or 0) for r in rows),
        'nodes_total': sum(r['nodes'] for r in rows),
    }
    return {'cases': rows, 'summary': summary}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='第十阶段消融基准（单模式进程）')
    parser.add_argument('--mode', choices=('A', 'B', 'C', 'D'), required=True)
    parser.add_argument('--out', required=True)
    parser.add_argument('--flt3', action='store_true')
    args = parser.parse_args()
    result = run(args.mode)
    if args.flt3:
        result['flt3'] = _flt3_trace(args.mode)
    print(json.dumps(result['summary'], ensure_ascii=False, indent=1))
    with open(args.out, 'w', encoding='utf-8') as fh:
        json.dump(result, fh, ensure_ascii=False, indent=1)
