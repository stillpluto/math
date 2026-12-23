"""公开回归复现脚本（#101）：106 条公开输入三臂对照。

用法（在仓库根目录）：
    python3 -B results/directions/integration-regression/bench_regression.py
    python3 -B results/directions/integration-regression/bench_regression.py --arms on

口径与 #75/#91 相同：time_budget=5、qrep=False、
given 由 JSON 列表以换行连接、逐条断言无入口拒绝（reason 不以
「拒绝」开头只计数记录）、非未知证书以原题 qcheck.verify(...,
qrep=False) 独立重放。臂别仅由 discovery/discovery_compose 开关
区分，无任何逐题逻辑。输出默认写到脚本同目录 summary.json，
只含计数与逐条状态/计数摘要（不含题面、答案或证书）。
"""
import argparse
import collections
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))

from descent import qcheck, qsearch  # noqa: E402

SETS = {
    'dev': 'benchmarks/dir_development.json',
    'C': 'benchmarks/dir_sealed_c.json',
    'E': 'benchmarks/dir_sealed_e.json',
    'G': 'benchmarks/dir_sealed_g.json',
    'Gv': 'benchmarks/dir_sealed_g_variant.json',
}
KERNEL_FILES = ['descent/__main__.py', 'descent/qsearch.py',
                'descent/qcheck.py', 'descent/whitelist.py',
                'descent/frozen.py', 'descent/qcombine.py',
                'descent/qdirection.py', 'descent/qbranch.py']
ARMS = {
    'off': {},
    'abl': {'discovery': True, 'discovery_compose': False},
    'on': {'discovery': True},
}
TIME_BUDGET = 5.0


def sha256(rel):
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


def run_arm(arm):
    records = []
    for set_name, rel in SETS.items():
        items = json.loads((ROOT / rel).read_text(encoding='utf-8'))
        for item in items:
            given = item.get('given') or ''
            if isinstance(given, (list, tuple)):
                given = '\n'.join(given)
            t0 = time.monotonic()
            r = qsearch.prove(item['goal'], given, item['domain'],
                              TIME_BUDGET, **ARMS[arm])
            elapsed = time.monotonic() - t0
            verified = None
            if r.get('certificate') is not None:
                try:
                    verified = qcheck.verify(
                        item['goal'], r['certificate'], given=given,
                        domain=item['domain'], qrep=False) is True
                except Exception:
                    verified = False
            d = r['stats'].get('discovery') or {}
            records.append({
                'set': set_name, 'case': item.get('case_id'),
                'status': r['status'],
                'rejected': str(r['stats'].get('reason', '')).startswith('拒绝'),
                'verified': verified,
                'time_s': round(elapsed, 3),
                'disc_status': d.get('status'),
                'disc_final': [(e.get('kind'), e.get('reason'))
                               for e in d.get('final_used', [])],
                'disc_atom_actions': d.get('atom_actions', 0),
                'disc_branch_actions': d.get('branch_actions', 0),
                'disc_branch_callbacks': d.get('branch_callbacks', 0),
                'disc_local_added': d.get('local_witnesses_added', 0),
                'disc_local_used': d.get('local_used_in_final', 0),
                'disc_gated': d.get('gated', 0),
                'disc_errors': d.get('errors', 0),
                'disc_final_direct': d.get('final_direct', 0),
                'disc_final_compose': d.get('final_compose', 0),
            })
            print(set_name, item.get('case_id'), r['status'],
                  'verified=', verified, flush=True)
    counts = collections.Counter(r['status'] for r in records)
    by_set = {}
    for set_name in SETS:
        c = collections.Counter(r['status'] for r in records
                                if r['set'] == set_name)
        by_set[set_name] = {'proved': c['proved'],
                            'disproved': c['disproved'],
                            'unknown': c['unknown']}
    return {
        'counts': {'proved': counts['proved'],
                   'disproved': counts['disproved'],
                   'unknown': counts['unknown']},
        'by_set': by_set,
        'rejected': sum(r['rejected'] for r in records),
        'bad_verify': sum(1 for r in records if r['verified'] is False),
        'total_time_s': round(sum(r['time_s'] for r in records), 3),
        'discovery_calls': {
            'atom_actions': sum(r['disc_atom_actions'] for r in records),
            'branch_actions': sum(r['disc_branch_actions'] for r in records),
            'branch_callbacks': sum(r['disc_branch_callbacks']
                                    for r in records),
            'local_added': sum(r['disc_local_added'] for r in records),
            'local_used_cases': sum(1 for r in records
                                    if r['disc_local_used'] > 0),
            'gated': sum(r['disc_gated'] for r in records),
            'errors': sum(r['disc_errors'] for r in records),
            'final_direct': sum(r['disc_final_direct'] for r in records),
            'final_compose': sum(r['disc_final_compose'] for r in records),
        },
        'records': records,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--arms', default='off,abl,on')
    parser.add_argument('--out', default=None)
    args = parser.parse_args()
    out = Path(args.out) if args.out else Path(__file__).with_name('summary.json')
    summary = {
        'schema': 'integration-regression/1',
        'time_budget_s': TIME_BUDGET,
        'qrep': False,
        'sets': SETS,
        'source_sha256': {rel: sha256(rel) for rel in KERNEL_FILES},
        'arms': {},
    }
    for arm in args.arms.split(','):
        arm = arm.strip()
        if arm:
            summary['arms'][arm] = run_arm(arm)
    out.write_text(json.dumps(summary, ensure_ascii=False, indent=1),
                   encoding='utf-8')
    print('WROTE', out)


if __name__ == '__main__':
    main()
