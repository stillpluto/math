"""独立题单回归。搜索只接收命题，模型给出的标签只用于统计。"""
import argparse
import json
from pathlib import Path

from descent.proofcheck import verify
from descent.unified import prove_unified
from lean_replay.check import check


def run(query):
    found = prove_unified(**query, time_budget=4, level='C')
    return dict(query=query, status=found['status'], certificate=found.get('certificate'),
                elapsed_s=found['stats']['elapsed_s'])


def replay(query, row):
    if row['query'] != query:
        raise ValueError('记录与原题不符')
    cert, status = row['certificate'], row['status']
    if status == 'unknown' and cert is None:
        return 'unknown'
    if status not in ('proved', 'disproved') or not cert:
        raise ValueError('结论与证书不匹配')
    if (status == 'disproved') != (cert['proof']['rule'] == 'counterexample'):
        raise ValueError('证书方向与结论不符')
    if status == 'disproved':
        verify(**query, certificate=cert)
        return 'exact'
    result = check(dict(query, certificate=cert))
    if result['status'] != 'verified':
        raise ValueError(result)
    return 'verified'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    cases = json.loads(Path(__file__).with_name('tests').joinpath('phase13_holdout.json').read_text())
    queries = [{k: c[k] for k in ('goal', 'given', 'domain')} for c in cases]
    if len({tuple(q.values()) for q in queries}) != 18 or len(queries) != 18:
        raise ValueError('应有 18 个不同的原始输入')
    rows = json.loads(args.path.read_text()) if args.replay else [run(q) for q in queries]
    if len(rows) != len(queries):
        raise ValueError('题数不符')
    for i, (q, row) in enumerate(zip(queries, rows)):
        audit = replay(q, row)
        print(i + 1, row['status'], audit, 'expected', cases[i]['expect'], flush=True)
    if not args.replay:
        with args.path.open('x') as out:
            json.dump(rows, out, ensure_ascii=False, indent=2)
            out.write('\n')
