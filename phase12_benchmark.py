"""从固定题库重建部分树并诊断，或只从原始输入核验证书。"""
import argparse
import json
from pathlib import Path
import time

from descent.plan_witness import verify_witness
from descent.proofplan import prove_tree
from descent.refine import refine, verify_fact
from tests.ntdata4 import CASES4


def run(case):
    args = case['givens'], case['target'], case['domains']
    start = time.monotonic()
    tree = prove_tree(*args, time_budget=8)
    split = time.monotonic()
    result = refine(*args, tree, time_budget=6)
    return dict(name=case['name'], baseline=tree['status'], nodes=len(tree['nodes']),
                tree_s=round(split - start, 3), refine_s=round(time.monotonic() - split, 3),
                result=result)


def replay(case, row):
    givens, target, domains = case['givens'], case['target'], case['domains']
    if row['name'] != case['name']:
        raise ValueError('题名不匹配')
    result = row['result']
    for lemma in result['lemmas']:
        verify_fact(givens, lemma['target'], domains, lemma['certificate'])
    cert = result['certificate']
    if result['status'] == 'disproved':
        verify_witness(givens, target, domains, cert)
    elif result['status'] == 'proved':
        verify_fact(givens, target, domains, cert)
    elif result['status'] != 'unknown' or cert is not None:
        raise ValueError('结论与证书不匹配')
    print(row['name'], result['status'], 'lemmas', len(result['lemmas']),
          'unresolved', len(result['unresolved']), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    cases = [c for c in CASES4 if c['expect'] == 'partial']
    if args.replay:
        rows = json.loads(args.path.read_text())
    else:
        rows = [run(c) for c in cases]
    if len(rows) != len(cases):
        raise ValueError('题数不符')
    for c, row in zip(cases, rows):
        replay(c, row)
    if not args.replay:
        with args.path.open('x') as out:
            json.dump(rows, out, ensure_ascii=False, indent=2)
            out.write('\n')
