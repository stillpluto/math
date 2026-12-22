"""等预算比较原 C 模式、自主发现、仅迁移、迁移后再发现。每题每模式独立进程。"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import time

from descent.lemma_bank import LemmaBank, signature
from descent.lemma_search import search
from descent.proofcheck import verify
from descent.statement import parse_problem
from descent.unified import prove_unified

MODES = ('baseline', 'discover', 'transfer', 'hybrid')
BUDGET = 2.4
ROOT = Path(__file__).resolve().parent


def query(case):
    return {k: case[k] for k in ('goal', 'given', 'domain')}


def train():
    from tests.phase5_data import CASES
    from tests.phase6_data import COMBO_CASES
    bank = LemmaBank()
    for case in CASES + COMBO_CASES:
        q = query(case)
        problem = parse_problem(**q)
        found = search(problem, bank, mode='discover', deadline=time.monotonic() + 1)
        if found:
            node, _ = found
            cert = dict(goal=problem.goal.source, given=problem.header()['given'],
                        domain=problem.domain, proof=node)
            bank.learn(**q, certificate=cert)
    return bank


def trial(q, mode, bank):
    options = {} if mode == 'baseline' else dict(lemma_bank=bank, lemma_mode=mode)
    start = time.monotonic()
    result = prove_unified(**q, **options, time_budget=BUDGET, level='C')
    return dict(status=result['status'], elapsed=round(time.monotonic() - start, 5),
                tactic=result['stats'].get('tactic'), refs=result['stats'].get('lemma_sources', []),
                certificate=result.get('certificate'))


def audit(q, mode, row, bank):
    status, cert, refs = row['status'], row['certificate'], row['refs']
    if status in ('unknown', 'timeout'):
        if cert is not None or refs:
            raise ValueError('未决结果不能带证书或复用记录')
        return
    if status not in ('proved', 'disproved') or not cert:
        raise ValueError('确定结果缺少证书')
    verify(**q, certificate=cert)
    node = cert['proof']
    if (status == 'disproved') != (node['rule'] == 'counterexample'):
        raise ValueError('证明与反例方向不匹配')
    if row['tactic'] != 'auxiliary':
        if refs:
            raise ValueError('回退路径不能归功于迁移')
        return
    if mode == 'baseline' or not refs:
        raise ValueError('缺少辅助引理来源')
    sources = bank.lookup(parse_problem(**q).goal.fact.p)
    keys = []
    while node['rule'] == 'lemma':
        if node['lemma_op'] == '>=':
            keys.append(signature(node['lemma_proof']))
        node = node['child']
    if (node['rule'] != 'lemma_combo' or len(keys) != len(refs)
            or not all(int(c.split('/')[0]) > 0 for c in node['ge_coeffs'])):
        raise ValueError('复用记录与实际用到的引理不符')
    for key, ref in zip(keys, refs):
        if ref is None:
            if mode == 'transfer':
                raise ValueError('仅迁移模式发生新发现')
        elif type(ref) is not int or mode == 'discover' or sources.get(key) != ref:
            raise ValueError('复用结构与库中的已验证来源不一致')


def run_one(q, mode, path):
    try:
        proc = subprocess.run([sys.executable, __file__, str(path), '--worker', mode],
                              input=json.dumps(q), text=True, stdout=subprocess.PIPE,
                              timeout=6, check=True)
    except subprocess.TimeoutExpired:
        return dict(status='timeout', elapsed=6, tactic=None, refs=[], certificate=None)
    return json.loads(proc.stdout)


def save(path, value):
    with path.open('x') as out:
        json.dump(value, out, ensure_ascii=False, separators=(',', ':'))
        out.write('\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    parser.add_argument('--train', action='store_true')
    parser.add_argument('--bank', type=Path, default=ROOT/'results/phase14-bank.json')
    parser.add_argument('--cases', type=Path, default=ROOT/'tests/phase14_holdout.json')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--worker', choices=MODES, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.train:
        bank = train()
        save(args.path, bank.records())
        print('sources', len(bank.records()), 'signatures', len(bank.lookup({})))
        return
    if args.worker:
        bank = LemmaBank(json.loads(args.path.read_text())) if args.worker in ('hybrid', 'transfer') else LemmaBank()
        print(json.dumps(trial(json.load(sys.stdin), args.worker, bank)))
        return
    bank = LemmaBank(json.loads(args.bank.read_text()))
    cases = json.loads(args.cases.read_text())
    rows = json.loads(args.path.read_text()) if args.replay else []
    if args.replay and len(rows) != len(cases):
        raise ValueError('结果条数不符')
    counts = {m: Counter() for m in MODES}
    for i, case in enumerate(cases):
        q = query(case)
        if not args.replay:
            rows.append(dict(query=q, runs={m: run_one(q, m, args.bank) for m in MODES}))
        if rows[i]['query'] != q:
            raise ValueError('题面不匹配')
        outcomes = set()
        for mode in MODES:
            row = rows[i]['runs'][mode]
            audit(q, mode, row, bank)
            counts[mode][row['status']] += 1
            counts[mode]['auxiliary'] += int(row['tactic'] == 'auxiliary')
            counts[mode]['transferred'] += int(any(r is not None for r in row['refs']))
            if row['status'] in ('proved', 'disproved'):
                outcomes.add(row['status'])
        if len(outcomes) > 1:
            raise ValueError('同一命题有相反的确定结论')
        print(i+1, *(rows[i]['runs'][m]['status'] for m in MODES), flush=True)
    if not args.replay:
        save(args.path, rows)
    print(json.dumps(counts, indent=2))


if __name__ == '__main__':
    main()
