"""阶段 17 的数据隔离检查与配对消融。结果文件先用 phase17_benchmark --replay 重放。"""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
from statistics import median

from descent.statement import parse_problem
from phase17_benchmark import MODES, query
from train_lemma_net import _canonical_group


def read(path):
    return Path(path).read_text(encoding='utf-8')


def groups(cases):
    """盲测题最多六个变量，超出该范围的已知题不可能与盲题同构。"""
    for case in cases:
        p = parse_problem(**query(case))
        if len(p.names) <= 6:
            yield _canonical_group(p)


def check_split(cases):
    from tests.phase5_data import CASES
    from tests.phase6_data import COMBO_CASES
    from tests.phase15_training import TRAINING

    split = json.loads(read('results/phase17-training.json'))['split']
    train = set(groups(split['train_problems']))
    validation = set(groups(split['validation_problems']))
    if train & validation:
        raise ValueError('训练与内部验证存在同构题')
    known = list(CASES) + list(COMBO_CASES) + list(TRAINING)
    for phase in (13, 14, 15):
        known.extend(json.loads(read(f'tests/phase{phase}_holdout.json')))
    known.extend(json.loads(read('results/phase15-bank.json')))
    held = list(groups(cases))
    if len(held) != len(cases) or len(set(held)) != len(cases):
        raise ValueError('盲题重复或超出变量数上限')
    if set(held) & (train | validation | set(groups(known))):
        raise ValueError('盲题与已知题或训练数据重合')


def difficulty(cases):
    problems = [parse_problem(**query(q)) for q in cases]
    return dict(variables=median(len(p.names) for p in problems),
                terms=median(len(p.goal.fact.p) for p in problems),
                degree=median(max(map(len, p.goal.fact.p)) for p in problems),
                constrained=sum(bool(p.given) for p in problems))


def compare(rows, off, on):
    """输出开关变化涉及的题号。候选数只比较双方均通过辅助引理证明的题。"""
    gain, loss, shared = [], [], []
    for row in rows:
        a, b = (row['runs'][mode] for mode in (off, on))
        left, right = a['status'] == 'proved', b['status'] == 'proved'
        if left != right:
            (gain if right else loss).append(row['id'])
        if left and right and a['tactic'] == b['tactic'] == 'auxiliary':
            shared.append((a['candidates'], b['candidates']))
    return dict(gain=gain, loss=loss, paired=len(shared),
                candidates=[sum(v[i] for v in shared) for i in (0, 1)])


def analyze(rows):
    comparisons = {'legacy/full': compare(rows, 'legacy', 'd1b1n1')}
    for i in range(3):
        for other in product('01', repeat=2):
            bits = list(other)
            bits.insert(i, '0')
            off = 'd{}b{}n{}'.format(*bits)
            bits[i] = '1'
            on = 'd{}b{}n{}'.format(*bits)
            comparisons[f'{off}/{on}'] = compare(rows, off, on)
    counts = {}
    for mode in MODES:
        runs = [r['runs'][mode] for r in rows]
        proofs = [r for r in runs if r['status'] == 'proved' and r['tactic'] == 'auxiliary']
        counts[mode] = dict(Counter(r['status'] for r in runs), auxiliary=len(proofs),
                            residual=sum(bool(r.get('residual_used')) for r in proofs),
                            reused=sum(any(k is not None for k in r['refs']) for r in proofs),
                            ranked=sum(bool(r.get('ranked')) for r in runs))
    return dict(counts=counts, comparisons=comparisons)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cases')
    parser.add_argument('results', nargs='?')
    args = parser.parse_args()
    tests = json.loads(read(args.cases))
    check_split(tests)
    report = dict(cases=len(tests), difficulty=difficulty(tests))
    if args.results:
        rows = json.loads(read(args.results))['rows']
        if [(r['id'], r['query']) for r in rows] != [(t['id'], query(t)) for t in tests]:
            raise ValueError('题面或顺序与成绩不符')
        report.update(analyze(rows))
    print(json.dumps(report, ensure_ascii=False, indent=2))
