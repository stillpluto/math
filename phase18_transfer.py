"""阶段18定量四臂: 纯迁移贡献分离 (原库/增长库 x lemma_match 开关)。
单进程只跑 search(mode='transfer', lemma_reduce=True, lemma_batch=24, deadline=0.4s), 无冷发现, 库只读; 固定乱序, audit 核验后落盘, 支持 --replay。
"""
import argparse
import json
import random
import sys
import time
from pathlib import Path

import phase17_benchmark as b17
import phase18_benchmark as b18
from descent.lemma_bank import LemmaBank
from descent.lemma_search import search
from descent.statement import parse_problem

ROOT = Path(__file__).resolve().parent
CASE_PATHS = (ROOT / 'tests/phase18_holdout.json', ROOT / 'tests/phase18_followup.json')
ARMS = (('old_nomatch', 'old', False), ('old_match', 'old', True),
        ('grown_nomatch', 'grown', False), ('grown_match', 'grown', True))
ARM_NAMES = tuple(a for a, _k, _m in ARMS)
AUDIT_ARM = {'old_nomatch': 'reduce', 'old_match': 'match',
             'grown_nomatch': 'grown', 'grown_match': 'full'}
DEADLINE = 0.4


def _cases():
    ids, queries = [], []
    for path in CASE_PATHS:
        i, q = b17._validate_cases(json.loads(path.read_text()))
        ids += i
        queries += q
    if len(ids) != len(set(ids)):
        raise ValueError('两题单 id 重复')
    return ids, queries


def _banks():
    return LemmaBank(json.loads(b18.OLD_BANK_PATH.read_text())), b18.build_grown_bank()


def _inputs(old, grown):
    return {'holdout_sha256': b17._sha256(CASE_PATHS[0]),
            'followup_sha256': b17._sha256(CASE_PATHS[1]),
            'bank_sha256': b17._sha256(b18.OLD_BANK_PATH),
            'grown_sources_sha256': [b17._sha256(p) for p in b18.GROWN_SOURCES],
            'old_records': old.record_count(), 'grown_records': grown.record_count(),
            'deadline_s': DEADLINE, 'arms': list(ARM_NAMES)}


def _order(index, case_id):
    order = list(ARMS)
    random.Random(f'phase18-transfer:{index}:{case_id}').shuffle(order)
    return order


def _trial(q, bank, match):
    start = time.monotonic()
    try:
        problem = parse_problem(**q)
        found = search(problem, bank, deadline=start + DEADLINE, mode='transfer',
                       lemma_reduce=True, lemma_match=match, lemma_batch=24)
    except Exception as error:  # phase17 口径: 异常保留为 error 行 (审计将拒)
        return b18._row('error', round(time.monotonic() - start, 5),
                        error=f'{type(error).__name__}: {error}')
    elapsed = round(time.monotonic() - start, 5)
    if not found:
        return b18._row('unknown', elapsed)
    node, ev = found
    cert = {'goal': problem.goal.source, 'given': problem.header()['given'],
            'domain': problem.domain, 'proof': node}
    return b18._row('proved', elapsed, tactic='auxiliary',
                    refs=ev['lemma_sources'],
                    candidates=ev['lemma_candidates_tried'], phase=ev['phase'],
                    certificate=cert, residual_used=ev.get('residual_used'),
                    ranked=ev.get('ranked'),
                    residual_positions=ev.get('residual_positions'),
                    match_positions=ev.get('match_positions'),
                    reduce_positions=ev.get('reduce_positions'))


def _summary(rows):
    proved = {a: [r['id'] for r in rows if r['runs'][a]['status'] == 'proved']
              for a in ARM_NAMES}
    return {'n': len(rows), 'proved': {a: len(v) for a, v in proved.items()},
            'proved_ids': proved,
            'any_proved': [r['id'] for r in rows if any(
                r['runs'][a]['status'] == 'proved' for a in ARM_NAMES)],
            'match_effect': {'old': b17._delta(rows, 'old_nomatch', 'old_match'),
                             'grown': b17._delta(rows, 'grown_nomatch', 'grown_match')},
            'grown_effect': {'nomatch': b17._delta(rows, 'old_nomatch', 'grown_nomatch'),
                             'match': b17._delta(rows, 'old_match', 'grown_match')},
            'elapsed': {a: round(sum(float(r['runs'][a]['elapsed'] or 0)
                                     for r in rows), 5) for a in ARM_NAMES}}


def _audit_rows(rows, old, grown):
    # b18.audit 按映射臂核验; 本试验另拒绝非 proved/unknown、非 transfer 的 proved、None 来源与虚报。
    for row in rows:
        for arm, _kind, match in ARMS:
            run = row['runs'][arm]
            if run.get('status') not in ('proved', 'unknown'):
                raise ValueError(f"四臂仅许 proved/unknown: {arm}:{run.get('status')}")
            if run.get('status') == 'proved' and (run.get('phase') != 'transfer'
                    or any(type(ref) is not int for ref in run.get('refs') or [])):
                raise ValueError(f'proved 非纯迁移或来源异常: {arm}')
            if not match and run.get('match_positions'):
                raise ValueError(f'未开匹配臂虚报 match_positions: {arm}')
            b18.audit(row['query'], AUDIT_ARM[arm], run, old, grown)


def _run(out):
    if out.exists():
        raise FileExistsError(f'输出已存在, 拒绝覆盖: {out}')
    old, grown = _banks()
    ids, queries = _cases()
    rows = []
    for i, (cid, q) in enumerate(zip(ids, queries)):
        runs = {name: _trial(q, old if kind == 'old' else grown, match)
                for name, kind, match in _order(i, cid)}
        rows.append({'id': cid, 'query': q, 'runs': runs})
        print(f'[{i + 1}/{len(ids)}] {cid} '
              + ' '.join(runs[a]['status'] for a in ARM_NAMES),
              file=sys.stderr, flush=True)
    _audit_rows(rows, old, grown)
    out.parent.mkdir(parents=True, exist_ok=True)
    b17.save(out, {'inputs': _inputs(old, grown), 'rows': rows,
                   'summary': _summary(rows)})


def _replay(out):
    payload = json.loads(out.read_text())
    old, grown = _banks()
    ids, queries = _cases()
    if payload.get('inputs') != _inputs(old, grown):
        raise ValueError('输入哈希/库条数与存储记录不符')
    rows = payload.get('rows')
    if not isinstance(rows, list) or len(rows) != len(ids):
        raise ValueError('结果条数与题单不符')
    for i, row in enumerate(rows):
        if row.get('id') != ids[i] or row.get('query') != queries[i]:
            raise ValueError(f'第 {i + 1} 题 id/query 与题单不符')
        if set(row.get('runs') or {}) != set(ARM_NAMES):
            raise ValueError(f'第 {i + 1} 题臂集合不符')
    _audit_rows(rows, old, grown)
    if payload.get('summary') != _summary(rows):
        raise ValueError('存储汇总与重演汇总不符')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True, help='输出 JSON 路径 (必填)')
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    (_replay if args.replay else _run)(args.out)
    print(json.dumps(json.loads(args.out.read_text())['summary'], indent=2,
                     ensure_ascii=False))

if __name__ == '__main__':
    main()
