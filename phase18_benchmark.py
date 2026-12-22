"""第18阶段六臂成对盲测：旧算法、空库冷发现、reduce/match 与增长库对照。

每题每臂独立子进程（软预算 2.4 秒、硬上限 6 秒、并发 1-4），搜索只收到
goal/given/domain。六臂均 lemma_residual=True、lemma_batch=24、无神经；
old 仅 lemma_reduce=False、lemma_match=False（见 reports/phase18-protocol.md）。
增长库由本脚本运行时确定性构造：从 phase15 旧库出发，按顺序学习
phase17-replay 再 phase17-challenge 中 d1b0n0 冷发现 proved 证书（bank.learn
核验后学习，现行数据得到 65 条）。结果顶层保存全部输入文件 sha256 与增长库
条数；--replay 不搜索即重验哈希、题集/模式对应关系并复跑全部证书审计。
error 行禁止静默通过：审计时直接拒绝。

用法：
  python3 phase18_benchmark.py out.json --cases cases.json --jobs 4
  重放：评测命令加 --replay
输出独占写入，拒绝覆盖。
"""
import argparse
import json
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

import phase17_benchmark as b17
from descent.lemma_bank import LemmaBank, signature
from descent.unified import prove_unified

ROOT = Path(__file__).resolve().parent
OLD_BANK_PATH = ROOT / 'results' / 'phase15-bank.json'
GROWN_SOURCES = (ROOT / 'results' / 'phase17-replay.json',
                 ROOT / 'results' / 'phase17-challenge.json')
ARMS = ('old', 'cold', 'reduce', 'match', 'grown', 'full')
BUDGET = b17.BUDGET
PROCESS_TIMEOUT = b17.PROCESS_TIMEOUT

# 单一映射：臂 -> (库种类, phase17 等价审计模式, lemma_reduce, lemma_match)。
ARM_SPEC = {
    'old': ('old', 'd1b1n0', False, False),
    'cold': ('empty', 'd1b0n0', True, False),
    'reduce': ('old', 'd1b1n0', True, False),
    'match': ('old', 'd1b1n0', True, True),
    'grown': ('grown', 'd1b1n0', True, False),
    'full': ('grown', 'd1b1n0', True, True),
}


def _row(status, elapsed=0.0, match_positions=None, reduce_positions=None, **kw):
    """b17._row 之上补 match/reduce 正贡献位置（None=未记录/未启用）。"""
    row = b17._row(status, elapsed, **kw)
    for key, val in (('match_positions', match_positions),
                     ('reduce_positions', reduce_positions)):
        row[key] = list(val) if isinstance(val, (list, tuple)) else None
    return row


def shuffled_arms(index, case_id=None):
    """每题臂顺序：固定种子打乱，可复现且与完成顺序无关。"""
    arms = list(ARMS)
    random.Random(f'phase18:{index}:{case_id}').shuffle(arms)
    return tuple(arms)


def build_grown_bank(old_bank_path=OLD_BANK_PATH, source_paths=GROWN_SOURCES):
    """确定性增长：旧库出发，依次学习冷发现 proved 证书（核验后入库存）。

    proved 行缺证书直接拒绝，不静默跳过；learn 失败异常上抛。
    """
    bank = LemmaBank(json.loads(Path(old_bank_path).read_text()))
    for source in source_paths:
        payload = json.loads(Path(source).read_text())
        rows = payload.get('rows') if isinstance(payload, dict) else None
        if not isinstance(rows, list):
            raise ValueError(f'增长来源须含 rows 数组: {source}')
        for row in rows:
            run = (row.get('runs') or {}).get('d1b0n0') if isinstance(row, dict) else None
            if not isinstance(run, dict) or run.get('status') != 'proved':
                continue
            cert = run.get('certificate')
            if cert is None:
                raise ValueError(f'd1b0n0 proved 行缺少证书: {source}:{row.get("id")}')
            q = row.get('query') or {}
            refs = run.get('refs') or []
            if (run.get('tactic') != 'auxiliary' or run.get('phase') != 'discover'
                    or any(ref is not None for ref in refs)):
                raise ValueError(
                    f'd1b0n0 proved 非空库冷发现无复用: {source}:{row.get("id")}')
            try:
                b17.audit(q, 'd1b0n0', run, LemmaBank())
            except Exception as exc:
                raise ValueError(
                    f'd1b0n0 proved 证书审计不通过: {source}:{row.get("id")}: {exc}'
                ) from exc
            bank.learn(q.get('goal', ''), q.get('given', ''),
                       q.get('domain', 'real'), cert)
    return bank


def trial(q, arm, old_bank=None, grown_bank=None):
    """在当前（子）进程内跑一题一臂。异常保留为 error 行，不向外抛。计时只覆盖搜索。"""
    if arm not in ARMS:
        raise ValueError(f'未知臂: {arm!r}')
    start = time.monotonic()
    try:
        kind, _equiv, reduce_, match = ARM_SPEC[arm]
        if kind == 'empty':
            bank, mode = LemmaBank(), 'discover'
        elif kind == 'grown':
            if grown_bank is None:
                raise ValueError(f'{arm} 臂缺少增长库')
            bank, mode = grown_bank, 'hybrid'
        else:
            bank, mode = old_bank, 'hybrid'
        result = prove_unified(
            **q, time_budget=BUDGET, level='C',
            lemma_bank=bank, lemma_mode=mode,
            lemma_residual=True, lemma_reduce=reduce_, lemma_match=match,
            lemma_ranker=None, lemma_batch=24,
        )
    except Exception as error:
        return _row('error', round(time.monotonic() - start, 5),
                    error=f'{type(error).__name__}: {error}')
    stats = result.get('stats') or {}
    return _row(
        result['status'],
        round(time.monotonic() - start, 5),
        tactic=stats.get('tactic'),
        refs=stats.get('lemma_sources') or [],
        candidates=stats.get('lemma_candidates_tried'),
        phase=stats.get('phase'),
        certificate=result.get('certificate'),
        residual_used=stats.get('residual_used'),
        ranked=stats.get('ranked'),
        residual_positions=stats.get('residual_positions'),
        match_positions=stats.get('match_positions'),
        reduce_positions=stats.get('reduce_positions'),
    )


def _positions(row, key):
    """位置列表基本形状（同 residual_positions）：None 视为未记录的空列表。"""
    pos = row.get(key)
    if pos is None:
        return []
    if (not isinstance(pos, (list, tuple))
            or any(type(p) is not int or p < 0 for p in pos)
            or any(b <= a for a, b in zip(pos, pos[1:]))):
        raise ValueError(f'{key} 须为严格递增的非负整数列表')
    return list(pos)


def _audit_origin_positions(row, arm, reduce_on, match_on):
    """match/reduce 正贡献位置审计：开关、阶段、来源、非重叠、正系数逐项核对。

    reduce 仅发现阶段新引理（ref 为 None）；match 用迁移候选（ref 非 None），
    允许 transfer 或 discover 阶段（发现阶段亦可使用已匹配的库候选）。
    """
    from fractions import Fraction

    pos_by_key = {key: _positions(row, key) for key in
                  ('residual_positions', 'reduce_positions', 'match_positions')}
    named = [k for k, v in pos_by_key.items() if v]
    for i, a in enumerate(named):
        for b in named[i + 1:]:
            if set(pos_by_key[a]) & set(pos_by_key[b]):
                raise ValueError(f'{a} 与 {b} 位置重叠')
    if pos_by_key['reduce_positions'] and not reduce_on:
        raise ValueError('未启用 lemma_reduce 的臂不能虚报 reduce_positions')
    if pos_by_key['match_positions'] and not match_on:
        raise ValueError('未启用 lemma_match 的臂不能虚报 match_positions')
    rules = (('reduce_positions', pos_by_key['reduce_positions'], False,
              ('discover',)),
             ('match_positions', pos_by_key['match_positions'], True,
              ('transfer', 'discover')))
    for key, positions, want_ref, phases in rules:
        if not positions:
            continue
        if (row.get('status') != 'proved' or row.get('tactic') != 'auxiliary'
                or row.get('phase') not in phases):
            raise ValueError(f'{key} 正贡献仅 {phases} 的 proved auxiliary 能有')
        refs = row.get('refs') or []
        coeffs = b17._ge_coeffs(row)
        if len(coeffs) != len(refs):
            raise ValueError('ge_coeffs 与 refs 长度不符')
        for pos in positions:
            if pos >= len(refs):
                raise ValueError(f'{key} 位置越界')
            if want_ref and type(refs[pos]) is not int:
                raise ValueError('match 贡献位置的来源 ref 必须为库索引')
            if not want_ref and refs[pos] is not None:
                raise ValueError('reduce 贡献位置的来源 ref 必须为 None')
            try:
                coeff = Fraction(str(coeffs[pos]))
            except (ValueError, TypeError, ZeroDivisionError) as exc:
                raise ValueError(f'ge_coeffs[{pos}] 不是精确系数: {exc}') from exc
            if coeff <= 0:
                raise ValueError(f'{key} 贡献位置的系数必须为正')


def audit(q, arm, row, old_bank, grown_bank=None):
    """error 行禁止静默通过；其余按 phase17 等价模式严格审计（全证书与来源）。"""
    if arm not in ARMS:
        raise ValueError(f'未知臂: {arm!r}')
    if row.get('status') == 'error':
        raise ValueError(f'{arm} error 行禁止静默通过: {row.get("error")}')
    kind, equiv, reduce_on, match_on = ARM_SPEC[arm]
    if kind == 'grown':
        if grown_bank is None:
            raise ValueError(f'{arm} 臂审计缺少增长库')
        bank = grown_bank
    elif kind == 'empty':
        bank = LemmaBank()
    else:
        bank = old_bank
    _audit_origin_positions(row, arm, reduce_on, match_on)
    b17.audit(q, equiv, row, bank)
    if row['status'] == 'unknown' and row.get('error') is not None:
        raise ValueError('未决结果不能携带运行错误')
    if row.get('match_positions'):
        node = row['certificate']['proof']
        keys = []
        while node.get('rule') == 'lemma':
            if node['lemma_op'] == '>=':
                keys.append(signature(node['lemma_proof']))
            node = node['child']
        for index in row['match_positions']:
            if not keys[index] or keys[index][0] not in ('sos3', 'sos4', 'sos5', 'sos6'):
                raise ValueError('新匹配只允许三至六项平方来源')



def run_one(q, arm, old_bank_path, grown_bank_path=None):
    """独立子进程跑一题一臂；超时、崩溃与坏输出一律保留为行。"""
    start = time.monotonic()
    command = [sys.executable, str(Path(__file__).resolve()),
               '--worker', arm, '--bank', str(old_bank_path)]
    if grown_bank_path is not None:
        command += ['--grown-bank', str(grown_bank_path)]
    try:
        proc = subprocess.run(
            command, input=json.dumps(q), text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=PROCESS_TIMEOUT, check=True,
        )
    except subprocess.TimeoutExpired:
        return _row('timeout', PROCESS_TIMEOUT,
                    error=f'进程超过 {PROCESS_TIMEOUT}s 上限')
    except subprocess.CalledProcessError as error:
        tail = (error.stderr or '').strip().splitlines()
        message = tail[-1] if tail else f'worker 退出码 {error.returncode}'
        return _row('error', round(time.monotonic() - start, 5), error=message)
    except Exception as error:
        return _row('error', round(time.monotonic() - start, 5),
                    error=f'{type(error).__name__}: {error}')
    try:
        raw = json.loads(proc.stdout)
    except Exception as error:
        return _row('error', round(time.monotonic() - start, 5),
                    error=f'worker 输出不可解析: {error}')
    return _row(
        raw.get('status', 'error'),
        raw.get('elapsed', 0),
        tactic=raw.get('tactic'),
        refs=raw.get('refs') or [],
        candidates=raw.get('candidates'),
        phase=raw.get('phase'),
        certificate=raw.get('certificate'),
        error=raw.get('error'),
        residual_used=raw.get('residual_used'),
        ranked=raw.get('ranked'),
        residual_positions=raw.get('residual_positions'),
        match_positions=raw.get('match_positions'),
        reduce_positions=raw.get('reduce_positions'),
    )


def summary(rows):
    """各臂 counts 与相对 old 的成对增失（沿用 phase17._delta 口径）。"""
    modes = {}
    for arm in ARMS:
        runs = [row['runs'][arm] for row in rows]
        entry = dict(Counter(r['status'] for r in runs))
        entry['auxiliary'] = sum(r.get('tactic') == 'auxiliary' for r in runs)
        entry['transferred'] = sum(
            any(x is not None for x in (r.get('refs') or [])) for r in runs
        )
        entry['phases'] = dict(Counter(
            r.get('phase') for r in runs if r.get('tactic') == 'auxiliary'
        ))
        for key in ('candidates', 'residual_used', 'ranked'):
            recorded = [r[key] for r in runs if type(r.get(key)) is int]
            entry[key] = sum(recorded) if recorded else None
            entry[f'{key}_recorded'] = len(recorded)
        for key in ('match_positions', 'reduce_positions'):
            recorded = [r[key] for r in runs if isinstance(r.get(key), list)]
            entry[key] = sum(len(v) for v in recorded) if recorded else None
            entry[f'{key}_recorded'] = len(recorded)
        entry['elapsed'] = round(
            sum(float(r.get('elapsed') or 0) for r in runs), 5
        )
        modes[arm] = entry
    return {
        'n': len(rows),
        'modes': modes,
        'vs_old': {a: b17._delta(rows, 'old', a) for a in ARMS[1:]},
    }


def _check_correspondence(rows, ids, queries):
    if not isinstance(rows, list) or len(rows) != len(ids):
        raise ValueError('结果条数与题单不符')
    for i, row in enumerate(rows):
        if not isinstance(row, dict):
            raise ValueError('结果条目须为对象')
        if row.get('id') != ids[i] or row.get('query') != queries[i]:
            raise ValueError(f'第 {i + 1} 题 id/query 与题单不符')
        runs = row.get('runs')
        if not isinstance(runs, dict) or set(runs) != set(ARMS):
            raise ValueError(f'第 {i + 1} 题模式对应关系不符')


def _write_grown_tmp(grown_bank):
    fd, name = tempfile.mkstemp(suffix='.json', prefix='phase18-grown-')
    with open(fd, 'w') as out:
        json.dump(grown_bank.records(), out, ensure_ascii=False)
    return Path(name)


def _worker(args):
    kind = ARM_SPEC[args.worker][0]
    old_bank = grown_bank = None
    if kind == 'old':
        old_bank = LemmaBank(json.loads(Path(args.bank).read_text()))
    elif kind == 'grown':
        grown_bank = LemmaBank(json.loads(Path(args.grown_bank).read_text()))
    print(json.dumps(trial(b17.query(json.load(sys.stdin)), args.worker,
                            old_bank, grown_bank)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path, nargs='?')
    parser.add_argument('--cases', type=Path)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--jobs', type=int, choices=(1, 2, 3, 4), default=1)
    parser.add_argument('--worker', choices=ARMS, help=argparse.SUPPRESS)
    parser.add_argument('--bank', type=Path, default=OLD_BANK_PATH,
                        help=argparse.SUPPRESS)
    parser.add_argument('--grown-bank', type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()

    if args.worker:
        _worker(args)
        return

    if not args.path or not args.cases:
        parser.error('--cases 必填，旧库与增长来源固定为 results/ 下文件')
    ids, queries = b17._validate_cases(json.loads(args.cases.read_text()))
    old_bank = LemmaBank(json.loads(OLD_BANK_PATH.read_text()))
    grown_bank = build_grown_bank(OLD_BANK_PATH, GROWN_SOURCES)
    inputs = {
        'cases_sha256': b17._sha256(args.cases),
        'bank_sha256': b17._sha256(OLD_BANK_PATH),
        'phase17_replay_sha256': b17._sha256(GROWN_SOURCES[0]),
        'phase17_challenge_sha256': b17._sha256(GROWN_SOURCES[1]),
        'grown_records': grown_bank.record_count(),
    }

    if args.replay:
        payload = json.loads(args.path.read_text())
        if not isinstance(payload, dict):
            raise ValueError('结果顶层须为对象')
        if payload.get('inputs') != inputs:
            raise ValueError('题集/库/增长来源哈希或增长库条数与存储记录不符')
        rows = payload.get('rows')
        _check_correspondence(rows, ids, queries)
    else:
        if args.path.exists():
            raise FileExistsError(f'输出已存在，拒绝覆盖: {args.path}')
        grown_tmp = _write_grown_tmp(grown_bank)
        try:
            runs = [dict() for _ in ids]
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                futures = {}
                for i in range(len(ids)):
                    for arm in shuffled_arms(i, ids[i]):
                        futures[pool.submit(run_one, queries[i], arm,
                                            OLD_BANK_PATH, grown_tmp)] = (i, arm)
                for future in as_completed(futures):
                    i, arm = futures[future]
                    runs[i][arm] = future.result()
                    print(f'[{i + 1}/{len(ids)}] {ids[i]} {arm} '
                          f'{runs[i][arm]["status"]}', file=sys.stderr, flush=True)
        finally:
            grown_tmp.unlink(missing_ok=True)
        rows = [{'id': ids[i], 'query': queries[i], 'runs': runs[i]}
                for i in range(len(ids))]
        payload = {'inputs': inputs, 'rows': rows, 'summary': summary(rows)}
        b17.save(args.path, payload)

    for i, row in enumerate(rows):
        outcomes = set()
        for arm in ARMS:
            run = row['runs'][arm]
            audit(queries[i], arm, run, old_bank, grown_bank)
            if run['status'] in ('proved', 'disproved'):
                outcomes.add(run['status'])
        if len(outcomes) > 1:
            raise ValueError('同一命题有相反的确定结论')
        print(f'[{i + 1}/{len(rows)}] {ids[i]} '
              + ' '.join(row['runs'][a]['status'] for a in ARMS),
              file=sys.stderr, flush=True)
    result = summary(rows)
    if args.replay and payload.get('summary') != result:
        raise ValueError('存储汇总与重演汇总不符')
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
