"""第15阶段盲测：等预算比较原 C、冷发现、仅迁移、混合四臂。

训练与出题分离：训练库只能由旧题独立建成，盲题永不入训。每题每模式
在独立子进程中运行，只接收 goal/given/domain，expect 等标签绝不传入
搜索（仅在汇总时计数）。每题软预算 2.4 秒，子进程上限 6 秒，并发至多
3 个子进程。基础审计复用第15阶段前身 phase14_benchmark.audit（证书重放、
复用来源逐项核对），本模块只追加候选计数、错误行与搜索相位的审计，
并报告净新增/损失与配对耗时、候选增量。结果可无搜索重放。

用法：
  训练：python3 phase15_benchmark.py /外部/bank15.json --train
  评测：python3 phase15_benchmark.py /外部/out15.json --bank B --cases C [--jobs 1..3]
  重放：评测命令加 --replay
输出路径不可覆盖，默认不写入仓库。
"""
import argparse
import importlib.util
import json
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import phase14_benchmark
from descent.lemma_bank import LemmaBank
from descent.lemma_search import search
from descent.statement import parse_problem
from descent.unified import prove_unified

MODES = ('baseline', 'discover', 'transfer', 'hybrid')
BUDGET = 2.4
PROCESS_TIMEOUT = 6


def query(case):
    """只保留搜索允许的三个字段，expect 等标签在此剥离。"""
    return {
        'goal': case['goal'],
        'given': case.get('given', ''),
        'domain': case.get('domain', 'real'),
    }


def _training_cases():
    """训练题只能来自旧题：不存在 phase15_training 时仅用第5、6阶段题集。"""
    from tests.phase5_data import CASES
    from tests.phase6_data import COMBO_CASES

    cases = list(CASES) + list(COMBO_CASES)
    if importlib.util.find_spec('tests.phase15_training') is not None:
        from tests.phase15_training import TRAINING

        cases += list(TRAINING)
    return cases


def train():
    """独立训练：冷发现 → 证书入学习。核验失败直接抛出，决不吞错续训。"""
    bank = LemmaBank()
    for case in _training_cases():
        q = query(case)
        problem = parse_problem(**q)
        found = search(problem, bank, mode='discover',
                       deadline=time.monotonic() + 1)
        if not found:
            continue
        cert = {
            'goal': problem.goal.source,
            'given': problem.header()['given'],
            'domain': problem.domain,
            'proof': found[0],
        }
        bank.learn(**q, certificate=cert)
    return bank


def _row(status, elapsed=0.0, tactic=None, refs=(), candidates=None,
         phase=None, certificate=None, error=None):
    """统一行结构。未记录的候选数保留为 None，绝不伪装成零。"""
    return {
        'status': status,
        'elapsed': elapsed,
        'tactic': tactic,
        'refs': list(refs),
        'candidates': candidates if type(candidates) is int else None,
        'phase': phase,
        'certificate': certificate,
        'error': error,
    }


def trial(q, mode, bank):
    """在当前（子）进程内跑一题一臂。异常保留为 error 行，不向外抛。"""
    if mode == 'baseline':
        options = {}
    else:
        options = {'lemma_bank': bank, 'lemma_mode': mode}
    start = time.monotonic()
    try:
        result = prove_unified(**q, **options, time_budget=BUDGET, level='C')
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
    )


def _audit_phase(mode, row):
    """搜索相位增量审计：回退/未决不得带相位，辅助引理须标真实阶段。

    纯迁移阶段（phase='transfer'）不得混有新发现引理；混合臂在发现
    阶段成功（phase='discover'）可同时含迁移与新发现，即合并搜索。
    """
    phase = row.get('phase')
    if row.get('tactic') != 'auxiliary':
        if phase is not None:
            raise ValueError('非辅助引理路径不得记录搜索阶段')
        return
    if phase not in ('transfer', 'discover'):
        raise ValueError('辅助引理结果缺少真实搜索阶段')
    if mode == 'transfer' and phase != 'transfer':
        raise ValueError('仅迁移模式的阶段必须为纯迁移')
    if mode == 'discover' and phase != 'discover':
        raise ValueError('冷发现模式的阶段必须为发现')
    if phase == 'transfer':
        if any(ref is None for ref in row.get('refs') or []):
            raise ValueError('纯迁移阶段不得包含新发现引理')


def audit(q, mode, row, bank):
    """复用 phase14 基础审计，再追加错误行、候选计数与相位审计。"""
    candidates = row.get('candidates')
    if candidates is not None and (type(candidates) is not int or candidates < 0):
        raise ValueError('候选计数必须是非负整数或未记录')
    if row.get('status') == 'error':
        if row.get('certificate') is not None or row.get('refs'):
            raise ValueError('错误行不能携带证书或复用记录')
        if row.get('phase') is not None:
            raise ValueError('错误行不能记录搜索阶段')
        return
    phase14_benchmark.audit(q, mode, row, bank)
    _audit_phase(mode, row)


def run_one(q, mode, path):
    """独立子进程跑一题一臂；超时、崩溃与坏输出一律保留为行。"""
    start = time.monotonic()
    try:
        proc = subprocess.run(
            [sys.executable, __file__, str(path), '--worker', mode],
            input=json.dumps(q),
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=PROCESS_TIMEOUT,
            check=True,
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
    )


def save(path, value):
    """以独占模式写出，目标存在时直接失败，拒绝覆盖。"""
    with path.open('x') as out:
        json.dump(value, out, ensure_ascii=False, separators=(',', ':'))
        out.write('\n')


def _delta(rows, base, mode):
    """相对基线臂的增量：gained/lost/net 按确定结论计。

    耗时与候选的平均增量只在两边都真正走辅助引理路径并成功
    （tactic='auxiliary' 且 status='proved'）时配对；候选增量还要求
    两边都记录了候选数，未记录绝不按零计。paired 计数两边均有确定
    结论的题数（含回退成功），与 aux_paired 严格区分。
    """
    gained = 0
    lost = 0
    paired = 0
    aux_paired = 0
    candidates_paired = 0
    elapsed_delta = 0.0
    candidates_delta = 0
    for row in rows:
        a = row['runs'][base]
        b = row['runs'][mode]
        a_done = a['status'] in ('proved', 'disproved')
        b_done = b['status'] in ('proved', 'disproved')
        gained += int(b_done and not a_done)
        lost += int(a_done and not b_done)
        paired += int(a_done and b_done)
        both_auxiliary = (
            a.get('tactic') == 'auxiliary'
            and b.get('tactic') == 'auxiliary'
            and a['status'] == 'proved'
            and b['status'] == 'proved'
        )
        if both_auxiliary:
            aux_paired += 1
            elapsed_delta += float(b.get('elapsed') or 0) - float(a.get('elapsed') or 0)
            if type(a.get('candidates')) is int and type(b.get('candidates')) is int:
                candidates_paired += 1
                candidates_delta += b['candidates'] - a['candidates']
    return {
        'gained': gained,
        'lost': lost,
        'net': gained - lost,
        'paired': paired,
        'aux_paired': aux_paired,
        'elapsed_delta_mean': (
            round(elapsed_delta / aux_paired, 5) if aux_paired else None
        ),
        'candidates_paired': candidates_paired,
        'candidates_delta_mean': (
            round(candidates_delta / candidates_paired, 3)
            if candidates_paired else None
        ),
    }


def summary(rows, expects=None):
    """汇总只统计行内已记录的证据：候选总量只累加已记录行并给出覆盖数。"""
    modes = {}
    for mode in MODES:
        runs = [row['runs'][mode] for row in rows]
        recorded = [r['candidates'] for r in runs
                    if type(r.get('candidates')) is int]
        entry = dict(Counter(r['status'] for r in runs))
        entry['auxiliary'] = sum(r.get('tactic') == 'auxiliary' for r in runs)
        entry['transferred'] = sum(
            any(x is not None for x in (r.get('refs') or [])) for r in runs
        )
        entry['phases'] = dict(Counter(
            r.get('phase') for r in runs if r.get('tactic') == 'auxiliary'
        ))
        entry['candidates'] = sum(recorded) if recorded else None
        entry['candidates_recorded'] = len(recorded)
        entry['elapsed'] = round(
            sum(float(r.get('elapsed') or 0) for r in runs), 5
        )
        modes[mode] = entry
    result = {
        'n': len(rows),
        'modes': modes,
        'vs_baseline': {
            m: _delta(rows, 'baseline', m) for m in MODES[1:]
        },
        'hybrid_vs_discover': _delta(rows, 'discover', 'hybrid'),
    }
    if expects is not None:
        result['expect_match'] = {
            m: sum(row['runs'][m]['status'] == e
                   for row, e in zip(rows, expects))
            for m in MODES
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    parser.add_argument('--bank', type=Path)
    parser.add_argument('--cases', type=Path)
    parser.add_argument('--train', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--jobs', type=int, choices=(1, 2, 3), default=1)
    parser.add_argument('--worker', choices=MODES, help=argparse.SUPPRESS)
    args = parser.parse_args()

    if args.train:
        if args.path.exists():
            raise FileExistsError(f'训练库已存在，拒绝覆盖: {args.path}')
        bank = train()
        save(args.path, bank.records())
        print('sources', len(bank.records()), 'signatures', len(bank.lookup({})))
        return

    if args.worker:
        if args.worker in ('hybrid', 'transfer'):
            bank = LemmaBank(json.loads(args.path.read_text()))
        else:
            bank = LemmaBank()
        print(json.dumps(trial(json.load(sys.stdin), args.worker, bank)))
        return

    if not args.bank or not args.cases:
        parser.error('--bank 与 --cases 必填，训练库与题单必须显式给出')
    bank = LemmaBank(json.loads(args.bank.read_text()))
    cases = json.loads(args.cases.read_text())
    if not isinstance(cases, list):
        raise ValueError('题单须为 JSON 数组')
    queries = [query(case) for case in cases]

    if args.replay:
        rows = json.loads(args.path.read_text())
    else:
        if args.path.exists():
            raise FileExistsError(f'输出已存在，拒绝覆盖: {args.path}')
        runs = [dict() for _ in cases]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futures = {}
            for i in range(len(cases)):
                for m in MODES:
                    futures[(i, m)] = pool.submit(
                        run_one, queries[i], m, args.bank
                    )
            for (i, m), future in futures.items():
                runs[i][m] = future.result()
        rows = [dict(query=queries[i], runs=runs[i])
                for i in range(len(cases))]
        save(args.path, rows)

    if len(rows) != len(cases):
        raise ValueError('结果条数不符')
    if all('expect' in case for case in cases):
        expects = [case.get('expect') for case in cases]
    else:
        expects = None
    for i, row in enumerate(rows):
        if row.get('query') != queries[i]:
            raise ValueError('题面不匹配')
        outcomes = set()
        for mode in MODES:
            run = row['runs'][mode]
            audit(queries[i], mode, run, bank)
            if run['status'] in ('proved', 'disproved'):
                outcomes.add(run['status'])
        if len(outcomes) > 1:
            raise ValueError('同一命题有相反的确定结论')
        print(i + 1, *(row['runs'][m]['status'] for m in MODES), flush=True)
    print(json.dumps(summary(rows, expects), indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
