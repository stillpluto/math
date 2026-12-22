"""第17阶段等预算多臂盲测：baseline、legacy 与 d×b×n 八臂全因子对照。

每题每臂独立子进程运行（软预算 2.4 秒、硬上限 6 秒、并发 1–4），搜索只
收到 goal/given/domain。b=0 用空库，b=1 用调用方固定的训练库，不使用
日常库、不在线学习。库/模型在子进程内、计时之外加载。每题模式执行顺序
以固定种子打乱。结果顶层保存 rows 及题集/库/模型文件 sha256，
--replay 不搜索即重验哈希、题集/模式对应关系并复跑全部证书审计。

用法：
  python3 phase17_benchmark.py out.json --cases cases.json \
      --bank results/phase15-bank.json --model results/phase17-net.json \
      --jobs 4
  重放：评测命令加 --replay
输出独占写入，拒绝覆盖。
"""
import argparse
from fractions import Fraction
import hashlib
import json
import random
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

import phase14_benchmark
from descent.lemma_bank import LemmaBank
from descent.unified import prove_unified

MODES = ('baseline', 'legacy') + tuple(
    f'd{d}b{b}n{n}' for d in (0, 1) for b in (0, 1) for n in (0, 1)
)
BUDGET = 2.4
PROCESS_TIMEOUT = 6
_CASE_FIELDS = frozenset(('id', 'goal', 'given', 'domain'))


def query(case):
    """只保留搜索允许的三个字段，id 等标签在此剥离。"""
    return {
        'goal': case['goal'],
        'given': case.get('given', ''),
        'domain': case.get('domain', 'real'),
    }


def mode_bits(mode):
    """模式名 → (d, b, n)。baseline 为 (0,0,0)，legacy 为 (0,1,0)。"""
    if mode == 'baseline':
        return (0, 0, 0)
    if mode == 'legacy':
        return (0, 1, 0)
    if (len(mode) == 6 and mode[0] == 'd' and mode[2] == 'b'
            and mode[4] == 'n' and mode[1] in '01' and mode[3] in '01'
            and mode[5] in '01'):
        return (int(mode[1]), int(mode[3]), int(mode[5]))
    raise ValueError(f'未知模式: {mode!r}')


def shuffled_modes(index, case_id=None):
    """每题模式顺序：固定种子打乱，可复现且与完成顺序无关。"""
    modes = list(MODES)
    random.Random(f'phase17:{index}:{case_id}').shuffle(modes)
    return tuple(modes)


def load_ranker(path):
    """仅 n=1 时调用；懒导入，组件未就绪不影响其他臂。"""
    from descent.lemma_net import load_model

    return load_model(path)


def _row(status, elapsed=0.0, tactic=None, refs=(), candidates=None,
         phase=None, certificate=None, error=None, residual_used=None,
         ranked=None, residual_positions=None):
    """统一行结构。未记录的计数保留为 None，绝不伪装成零。

    residual_positions 为证书 >= 子引理序列中实际正贡献残差引理的位置
    (0 基、按贡献原序); 未记录为 None, 已记录则原样保留供 audit 核验。
    """
    def count(value):
        return value if type(value) is int else None

    return {
        'status': status,
        'elapsed': elapsed,
        'tactic': tactic,
        'refs': list(refs),
        'candidates': count(candidates),
        'phase': phase,
        'certificate': certificate,
        'error': error,
        'residual_used': count(residual_used),
        'ranked': count(ranked),
        'residual_positions': (list(residual_positions)
                                if isinstance(residual_positions, (list, tuple))
                                else None),
    }


def trial(q, mode, bank, ranker=None, model_path=None):
    """在当前（子）进程内跑一题一臂。异常保留为 error 行，不向外抛。

    计时只覆盖搜索本身。b=0 强制空库；ranker 仅 n=1 时传入求解器，
    未直接传入时可由 model_path 在计时外加载。
    """
    d, b, n = mode_bits(mode)
    if n and ranker is None and model_path is not None:
        ranker = load_ranker(model_path)
    start = time.monotonic()
    try:
        if mode == 'baseline':
            result = prove_unified(**q, time_budget=BUDGET, level='C')
        elif mode == 'legacy':
            result = prove_unified(**q, time_budget=BUDGET, level='C',
                                   lemma_bank=bank, lemma_mode='hybrid')
        else:
            result = prove_unified(
                **q, time_budget=BUDGET, level='C',
                lemma_bank=bank if b else LemmaBank(),
                lemma_mode='hybrid' if b else 'discover',
                lemma_residual=bool(d),
                lemma_ranker=ranker if n else None,
                lemma_batch=24,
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
    )


def _check_count(row, key):
    value = row.get(key)
    if value is not None and (type(value) is not int or value < 0):
        raise ValueError(f'{key} 必须是非负整数或未记录')


def _residual_positions(row):
    """校验残差位置列表的基本形状并与 residual_used 计数对齐。

    无位置记录 (None) 时不得声称 residual_used>0 (拒绝自报计数);
    有记录时须为严格递增的非负整数列表且长度等于计数。
    """
    positions = row.get('residual_positions')
    used = row.get('residual_used')
    if positions is None:
        if used:
            raise ValueError('residual_used>0 缺少实际正贡献残差位置记录')
        return []
    if not isinstance(positions, (list, tuple)) \
            or any(type(p) is not int or p < 0 for p in positions) \
            or any(b <= a for a, b in zip(positions, positions[1:])):
        raise ValueError('residual_positions 须为严格递增的非负整数列表')
    if len(positions) != (used if type(used) is int else 0):
        raise ValueError('residual_positions 长度须与 residual_used 计数相等')
    return list(positions)


def _ge_coeffs(row):
    """从证书 lemma_combo 读 >= 子引理贡献系数序列 (与 refs 同序对齐)。"""
    cert = row.get('certificate')
    node = cert.get('proof') if isinstance(cert, dict) else None
    while isinstance(node, dict) and node.get('rule') == 'lemma':
        node = node.get('child')
    if not isinstance(node, dict) or node.get('rule') != 'lemma_combo' \
            or not isinstance(node.get('ge_coeffs'), list):
        raise ValueError('辅助引理证书缺少 lemma_combo 的 ge_coeffs')
    return node['ge_coeffs']


def _audit_residual(mode, row, positions):
    """正贡献残差归因审计: 只有 discover 阶段的 proved auxiliary 能有,
    且每个位置须对应正系数贡献、其来源 ref 为 None。"""
    if not positions:
        return
    d, _b, _n = mode_bits(mode)
    if not d or row.get('status') != 'proved' \
            or row.get('tactic') != 'auxiliary' or row.get('phase') != 'discover':
        raise ValueError('残差正贡献仅 phase=discover 的 proved auxiliary 能有')
    refs = row.get('refs') or []
    coeffs = _ge_coeffs(row)
    if len(coeffs) != len(refs):
        raise ValueError('ge_coeffs 与 refs 长度不符')
    for pos in positions:
        if pos >= len(refs) or refs[pos] is not None:
            raise ValueError('残差贡献位置的来源 ref 必须为 None')
        try:
            coeff = Fraction(str(coeffs[pos]))
        except (ValueError, TypeError, ZeroDivisionError) as exc:
            raise ValueError(f'ge_coeffs[{pos}] 不是精确系数: {exc}') from exc
        if coeff <= 0:
            raise ValueError('残差贡献位置的系数必须为正')


def _audit_phase(mode, row):
    """搜索相位审计：回退/未决不得带相位，空库臂不得谎称纯迁移。"""
    _, b, _ = mode_bits(mode)
    phase = row.get('phase')
    if row.get('tactic') != 'auxiliary':
        if phase is not None:
            raise ValueError('非辅助引理路径不得记录搜索阶段')
        return
    if mode == 'baseline':
        raise ValueError('基线不得声称辅助引理路径')
    if phase not in ('transfer', 'discover'):
        raise ValueError('辅助引理结果缺少真实搜索阶段')
    if not b and phase != 'discover':
        raise ValueError('空库模式的阶段必须为发现，不能谎称迁移')
    if phase == 'transfer' and any(ref is None for ref in row.get('refs') or []):
        raise ValueError('纯迁移阶段不得包含新发现引理')


def audit(q, mode, row, bank):
    """先核查未启用能力不得虚报贡献，再交 phase14 证书/来源审计。

    非空 refs 一律交原审计逐项核对（空库臂以空库查找，必然不符）；
    残差/排序贡献在审计层按模式位钳制：d=0 不得 residual_used>0，
    n=0 不得 ranked>0，无库不得出现非空来源。残差计数不得自报：
    须由 residual_positions 给出证书中实际正贡献的位置并逐项核验。
    ranked 仅是尝试统计，真实回退时可以存在。
    """
    d, b, n = mode_bits(mode)
    for key in ('candidates', 'residual_used', 'ranked'):
        _check_count(row, key)
    positions = _residual_positions(row)
    if not d and row.get('residual_used'):
        raise ValueError('未启用残差的模式不能虚报 residual_used')
    if not n and row.get('ranked'):
        raise ValueError('未启用神经排序的模式不能虚报 ranked')
    if not b and any(ref is not None for ref in row.get('refs') or []):
        raise ValueError('无库模式不能虚报复用来源')
    if row.get('status') == 'error':
        if (row.get('certificate') is not None or row.get('refs')
                or row.get('phase') is not None):
            raise ValueError('错误行不能携带证书、复用记录或搜索阶段')
        if row.get('residual_used') or row.get('ranked') or positions:
            raise ValueError('错误行不能虚报残差或排序贡献')
        return
    effective_mode = ('baseline' if mode == 'baseline'
                      else 'discover' if not b else 'hybrid')
    effective_bank = bank if b else LemmaBank()
    phase14_benchmark.audit(q, effective_mode, row, effective_bank)
    _audit_phase(mode, row)
    _audit_residual(mode, row, positions)


def run_one(q, mode, bank_path, model_path=None):
    """独立子进程跑一题一臂；超时、崩溃与坏输出一律保留为行。"""
    start = time.monotonic()
    command = [sys.executable, str(Path(__file__).resolve()),
               '--worker', mode, '--bank', str(bank_path)]
    if model_path is not None:
        command += ['--model', str(model_path)]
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
    )


def save(path, value):
    """以独占模式写出，目标存在时直接失败，拒绝覆盖。"""
    with path.open('x') as out:
        json.dump(value, out, ensure_ascii=False, separators=(',', ':'))
        out.write('\n')


def _delta(rows, base, mode):
    """相对基线臂的增量（沿用 phase15 配对口径）。"""
    gained = lost = paired = aux_paired = candidates_paired = 0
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
    """汇总只统计行内已记录的证据；未记录计数不按零计入总量。"""
    modes = {}
    for mode in MODES:
        runs = [row['runs'][mode] for row in rows]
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
        entry['elapsed'] = round(
            sum(float(r.get('elapsed') or 0) for r in runs), 5
        )
        modes[mode] = entry
    result = {
        'n': len(rows),
        'modes': modes,
        'vs_baseline': {_m: _delta(rows, 'baseline', _m) for _m in MODES[1:]},
    }
    if expects is not None:
        result['expect_match'] = {
            m: sum(row['runs'][m]['status'] == e
                   for row, e in zip(rows, expects))
            for m in MODES
        }
    return result


def _sha256(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as source:
        for chunk in iter(lambda: source.read(65536), b''):
            digest.update(chunk)
    return digest.hexdigest()


def _validate_cases(raw):
    """题单仅允许 id/goal/given/domain，id 必填且不重复。"""
    if not isinstance(raw, list):
        raise ValueError('题单须为 JSON 数组')
    ids, queries, seen = [], [], set()
    for case in raw:
        if not isinstance(case, dict):
            raise ValueError('题单条目须为对象')
        extra = set(case) - _CASE_FIELDS
        if extra:
            raise ValueError(f'题面含不允许的字段: {sorted(extra)}')
        if 'id' not in case or 'goal' not in case:
            raise ValueError('每题须含 id 与 goal')
        case_id = case['id']
        if type(case_id) not in (str, int):
            raise ValueError('id 须为字符串或整数')
        if case_id in seen:
            raise ValueError(f'id 重复: {case_id!r}')
        if type(case['goal']) is not str or not case['goal']:
            raise ValueError('goal 须为非空字符串')
        for field in ('given', 'domain'):
            if field in case and type(case[field]) is not str:
                raise ValueError(f'{field} 须为字符串')
        seen.add(case_id)
        ids.append(case_id)
        queries.append(query(case))
    return ids, queries


def _check_correspondence(rows, ids, queries):
    """重放时逐题核对 id、query 与十臂 runs 键集合。"""
    if not isinstance(rows, list) or len(rows) != len(ids):
        raise ValueError('结果条数与题单不符')
    for i, row in enumerate(rows):
        if not isinstance(row, dict):
            raise ValueError('结果条目须为对象')
        if row.get('id') != ids[i] or row.get('query') != queries[i]:
            raise ValueError(f'第 {i + 1} 题 id/query 与题单不符')
        runs = row.get('runs')
        if not isinstance(runs, dict) or set(runs) != set(MODES):
            raise ValueError(f'第 {i + 1} 题模式对应关系不符')


def _worker(args):
    _, b, n = mode_bits(args.worker)
    bank = LemmaBank()
    if b:
        bank = LemmaBank(json.loads(Path(args.bank).read_text()))
    ranker = load_ranker(args.model) if n else None
    print(json.dumps(trial(query(json.load(sys.stdin)), args.worker,
                           bank, ranker)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path, nargs='?')
    parser.add_argument('--bank', type=Path)
    parser.add_argument('--cases', type=Path)
    parser.add_argument('--model', type=Path)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--jobs', type=int, choices=(1, 2, 3, 4), default=1)
    parser.add_argument('--worker', choices=MODES, help=argparse.SUPPRESS)
    args = parser.parse_args()

    if args.worker:
        _worker(args)
        return

    if not args.path or not args.cases or not args.bank or not args.model:
        parser.error('--cases、--bank 与 --model 必填，题单与固定库/模型必须显式给出')
    ids, queries = _validate_cases(json.loads(args.cases.read_text()))
    inputs = {
        'cases_sha256': _sha256(args.cases),
        'bank_sha256': _sha256(args.bank),
        'model_sha256': _sha256(args.model),
    }

    if args.replay:
        payload = json.loads(args.path.read_text())
        if not isinstance(payload, dict):
            raise ValueError('结果顶层须为对象')
        if payload.get('inputs') != inputs:
            raise ValueError('题集/库/模型哈希与存储记录不符')
        rows = payload.get('rows')
        _check_correspondence(rows, ids, queries)
    else:
        if args.path.exists():
            raise FileExistsError(f'输出已存在，拒绝覆盖: {args.path}')
        runs = [dict() for _ in ids]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futures = {}
            for i in range(len(ids)):
                for m in shuffled_modes(i, ids[i]):
                    futures[pool.submit(run_one, queries[i], m,
                                        args.bank, args.model)] = (i, m)
            for future in as_completed(futures):
                i, m = futures[future]
                runs[i][m] = future.result()
                print(f'[{i + 1}/{len(ids)}] {ids[i]} {m} '
                      f'{runs[i][m]["status"]}', file=sys.stderr, flush=True)
        rows = [{'id': ids[i], 'query': queries[i], 'runs': runs[i]}
                for i in range(len(ids))]
        payload = {'inputs': inputs, 'rows': rows, 'summary': summary(rows)}
        save(args.path, payload)

    bank = LemmaBank(json.loads(args.bank.read_text()))
    for i, row in enumerate(rows):
        outcomes = set()
        for mode in MODES:
            run = row['runs'][mode]
            audit(queries[i], mode, run, bank)
            if run['status'] in ('proved', 'disproved'):
                outcomes.add(run['status'])
        if len(outcomes) > 1:
            raise ValueError('同一命题有相反的确定结论')
        print(f'[{i + 1}/{len(rows)}] {ids[i]} '
              + ' '.join(row['runs'][m]['status'] for m in MODES),
              file=sys.stderr, flush=True)
    result = summary(rows)
    if args.replay and payload.get('summary') != result:
        raise ValueError('存储汇总与重演汇总不符')
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
