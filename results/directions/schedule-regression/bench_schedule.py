"""调度版公开回归复现脚本（#134）。

从命令行接收候选临时树（或由基提交+两补丁自建临时副本）、公开
输入根与单独全新输出路径；先核对冻结 SHA，不符拒绝运行；输出
路径已存在时拒绝覆盖。口径固定：time_budget=5、qrep=False、
given 由 JSON 列表换行连接、原计数、非未知以原题
qcheck.verify(..., qrep=False) 重放；臂别仅由
discovery/discovery_compose 开关区分，无逐题逻辑。

示例（仓库根目录）：
  # 自建临时候选树并只核对 SHA（不跑回归）：
  python3 -B results/directions/schedule-regression/bench_schedule.py --check-only
  # 自建临时候选树跑三臂回归（需数分钟）：
  PYTHONHASHSEED=0 python3 -B results/directions/schedule-regression/bench_schedule.py \
      --out results/directions/schedule-regression/rerun-<unique>.json
  # 使用已有候选树：
  PYTHONHASHSEED=0 python3 -B .../bench_schedule.py \
      --candidate-root <candidate-tree> --out <fresh-output.json>
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

# 冻结清单（schedule-v1.json 的 file_sha256_after_restore，原样登记）
EXPECTED_SHA256 = {
    'descent/__main__.py': 'e4d23d280325ee31df9da51d90928633a05279c045782411181d8648dccbd169',
    'descent/qsearch.py': '9a90dd540126f6162a52d72561b0b6ece5fffc2de017aa87d0c707ab65fe610e',
    'descent/qcheck.py': 'e46373a81e74fc69245c7215ed80147b292c40d9561dc983dfafdce41fcaffb8',
    'descent/whitelist.py': 'a43253040ef7acbead0a28476a883facbc8747bfa0688dc5181a6e9ab35cb447',
    'descent/frozen.py': '271cb16c85045001847fd255a897645b60b6d94534c0319ec739d0e7c0fd8e48',
    'descent/qcombine.py': 'be0b86f562303b4fae700e87c4f3e2ea0abb54bb2c9a4abe57d5edf79deb75a1',
    'descent/qdirection.py': 'a9ec93bbae637584f6ee628401b602c41ad359bf54780f56918fa3a2aae870b7',
    'descent/qbranch.py': '407180986b9957221e056096ab7967df0847f3216ddecb31dd5da3c43b123fc3',
    'descent/qproject.py': '0c4215ff8dd4c1715e9611c5a633008d857d9a567cf40ec9d55237ac1c5fd978',
    'tests/test_qproject.py': 'f43d76fdd84c4dda9a465d108b927832bcea7e3eb23336babdb01d45f47ba475',
}
EXPECTED_PATCH_SHA256 = {
    'results/directions/repro/discovery-v1.patch':
        '1302128a2e94c56812e754afe7eba35c82bb68dc7b0e45c3e3b0cc8c7b47f71a',
    'results/directions/repro/schedule-v1.patch':
        'ff9a4d72378cab34d137a0ac55fd250f5d45d9b1edbca5989796aee4803184cd',
}
BASE_COMMIT = '8e7ebda59e489cab8f50604bdd6e88010f3e5e87'
# 公开输入（相对输入根；K 输入已归档于同一相对路径）
SETS = {
    'dev': 'benchmarks/dir_development.json',
    'C': 'benchmarks/dir_sealed_c.json',
    'E': 'benchmarks/dir_sealed_e.json',
    'G': 'benchmarks/dir_sealed_g.json',
    'Gv': 'benchmarks/dir_sealed_g_variant.json',
    'I': 'benchmarks/dir_sealed_i.json',
    'K': 'benchmarks/dir_sealed_k.json',
}
ARMS = {
    'on': {'discovery': True, 'discovery_compose': True},
    'abl': {'discovery': True, 'discovery_compose': False},
    'off': {'discovery': False},
}
TIME_BUDGET = 5.0


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_tree(root: Path, skip: bool = False) -> dict:
    actual = {}
    ok = True
    for rel, expected in EXPECTED_SHA256.items():
        p = root / rel
        got = sha256_file(p) if p.is_file() else None
        actual[rel] = got
        if got != expected:
            ok = False
    if not ok and not skip:
        raise SystemExit(f'SHA mismatch under {root}:\n' + '\n'.join(
            f'  {rel}: got={actual[rel]} expected={EXPECTED_SHA256[rel]}'
            for rel in EXPECTED_SHA256 if actual[rel] != EXPECTED_SHA256[rel]))
    return actual


def verify_patches(input_root: Path) -> None:
    for rel, expected in EXPECTED_PATCH_SHA256.items():
        got = sha256_file(input_root / rel)
        if got != expected:
            raise SystemExit(f'patch SHA mismatch: {rel} got={got}')


def build_candidate(input_root: Path, base: str, keep: bool) -> Path:
    verify_patches(input_root)
    tmp = Path(tempfile.mkdtemp(prefix='schedule-candidate-'))
    subprocess.run(f'git -C {input_root} archive {base} | tar -x -C {tmp}',
                   shell=True, check=True)
    for patch_rel in EXPECTED_PATCH_SHA256:
        subprocess.run(['patch', '-p1', '-d', str(tmp)],
                       stdin=open(input_root / patch_rel, 'rb'), check=True)
    print(f'candidate built at {tmp}')
    return tmp


def ensure_fresh_out(out: Path) -> None:
    if out.exists():
        raise SystemExit(f'output refuses overwrite: {out} (exists)')


def worker_main(args) -> int:
    """在候选树子进程内运行（PYTHONPATH=候选根，cwd=临时目录）。"""
    sys.path.insert(0, args.candidate_root)
    from descent import qcheck, qsearch  # noqa: E402
    input_root = Path(args.input_root)
    records = {}
    arms = [a.strip() for a in args.arms.split(',') if a.strip()]
    jobs = []
    for arm in arms:
        names = [s.strip() for s in args.abl_sets.split(',') if s.strip()] \
            if arm == 'abl' else list(SETS)
        jobs.append((arm, names))
    for arm, set_names in jobs:
        rows = []
        for sname in set_names:
            items = json.loads((input_root / SETS[sname]).read_text(
                encoding='utf-8'))
            for item in items:
                given = item.get('given') or ''
                if isinstance(given, (list, tuple)):
                    given = '\n'.join(given)
                t0 = time.monotonic()
                r = qsearch.prove(item['goal'], given, item['domain'],
                                  TIME_BUDGET, qrep=False, **ARMS[arm])
                elapsed = time.monotonic() - t0
                verified = None
                if r.get('certificate') is not None:
                    try:
                        verified = qcheck.verify(
                            item['goal'], r['certificate'], given=given,
                            domain=item['domain'], qrep=False) is True
                    except Exception:
                        verified = False
                    if verified is not True:
                        raise SystemExit(
                            f'bad certificate, stop: {sname} '
                            f'{item.get("case_id")}')
                st = r['stats']
                d = st.get('discovery') or {}
                rows.append({
                    'set': sname, 'case': item.get('case_id'),
                    'status': r['status'], 'verified': verified,
                    'rejected': str(st.get('reason', '')).startswith('拒绝'),
                    'time_s': round(elapsed, 3), 'nodes': st.get('nodes'),
                    'candidates': st.get('candidates'),
                    'exists_nodes': st.get('exists_nodes'),
                    'disc_status': d.get('status'),
                    'atom_actions': d.get('atom_actions', 0),
                    'branch_actions': d.get('branch_actions', 0),
                    'branch_callbacks': d.get('branch_callbacks', 0),
                    'local_added': d.get('local_witnesses_added', 0),
                    'local_used': d.get('local_used_in_final', 0),
                    'gated': d.get('gated', 0), 'errors': d.get('errors', 0),
                    'final_used': [(e.get('kind'), e.get('reason'))
                                   for e in d.get('final_used', [])],
                    'project': d.get('project'),
                })
                print(arm, sname, item.get('case_id'), r['status'],
                      'verified=', verified, flush=True)
        counts = collections.Counter(r['status'] for r in rows)
        by_set = {}
        for sname in set_names:
            c = collections.Counter(r['status'] for r in rows
                                    if r['set'] == sname)
            by_set[sname] = {'proved': c['proved'],
                             'disproved': c['disproved'],
                             'unknown': c['unknown']}
        records[arm] = {
            'counts': {'proved': counts['proved'],
                       'disproved': counts['disproved'],
                       'unknown': counts['unknown']},
            'by_set': by_set,
            'rejected': sum(r['rejected'] for r in rows),
            'bad_verify': sum(1 for r in rows if r['verified'] is False),
            'total_time_s': round(sum(r['time_s'] for r in rows), 3),
            'records': rows,
        }
    out = Path(args.out)
    ensure_fresh_out(out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({
        'schema': 'schedule-regression-run/1', 'arms': records,
        'source_sha256': {rel: sha256_file(Path(args.candidate_root) / rel)
                          for rel in EXPECTED_SHA256},
    }, ensure_ascii=False, indent=1), encoding='utf-8')
    print('WROTE', out)
    return 0


def self_test(input_root: Path) -> int:
    """轻量自检：参数/覆盖拒绝/摘要核对（不跑回归）。"""
    # 1) 输出拒绝覆盖
    with tempfile.TemporaryDirectory() as td:
        victim = Path(td) / 'existing.json'
        victim.write_text('{}', encoding='utf-8')
        try:
            ensure_fresh_out(victim)
        except SystemExit:
            print('self-test ok: overwrite refused')
        else:
            raise SystemExit('self-test FAILED: overwrite not refused')
    # 2) 冻结补丁 SHA 可核对（输入根内）
    verify_patches(input_root)
    print('self-test ok: patch SHAs verified under', input_root)
    # 3) 摘要核对：若同目录已有 summary.json，校验其臂计数与逐条一致
    summary = Path(__file__).with_name('summary.json')
    if summary.is_file():
        data = json.loads(summary.read_text(encoding='utf-8'))
        for arm, payload in data['arms'].items():
            recs = payload['records']
            counts = collections.Counter(r['status'] for r in recs)
            assert payload['counts'] == {
                'proved': counts['proved'],
                'disproved': counts['disproved'],
                'unknown': counts['unknown']}, arm
        print('self-test ok: summary counts consistent:', sorted(data['arms']))
    else:
        print('self-test ok: no summary.json yet (skip consistency check)')
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input-root', default=None,
                        help='公开输入根（默认按脚本位置推定仓库根）')
    parser.add_argument('--candidate-root', default=None,
                        help='已重建的候选临时树（与补丁自建二选一）')
    parser.add_argument('--base', default=BASE_COMMIT,
                        help='自建候选树用的基提交')
    parser.add_argument('--arms', default='on,abl',
                        help='逗号分隔臂名（off/on/abl）')
    parser.add_argument('--abl-sets', default='K',
                        help='abl 臂运行的集合名（逗号分隔）')
    parser.add_argument('--out', default=None, help='全新输出 JSON 路径')
    parser.add_argument('--skip-sha-check', action='store_true')
    parser.add_argument('--check-only', action='store_true',
                        help='仅核对候选树冻结 SHA 后退出')
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--worker', action='store_true', help=argparse.SUPPRESS)
    args = parser.parse_args()

    here = Path(__file__).resolve()
    input_root = Path(args.input_root).resolve() if args.input_root \
        else here.parents[3]
    if args.worker:
        return worker_main(args)
    if args.self_test:
        return self_test(input_root)

    candidate = Path(args.candidate_root).resolve() \
        if args.candidate_root else build_candidate(input_root, args.base, False)
    actual = verify_tree(candidate, skip=args.skip_sha_check)
    print('candidate SHA verified:', candidate)
    if args.check_only:
        print(json.dumps(actual, ensure_ascii=False, indent=1))
        return 0
    if not args.out:
        parser.error('--out is required for a bench run')
    out = Path(args.out)
    ensure_fresh_out(out)
    env = dict(os.environ)
    env['PYTHONHASHSEED'] = '0'
    env['PYTHONPATH'] = str(candidate)
    cmd = [sys.executable, '-B', str(here), '--worker',
           '--candidate-root', str(candidate),
           '--input-root', str(input_root),
           '--arms', args.arms, '--abl-sets', args.abl_sets,
           '--out', str(out)]
    with tempfile.TemporaryDirectory() as td:
        return subprocess.run(cmd, cwd=td, env=env).returncode


if __name__ == '__main__':
    raise SystemExit(main())
