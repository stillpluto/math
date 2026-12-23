"""调度复核脚本（自拟小例）：v1 基线（discovery=True）与候选同开对照。

用法（任选其一指定基线；不写任何绝对临时路径）:

  # 候选树内直接运行（无基线，仅候选断言）:
  python3 -B results/directions/schedule-dev/check-repro.py

  # 指定已还原的 v1 基线树（main + discovery-v1.patch）:
  python3 -B results/directions/schedule-dev/check-repro.py \
      --baseline /path/to/restored-v1-tree

  # 或由脚本在系统临时目录重建基线（patch 文件路径由调用方给出）:
  python3 -B results/directions/schedule-dev/check-repro.py \
      --rebuild-baseline /path/to/discovery-v1.patch [--keep-baseline]

对照口径：基线与候选均 discovery=True、qrep=False，不以关闭
整个 discovery 作对照。每个证书以
qcheck.verify(..., qrep=False) 对原题复验；断言失败退出码非零。
"""
import argparse
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

CASES = [
    # name, goal, given, domain, kwargs, kind
    ('chain', 'exists x. exists y. x*y=a*b and x-y=a-b and x*x=a*a',
     '', 'integer', {}, 'gain'),
    ('simultaneous',
     'exists x. exists y. exists z. exists w. '
     'y+z=a and z+w=b and y+z+w=a+b and y+z+w=x and 2*y+2*z=2*a',
     '', 'integer', {}, 'gain'),
    ('purebounds', 'exists x. exists y. y<=a and y>=x+b',
     '', 'integer', {}, 'gain'),
    ('inner-local', 'exists x. (exists y. y>a and y<b) and x=a',
     'a<b', 'real', {}, 'preserve'),
    ('inner-branch', 'exists x. (exists y. y>=0 and y*y=x*x) and x=t',
     '', 'real', {}, 'preserve'),
    ('review-unsat', 'exists x. exists y. x=0 and y=x and a+b>=0',
     'a>=0\nb>=0\na+b<0', 'real', {}, 'preserve'),
    ('noparam-unsat', 'exists x. exists y. x*y=6 and x-y=-1 and x*x=4',
     '0>=1', 'integer', {}, 'preserve'),
    ('counterexample', 'exists y. y*y=-1', '', 'real', {}, 'same'),
    ('hard-nonsolution', 'exists x. exists y. x*x+y*y=3',
     '', 'integer', {}, 'same'),
    ('qb2-accounting',
     'exists x. exists y. x*y=a*b and x-y=a-b and x*x=a*a',
     '', 'integer', {'quantifier_budget': 2, 'witness_budget': 12},
     'candidate-only'),
]


def run_child():
    tree = os.environ.get('SCHEDULE_DEV_TREE') or os.getcwd()
    sys.path.insert(0, tree)
    from descent import qcheck, qsearch
    for name, goal, given, domain, kw, _kind in CASES:
        r = qsearch.prove(goal, given, domain, 5.0, qrep=False,
                          discovery=True, **kw)
        if r['certificate'] is not None:
            assert qcheck.verify(goal, r['certificate'], given=given,
                                 domain=domain,
                                 qrep=False) is True, name
        s = r['stats']
        d = s.get('discovery', {})
        row = {'case': name, 'status': r['status'],
               'reason': s.get('reason'), 'nodes': s.get('nodes'),
               'candidates': s.get('candidates'),
               'project': d.get('project'),
               'local_used': d.get('local_used_in_final'),
               'branch_callbacks': d.get('branch_callbacks')}
        print('RESULT ' + json.dumps(row), flush=True)
    return 0


def run_tree(tree):
    env = dict(os.environ, SCHEDULE_DEV_TREE=str(tree))
    script = Path(__file__).resolve()
    proc = subprocess.run(
        [sys.executable, '-B', str(script), '--child'],
        cwd=str(tree), env=env, capture_output=True, text=True)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise SystemExit(f'child tree failed: {tree}')
    rows = {}
    for line in proc.stdout.splitlines():
        if line.startswith('RESULT '):
            row = json.loads(line[len('RESULT '):])
            rows[row['case']] = row
    return rows


def rebuild_baseline(candidate, patch_path):
    tmp = tempfile.mkdtemp(prefix='schedule-baseline-')
    base = Path(tmp) / 'baseline'
    base.mkdir()
    archive = subprocess.run(
        ['git', '-C', str(candidate), 'archive', 'HEAD'],
        capture_output=True, check=True).stdout
    with tarfile.open(fileobj=io.BytesIO(archive)) as tf:
        try:
            tf.extractall(base, filter='data')
        except TypeError:
            tf.extractall(base)
    with open(patch_path, 'rb') as fh:
        subprocess.run(['patch', '-p1', '-d', str(base)],
                       stdin=fh, check=True)
    print(f'rebuilt v1 baseline at {base}')
    return base, tmp


def check_candidate(rows):
    expect = {'chain': 'proved', 'simultaneous': 'proved',
              'purebounds': 'proved', 'inner-local': 'proved',
              'inner-branch': 'proved', 'review-unsat': 'proved',
              'noparam-unsat': 'proved', 'counterexample': 'disproved',
              'qb2-accounting': 'unknown'}
    for name, status in expect.items():
        assert rows[name]['status'] == status, (name, rows[name])
    assert rows['hard-nonsolution']['status'] != 'proved'
    assert (rows['hard-nonsolution'].get('project') or {})
    proj = rows['hard-nonsolution']['project']
    assert proj['rejected'] == 0, proj
    assert rows['review-unsat']['project']['rejected'] == 0
    assert rows['noparam-unsat']['project']['rejected'] == 0
    qb = rows['qb2-accounting']['project']
    assert (qb['started'], qb['nodes']) == (1, 1), qb


def check_against_baseline(base_rows, cand_rows):
    kinds = {name: kind for name, _g, _gv, _d, _kw, kind in CASES}
    for name, kind in kinds.items():
        b, c = base_rows[name], cand_rows[name]
        if kind == 'gain':
            assert b['status'] != 'proved', (name, b)
            assert c['status'] == 'proved', (name, c)
            assert c['candidates'] < b['candidates'], (name, b, c)
        elif kind == 'preserve':
            assert b['status'] == c['status'] == 'proved', (name, b, c)
            assert c['project'] is not None, name
            diff = c['nodes'] - b['nodes']
            assert diff == c['project']['nodes'], (name, b, c)
        elif kind == 'same':
            assert b['status'] == c['status'], (name, b, c)
        print(f"{name}: baseline={b['status']}/cand={b['candidates']} "
              f"candidate={c['status']}/cand={c['candidates']} "
              f"nodes {b['nodes']}->{c['nodes']}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--child', action='store_true')
    parser.add_argument('--candidate', default=None)
    parser.add_argument('--baseline', default=None)
    parser.add_argument('--rebuild-baseline', default=None,
                        help='discovery-v1.patch path for rebuilding')
    parser.add_argument('--keep-baseline', action='store_true')
    args = parser.parse_args()
    if args.child:
        return run_child()
    candidate = Path(args.candidate).resolve() if args.candidate \
        else Path(__file__).resolve().parents[3]
    cand_rows = run_tree(candidate)
    check_candidate(cand_rows)
    tmp_to_clean = None
    try:
        if args.rebuild_baseline:
            base, tmp_to_clean = rebuild_baseline(
                candidate, args.rebuild_baseline)
        elif args.baseline:
            base = Path(args.baseline).resolve()
        else:
            base = None
        if base is not None:
            base_rows = run_tree(base)
            check_against_baseline(base_rows, cand_rows)
    finally:
        if tmp_to_clean and not args.keep_baseline:
            shutil.rmtree(tmp_to_clean, ignore_errors=True)
    print(json.dumps({'ok': True, 'baseline': bool(base is not None)}))
    return 0


if __name__ == '__main__':
    sys.exit(main())
