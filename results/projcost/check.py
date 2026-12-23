"""projcost 窄预算复现实验（自拟矩阵 + 公开 dev 样本同额对照）。

用法: python3 -B results/projcost/check.py
在当前树上运行; 每份 proved/disproved 证书都以 qcheck.verify(qrep=False)
对原题独立重放, 任一失败或阈值断言不符退出码 1。
矩阵目标均为自拟小例 (与 tests/test_qproject.py 同源), 不读封存题库。
公开样本只读 benchmarks/dir_development.json (22 题, 默认预算)。
"""
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from descent import qcheck, qsearch  # noqa: E402

CHAIN = 'exists x. exists y. x*y=a*b and x-y=a-b and x*x=a*a'
STRUCT = 'exists x. (exists y. x*y=a*b and x-y=a-b) and x*x=a*a'
NOPARAM = 'exists x. exists y. x*y=6 and x-y=-1 and x*x=4'
UNSAT = ('exists x. exists y. x=0 and y=x and a+b>=0', 'a>=0\nb>=0\na+b<0', 'real')
LOCAL = ('exists x. (exists y. y>a and y<b) and x=a', 'a<b', 'real')
BOUNDS = 'exists x. exists y. y<=a and y>=x+b'

ARMS = {'on': dict(discovery=True),
        'omit': dict(discovery=True, discovery_omit='project'),
        'off': dict(discovery=False)}

failures = []


def run(goal, given, domain, arm, **kw):
    r = qsearch.prove(goal, given, domain, 5.0, qrep=False, **ARMS[arm], **kw)
    if r['certificate'] is not None and r['status'] in ('proved', 'disproved'):
        ok = qcheck.verify(goal, r['certificate'], given=given,
                           domain=domain, qrep=False)
        if ok is not True:
            failures.append(f'replay failed: {goal!r} arm={arm} kw={kw}')
    return r


def brief(r):
    p = r['stats']['discovery']['project']
    return (f"{r['status'][:4]}/{r['stats'].get('reason')}"
            f"/n{r['stats'].get('nodes')}/c{r['stats'].get('candidates')}"
            f"/proj(start{p['started']},rej{p['rejected']},"
            f"pass{p['passed']},noenv{p.get('skipped_no_env', '?')},"
            f"bud{p.get('skipped_budget', '?')},nodes{p['nodes']})")


def expect(cond, label):
    print(f"  [{'OK' if cond else 'FAIL'}] {label}")
    if not cond:
        failures.append(label)


def matrix():
    print('== narrow matrix (same budget, on/omit/off) ==')
    cases = [
        ('CHAIN node12', CHAIN, '', 'integer', dict(node_budget=12)),
        ('CHAIN node15', CHAIN, '', 'integer', dict(node_budget=15)),
        ('CHAIN node16', CHAIN, '', 'integer', dict(node_budget=16)),
        ('CHAIN qb10', CHAIN, '', 'integer', dict(quantifier_budget=10)),
        ('CHAIN qb16', CHAIN, '', 'integer', dict(quantifier_budget=16)),
        ('STRUCT node9', STRUCT, '', 'integer', dict(node_budget=9)),
        ('STRUCT node10', STRUCT, '', 'integer', dict(node_budget=10)),
        ('STRUCT qb8', STRUCT, '', 'integer', dict(quantifier_budget=8)),
        ('NOPARAM node10', NOPARAM, '', 'integer', dict(node_budget=10)),
        ('NOPARAM node11', NOPARAM, '', 'integer', dict(node_budget=11)),
        ('UNSAT node6', UNSAT[0], UNSAT[1], UNSAT[2], dict(node_budget=6)),
        ('UNSAT node7', UNSAT[0], UNSAT[1], UNSAT[2], dict(node_budget=7)),
        ('LOCAL node7', LOCAL[0], LOCAL[1], LOCAL[2], dict(node_budget=7)),
        ('LOCAL node8', LOCAL[0], LOCAL[1], LOCAL[2], dict(node_budget=8)),
        ('BOUNDS node27', BOUNDS, '', 'integer', dict(node_budget=27)),
        ('CHAIN a>=5 node40', CHAIN, 'a>=5', 'integer', dict(node_budget=40)),
    ]
    results = {}
    for label, goal, given, domain, kw in cases:
        row = {arm: run(goal, given, domain, arm, **kw) for arm in ARMS}
        results[label] = row
        print(f"{label:18} on[{brief(row['on'])}] "
              f"omit[{brief(row['omit'])}] off[{brief(row['off'])}]")
    return results


def assertions(res):
    print('== threshold assertions (post-fix expectations) ==')
    expect(res['UNSAT node7']['on']['status'] == 'proved',
           'UNSAT node7: on proved (no-env skip saves the wasted tick)')
    p = res['UNSAT node7']['on']['stats']['discovery']['project']
    expect(p['skipped_no_env'] == 1 and p['nodes'] == 0,
           'UNSAT node7: skipped_no_env=1, proj nodes=0')
    expect(res['UNSAT node6']['on']['status'] == 'unknown',
           'UNSAT node6: on unknown (no budget created)')
    expect(res['STRUCT node9']['on']['status'] == 'proved',
           'STRUCT node9: on proved via straight-est skip (skipped_budget)')
    p9 = res['STRUCT node9']['on']['stats']['discovery']['project']
    expect(p9['skipped_budget'] == 1 and p9['nodes'] == 0,
           'STRUCT node9: skipped_budget=1, proj nodes=0')
    expect(res['STRUCT node10']['on']['status'] == 'proved',
           'STRUCT node10: on proved')
    p10 = res['STRUCT node10']['on']['stats']['discovery']['project']
    expect((p10['started'], p10['rejected'], p10['passed'], p10['nodes'])
           == (1, 0, 1, 1),
           'STRUCT node10: check really runs and pays 1 when budget fits')
    expect(res['LOCAL node7']['on']['status'] == 'proved',
           'LOCAL node7: on proved via straight-est skip')
    expect(res['CHAIN node12']['on']['status'] == 'unknown'
           and res['CHAIN node12']['omit']['status'] == 'unknown',
           'CHAIN node12: both unknown (pure narrow exhaustion, not a loss)')
    expect(res['CHAIN node15']['on']['status'] == 'proved',
           'CHAIN node15: on proved (threshold improved 16 -> 15)')
    expect(res['CHAIN node16']['on']['status'] == 'proved',
           'CHAIN node16: on proved (pruning benefit retained)')
    expect(res['NOPARAM node10']['on']['status'] == 'proved',
           'NOPARAM node10: on proved via straight-est skip')
    expect(res['BOUNDS node27']['on']['status'] == 'proved',
           'BOUNDS node27: on proved (no regression at threshold)')


def public_sample():
    print('== public dev sample, default budget (22 problems) ==')
    items = json.loads((ROOT / 'benchmarks/dir_development.json').read_text())
    by_arm = {}
    counts = {}
    for arm in ARMS:
        rows = []
        for it in items:
            given = '\n'.join(it.get('given') or [])
            r = run(it['goal'], given, it['domain'], arm)
            rows.append((it['case_id'], r['status'], r['stats'].get('nodes')))
        by_arm[arm] = dict((cid, st) for cid, st, _ in rows)
        from collections import Counter
        counts[arm] = {'statuses': dict(Counter(st for _, st, _ in rows)),
                       'total_nodes': sum(n or 0 for _, _, n in rows),
                       'by_case': {cid: st for cid, st, _ in rows}}
        print(f"  {arm}: {counts[arm]['statuses']} "
              f"total_nodes={counts[arm]['total_nodes']}")
    flips = [cid for cid in by_arm['on']
             if by_arm['on'][cid] != by_arm['omit'][cid]]
    print(f"  on-vs-omit status flips: {flips}")
    expect(not flips, 'public sample: no on/omit status flips at default budget')
    return {'arms': counts, 'on_vs_omit_flips': flips}


def main():
    res = matrix()
    assertions(res)
    public = public_sample()
    matrix_data = {}
    for label, row in res.items():
        matrix_data[label] = {}
        for arm, r in row.items():
            p = r['stats']['discovery']['project']
            matrix_data[label][arm] = {
                'status': r['status'], 'reason': r['stats'].get('reason'),
                'nodes': r['stats'].get('nodes'),
                'candidates': r['stats'].get('candidates'),
                'project': {k: p.get(k) for k in
                            ('started', 'rejected', 'passed',
                             'skipped_shape', 'skipped_no_env',
                             'skipped_budget', 'nodes')}}
    out = {'matrix': matrix_data, 'public_dev': public,
           'failures': failures}
    (ROOT / 'results/projcost/summary.json').write_text(
        json.dumps(out, indent=1, ensure_ascii=False) + '\n')
    print('== summary ==')
    if failures:
        print(f'FAIL ({len(failures)}):')
        for f in failures:
            print(f'  - {f}')
        return 1
    print('OK: all replays passed and threshold assertions hold')
    return 0


if __name__ == '__main__':
    sys.exit(main())
