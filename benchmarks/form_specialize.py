"""预设表示法的实例化实验（显式开启 qrep，开发题，不计入默认成绩）。

每题经 qsearch.prove 全入口运行，记录实际状态、证明路线、qspec
诊断与独立核验结果。状态如实记录：主搜索先行证明、qspec 补救证明、
UNKNOWN（含 P 前缀/负半轴取负的诚实失败）均按实际发生记录，不预设。
用法：python3 -m benchmarks.form_specialize [--out results/four/specialize-summary.json]
"""
import argparse
import json
import time

from descent import qcheck, qsearch

CASES = [
    # (编号, 目标, 域, 说明)
    ('nat-1111-deg2', 'forall n exists a b c d. a^2+b^2+c^2+d^2=n^2+n+1',
     'natural', '次数2正半轴 S=0'),
    ('nat-1111-deg2-shift', 'forall n exists a b c d. a^2+b^2+c^2+d^2=n^2-4*n+5',
     'natural', '前缀取正后 S=2 展开尾部'),
    ('int-1111-deg2', 'forall n exists a b c d. a^2+b^2+c^2+d^2=n^2-4*n+5',
     'integer', '正负两半轴'),
    ('int-1111-deg4', 'forall n exists a b c d. a^2+b^2+c^2+d^2=n^4-2*n^2+2',
     'integer', '次数4双半轴'),
    ('nat-11111-deg2', 'forall n exists a b c d e. a^2+b^2+c^2+d^2+e^2=n^2+n',
     'natural', '五维基引理经嵌入路线'),
    ('nat-21111-deg2', 'forall n exists a b c d e. 2*a^2+b^2+c^2+d^2+e^2=n^2+n',
     'natural', '不同权重基引理经嵌入路线'),
    ('nat-1111-deg3', 'forall n exists a b c d. a^2+b^2+c^2+d^2=2*n^3-n^2+3*n+1',
     'natural', '次数3'),
    ('nat-prefix-neg', 'forall n exists a b c d. a^2+b^2+c^2+d^2=n^2-4*n+3',
     'natural', 'P(2)=-1 前缀负值诚实失败'),
    ('int-neg-half', 'forall n exists a b c d. a^2+b^2+c^2+d^2=n^3+n',
     'integer', '负半轴 P(-m) 取负诚实失败'),
    ('int-identity', 'forall n exists a b c d. a^2+b^2+c^2+d^2=n',
     'integer', '恒等 P 在整数域负半轴失败'),
    ('pos-rejected', 'forall n exists a b c d. a^2+b^2+c^2+d^2=n^2+n+1',
     'positive', 'positive 见证域 qspec 不适用'),
]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', default=None)
    args = parser.parse_args()
    rows = []
    for cid, goal, domain, note in CASES:
        start = time.monotonic()
        result = qsearch.prove(goal, domain=domain, time_budget=20.0,
                               recurrence=False, invariants=False, qrep=True)
        elapsed = time.monotonic() - start
        tree = None
        verified = None
        if result['certificate'] is not None:
            tree = result['certificate']['proof'].get('tree', {}).get('rule')
            try:
                verified = qcheck.verify(goal, result['certificate'],
                                         domain=domain) is True
            except ValueError:
                verified = False
        row = {'id': cid, 'goal': goal, 'domain': domain, 'note': note,
               'status': result['status'], 'tree_rule': tree,
               'verified': verified, 'elapsed_s': round(elapsed, 3),
               'qspec': result['stats']['qspec']}
        rows.append(row)
        print(json.dumps(row, ensure_ascii=False))
    summary = {'experimental_qrep': True, 'cases': rows,
               'proved': sum(r['status'] == 'proved' for r in rows),
               'qspec_proved': sum(r['tree_rule'] == 'qspec_goal'
                                   for r in rows)}
    print(json.dumps({'summary': {k: summary[k]
                                  for k in ('proved', 'qspec_proved')}},
                     ensure_ascii=False))
    if args.out:
        with open(args.out, 'w', encoding='utf-8') as fh:
            json.dump(summary, fh, ensure_ascii=False, indent=1)
            fh.write('\n')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
