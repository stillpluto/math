"""第十一阶段补充第 1 项：叶子求解器消融。

proofplan 分别以 F（纯前向）、C（增量过滤）、bidir（双向搜索）为
叶子引擎，在完全相同的 20 道分类题（tests/ntdata4.py）与相同总预算
（每题每模式 20 秒）下比较。不预设任何模式最优；结果同时记录
全闭合数、部分树数、耗时、叶子超时率、探测花费与最大预算超支。
"""
import argparse
import json
import time

from descent.proofplan import prove_tree, verify_tree
from tests.ntdata4 import CASES4

MODES = ('F', 'C', 'bidir')
OUT = 'results/phase11-ablation.json'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--budget', type=float, default=20.0)
    parser.add_argument('--out', default=OUT)
    args = parser.parse_args()
    rows = []
    summary = {}
    for mode in MODES:
        mode_rows = []
        total_elapsed = 0.0
        leaf_calls = 0
        leaf_timeouts = 0
        probe_spent = 0.0
        max_overrun = 0.0
        fully_count = 0
        for case in CASES4:
            started = time.monotonic()
            tree = prove_tree(case['givens'], case['target'], case['domains'],
                              time_budget=args.budget, leaf_mode=mode)
            elapsed = time.monotonic() - started
            ok, fully, errors = verify_tree(tree)
            stats = tree.get('search_stats', {})
            row = {'name': case['name'], 'expect': case['expect'], 'mode': mode,
                   'status': tree['status'], 'fully_proved': bool(fully),
                   'verified_structure': ok, 'verify_errors': errors[:3],
                   'elapsed_s': round(elapsed, 2), 'nodes': len(tree['nodes']),
                   'search_stats': stats}
            mode_rows.append(row)
            rows.append(row)
            total_elapsed += elapsed
            fully_count += bool(fully)
            leaf_calls += stats.get('leaf_calls', 0)
            leaf_timeouts += stats.get('leaf_timeouts', 0)
            probe_spent += stats.get('probe_spent_s', 0.0)
            max_overrun = max(max_overrun, stats.get('max_leaf_overrun_s', 0.0))
            print(f"{mode:6s} {case['name']:26s} expect={case['expect']:7s} "
                  f"status={tree['status']:7s} fully={fully} "
                  f"{round(elapsed, 1)}s nodes={len(tree['nodes'])}", flush=True)
            with open(args.out, 'w', encoding='utf-8') as fh:
                json.dump({'budget_s': args.budget, 'modes': MODES,
                           'rows': rows, 'summary': summary}, fh,
                          ensure_ascii=False, indent=1, default=str)
        summary[mode] = {
            'fully_proved': fully_count,
            'partial': len(CASES4) - fully_count,
            'total_elapsed_s': round(total_elapsed, 1),
            'leaf_calls': leaf_calls,
            'leaf_timeouts': leaf_timeouts,
            'leaf_timeout_ratio': round(leaf_timeouts / leaf_calls, 4) if leaf_calls else 0.0,
            'probe_spent_s': round(probe_spent, 2),
            'max_leaf_overrun_s': round(max_overrun, 3),
        }
        print(f"== mode {mode}: {summary[mode]}", flush=True)
    with open(args.out, 'w', encoding='utf-8') as fh:
        json.dump({'budget_s': args.budget, 'modes': MODES,
                   'rows': rows, 'summary': summary}, fh,
                  ensure_ascii=False, indent=1, default=str)
    print('SUMMARY', json.dumps(summary, ensure_ascii=False), flush=True)


if __name__ == '__main__':
    main()
