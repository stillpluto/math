"""第十一阶段补充第 3 项：费马 n=3 分支诊断。

独立重放第十一阶段自主生成的费马树（results/phase11-flt3-tree.json）
中未展开的分支：逐分支以其原上下文与目标为输入，分别给予相等预算
运行三种叶子求解器（F/C/bidir）与规划器递归（通用策略，无任何
针对具体分支的数学提示）。按结果分类：
- closed_leaf: 某叶子模式独立闭合；
- closed_planner: 仅规划器递归闭合；
- timeout_only: 全部尝试均在预算内超时（未饱和，可能只是时间不足）；
- saturated_missing: 至少一种叶子在预算内饱和收敛仍未证出
  （当前规则下缺推理规则，或需更深/不同分类）。
原始逐尝试状态全部记录在输出 JSON 中。
"""
import argparse
import json
import time

from descent.bidir import prove_bidir
from descent.ntkernel import prove_fact
from descent.proofplan import prove_tree, verify_tree

TREE_IN = 'results/phase11-flt3-tree.json'
OUT = 'results/phase11-flt3-branch-diagnostics.json'


def classify_attempt(status, stats, budget):
    if status == 'proved':
        return 'proved'
    elapsed = float(stats.get('elapsed_s', 0) or 0)
    if stats.get('timed_out') or elapsed >= 0.95 * budget:
        return 'timeout'
    return 'saturated'


def branch_label(node):
    fact = node.get('assumption') or {}
    if fact.get('kind') == 'valuation_mod':
        return (f"v{fact.get('prime')}({fact.get('expr')}) "
                f"≡ {fact.get('residue')} (mod {fact.get('modulus')})")
    return f"node {node['id']} ({fact.get('kind')})"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--leaf-budget', type=float, default=25.0)
    parser.add_argument('--planner-budget', type=float, default=40.0)
    parser.add_argument('--tree', default=TREE_IN)
    parser.add_argument('--out', default=OUT)
    args = parser.parse_args()
    tree = json.load(open(args.tree, encoding='utf-8'))
    branches = [n for n in tree['nodes']
                if n['kind'] == 'branch' and not n.get('children')]
    print(f'branches to replay: {[b["id"] for b in branches]}', flush=True)
    results = []
    for node in branches:
        context = node['context']
        goal = node['goal']
        domains = node['domains']
        entry = {'node_id': node['id'], 'label': branch_label(node),
                 'assumption': node.get('assumption'),
                 'context_kinds': [f['kind'] for f in context],
                 'attempts': {}}
        for mode in ('F', 'C'):
            started = time.monotonic()
            result = prove_fact(goal, context, domains,
                                time_budget=args.leaf_budget, mode=mode)
            elapsed = time.monotonic() - started
            stats = result.get('stats', {})
            entry['attempts'][f'leaf_{mode}'] = {
                'result': classify_attempt(result['status'], stats,
                                           args.leaf_budget),
                'status': result['status'],
                'elapsed_s': round(elapsed, 2),
                'timed_out': bool(stats.get('timed_out')),
                'facts': stats.get('facts'), 'rounds': stats.get('rounds')}
            print(f"node {node['id']} leaf_{mode}: "
                  f"{entry['attempts'][f'leaf_{mode}']}", flush=True)
        started = time.monotonic()
        result = prove_bidir(goal, context, domains,
                             time_budget=args.leaf_budget, mode='D')
        elapsed = time.monotonic() - started
        stats = result.get('stats', {})
        entry['attempts']['leaf_bidir'] = {
            'result': classify_attempt(result['status'], stats, args.leaf_budget),
            'status': result['status'], 'elapsed_s': round(elapsed, 2),
            'timed_out': bool(stats.get('timed_out')),
            'facts': stats.get('facts'), 'nodes': stats.get('nodes')}
        print(f"node {node['id']} leaf_bidir: "
              f"{entry['attempts']['leaf_bidir']}", flush=True)
        started = time.monotonic()
        ptree = prove_tree(context, goal, domains,
                           time_budget=args.planner_budget, leaf_mode='C')
        elapsed = time.monotonic() - started
        ok, fully, errors = verify_tree(ptree)
        pstats = ptree.get('search_stats', {})
        entry['attempts']['planner'] = {
            'result': 'proved' if fully else (
                'timeout' if elapsed >= 0.95 * args.planner_budget
                or pstats.get('leaf_timeouts', 0) > 0 else 'saturated'),
            'status': ptree['status'], 'fully_proved': bool(fully),
            'verified_structure': ok, 'elapsed_s': round(elapsed, 2),
            'nodes': len(ptree['nodes']), 'search_stats': pstats}
        print(f"node {node['id']} planner: status={ptree['status']} "
              f"fully={fully} {round(elapsed,1)}s", flush=True)
        leaf_results = [entry['attempts'][k]['result']
                        for k in ('leaf_F', 'leaf_C', 'leaf_bidir')]
        if 'proved' in leaf_results:
            entry['classification'] = 'closed_leaf'
        elif entry['attempts']['planner']['result'] == 'proved':
            entry['classification'] = 'closed_planner_only'
        elif 'saturated' in leaf_results:
            entry['classification'] = 'saturated_missing'
        else:
            entry['classification'] = 'timeout_only'
        results.append(entry)
        with open(args.out, 'w', encoding='utf-8') as fh:
            json.dump({'leaf_budget_s': args.leaf_budget,
                       'planner_budget_s': args.planner_budget,
                       'source_tree': args.tree, 'branches': results}, fh,
                      ensure_ascii=False, indent=1, default=str)
        print(f"node {node['id']} CLASSIFICATION: "
              f"{entry['classification']}", flush=True)
    print('DONE', [(r['node_id'], r['classification']) for r in results],
          flush=True)


if __name__ == '__main__':
    main()
