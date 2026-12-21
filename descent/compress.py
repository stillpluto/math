"""把分类证书里逐字相同的子证明只存一份，其余分支改为引用编号。

两个子证明只在子问题前提的顺序也一致时才合并：步骤里的 refs
是子问题前提的序号，前提顺序不同则同一编号指的事实不同，不能合并。
"""
import copy
import json

from . import cases


def _signatures(problem, order, branch):
    facts, p = cases.transform(problem, order, branch['definitions'])
    sigs = []
    for _factor, q in cases.coefficients(p, branch['pivot']):
        sub = cases.subproblem(facts, q)
        goal = sub.goal.fact
        sigs.append((
            (goal.op, goal.modulus, tuple(sorted(goal.p.items()))),
            tuple((s.fact.op, s.fact.modulus, tuple(sorted(s.fact.p.items())))
                  for s in sub.given),
        ))
    return sigs


def compress_certificate(certificate, problem=None):
    """返回压缩副本；没有可合并的重复子证明时原样返回（深拷贝）。"""
    result = copy.deepcopy(certificate)
    if problem is None or 'cases' not in result or 'shared' in result['cases']:
        return result
    branches = result['cases'].get('branches', {})
    occurrences = []  # (order, 序号, 键, 步骤)
    counts = {}
    for order, branch in branches.items():
        if 'proofs' not in branch:
            continue
        try:
            sigs = _signatures(problem, order, branch)
        except Exception:
            continue
        for i, steps in enumerate(branch['proofs']):
            if not isinstance(steps, list) or i >= len(sigs):
                continue
            key = (json.dumps(steps, sort_keys=True, ensure_ascii=False), sigs[i])
            occurrences.append((order, i, key, steps))
            counts[key] = counts.get(key, 0) + 1
    shared, ids = [], {}
    for _order, _i, key, steps in occurrences:
        if counts[key] >= 2 and key not in ids:
            ids[key] = len(shared)
            shared.append(copy.deepcopy(steps))
    if not shared:
        return result
    for order, i, key, _steps in occurrences:
        if key in ids:
            branches[order]['proofs'][i] = {'share': ids[key]}
    result['cases']['shared'] = shared
    return result


def expand_certificate(certificate):
    """把共享引用展开回旧格式；引用坏了抛 ValueError。"""
    result = copy.deepcopy(certificate)
    proof = result.get('cases')
    if not isinstance(proof, dict) or 'shared' not in proof:
        return result
    shared = proof['shared']
    if not isinstance(shared, list):
        raise ValueError('共享子证明无效')
    for branch in proof.get('branches', {}).values():
        for i, item in enumerate(branch.get('proofs', [])):
            if isinstance(item, dict):
                ref = item.get('share')
                if set(item) != {'share'} or type(ref) is not int or not 0 <= ref < len(shared):
                    raise ValueError('共享子证明引用无效')
                branch['proofs'][i] = copy.deepcopy(shared[ref])
    del proof['shared']
    return result
