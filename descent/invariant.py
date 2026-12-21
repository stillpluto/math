"""不变量与适用条件发现（第四阶段最终实验的通用工具层）。

工具包括：整数可逆线性变换下的二次型搬运、变换枚举、
有界整数点上的聚合派生特征、以及在带标签数据上搜索
简单谓词条件（单谓词与双谓词合取）。本模块不预置任何
目标不变量、标准形式或适用条件，也不读取证明文件；
真值（M 值）只能由调用方通过 oracle 注入。
"""
from fractions import Fraction
from math import gcd


def transform_form(form, transport):
    """Q'(x,y)=Q(T(x,y))，T=((a,b),(c,d))。"""
    (a, b, c), (t11, t12, t21, t22) = form, transport
    return (a * t11 * t11 + b * t11 * t21 + c * t21 * t21,
            2 * a * t11 * t12 + b * (t11 * t22 + t12 * t21) + 2 * c * t21 * t22,
            a * t12 * t12 + b * t12 * t22 + c * t22 * t22)


def gen_transforms(bound=2):
    out = []
    for t11 in range(-bound, bound + 1):
        for t12 in range(-bound, bound + 1):
            for t21 in range(-bound, bound + 1):
                for t22 in range(-bound, bound + 1):
                    if abs(t11 * t22 - t12 * t21) == 1:
                        out.append((t11, t12, t21, t22))
    return out


def find_transform(form, predicate, bound=3):
    """在有界整数可逆变换中找使 predicate(Q') 成立的第一个变换。"""
    for transport in gen_transforms(bound):
        if predicate(transform_form(form, transport)):
            return transport
    return None


def q_value(form, x, y):
    a, b, c = form
    return a * x * x + b * x * y + c * y * y


def derived_features(form, box=3):
    """由系数直接计算的派生特征（不调用 oracle）。

    minval_box 是在有限盒子 [-box,box]^2 去掉原点后的最小值，
    是真最小值的上界近似，实验结论须按有界特征表述。
    """
    a, b, c = form
    disc = b * b - 4 * a * c
    values = [q_value(form, x, y)
              for x in range(-box, box + 1) for y in range(-box, box + 1)
              if (x, y) != (0, 0)]
    return {
        'A': a, 'B': b, 'C': c,
        'absdisc': abs(disc),
        'discmod4': disc % 4,
        'Bmod2': b % 2,
        'Amod2': a % 2,
        'minval_box': min(values),
        'maxval_box': max(values),
        'n_small_values': sum(1 for v in values if v <= 2),
    }


def _predicate_holds(predicate, features):
    feature, op, value = predicate
    actual = features[feature]
    if op == 'eq':
        return actual == value
    if op == 'le':
        return actual <= value
    return actual >= value


def condition_holds(condition, features):
    return all(_predicate_holds(p, features) for p in condition)


def _candidate_predicates(labeled):
    features = sorted(labeled[0]['features'])
    predicates = []
    for feature in features:
        values = sorted({item['features'][feature] for item in labeled})
        for value in values:
            predicates.append((feature, 'eq', value))
            predicates.append((feature, 'le', value))
            predicates.append((feature, 'ge', value))
    return predicates


def _evaluate_condition(condition, labeled):
    inside = [item for item in labeled if condition_holds(condition, item['features'])]
    positives = [item for item in labeled if item['label']]
    if not inside:
        return None
    correct = sum(1 for item in inside if item['label'])
    return {
        'condition': [list(p) for p in condition],
        'n_predicates': len(condition),
        'inside': len(inside),
        'precision': Fraction(correct, len(inside)),
        'coverage': Fraction(len(inside), len(labeled)),
        'recall': Fraction(correct, len(positives)) if positives else Fraction(0),
        'counterexamples': [
            {'form': item['form'], 'features': {k: str(v) for k, v in item['features'].items()}}
            for item in inside if not item['label']][:5],
    }


def search_conditions(labeled, max_predicates=2):
    """搜索精度为 1（在当前标签数据上）且覆盖率最大的简单条件。

    先单谓词，再双谓词合取（不同特征）；结果按覆盖率降序、
    谓词数与描述长度升序排列。无精度 1 的条件时返回最优近似并标注。
    """
    if not labeled:
        return []
    predicates = _candidate_predicates(labeled)
    # 去掉恒真谓词（全体满足）以控制搜索量
    predicates = [p for p in predicates
                  if any(not _predicate_holds(p, item['features']) for item in labeled)]
    results = []
    for predicate in predicates:
        scored = _evaluate_condition([predicate], labeled)
        if scored is not None:
            results.append(scored)
    exact = [r for r in results if r['precision'] == 1]
    exact.sort(key=lambda r: (-r['coverage'], r['n_predicates']))
    if exact:
        best = exact[:5]
    else:
        results.sort(key=lambda r: (-r['precision'], -r['coverage']))
        best = results[:5]
    if max_predicates >= 2:
        pair_results = []
        # 启发式剪枝：只组合单独精度不低于 1/2 的谓词（可能漏检异或型条件）
        scored_singles = []
        for predicate in predicates:
            scored = _evaluate_condition([predicate], labeled)
            if scored is not None and scored['precision'] >= Fraction(1, 2):
                scored_singles.append(predicate)
        singles = scored_singles[:80]
        for i, p1 in enumerate(singles):
            for p2 in singles[i + 1:]:
                if p1[0] == p2[0]:
                    continue
                scored = _evaluate_condition([p1, p2], labeled)
                if scored is not None and scored['precision'] == 1:
                    pair_results.append(scored)
        pair_results.sort(key=lambda r: (-r['coverage'], r['n_predicates']))
        # 合并：精度 1 者按覆盖率统一排序，双谓词只在覆盖率更高时优先
        merged = sorted(best + pair_results[:5],
                        key=lambda r: (-r['coverage'], r['n_predicates']))
        # 若单谓词已有精度1且覆盖不低于所有双谓词，优先它（描述更短）
        best = merged[:5]
    return best


def transform_invariance_report(form, oracle, transforms):
    """对一个二次型在若干变换下查询 oracle，比较 M 与判别式是否不变。"""
    base_m = oracle(form)
    rows = []
    for transport in transforms:
        moved = transform_form(form, transport)
        rows.append({
            'transport': list(transport),
            'moved_form': list(moved),
            'M_invariant': oracle(moved) == base_m,
            'disc_invariant': (moved[1] ** 2 - 4 * moved[0] * moved[2]
                               == form[1] ** 2 - 4 * form[0] * form[2]),
        })
    return rows
