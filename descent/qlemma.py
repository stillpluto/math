"""失败后尝试一条较小的中间命题。只负责搜索，不扩展核验规则。

候选可以还没有证明。小赋值只能淘汰候选，两次搜索必须分别给出
Γ,L ⊢ G 与 Γ ⊢ L 的证书。最终仍在原输入上检查整个 cut。
"""
import time
from fractions import Fraction
from itertools import chain, combinations, islice, product
from math import gcd
from string import ascii_letters

from . import qcheck, qpolyorder
from .qconflict import _flatten_and
from .qdirection import _equiv_key
from .qformula import (And, Atom, ForAll, Imp, all_vars, atom, children,
                       formula_from_json, formula_to_json, free_vars, poly_from_json, subst)
from .qlemma_gap import affine_points, backward, integral_squares
from .qlinear import solve
from .qnonneg import coefficients as univariate_coefficients
from .qshift_search import _int_nth_root, _mono_root
from .statement import add, mono, scale

_MAX_POOL = 32
_MAX_TRIALS = 6
_MAX_POINTS = 96


def _cost(f):
    """展开后每项的系数及各变量出现一次计一，连接词和量词各计一。"""
    if isinstance(f, Atom):
        return sum(1 + len(m) for m, _ in f.poly)
    return 1 + sum(_cost(s) for s in children(f))


def _degree(p):
    return max(map(len, p), default=0)


def _in_span(target, cols):
    terms = sorted(set(target).union(*cols))
    coeffs = solve([[col.get(m, Fraction(0)) for col in cols] for m in terms],
                   [target.get(m, Fraction(0)) for m in terms])
    return coeffs is not None


def _rewrite(p, target, equations):
    # 也排除在已知等式的线性张成空间中等价的改写。
    return (qcheck._ratio(p, target) is not None
            or bool(equations) and _in_span(target, [p, *equations]))


def _roots(p):
    """从异号项对抽取公共幂的底，提出较低次的比较。符号仍须另证。"""
    for (m, a), (n, b) in combinations(p.items(), 2):
        if a * b >= 0 or a.denominator != 1 or b.denominator != 1:
            continue
        for k in range(min(8, max(len(m), len(n))), 1, -1):
            u, v = _mono_root(m, k), _mono_root(n, k)
            if u is None or v is None:
                continue
            x, y = _int_nth_root(abs(int(a)), k), _int_nth_root(abs(int(b)), k)
            if x is not None and y is not None:
                diff = add(scale(mono(u), x), scale(mono(v), -y))
                yield diff if a > 0 else scale(diff, -1)


def _univariate(p, var):
    """目标的单项式对若都是同一底的幂，抽象该底并保留或约去系数。"""
    for (m, a), (n, b) in combinations(p.items(), 2):
        if not m or not n or a * b >= 0 or len(m) == len(n):
            continue
        k = gcd(len(m), len(n))
        i, j = len(m) // k, len(n) // k
        base = _mono_root(m, i)
        if not base or base != _mono_root(n, j) or max(i, j) > 8:
            continue
        for c, d in ((a, b), (a / abs(a), b / abs(b))):
            yield ForAll(var, atom({var*i: c, var*j: d}, '>='))


def _parts(p, variables):
    # 仅保留所选变量上的项，截取一到两个变量的子式。
    for size in (1, 2):
        for group in combinations(variables, size):
            if size == len(variables):
                continue
            part = {m: c for m, c in p.items() if set(m) <= set(group)}
            if any(c < 0 for c in part.values()) and any(c > 0 for c in part.values()):
                yield part


def generate(gamma, params, goal, domain, deadline=None, *, plans=None, analysis=None):
    """返回按优先级排列的 (来源, 公式)。不假设候选为真。"""
    if analysis is None:
        analysis = {}
    if deadline is None:
        deadline = float('inf')
    if (not isinstance(goal, Atom) or goal.op not in ('>=', '>')
            or not goal.p or len(goal.p) > 24 or len(params) > 8 or len(gamma) > 16):
        analysis['skip'] = 'shape_or_size'
        return []
    p = goal.p
    variables = tuple(free_vars(goal))
    facts = [f for g in gamma for f in (_flatten_and(g) or ())]
    equations = [g.p for g in facts if g.op == '=']
    if sum(map(len, equations)) > 64:
        analysis['skip'] = 'large_equations'
        return []
    seen = set()
    residuals = {}
    prior_sources = {}
    out = []

    def offer(source, f, plan=None):
        if _cost(f) >= _cost(goal):
            return
        body = f.body if isinstance(f, ForAll) else f
        parts = (body.left, body.right) if isinstance(body, And) else (body,)
        keys = []
        for part in parts:
            poly = part.p
            if (not free_vars(part) or _degree(poly) > _degree(p)
                    or _rewrite(poly, p, equations)):
                return
            if any(g.op in ('=', '>=', '>') and qcheck._fact_implies(g.p, g.op, part)
                   for g in facts):
                return
            keys.append(_equiv_key(poly, part.op))
        key = type(f), tuple(sorted(keys))
        if key not in seen:
            seen.add(key)
            # 若已知等式令所有移走的平方底恒为零，剩下的就是原目标。
            # 保留去重标记，防止同一改写通过变量投影重新进入。
            if plan and equations:
                squares = plan['evidence']['squares']
                if squares and all(_in_span(poly_from_json(s['poly']), equations)
                                   for s in squares):
                    return
            out.append((source, f))
            if plan is not None:
                residuals[key] = f
                if plans is not None:
                    plans[f] = plan
        elif key in residuals and source != 'residual':
            # 同一条界也能从旧来源得到，保留其原有试用优先级。
            prior_sources.setdefault(residuals[key], source)

    def expired():
        return time.monotonic() >= deadline

    for f, plan in islice(backward(gamma, goal, domain, deadline, analysis), 32):
        if expired():
            return []
        offer('residual', f, plan)

    if domain in ('integer', 'natural') and len(variables) > 1:
        avoid = set(params).union(*(all_vars(g) for g in gamma))
        v = next((c for c in ascii_letters if c not in avoid), None)
        if v is None:
            return []
        for f in islice(_univariate(p, v), 32):
            if expired():
                return []
            offer('generalize', f)
    for part in _parts(p, variables):
        if expired():
            return []
        offer('projection', atom(part, '>='))
    # 同一关系的若干幂界可以作为一个合取引理，不能只核验一侧。
    for relation in (goal, *gamma):
        if expired():
            return []
        if (not isinstance(relation, Atom) or relation.op not in ('=', '>', '>=')
                or len(relation.poly) > 24):
            continue
        for orient in ((1, -1) if relation.op == '=' else (1,)):
            bounds = []
            for poly in islice(_roots(scale(relation.p, orient)), 10):
                if expired():
                    return []
                f = atom(poly, '>=')
                if f not in bounds:
                    bounds.append(f)
                    offer('power', f)
            for a, b in combinations(bounds[:4], 2):
                if set(free_vars(a)) != set(free_vars(b)):
                    offer('joint', And(a, b))
    # 能直接交给既有一元非负搜索的缺口优先。其余新余项只在已有
    # 来源之后试用，不能仅凭假设后易于闭合就挤掉旧候选。
    priority = {'generalize': 0, 'joint': 1, 'projection': 2, 'power': 3, 'residual': 4}

    def order(item):
        source, f = item
        if (source == 'residual' and domain in ('integer', 'natural')
                and univariate_coefficients(f, params) is not None):
            return -1, _cost(f)
        return priority[prior_sources.get(f, source)], _cost(f)

    out.sort(key=order)
    return out[:_MAX_POOL]


def _points(domain, gamma, params, deadline):
    pool = {'positive': (1, 2, 3), 'natural': (0, 1, 2, 3),
            'integer': (0, 1, -1, 2, -2, 3, -3),
            'real': (0, 1, -1, Fraction(1, 2), Fraction(-1, 2), 2, -2)}[domain]
    vals = tuple(map(Fraction, pool))
    # 笛卡尔积只取前缀会把前几个参数都固定成零。先试对角线、坐标轴
    # 和前提里出现的轻量边界，再遍历小格点。无可行点不视为验证通过。
    extra = []
    for g in gamma:
        if isinstance(g, Atom) and len(g.poly) == 2 and '' in g.p:
            p = g.p
            v = next(m for m in p if m)
            x = -p[''] / p[v]
            if (len(v) == 1 and abs(x) <= 256
                    and (domain == 'real' or x.denominator == 1)
                    and (domain != 'natural' or x >= 0)
                    and (domain != 'positive' or x > 0)):
                extra.append(x)
    diagonal = ((x,) * len(params) for x in (*vals, *extra))
    axes = (tuple(x if i == j else vals[0] for j in range(len(params)))
            for x in vals[1:] for i in range(len(params)))
    grid = chain(diagonal, axes, product(vals, repeat=len(params)))
    points = []
    assigned = affine_points(islice(grid, _MAX_POINTS), gamma, params, domain, deadline)
    for xs in dict.fromkeys(assigned):
        if time.monotonic() >= deadline:
            break
        env = dict(zip(params, xs))
        if all(qcheck._truth(g, env) is True for g in gamma):
            points.append(env)
    return points, vals


def counterexample(f, points, vals):
    """只返回满足当前前提、且使候选为假的精确赋值。空样本不给结论。"""
    if isinstance(f, ForAll):
        if not points:
            return None
        # 生成的一元全称式没有自由变量，任取一个可行上下文即可。
        for value in vals:
            env = {**points[0], f.var: value}
            if qcheck._falsity(f, env) is True:
                return env
    else:
        for env in points:
            if qcheck._falsity(f, env) is True:
                return env
    return None


def _explicit_products(node, gamma, domain):
    """将 cut 内 X*1=Z 的连乘符号证据交给已有的分因子重放路径。

    原 product_order 的 Lean 重建可能无法一次推导三项乘积。这里只改变
    可由 poly_factor_order 独立复核的证书编码，不修改缓存中的原树。
    """
    if node.get('rule') != 'cut':
        return node
    fact = formula_from_json(node['formula'])
    # 自证引理也可能用多层 cut 引入连乘，须在加入该引理前处理其证据。
    proof = _explicit_products(node['proof'], gamma, domain)
    if (proof.get('rule') == 'product_order' and proof['y'] == {'': '1'}
            and not proof['product_terms']):
        ev = proof['z_sign']['evidence']
        if ev['kind'] == 'product':
            signs = [ev['left'], ev['right']]
            alt = dict(rule='poly_factor_order', goal_poly=proof['z'],
                       factors=[s['poly'] for s in signs], factor_signs=signs,
                       remainder_terms=[], remainder_poly={}, remainder_strict=False,
                       squares=[], offset='0')
            try:
                qpolyorder.verify(alt, gamma, domain, fact)
            except ValueError:
                pass  # 例如分数因子超出分因子规则，保留原始证据。
            else:
                proof = alt
    rest = _explicit_products(node['then'], gamma + (fact,), domain)
    if rest is node['then'] and proof is node['proof']:
        return node
    return dict(node, proof=proof, then=rest)


def search(prover, gamma, params, goal, stats, *, experience=None):
    """只处理剥去全称、蕴含前缀后的完整目标，不为局部进展记成功。"""
    prefix = []
    analysis = stats['analysis'] = dict(nodes_before=prover.nodes, bindings={})
    while isinstance(goal, (ForAll, Imp)):
        if isinstance(goal, ForAll):
            # 旧搜索已退出量词帧。将已用节点也保守计入，避免重新领到一份预算。
            prover.node_budget = min(prover.node_budget, prover.quantifier_budget)
        prover._tick()
        if isinstance(goal, ForAll):
            v = prover.fresh(gamma, params, goal, (goal.var,))
            if v is None:
                stats['reason'] = 'no_fresh_variable'
                return None
            analysis['bindings'][v] = goal.var
            prefix.append({'rule': 'forall_intro', 'eigen': v})
            params += (v,)
            goal = subst(goal.body, goal.var, mono(v))
        else:
            prefix.append({'rule': 'imp_intro'})
            gamma += (goal.left,)
            goal = goal.right

    analysis['shape'] = type(goal).__name__
    if not isinstance(goal, Atom) or goal.op not in ('>=', '>'):
        stats['reason'] = 'unsupported_shape'
        return None
    analysis['goal'] = formula_to_json(goal)
    analysis['atom_failed'] = prover._atom_cache.get((gamma, params, goal), False) is None
    if experience is not None:
        from .qtransfer import propose
        report = stats['experience'] = {}
        node = propose(prover, gamma, params, goal, experience, report)
        if node is not None:
            for intro in reversed(prefix):
                node = dict(intro, proof=node)
            stats['reason'] = 'experience'
            return node
    plans = {}
    pool = generate(gamma, params, goal, prover.domain, prover.deadline,
                    plans=plans, analysis=analysis)
    analysis['backward_candidates'] = sum(f in plans for _, f in pool)
    stats.update(generated=len(pool), records=[], goal_cost=_cost(goal))
    if not pool:
        stats['reason'] = 'no_candidates'
        return None
    points, vals = _points(prover.domain, gamma, params, prover.deadline)
    stats['feasible_samples'] = len(points)
    trials = 0
    for rank, (source, lemma) in enumerate(pool, 1):
        if trials >= _MAX_TRIALS:
            break
        prover._tick()
        record = dict(rank=rank, source=source, formula=formula_to_json(lemma),
                      cost=_cost(lemma))
        stats['records'].append(record)
        bad = counterexample(lemma, points, vals)
        if bad is not None:
            record.update(result='counterexample', env={v: str(x) for v, x in bad.items()})
            continue
        trials += 1
        record['result'] = 'goal_open'
        start = prover.nodes
        plan = plans.get(lemma)
        if plan is not None:
            record['decomposition'] = plan['evidence']
        tail = prover.lemma_step(gamma + (lemma,), params, goal, proving=False, plan=plan)
        record['trial_nodes'] = prover.nodes - start
        if tail is None:
            continue
        if tail['rule'] == 'forall_elim':
            record['result'] = 'direct_instance'
            continue
        # 同一证明若改用无信息的前提仍有效，不能归因为此引理。
        try:
            qcheck._Verifier(prover.domain, prover.descent_rules, qrep=False).verify_node(
                tail, gamma + (atom({}, '='),), params, goal)
        except ValueError:
            pass
        else:
            record['result'] = 'unused'
            continue
        record['result'] = 'lemma_open'
        start = prover.nodes
        proof = prover.lemma_step(gamma, params, lemma, proving=True, report=record)
        record['proof_nodes'] = prover.nodes - start
        if proof is None:
            continue
        node = dict(rule='cut', formula=record['formula'], proof=proof, then=tail)
        node = _explicit_products(node, gamma, prover.domain)
        if prover.domain != 'real':
            node = integral_squares(node)
        for intro in reversed(prefix):
            node = dict(intro, proof=node)
        record['result'] = 'assembled'
        stats['reason'] = 'assembled'
        return node
    if not trials:
        stats['reason'] = 'refuted_all'
    elif any('proof_nodes' in r for r in stats['records']):
        stats['reason'] = 'lemma_open'
    else:
        stats['reason'] = 'goal_open'
    return None
