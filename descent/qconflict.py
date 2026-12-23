"""联合条件矛盾搜索（搜索侧提议器，不拥有证明权限）。

算法代码与已复核原型逐项一致（同一 env 池顺序、工具池序列、容量
与异常口径），仅多出 meta 的 cut_formulas/gamma_len 两项终局归因
字段与本说明。集成口径：仅由 qsearch.prove 在普通证明、旧反例与
既有回退全部失败、仍有时间且非显式小预算时调用（discovery 门控与
discovery_omit 消融在调用方判定）；本模块只按 joint/squares
参数搜索，不自带入口开关或独立总预算（截止由调用方传入）。

把已地面化的存在量词实例展开后，合取体中的每条原子前提化成一列：
等式双向（正负两列）、弱/严序系数非负，另有域事实、非负常数项，
必要时再加输入支撑的平方项。用 :func:`lemma_cone.solve_cone` 精确求
零多项式组合，并给严格来源（严序原子、正域事实与正常数项）加一个
独立标记行、总严格权重规范为 1，从而得到真正的矛盾（如 0>0）。
标记行只是选解手段，绝不写入证据。只对锥解中非零且真正使用的
合取项编译 cut；每个节点与整棵树都复验，最终结论仍须由原题
qcheck.verify(qrep=False) 独立重放。找不到组合只是搜索失败。

对照公平性（joint=True 与 False）：同一已地面化实例、同一参数候选
顺序与合法 env、同一无条件工具来源。域事实按全部特征变量全局共用；
平方阶段用同一有序无条件工具子池序列（逐叶局部池在前、全局池在后，
去重保序），两臂子池顺序与内容逐项一致，仅子集列不同（联合取全部
合取项列，单条件每次只取一条叶列）。单条件臂不得把其它合取项作
前提、等式、乘子假设或 cut 切入；域事实与平方是与合取项真值无关的
独立可核验事实，故可共用同一组。线性阶段每子集只解一次（池差异仅
在平方列），同 gens 的重复尝试直接跳过。两臂共用同一总量上限，
不声称计算量相同。
"""
from __future__ import annotations

import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from string import ascii_letters

from . import qcheck
from .lemma_cone import solve_cone
from .qformula import (And, Atom, Exists, FalseF, ForAll, Imp, Not, all_vars,
                       bound_vars, formula_to_json, free_vars,
                       is_quantifier_free, poly_to_json, poly_vars, subst)
from .statement import DOMAINS, TooLarge, add, mono, power, scale

__all__ = ["search_counterexample_tree"]

_MARKER = "\x00strict"  # 独立标记单项式，仅选解用，永不进证据
_MAX_PARAMS = 3
_MAX_EXISTS = 6
_MAX_LEAVES = 8
_MAX_TERMS = 64
_MAX_MONO_LEN = 12
_MAX_COEFF_BITS = 512
_MAX_COMBOS_SEEN = 1024
_MAX_TREE_ATTEMPTS = 48
_MAX_PIVOTS_TOTAL = 512
_MAX_PIVOTS_PER_CALL = 128
_MAX_GENERATORS = 64
_MAX_MONOMIALS = 160
_MAX_SQUARE_BASES = 20


def _flatten_and(f):
    """And 树展平为叶子列表；出现非 Atom 叶子时返回 None。"""
    if isinstance(f, Atom):
        return [f]
    if isinstance(f, And):
        left = _flatten_and(f.left)
        right = _flatten_and(f.right)
        if left is not None and right is not None:
            return left + right
    return None


def _component_proof(formula, target, base):
    """在当前 gamma 中由 base 证明 formula 时取出 target 分量的证明。"""
    if formula == target:
        return base
    if isinstance(formula, And):
        left_leaves = _flatten_and(formula.left)
        if left_leaves is not None and target in left_leaves:
            return _component_proof(
                formula.left, target,
                {'rule': 'and_elim_left', 'formula': formula_to_json(formula),
                 'proof': base})
        right_leaves = _flatten_and(formula.right)
        if right_leaves is not None and target in right_leaves:
            return _component_proof(
                formula.right, target,
                {'rule': 'and_elim_right', 'formula': formula_to_json(formula),
                 'proof': base})
    return None


def _verify_ok(node, gamma, params, goal, domain, descent_rules):
    """用原核验器（禁用 qrep 路线）自检单个节点；拒绝只丢弃候选。"""
    try:
        result = qcheck._Verifier(domain, descent_rules, qrep=False).verify_node(
            node, gamma, params, goal)
    except TooLarge:
        raise
    except ValueError:
        return False
    return result is not False


def _note_limit(stats, reason):
    """记录资源受限：limit_reasons 留全部真值，reason 留最新限制。"""
    limits = stats.setdefault('limit_reasons', [])
    if reason not in limits:
        limits.append(reason)
    stats['reason'] = reason


def _domain_poly(kind, var, domain):
    if kind == 'domain':
        return mono(var)
    return add(mono(var), {'': Fraction(1)}, -1)


def _domain_specs(params, domain):
    specs = []
    if domain == 'natural':
        for v in params:
            specs.append(('domain', v, mono(v), False, Fraction(1), None))
    elif domain == 'positive':
        for v in params:
            specs.append(('domain', v, mono(v), True, Fraction(1), None))
            specs.append(('domain1', v, _domain_poly('domain1', v, domain),
                          False, Fraction(1), None))
    return specs


def _square_bases(leaves, eigens):
    """输入支撑的平方底：特征变量单项式、叶子偶单项式之根、支撑内的
    变量和/差、特征变量加减一、叶子短单项式。四大小上限、确定性序。"""
    bases, seen = [], set()

    def push(p):
        p = {k: Fraction(v) for k, v in p.items() if v}
        if not p or len(bases) >= _MAX_SQUARE_BASES:
            return
        if any(len(k) > 8 for k in p):
            return
        if not set(poly_vars(p)) <= set(eigens):
            return
        key = tuple(sorted(p.items()))
        if key not in seen:
            seen.add(key)
            bases.append(p)

    support = set()
    for leaf in leaves:
        support |= set(leaf.p)
    leaf_varsets = [set(poly_vars(leaf.p)) for leaf in leaves]
    # 单项式底只取叶子实际涉及的特征变量（调用方相关作用域现已限定，
    # 函数内层再守一次，防无关变量挤占上限名额）。
    for e in eigens:
        if any(e in vs for vs in leaf_varsets):
            push(mono(e))
    for m in sorted(support):
        if m and all(n % 2 == 0 for n in Counter(m).values()):
            root = ''.join(ch * (n // 2) for ch, n in sorted(Counter(m).items()))
            if root:
                push({root: Fraction(1)})

    def _share(a, b):
        return any(a in vs and b in vs for vs in leaf_varsets)

    for a, b in combinations(eigens, 2):
        if ''.join(sorted(a + b)) in support or _share(a, b):
            push({a: Fraction(1), b: Fraction(-1)})
            push({a: Fraction(1), b: Fraction(1)})
    for e in eigens:
        if any(e in vs for vs in leaf_varsets):
            push(add(mono(e), {'': Fraction(1)}, -1))
            push(add(mono(e), {'': Fraction(1)}))
    for m in sorted(support):
        if m and len(m) <= 3:
            push({m: Fraction(1)})
    return bases


def _relevant(scope_leaves, eigens):
    """作用域叶实际涉及的特征变量（按 eigens 原序）。"""
    return tuple(e for e in eigens
                 if any(e in poly_vars(leaf.p) for leaf in scope_leaves))


def _tool_pools(leaves, eigens, squares_enabled):
    """两臂共用的有序无条件平方工具子池序列。

    逐叶局部池按叶序在前、全局池最后，去重保序；每池只记其平方底
    的来源作用域（square_scope）。域事实不归池、由调用方按全部
    eigens 全局共用，故线性阶段与池无关、每子集只解一次。
    squares 关闭时只有空的 linear 池。两臂调用同一函数、同序返回。
    """
    if not squares_enabled:
        return [{'label': 'linear', 'eigens': tuple(eigens), 'bases': []}]
    pools, seen = [], set()

    def _add(label, scope_eigens, bases):
        key = tuple(tuple(sorted(b.items())) for b in bases)
        if key in seen:
            return
        seen.add(key)
        pools.append({'label': label, 'eigens': tuple(scope_eigens),
                      'bases': list(bases)})

    for idx, leaf in enumerate(leaves):
        rel = _relevant([leaf], eigens)
        _add('local:%d' % idx, rel, _square_bases([leaf], rel))
    _add('global', tuple(eigens), _square_bases(leaves, tuple(eigens)))
    return pools


def _pool_summaries(tool_pools):
    """工具子池的可序列化摘要（顺序、来源作用域、平方底原样）。"""
    return [{'label': p['label'],
             'square_scope_eigens': list(p['eigens']),
             'square_bases': [poly_to_json(b) for b in p['bases']]}
            for p in tool_pools]


def _specs_for(subset, leaves, eigens, domain, square_bases):
    """列规格：(kind, key, poly, strict, sign, base)。等式给正负两列。"""
    specs = []
    for idx in subset:
        leaf = leaves[idx]
        if leaf.op == '=':
            specs.append(('leaf', idx, leaf.p, False, Fraction(1), None))
            specs.append(('leaf', idx, scale(leaf.p, -1), False,
                          Fraction(-1), None))
        elif leaf.op == '>=':
            specs.append(('leaf', idx, leaf.p, False, Fraction(1), None))
        elif leaf.op == '>':
            specs.append(('leaf', idx, leaf.p, True, Fraction(1), None))
    specs.extend(_domain_specs(eigens, domain))
    # 非负常数项：既是正常数列（严格来源），也是证据 offset。
    specs.append(('offset', None, {'': Fraction(1)}, True, Fraction(1), None))
    for base in square_bases:
        specs.append(('square', None, power(base, 2), False, Fraction(1), base))
    return specs


def _tree_for_instance(inst, env, domain, deadline, joint, squares_enabled,
                       descent_rules, stats):
    """为已地面化实例构造带联合矛盾末端的反证树；成功返回 (tree, meta)。"""
    # 真实抵达的 env（调用方已计 env_attempts）：精简键 {名: 值串} 留痕，
    # 两臂在同一问题上的共同抵达集合可由 envs_reached 直接求交比对。
    stats.setdefault('envs_reached', []).append(
        {k: str(env[k]) for k in sorted(env)})
    stats.setdefault('generator_counts', [])
    stats.setdefault('duplicate_attempts_skipped', 0)
    stats.setdefault('tool_pool_sequences', [])
    layers, cur = [], inst
    while isinstance(cur, Exists):
        layers.append(cur)
        cur = cur.body
    if not layers or len(layers) > _MAX_EXISTS:
        return None
    leaves0 = _flatten_and(cur)
    if leaves0 is None:
        return None
    avoid = set(all_vars(inst)) | set(env)
    eigens = []
    for ch in ascii_letters:
        if ch not in avoid and ch not in eigens:
            eigens.append(ch)
            if len(eigens) == len(layers):
                break
    if len(eigens) < len(layers):
        return None
    gamma, formulas, cur = [inst], [], inst
    for e in eigens:
        formulas.append(cur)
        cur = subst(cur.body, cur.var, mono(e))
        gamma.append(cur)
    gamma_final = tuple(gamma)
    params = tuple(eigens)
    body_e = cur
    leaves_e = _flatten_and(body_e)
    if leaves_e is None or len(leaves_e) != len(leaves0):
        return None
    base_idx = len(gamma_final) - 1
    if joint:
        subsets = [list(range(len(leaves_e)))]
    else:
        subsets = [[i] for i in range(len(leaves_e))]

    # 两臂共用同一有序无条件工具子池序列（逐叶局部在前、全局在后，
    # 见 _tool_pools）：局部池在前保证无关合取项的变量对/支撑单项式
    # 不会挤掉本叶的简单平方基（容量上限内仍先试局部）；域事实按全部
    # 特征变量全局共用（与合取项真值无关）、不随池变化，故线性阶段每
    # 子集只解一次。尝试计划 = 线性（每子集一次）+ 平方（池序外层、
    # 子集内层）；两臂只差子集列（joint 全列 / single 逐条单列）。
    # 空平方池只在开启平方时出现则跳过（与线性 gens 相同、纯重复）。
    tool_pools = _tool_pools(leaves_e, tuple(eigens), squares_enabled)
    stats.setdefault('tool_pool_sequences', []).append(
        _pool_summaries(tool_pools))
    attempt_plan = [(subset, [], 'linear', -1) for subset in subsets]
    if squares_enabled:
        for pool_index, pool in enumerate(tool_pools):
            if not pool['bases']:
                continue
            for subset in subsets:
                attempt_plan.append(
                    (subset, pool['bases'], pool['label'], pool_index))
    seen_gens = set()
    env_key = stats['envs_reached'][-1]

    for subset, active_bases, pool_label, pool_index in attempt_plan:
        if time.monotonic() > deadline:
            _note_limit(stats, 'deadline')
            return None
        remaining_pivots = _MAX_PIVOTS_TOTAL - stats.get('pivots', 0)
        if remaining_pivots <= 0:
            _note_limit(stats, 'pivot_budget')
            return None
        # TooLarge 是资源信号：不吞掉，上抛由调用方记 resource_limit。
        # 域事实全局共用：恒按全部特征变量生成，不随池/子集变化。
        specs = _specs_for(subset, leaves_e, tuple(eigens), domain,
                           active_bases)
        if len(specs) > _MAX_GENERATORS:
            _note_limit(stats, 'too_large')
            continue
        gens = []
        universe = {_MARKER}
        ok_size = True
        for _kind, _key, poly, strict, _sign, _base in specs:
            try:
                gen = dict(poly)
                if strict:
                    gen[_MARKER] = gen.get(_MARKER, Fraction(0)) + 1
            except TooLarge:
                ok_size = False
                break
            gens.append(gen)
            universe |= set(gen)
            if len(universe) > _MAX_MONOMIALS:
                ok_size = False
                break
        if not ok_size:
            _note_limit(stats, 'too_large')
            continue
        # 同一 gens 不重复求解（线性池去重与空池/同池去重的兜底）。
        gen_key = tuple(tuple(sorted(g.items())) for g in gens)
        if gen_key in seen_gens:
            stats['duplicate_attempts_skipped'] = \
                stats.get('duplicate_attempts_skipped', 0) + 1
            continue
        seen_gens.add(gen_key)
        stats.setdefault('generator_counts', []).append(len(gens))
        stats['cone_calls'] = stats.get('cone_calls', 0) + 1
        diag = {}
        sol = solve_cone({_MARKER: Fraction(1)}, gens, deadline=deadline,
                         max_pivots=min(_MAX_PIVOTS_PER_CALL,
                                        remaining_pivots), diag=diag)
        stats['pivots'] = stats.get('pivots', 0) + int(diag.get('pivots', 0) or 0)
        if sol is None:
            # 单次枢轴上限不放弃其余合法额度，只留痕续试；
            # 截止则立即退出，最终 reason 不得被 not_found 掩蔽。
            if diag.get('reason') == 'deadline':
                _note_limit(stats, 'deadline')
                return None
            if diag.get('reason') == 'pivot_limit':
                _note_limit(stats, 'pivot_limit')
            continue
        # 硬截止复查：锥求解返回后至交付前的解码/构树/核验均不得越时
        # 接纳（已付 pivots/cone_calls 计数保留，只丢弃迟到结果）。
        if time.monotonic() > deadline:
            _note_limit(stats, 'deadline')
            return None
        # 解码：净叶子系数、域项、平方项、常数偏移，并精确复算零组合。
        leaf_coeff = {}
        domain_used = []
        squares_used = []
        offset = Fraction(0)
        total = {}
        valid = True
        for coeff_raw, (kind, key, poly, _strict, sign, base) in zip(sol, specs):
            coeff = Fraction(coeff_raw)
            if not coeff:
                continue
            if coeff < 0:
                valid = False
                break
            total = add(total, poly, coeff)
            if kind == 'leaf':
                leaf_coeff[key] = leaf_coeff.get(key, Fraction(0)) + sign * coeff
            elif kind in ('domain', 'domain1'):
                domain_used.append((kind, key, coeff))
            elif kind == 'square':
                squares_used.append((base, coeff))
            elif kind == 'offset':
                offset += coeff
        if not valid or total:
            continue
        used = sorted(i for i, c in leaf_coeff.items() if c)
        if not used or (not joint and len(used) != 1):
            continue
        # 证据系数约束须与核验器的组合规则一致。
        bad = False
        strict_present = offset > 0
        for i in used:
            if leaves_e[i].op in ('>=', '>') and leaf_coeff[i] <= 0:
                bad = True
                break
            if leaves_e[i].op == '>' and leaf_coeff[i] > 0:
                strict_present = True
        if bad:
            continue
        for kind, _var, coeff in domain_used:
            if coeff <= 0:
                bad = True
                break
            if kind == 'domain' and domain == 'positive':
                strict_present = True
        if bad or not strict_present:
            continue
        # 只为真正使用的合取项编译 cut（正确引用与作用域）。
        if isinstance(body_e, Atom):
            refs = {used[0]: base_idx}
            cut_leaves = []
        else:
            refs = {}
            cut_leaves = list(used)
            for pos, leaf_idx in enumerate(cut_leaves):
                refs[leaf_idx] = len(gamma_final) + pos
        terms = [{'ref': refs[i], 'coeff': str(leaf_coeff[i])} for i in used]
        for kind, var, coeff in domain_used:
            terms.append({kind: var, 'coeff': str(coeff)})
        evidence = {
            'method': 'combination',
            'terms': terms,
            'squares': [{'poly': poly_to_json(base), 'coeff': str(coeff)}
                        for base, coeff in squares_used],
            'offset': str(offset),
        }
        final_node = {'rule': 'atom', 'evidence': evidence}
        ext_gamma = gamma_final + tuple(leaves_e[i] for i in cut_leaves)
        if time.monotonic() > deadline:
            _note_limit(stats, 'deadline')
            return None
        if not _verify_ok(final_node, ext_gamma, params, FalseF(),
                          domain, descent_rules):
            continue
        if time.monotonic() > deadline:
            _note_limit(stats, 'deadline')
            return None
        wrapped = final_node
        cut_ok = True
        for leaf_idx in reversed(cut_leaves):
            if time.monotonic() > deadline:
                _note_limit(stats, 'deadline')
                return None
            leaf = leaves_e[leaf_idx]
            comp = _component_proof(body_e, leaf,
                                    {'rule': 'assumption', 'index': base_idx})
            if comp is None or not _verify_ok(comp, gamma_final, params,
                                              leaf, domain, descent_rules):
                cut_ok = False
                break
            wrapped = {'rule': 'cut', 'formula': formula_to_json(leaf),
                       'proof': comp, 'then': wrapped}
        if not cut_ok:
            continue
        if time.monotonic() > deadline:
            _note_limit(stats, 'deadline')
            return None
        if not _verify_ok(wrapped, gamma_final, params, FalseF(),
                          domain, descent_rules):
            continue
        if time.monotonic() > deadline:
            _note_limit(stats, 'deadline')
            return None
        body = wrapped
        for idx in reversed(range(len(layers))):
            body = {'rule': 'exists_elim',
                    'formula': formula_to_json(formulas[idx]),
                    'premise': {'rule': 'assumption', 'index': idx},
                    'eigen': eigens[idx], 'body': body}
        tree = {'rule': 'not_intro', 'proof': body}
        if time.monotonic() > deadline:
            _note_limit(stats, 'deadline')
            return None
        if not _verify_ok(tree, (), (), Not(inst), domain, descent_rules):
            continue
        if time.monotonic() > deadline:
            _note_limit(stats, 'deadline')
            return None
        meta = {
            'used_conditions': list(used),
            'condition_count': len(used),
            'joint_used': len(used) > 1,
            'squares_used': [poly_to_json(b) for b, _c in squares_used],
            'square_count': len(squares_used),
            'domain_terms_used': [
                {'kind': kind, 'var': var, 'coeff': str(coeff)}
                for kind, var, coeff in domain_used],
            'stage': 'squares' if squares_used else 'linear',
            'offset': str(offset),
            'pool': pool_label,
            'pool_index': pool_index,
            'tool_pools': _pool_summaries(tool_pools),
            'domain_eigens': list(eigens),
            'generator_count': len(specs),
            'env_key': env_key,
            # 终局归因复核用：实际 cut 公式（appended 序）与 gamma_final
            # 长度；调用方据此由证书树实际 cut/证据引用反推使用条件。
            'cut_formulas': [formula_to_json(leaves_e[i])
                             for i in cut_leaves],
            'gamma_len': len(gamma_final),
        }
        return tree, meta
    return None


def _required(goal_f, given_fs):
    """与 qcheck._tree_instance 同口径：(核心, 必需参数集, 内层绑定集)。"""
    outer = goal_f.var if isinstance(goal_f, ForAll) else None
    core = goal_f.body if outer is not None else goal_f
    required = set(free_vars(core))
    if outer is not None:
        required.add(outer)
    for g in given_fs:
        required |= set(free_vars(g))
    return core, required, set(bound_vars(core))


def _pool(domain):
    if domain == 'positive':
        return [Fraction(v) for v in (1, 2, 3, 4, 5, 6, 7)]
    if domain == 'natural':
        return [Fraction(v) for v in (0, 1, 2, 3, 4, 5, 6, 7)]
    if domain == 'real':
        return [Fraction(0), Fraction(1), Fraction(-1), Fraction(2),
                Fraction(-2), Fraction(1, 2), Fraction(3)]
    return [Fraction(v) for v in (0, 1, -1, 2, -2, 3, -3, 4, 5, 6, 7, -4)]


def search_counterexample_tree(goal_f, given_fs, domain, *, deadline, joint,
                               squares, descent_rules=None, stats=None):
    """搜索 env + 树反例候选；成功返回 (env, tree, meta)，否则 None。

    joint=False 时每次只用一个原合取项（域事实/常数/平方工具除外），
    squares=False 时不生成平方列。两臂同问题共用参数池顺序、同一
    有序无条件工具池序列与同一总量上限，仅叶列可用性不同；stats
    另记真实抵达 env（envs_reached 精简键）、每次 cone 调用的
    generator 数、跳过的重复尝试与每 env 的工具池序列，成功使用
    的条件只经 meta 返回，调用方在最终原题核验通过后才可记入
    正式 stats。两臂因单条件臂子集更多，锥调用/枢轴消耗可不同，
    预算未共同抵达的 env/池以 envs_reached 与计数之差查明。
    """
    if type(joint) is not bool or type(squares) is not bool:
        raise TypeError('joint/squares 应为 bool')
    if domain not in DOMAINS:
        raise ValueError('未知变量范围')
    if stats is None:
        stats = {}
    stats.setdefault('attempted', False)
    stats.setdefault('reason', 'not_started')
    stats.setdefault('env_attempts', 0)
    stats.setdefault('combos_seen', 0)
    stats.setdefault('cone_calls', 0)
    stats.setdefault('pivots', 0)
    stats.setdefault('limit_reasons', [])
    stats.setdefault('envs_reached', [])
    stats.setdefault('generator_counts', [])
    stats.setdefault('duplicate_attempts_skipped', 0)
    stats.setdefault('tool_pool_sequences', [])
    stats['reason'] = 'not_found'
    if any(not is_quantifier_free(g) for g in given_fs):
        stats['reason'] = 'inapplicable:given_quantified'
        return None
    core, required, bound_inner = _required(goal_f, given_fs)
    if len(required) > _MAX_PARAMS:
        stats['reason'] = 'inapplicable:params=%d' % len(required)
        return None
    if required & bound_inner:
        stats['reason'] = 'inapplicable:capture'
        return None
    shape = core
    while isinstance(shape, Imp):
        shape = shape.right
    chain, cur, exists_vars = 0, shape, []
    while isinstance(cur, Exists):
        chain += 1
        exists_vars.append(cur.var)
        cur = cur.body
    if chain < 1:
        stats['reason'] = 'inapplicable:no_exists'
        return None
    if chain > _MAX_EXISTS:
        stats['reason'] = 'inapplicable:exists_too_many'
        return None
    leaves = _flatten_and(cur)
    if leaves is None or any(
            leaf.op not in ('=', '>=', '>') or leaf.modulus != 0
            for leaf in leaves):
        stats['reason'] = 'inapplicable:body_shape'
        return None
    if len(leaves) > _MAX_LEAVES:
        stats['reason'] = 'inapplicable:too_many_leaves'
        return None
    total_terms = sum(len(leaf.p) for leaf in leaves)
    too_large = total_terms > _MAX_TERMS or any(
        len(m) > _MAX_MONO_LEN
        or any(v.numerator.bit_length() > _MAX_COEFF_BITS
               or v.denominator.bit_length() > _MAX_COEFF_BITS
               for v in leaf.p.values())
        for leaf in leaves for m in leaf.p)
    if too_large:
        stats['reason'] = 'inapplicable:too_large'
        return None
    if any(not set(poly_vars(leaf.p)) <= (set(exists_vars) | required)
           for leaf in leaves):
        stats['reason'] = 'inapplicable:free_in_body'
        return None
    stats['attempted'] = True
    names = sorted(required)
    pool = _pool(domain)
    combos = [()] if not names else product(pool, repeat=len(names))
    for values in combos:
        if stats['combos_seen'] >= _MAX_COMBOS_SEEN:
            stats['reason'] = 'env_budget'
            return None
        if time.monotonic() > deadline:
            stats['reason'] = 'deadline'
            return None
        stats['combos_seen'] += 1
        env = dict(zip(names, values))
        if any(qcheck._truth(g, env) is not True for g in given_fs):
            continue
        try:
            inst = qcheck._tree_instance(goal_f, given_fs, env)
        except TooLarge:
            raise
        except ValueError:
            continue
        if free_vars(inst):
            continue
        # env_attempts 只计真正通过 given 与蕴含前件、进入树组合的 env；
        # combos_seen 计环境池每次考察，两者分开记真值。
        if stats['env_attempts'] >= _MAX_TREE_ATTEMPTS:
            stats['reason'] = 'tree_attempt_budget'
            return None
        stats['env_attempts'] += 1
        got = _tree_for_instance(inst, env, domain, deadline, joint, squares,
                                 descent_rules, stats)
        if got is not None:
            # 生成返回前最后一查：迟到候选不交付（计数保留、记 deadline）。
            if time.monotonic() > deadline:
                _note_limit(stats, 'deadline')
                return None
            tree, meta = got
            stats['reason'] = 'found_candidate'
            return env, tree, meta
        if stats.get('reason') in ('deadline', 'pivot_budget'):
            return None
    return None
