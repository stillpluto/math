"""量化反例枚举、实例否定和反例树重放。"""
from __future__ import annotations

import time
from collections import Counter
from fractions import Fraction
from itertools import product
from string import ascii_letters

from . import qcheck
from .qformula import (And, Atom, Exists, FalseF, ForAll, Imp, Not, Predicate,
                       all_vars, bound_vars, formula_to_json, free_vars,
                       is_quantifier_free, poly_to_json, subst)
from .statement import mono


def _fails_identity(f):
    if isinstance(f, And):
        return _fails_identity(f.left) or _fails_identity(f.right)
    return isinstance(f, Atom) and f.op == '=' and bool(f.p)


def _extra_binder(goal_f):
    if isinstance(goal_f, ForAll):
        return goal_f.var
    if isinstance(goal_f, Not) and isinstance(goal_f.sub, (Exists, ForAll)):
        return goal_f.sub.var
    return None


def _outer_forall_prefix(goal_f):
    """顶层连续显式 ∀ 前缀的变量序列与剥离后的核心（仅搜索侧枚举名）。"""
    prefix, cur = [], goal_f
    while isinstance(cur, ForAll):
        prefix.append(cur.var)
        cur = cur.body
    return prefix, cur


def _refute_required(goal_f, given_fs):
    """与 qcheck._tree_instance 同口径：(核心, 必需参数集, 内层绑定集)。"""
    outer = goal_f.var if isinstance(goal_f, ForAll) else None
    core = goal_f.body if outer is not None else goal_f
    required = set(free_vars(core))
    if outer is not None:
        required.add(outer)
    for g in given_fs:
        required |= set(free_vars(g))
    return core, required, set(bound_vars(core))


def _refute_instance(goal_f, env):
    """代入 env 并剥蕴含前件（须地面为真）；不合要求返回 None。

    逐变量捕获避免代入与 qcheck._tree_instance 严格同口径。"""
    outer = goal_f.var if isinstance(goal_f, ForAll) else None
    core = goal_f.body if outer is not None else goal_f
    inst = core
    for v, val in env.items():
        inst = subst(inst, v, {'': val})
    while isinstance(inst, Imp):
        if qcheck._truth(inst.left, {}) is not True:
            return None
        inst = inst.right
    if free_vars(inst):
        return None
    return inst


def _and_leaves(f):
    if isinstance(f, And):
        return _and_leaves(f.left) + _and_leaves(f.right)
    if isinstance(f, (Atom, Predicate)):
        return [f]
    return []


def _component_proof(formula, target, base):
    """在当前 gamma 中由 base 证明 formula 时，取出 target 合取分量的证明。"""
    if formula == target:
        return base
    if isinstance(formula, And):
        if target in _and_leaves(formula.left):
            return _component_proof(
                formula.left, target,
                {'rule': 'and_elim_left', 'formula': formula_to_json(formula),
                 'proof': base})
        if target in _and_leaves(formula.right):
            return _component_proof(
                formula.right, target,
                {'rule': 'and_elim_right', 'formula': formula_to_json(formula),
                 'proof': base})
    return None


def _false_ok(node, gamma, params, domain, descent_rules, goal=None):
    # 搜索侧自检：候选构造异常只丢弃候选（核验端 qcheck 严格性不变）
    try:
        qcheck._Verifier(domain, descent_rules).verify_node(
            node, gamma, params, FalseF() if goal is None else goal)
        return True
    except Exception:
        return False


def _mod_clash_node(gamma, domain, deadline):
    """通用模穷尽候选：候选模数取自 ntresidue 的通用候选集（上下文整数
    与默认模数闭包），首个合法剩余类为空的模数给出 residue_clash
    节点；节点由调用方经 _Verifier 自检、最终由 qcheck 重算。"""
    from . import ntresidue
    try:
        info = ntresidue.extract_q(gamma)
    except (ValueError, TypeError, KeyError, AttributeError):
        return None
    descriptors = info['descriptors']
    if not descriptors:
        return None
    var_names = tuple(sorted(info['constraint_vars']))
    total = 0
    for enum_modulus in ntresidue.candidate_moduli(info['context_ints'],
                                                    deadline=deadline):
        if time.monotonic() > deadline:
            return None
        cost, ok = 1, True
        for _ in var_names:
            cost *= enum_modulus
            if cost > ntresidue.MAX_ENUM_ASSIGNMENTS:
                ok = False
                break
        if not ok:
            if var_names:
                break  # 候选模数升序，更大模数成本只增
            continue
        if total + cost > 240000:
            break
        total += cost
        try:
            legal = ntresidue.legal_assignments(
                descriptors, enum_modulus, var_names, deadline=deadline)
        except ntresidue.BudgetExceeded:
            continue
        if not legal:
            return {'rule': 'residue_clash', 'enum_modulus': enum_modulus,
                    'vars': list(var_names),
                    'premises': list(info['premises'])}
    return None


def _even_squares(poly, positive):
    """多项式各单项式次数皆偶且同号时返回单项式平方证据（供符号否定）。"""
    squares = []
    for key in sorted(poly):
        if not key:
            continue
        coeff = poly[key]
        if positive and coeff <= 0:
            return None
        if not positive and coeff >= 0:
            return None
        counts = Counter(key)
        if any(n % 2 for n in counts.values()):
            return None
        base = ''.join(ch * (n // 2) for ch, n in sorted(counts.items()))
        squares.append({'poly': poly_to_json({base: Fraction(1)}),
                        'coeff': str(abs(coeff))})
    return squares


def _sign_node(gamma, params, domain, descent_rules):
    """符号候选：单项式平方底证据与单个原子前提的兼容性由核验器裁决，
    本函数只生成至多四种通用模式并逐一自检（见 _false_ok）。"""
    for idx, g in enumerate(gamma):
        if not isinstance(g, Atom) or g.op == '|':
            continue
        const = g.p.get('', Fraction(0))
        patterns = []
        pos = _even_squares(g.p, True)
        if pos is not None:
            off = str(const) if const > 0 else '0'
            patterns.append(([], pos, off))
            if g.op == '=':
                patterns.append(([{'ref': idx, 'coeff': '-1'}], pos, off))
        neg = _even_squares(g.p, False)
        if neg is not None:
            off = str(-const) if const < 0 else '0'
            patterns.append(([], neg, off))
            if g.op == '=':
                patterns.append(([{'ref': idx, 'coeff': '1'}], neg, off))
        for terms, squares, off in patterns:
            node = {'rule': 'atom', 'evidence': {
                'method': 'combination', 'terms': terms,
                'squares': squares, 'offset': off}}
            if _false_ok(node, gamma, params, domain, descent_rules):
                return node
    return None


def _refutation_tree(inst, domain, deadline, descent_rules, forbidden=()):
    """为已地面化的多层 ∃ 实例构造 Not(实例) 证明树（搜索侧提议）。

    骨架只用既有规则：not_intro + 逐层 exists_elim（特征变量避开实例
    全部变量与 env 名），末端在 Atom/Predicate 合取体中依次尝试模
    穷尽（residue_clash）与单项式平方符号证据（atom combination），
    合公布体可经 and_elim cut 取单个分量。每步候选均经 _Verifier
    自检，并以整树自检收尾；任一步失败只丢弃候选，不作否定结论。
    """
    if free_vars(inst):
        return None, None
    layers, cur = [], inst
    while isinstance(cur, Exists):
        layers.append(cur)
        cur = cur.body
    if len(layers) < 2:
        return None, None
    leaves = _and_leaves(cur)
    if not leaves or len(leaves) > 8:
        return None, None
    avoid = set(all_vars(inst)) | set(forbidden)
    eigens = []
    for ch in ascii_letters:
        if ch not in avoid and ch not in eigens:
            eigens.append(ch)
            if len(eigens) == len(layers):
                break
    if len(eigens) < len(layers):
        return None, None
    gamma, formulas, cur = [inst], [], inst
    for e in eigens:
        formulas.append(cur)
        cur = subst(cur.body, cur.var, mono(e))
        gamma.append(cur)
    gamma_final, params = tuple(gamma), tuple(eigens)
    contexts = [(gamma_final, None)]
    if isinstance(cur, And):
        base_idx = len(gamma_final) - 1
        for leaf in _and_leaves(cur):
            comp = _component_proof(cur, leaf,
                                    {'rule': 'assumption', 'index': base_idx})
            if comp is not None:
                contexts.append((gamma_final + (leaf,),
                                 {'rule': 'cut',
                                  'formula': formula_to_json(leaf),
                                  'proof': comp, 'then': None}))
    final = kind = None
    for ctx_gamma, cut_template in contexts:
        if time.monotonic() > deadline:
            return None, None
        node = node_kind = None
        if domain in ('integer', 'natural', 'positive'):
            cand = _mod_clash_node(ctx_gamma, domain, deadline)
            if cand is not None and _false_ok(cand, ctx_gamma, params,
                                              domain, descent_rules):
                node, node_kind = cand, 'modulus'
        if node is None:
            cand = _sign_node(ctx_gamma, params, domain, descent_rules)
            if cand is not None:
                node, node_kind = cand, 'sign'
        if node is None:
            continue
        if cut_template is not None:
            node = {**cut_template, 'then': node}
        final, kind = node, node_kind
        break
    if final is None:
        return None, None
    body = final
    for idx in reversed(range(len(layers))):
        body = {'rule': 'exists_elim', 'formula': formula_to_json(formulas[idx]),
                'premise': {'rule': 'assumption', 'index': idx},
                'eigen': eigens[idx], 'body': body}
    tree = {'rule': 'not_intro', 'proof': body}
    if not _false_ok(tree, (), (), domain, descent_rules, goal=Not(inst)):
        return None, None
    return tree, kind


def _quantified_refutation(goal, given, domain, goal_f, given_fs, deadline,
                           descent_rules, info, qrep=False):
    """多层存在量词的树反例搜索（严格限额，仅搜索侧提议）。

    适用范围：至多一个全称参数（显式 ∀ 或隐式自由变量，零参数亦可）、
    given 无量词、核心为至少两层 ∃ 且体为 Atom/Predicate 合取。
    枚举域内小赋值（与 legacy 反例池同口径），given 须地面为真；
    每 env 至多 0.75 秒、整体至多 2 秒且不越过总截止。候选证书
    仍须经 qcheck.verify 按原题完整重放才返回。
    """
    start = time.monotonic()
    try:
        if any(not is_quantifier_free(g) for g in given_fs):
            info['reason'] = 'inapplicable:given_quantified'
            return None
        core, required, bound_inner = _refute_required(goal_f, given_fs)
        if len(required) > 1:
            info['reason'] = 'inapplicable:params=%d' % len(required)
            return None
        if set(required) & bound_inner:
            info['reason'] = 'inapplicable:capture'
            return None
        shape = core
        while isinstance(shape, Imp):
            shape = shape.right
        chain, cur = 0, shape
        while isinstance(cur, Exists):
            chain += 1
            cur = cur.body
        if chain < 2 or not _and_leaves(cur):
            info['reason'] = 'inapplicable:shape'
            return None
        # 池在 legacy 小值池基础上扩到覆盖 mod 8 全部剩余类的小整数
        # （如自然域三平方和的首个反例 n=7）；仍为通用小值枚举，不
        # 针对任何题型/模数，legacy 路径的池不变。
        if domain == 'positive':
            pool = [Fraction(v) for v in (1, 2, 3, 4, 5, 6, 7)]
        elif domain == 'natural':
            pool = [Fraction(v) for v in (0, 1, 2, 3, 4, 5, 6, 7)]
        elif domain == 'real':
            pool = [Fraction(v) for v in (-2, -1, 0, 1, 2, 3)]
            pool.append(Fraction(1, 2))
        else:
            pool = [Fraction(v) for v in
                    (-2, -1, 0, 1, 2, 3, 4, 5, 6, 7, -3, -4)]
        names = sorted(required)
        info['attempted'] = True
        tree_deadline = min(deadline, start + 2.0)
        for values in ([()] if not names else [(v,) for v in pool]):
            info['combos'] += 1
            if info['tree_attempts'] >= 16 or time.monotonic() > tree_deadline:
                info['reason'] = 'time_slice_exceeded'
                return None
            env = dict(zip(names, values))
            if any(qcheck._truth(g, env) is not True for g in given_fs):
                continue
            inst = _refute_instance(goal_f, env)
            if inst is None:
                continue
            info['tree_attempts'] += 1
            sub_deadline = min(tree_deadline, time.monotonic() + 0.75)
            try:
                tree, kind = _refutation_tree(inst, domain, sub_deadline,
                                              descent_rules, forbidden=env)
            except (ValueError, TypeError, KeyError, IndexError,
                    RecursionError, ArithmeticError):
                continue
            if tree is None:
                continue
            cert = {'goal': goal, 'given': given, 'domain': domain,
                    'proof': {'kind': 'counterexample',
                              'env': {k: str(v) for k, v in env.items()},
                              'tree': tree}}
            try:
                if qcheck.verify(goal, cert, given=given, domain=domain,
                                 descent_rules=descent_rules,
                                 qrep=qrep) is True:
                    info['reason'] = 'found'
                    info['cert_kind'] = kind
                    return cert
            except ValueError:
                continue
        info['reason'] = 'not_found'
        return None
    finally:
        info['time'] = time.monotonic() - start


def _counterexample(goal, given, domain, goal_f, given_fs, deadline,
                    info=None, max_combos=6000, slice_seconds=None):
    """legacy env 反例枚举（搜索侧提议，证书须经核验器重放）。

    默认口径与旧版一致：组合上限 6000、截止为总截止。耗尽后扩展
    回退调用时传紧上限（slice_seconds/max_combos），不重开总时间。
    info 非空时如实记账：调用次数、实际求值组合数、累计耗时与
    退出原因（found/not_found/combo_cap/time_limit_exceeded/
    inapplicable:*/error:*）。地面预筛不吞实现错误：求值异常照常
    上抛（仅记账后重新抛出），核验器对单个候选的拒绝才是候选
    淘汰（ValueError 后继续枚举）。
    """
    start = time.monotonic()
    evaluated = 0
    exit_reason = 'error'
    try:
        if any(not is_quantifier_free(g) for g in given_fs):
            exit_reason = 'inapplicable:given_quantified'
            return None
        names = []
        for f in list(given_fs) + [goal_f]:
            for v in free_vars(f):
                if v not in names:
                    names.append(v)
        # 多层显式外层 ∀：qcheck._falsity 依 env 递归进入每一层外层
        # ∀，故前缀绑定变量须全部枚举（旧口径只枚举首层）。仅当顶层
        # 连续 ∀ 前缀无重复且不与核心内层绑定相交时扩展；混合/复杂
        # 式（Not 下绑定、内层 ∀ 等）保留 _extra_binder 的旧行为。
        # 前缀变量与 given 自由变量同名时沿用旧口径去重（同一 env
        # 赋值，最终仍由核验器按 _truth(given)/_falsity(goal) 重放）。
        # 旧口径(含首层 extra)之外的变量才算扩展枚举：扩展时变量
        # 数 >=4 只取原池前三个小值，把新枚举组合数紧压到 <=729。
        legacy_extra = _extra_binder(goal_f)
        legacy_names = list(names)
        if legacy_extra and legacy_extra not in legacy_names:
            legacy_names.append(legacy_extra)
        prefix, core = _outer_forall_prefix(goal_f)
        extended = False
        if prefix and len(set(prefix)) == len(prefix) \
                and not (set(prefix) & set(bound_vars(core))):
            for v in prefix:
                if v not in names:
                    names.append(v)
                    if v not in legacy_names:
                        extended = True
        elif legacy_extra and legacy_extra not in names:
            names.append(legacy_extra)
        if len(names) > 6:
            exit_reason = 'inapplicable:names_over_limit'
            return None
        if domain == 'positive':
            pool = [Fraction(1), Fraction(2), Fraction(3), Fraction(4)]
        elif domain == 'natural':
            pool = [Fraction(0), Fraction(1), Fraction(2), Fraction(3)]
        else:
            pool = [Fraction(-2), Fraction(-1), Fraction(0), Fraction(1), Fraction(2), Fraction(3)]
            if domain == 'real':
                pool.append(Fraction(1, 2))
        if len(names) > 4 or (extended and len(names) >= 4):
            pool = pool[:3]
        cap = min(max_combos, 1000) if extended else max_combos
        # 地面预筛与核验器 legacy 分支同口径（given 全真、结论全
        # 假）：仅在已解析公式上求值筛候选，避免每组合重复编译。
        end = deadline if slice_seconds is None \
            else min(deadline, start + slice_seconds)
        for values in product(pool, repeat=len(names)):
            if evaluated >= cap:
                exit_reason = 'combo_cap'
                return None
            if time.monotonic() > end:
                exit_reason = 'time_limit_exceeded'
                return None
            evaluated += 1
            env_f = dict(zip(names, values))
            if any(qcheck._truth(g, env_f) is not True for g in given_fs):
                continue
            if qcheck._falsity(goal_f, env_f) is not True:
                continue
            env = {k: str(v) for k, v in env_f.items()}
            cert = {'goal': goal, 'given': given, 'domain': domain,
                    'proof': {'kind': 'counterexample', 'env': env}}
            try:
                if qcheck.verify(goal, cert, given=given, domain=domain,
                                 qrep=False) is True:
                    exit_reason = 'found'
                    return cert
            except ValueError:
                continue
        exit_reason = 'not_found'
        return None
    except BaseException as err:  # 记账后照常抛出，不吞实现错误
        exit_reason = 'error:%s' % type(err).__name__
        raise
    finally:
        if info is not None:
            info['attempted'] = True
            info['calls'] = info.get('calls', 0) + 1
            info['combos'] = info.get('combos', 0) + evaluated
            info['time'] = info.get('time', 0.0) + (time.monotonic() - start)
            info['reason'] = exit_reason
