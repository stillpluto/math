"""统一证明调度（第六阶段）。

组合方式：第五阶段证明引擎 → 加权 AM-GM / 缩放递降 / 通用递降 →
自动辅助引理发现（枚举候选、反例淘汰、引擎证明、组合使用）。
所有产物回到 proofcheck 的证书语言并独立复核；引理证明不许
使用其他引理，禁止循环。仅缓存已证和已否证结果，按原始目标、
约束、域与策略分开存放。调用者可独立修改返回的副本。
"""
import random
import time
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, product

from .gdcheck import CONSTRUCTIVE_RULES, GENERIC_RULES
from .proofcheck import InvalidProof, encode_poly, verify
from .proofengine import (_Engine, _coeff_ok, _homogeneous_degree, _initial_domains,
                          _monomials, _mono_of, _rref_solve, _vars_of,
                          prove_proposition)
from .statement import add, evaluate, mono, mul_unchecked, parse_problem, replace, scale, show

_NN = ('nn', 'nnint', 'pos', 'posint')
_INT = ('int', 'nnint', 'pos', 'posint')


def _exp_of(term, variables):
    return tuple(term.count(v) for v in variables)


def _mono_nonneg(mono_str, domains):
    return all(domains.get(v) in ('nn', 'nnint', 'pos', 'posint')
               or mono_str.count(v) % 2 == 0 for v in set(mono_str))


def _find_wamgm_group(term, coeff, residual, variables, domains):
    if not _mono_nonneg(term, domains):
        return None
    target_exp = _exp_of(term, variables)
    positives = [(m, _exp_of(m, variables), c) for m, c in residual.items()
                 if c > 0 and m != term and _mono_nonneg(m, domains)]
    best = None

    def consider(monos, weights):
        nonlocal best
        if any(w <= 0 for w in weights):
            return
        amount = -coeff
        for mono_str, weight in zip(monos, weights):
            amount = min(amount, residual[mono_str] / weight)
        if amount <= 0:
            return
        key = (amount, -len(monos))
        if best is None or key > best[0]:
            best = (key, monos, list(weights), amount)

    for (m1, e1, _c1), (m2, e2, _c2) in combinations(positives, 2):
        lam = None
        for a, b, t in zip(e1, e2, target_exp):
            if a != b:
                lam = Fraction(t - b, a - b)
                break
        if lam is None or not (0 < lam < 1):
            continue
        if all(lam * a + (1 - lam) * b == t for a, b, t in zip(e1, e2, target_exp)):
            consider([m1, m2], [lam, 1 - lam])
    for triple in combinations(positives, 3):
        rows = [[Fraction(1)] * 3]
        rhs = [Fraction(1)]
        for k in range(len(variables)):
            rows.append([Fraction(item[1][k]) for item in triple])
            rhs.append(Fraction(target_exp[k]))
        solved = _rref_solve(rows, rhs, 3)
        if solved is None:
            continue
        particular, basis = solved
        if basis:
            continue
        if all(w > 0 for w in particular):
            consider([m for m, _e, _c in triple], list(particular))
    return best


def _try_wamgm(poly, domains, deadline):
    variables = _vars_of(poly)
    if not variables or any(v not in domains for v in variables):
        return None
    residual = dict(poly)
    groups = []
    for _round in range(100):
        if time.monotonic() > deadline:
            return None
        negatives = [(t, c) for t, c in residual.items() if c < 0]
        if not negatives:
            if _coeff_ok(residual, domains):
                return {'rule': 'wamgm', 'groups': groups,
                        'remainder_poly': encode_poly(residual), 'multiplier': None}
            return None
        progress = False
        for term, coeff in sorted(negatives):
            found = _find_wamgm_group(term, coeff, residual, variables, domains)
            if found is None:
                continue
            _key, monos, weights, amount = found
            for mono_str, weight in zip(monos, weights):
                residual = add(residual, mono(mono_str) if mono_str else {'': Fraction(1)},
                               -amount * weight)
            residual = add(residual, mono(term) if term else {'': Fraction(1)}, amount)
            groups.append({'monos': monos, 'weights': [str(w) for w in weights],
                           'target': term, 'amount': str(amount)})
            progress = True
            break
        if not progress:
            return None
    return None


def _eval_mod(poly, assignment, modulus):
    total = 0
    for term, coeff in poly.items():
        if coeff.denominator != 1:
            return None
        prod = int(coeff)
        for var, residue in assignment.items():
            prod *= residue ** term.count(var)
        total += prod
    return total % modulus


def _try_scaling(problem, poly, domains, deadline):
    variables = _vars_of(poly)
    if len(variables) > 3 or not variables:
        return None
    if any(domains.get(v) not in _INT for v in variables):
        return None
    if any(c.denominator != 1 for c in poly.values()):
        return None
    if _homogeneous_degree(poly) is None:
        return None
    moduli = []
    for prime in (2, 3, 5, 7, 11, 13, 17, 19):
        power = prime
        while power <= 64:
            moduli.append((prime, power))
            power *= prime
    for prime, modulus in moduli:
        if time.monotonic() > deadline:
            return None
        ok = True
        for residues in product(range(modulus), repeat=len(variables)):
            assignment = dict(zip(variables, residues))
            if _eval_mod(poly, assignment, modulus) == 0 and \
                    any(r % prime for r in residues):
                ok = False
                break
        if ok:
            return {'rule': 'scaling_descent', 'modulus': modulus, 'prime': prime,
                    'equation': encode_poly(poly)}
    return None


def _equation_from_poly(poly):
    """把目标多项式规范化为两项幂和形式的 Equation 对象。

    约分整体系数、允许符号翻转（左右互换）与混合次数；
    返回 (Equation, factor)，满足 goal_poly = factor * equation_poly。
    不满足单变量幂项 ±1 系数结构时返回 None。
    """
    from math import gcd

    from .algebra import Equation, Term
    if not poly or any(c.denominator != 1 for c in poly.values()):
        return None
    content = 0
    for coeff in poly.values():
        content = gcd(content, abs(int(coeff)))
    if content == 0:
        return None
    normalized = {t: int(c) // content for t, c in poly.items()}
    for sign in (1, -1):
        signed = {t: sign * c for t, c in normalized.items()}
        positives = [(t, c) for t, c in signed.items() if c > 0]
        negatives = [(t, c) for t, c in signed.items() if c < 0]
        if len(negatives) != 1 or any(c != 1 for _t, c in positives) \
                or negatives[0][1] != -1:
            continue
        if any(len(set(t)) != 1 for t in signed):
            return None

        def term_of(mono_str):
            var = mono_str[0]
            return Term(((var, len(mono_str)),))

        lhs = tuple(term_of(t) for t, _c in sorted(positives))
        rhs = term_of(negatives[0][0])
        factor = Fraction(content * sign)
        return Equation(lhs, rhs), factor
    return None


def _try_descent(problem, deadline, measure_mode='rhs', rules=GENERIC_RULES):
    if problem.domain != 'positive':
        return None
    converted = _equation_from_poly(problem.goal.fact.p)
    if converted is None:
        return None
    equation_obj, factor = converted
    try:
        from . import gdescent
        remaining = max(1.0, deadline - time.monotonic())
        result = gdescent.search_equation(
            equation_obj, max_depth=11, max_states=100_000,
            time_limit=min(20.0, remaining), measure_mode=measure_mode, rules=rules)
    except Exception:
        return None
    if result['status'] != 'proved':
        return None
    return {'rule': 'descent', 'equation': str(equation_obj),
            'cert': result['certificate'], 'factor': str(factor)}


def _sample_points(problem, domains, limit=200):
    if problem.domain == 'real':
        values = [Fraction(v) for v in (-2, -1, 0, 1, 2)] + [Fraction(1, 2)]
    elif problem.domain == 'integer':
        values = [Fraction(v) for v in range(-4, 5)]
    elif problem.domain == 'natural':
        values = [Fraction(v) for v in range(0, 5)]
    else:
        values = [Fraction(v) for v in range(1, 6)]
    names = list(problem.names)
    points = []
    rng = random.Random(11)
    total = 1
    for _ in names:
        total *= len(values)
    if total <= 4000:
        combos = product(values, repeat=len(names))
    else:
        combos = [tuple(rng.choice(values) for _ in names) for _ in range(4000)]
    for combo in combos:
        env = dict(zip(names, combo))
        if problem.defined(env) and all(s.fact.holds(env) for s in problem.given):
            points.append(env)
            if len(points) >= limit:
                break
    return points


def _lemma_candidates(poly, givens, domains):
    variables = _vars_of(poly)
    candidates = []  # (poly, op)
    seen = set()

    def add_candidate(candidate_poly, op):
        if not candidate_poly or len(candidate_poly) > 30:
            return
        if max(len(t) for t in candidate_poly) > 8:
            return
        key = (op, tuple(sorted((k, str(v)) for k, v in candidate_poly.items())))
        if key in seen:
            return
        seen.add(key)
        candidates.append((candidate_poly, op))

    basis_monos = [_mono_of(e, variables) for e in _monomials(variables, 2)]
    for mi in basis_monos:
        if mi:
            add_candidate(mul_unchecked(mono(mi), mono(mi)), '>=')
    goal_roots = []
    for term in poly:
        exps = _exp_of(term, variables)
        if all(e % 2 == 0 for e in exps):
            goal_roots.append(_mono_of(tuple(e // 2 for e in exps), variables))
    for i, mi in enumerate(goal_roots):
        for mj in goal_roots[i + 1:]:
            pi = mono(mi) if mi else {'': Fraction(1)}
            pj = mono(mj) if mj else {'': Fraction(1)}
            for sign in (1, -1):
                square = mul_unchecked(pi, pi)
                square = add(square, mul_unchecked(pj, pj))
                square = add(square, mul_unchecked(pi, pj), 2 * sign)
                add_candidate(square, '>=')
    for i, mi in enumerate(basis_monos):
        for mj in basis_monos[i + 1:]:
            pi = mono(mi) if mi else {'': Fraction(1)}
            pj = mono(mj) if mj else {'': Fraction(1)}
            for sign in (1, -1):
                square = mul_unchecked(pi, pi)
                square = add(square, mul_unchecked(pj, pj))
                square = add(square, mul_unchecked(pi, pj), 2 * sign)
                add_candidate(square, '>=')
    # AM-GM 关系引理（单组）
    residual = dict(poly)
    for term, coeff in poly.items():
        if coeff >= 0:
            continue
        found = _find_wamgm_group(term, coeff, residual, variables, domains)
        if found is None:
            continue
        _key, monos, weights, _amount = found
        lemma = {}
        for mono_str, weight in zip(monos, weights):
            lemma = add(lemma, mono(mono_str) if mono_str else {'': Fraction(1)}, weight)
        lemma = add(lemma, mono(term) if term else {'': Fraction(1)}, -1)
        add_candidate(lemma, '>=')
    # 等式引理：已知等式乘单项式
    small_monos = [''] + [mono(v) and v for v in variables] + basis_monos
    for given in givens:
        for mono_str in small_monos:
            factor = mono(mono_str) if mono_str else {'': Fraction(1)}
            add_candidate(mul_unchecked(given, factor), '=')
    # 过滤平凡可证（系数已非负）的候选，并按与目标次数的接近程度排序
    filtered = [(p, op) for p, op in candidates
                if op == '=' or not _coeff_ok(p, domains)]
    goal_degree = max(len(t) for t in poly)
    goal_monos = set(poly)
    filtered.sort(key=lambda item: (item[1] != '>=',
                                    -len(set(item[0]) & goal_monos),
                                    abs(max(len(t) for t in item[0]) - goal_degree),
                                    max(len(t) for t in item[0]), len(item[0])))
    return filtered


def _prove_lemma(poly, op, problem, domains, deadline):
    budget = max(0.5, min(4.0, deadline - time.monotonic()))
    if budget <= 0:
        return None
    if op == '>=':
        node = _try_wamgm(poly, domains, deadline)
        if node is not None:
            return node
    if op == '=':
        eq_givens = [s.fact.p for s in problem.given if s.fact.op == '=']
        small = [_mono_of(e, sorted(problem.names))
                 for e in _monomials(sorted(problem.names), 3)]
        for index, given in enumerate(eq_givens):
            for mono_str in small:
                factor = mono(mono_str) if mono_str else {'': Fraction(1)}
                if mul_unchecked(given, factor) == poly:
                    return {'rule': 'eq_multiply', 'given_index': index,
                            'factor': encode_poly(factor)}
    goal_str = show(poly) + ('>=0' if op == '>=' else '=0')
    given_str = ','.join(s.source for s in problem.given)
    result = prove_proposition(goal_str, given_str, problem.domain, time_budget=budget)
    if result['status'] == 'proved':
        return result['certificate']['proof']
    return None


def _find_combo(poly, domains, ge_lemmas, eq_lemmas, deadline):
    """在 (等式系数自由, 不等式系数≥0) 下找分解 target = Σeq + Σge + R, R 系数非负。"""
    from itertools import combinations as _combos
    universe = sorted(set(poly) | set().union(*[set(x) for x in ge_lemmas + eq_lemmas])
                      if ge_lemmas or eq_lemmas else set(poly))

    def is_bad(mono_str):
        return any(domains.get(v) not in _NN for v in set(mono_str))

    for ge_size in range(0, min(3, len(ge_lemmas)) + 1):
        for ge_subset in _combos(range(len(ge_lemmas)), ge_size):
            chosen_ge = [ge_lemmas[i] for i in ge_subset]
            all_lemmas = list(eq_lemmas) + chosen_ge
            n_vars = len(all_lemmas)
            if n_vars == 0:
                continue
            # 先试全等式精确解（余项为 0）：所有单项式都按等式处理
            all_rows = [[lem.get(m, Fraction(0)) for lem in all_lemmas] for m in universe]
            all_rhs = [poly.get(m, Fraction(0)) for m in universe]
            solved_all = _rref_solve(all_rows, all_rhs, n_vars)
            if solved_all is not None:
                coeffs0 = solved_all[0]
                if all(c >= 0 for c in coeffs0[len(eq_lemmas):]):
                    return {'ge_subset': list(ge_subset), 'coeffs': coeffs0,
                            'remainder': {}}
            eq_rows, eq_rhs, le_rows, le_rhs = [], [], [], []
            for mono_str in universe:
                row = [lem.get(mono_str, Fraction(0)) for lem in all_lemmas]
                bound = poly.get(mono_str, Fraction(0))
                if is_bad(mono_str):
                    eq_rows.append(row)
                    eq_rhs.append(bound)
                else:
                    le_rows.append(row)
                    le_rhs.append(bound)
            need = max(0, n_vars - len(eq_rows))
            candidates = []
            solved_eq = _rref_solve(eq_rows, eq_rhs, n_vars) if eq_rows else \
                ([Fraction(0)] * n_vars, [[Fraction(1) if i == j else Fraction(0)
                                            for i in range(n_vars)] for j in range(n_vars)])
            if solved_eq is not None:
                particular, _basis = solved_eq
                candidates.append(particular)
                # 用不等式中的若干条补紧到顶点（变量过多时跳过枚举防爆炸）
                for tight in (_combos(range(len(le_rows)), min(need, len(le_rows)))
                              if need <= 6 else []):
                    rows = eq_rows + [le_rows[i] for i in tight]
                    rhs = eq_rhs + [le_rhs[i] for i in tight]
                    solved2 = _rref_solve(rows, rhs, n_vars)
                    if solved2 is not None:
                        candidates.append(solved2[0])
            for coeffs in candidates:
                if time.monotonic() > deadline:
                    return None
                if any(c < 0 for c in coeffs[len(eq_lemmas):]):
                    continue
                remainder = dict(poly)
                for coeff, lemma in zip(coeffs, all_lemmas):
                    if coeff:
                        remainder = add(remainder, lemma, -coeff)
                if not _coeff_ok(remainder, domains):
                    continue
                return {'ge_subset': list(ge_subset), 'coeffs': coeffs,
                        'remainder': remainder}
    return None


def _try_nt_kernel(problem, deadline, mode):
    """把 ≠ 目标转成假设方程后交给数论内核饱和，推出 false 即胜。"""
    if problem.domain not in ('integer', 'positive', 'natural'):
        return None
    from .ntkernel import prove_fact
    # 域与核验器 _initial_domains 逐字一致，不得把实数非负域强转为整数域
    domains = dict(_initial_domains(problem))
    givens = [{'kind': 'eq', 'poly': encode_poly(problem.goal.fact.p)}]
    for statement in problem.given:
        if statement.fact.op in ('>=', '>'):
            givens.append({'kind': 'ge', 'poly': encode_poly(statement.fact.p)})
        elif statement.fact.op == '=':
            givens.append({'kind': 'eq', 'poly': encode_poly(statement.fact.p)})
    remaining = deadline - time.monotonic()
    if remaining <= 0:
        return None
    result = prove_fact({'kind': 'false'}, givens, domains,
                        time_budget=min(20.0, remaining), mode=mode)
    if result['status'] != 'proved':
        return None
    return {'rule': 'nt_kernel', 'kernel_cert': result['certificate']}


_RESULT_CACHE = {}



def _try_bidir_kernel(problem, deadline, mode='D'):
    """双向搜索尝试：!= 目标推理 false，>= 目标推理对应 ge 事实。"""
    from .bidir import prove_bidir
    domains = dict(_initial_domains(problem))
    givens = []
    for statement in problem.given:
        if statement.fact.op == '=':
            givens.append({'kind': 'eq', 'poly': encode_poly(statement.fact.p)})
        elif statement.fact.op in ('>=', '>'):
            givens.append({'kind': 'ge', 'poly': encode_poly(statement.fact.p)})
    op = problem.goal.fact.op
    remaining = max(0.5, deadline - time.monotonic())
    if op == '!=':
        all_givens = [{'kind': 'eq', 'poly': encode_poly(problem.goal.fact.p)}] + givens
        result = prove_bidir({'kind': 'false'}, all_givens, domains,
                             time_budget=remaining, mode=mode)
        if result['status'] == 'proved':
            return {'rule': 'nt_kernel', 'kernel_cert': result['certificate']}
    elif op == '>=':
        target = {'kind': 'ge', 'poly': encode_poly(problem.goal.fact.p)}
        result = prove_bidir(target, givens, domains,
                             time_budget=remaining, mode=mode)
        if result['status'] == 'proved':
            return {'rule': 'nt_kernel_ge', 'kernel_cert': result['certificate']}
    return None


def prove_unified(goal, given='', domain='real', time_budget=25.0, level='C', *,
                  lemma_bank=None, lemma_mode='hybrid', lemma_trace=None,
                  lemma_residual=False, lemma_ranker=None, lemma_batch=None,
                  lemma_reduce=False, lemma_match=False, descent_rules=GENERIC_RULES,
                  node_budget=2048, witness_budget=96, exists_budget=None,
                  quantifier_budget=None, poly_factor=False, poly_order=False):
    """C 模式显式传入引理库时先尝试跨题组合。引理库由调用者训练，搜索只读。

    descent_rules 仅限定通用递降子证明，随缓存键与独立核验传递。
    lemma_trace 为普通 list 时透传给辅助引理搜索追加 candidate/combination/
    finished 事件; 为 None 时不记录, 无引理库的回退路径不写轨迹。
    lemma_reduce 在等式消元后找新引理，lemma_match 优先匹配库中的多项平方。
    lemma_residual/lemma_ranker/lemma_batch 透传给辅助搜索（默认全关，
    保持原顺序与统计口径）；显式 lemma_batch 时 stats 另含 residual_used/
    ranked，且辅助搜索失败回退后仍保留实际值。
    """
    descent_rules = frozenset(GENERIC_RULES if descent_rules is None else descent_rules)
    if isinstance(given, (tuple, list)) and all(isinstance(g, str) for g in given):
        given = '\n'.join(given)
    from .qformula import arithmetic_context, quantified_context
    context = quantified_context(goal, given)
    if context is not None:
        from .qsearch import prove
        result = prove(goal, context, domain, time_budget,
                       descent_rules=descent_rules,
                       node_budget=node_budget, witness_budget=witness_budget,
                       exists_budget=exists_budget,
                       quantifier_budget=quantifier_budget,
                       poly_factor=poly_factor, poly_order=poly_order)
        stats = result['stats']
        stats.update(tactic='quantified', tactics=['quantified'], elapsed_s=stats['time'],
                     lemmas_proved=0, lemma_candidates_tried=0)
        return result
    if lemma_bank is not None and level != 'C':
        raise ValueError('跨题引理仅适用于 C 模式')
    if lemma_batch is not None and (type(lemma_batch) is not int or lemma_batch <= 0):
        raise ValueError('lemma_batch 必须为正整数或 None')
    started = time.monotonic()
    deadline = started + time_budget
    stats = {'tactics': [], 'lemmas_proved': 0, 'lemma_candidates_tried': 0}
    if lemma_batch is not None:
        stats.update(residual_used=0, ranked=0)

    def remaining():
        return max(0.0, deadline - time.monotonic())

    # 普通原题先轻量尝试算术能力。两套完整递降白名单均可用，消融时跳过，
    # 以免改变消融/引理库语义。try_arithmetic 返回 None 时回退旧证明器。
    arithmetic_eligible = (
        level == 'C' and lemma_bank is None and lemma_mode == 'hybrid'
        and lemma_trace is None and not lemma_residual and lemma_ranker is None
        and lemma_batch is None and not lemma_reduce and not lemma_match
        and descent_rules in (GENERIC_RULES, CONSTRUCTIVE_RULES))
    if arithmetic_eligible and arithmetic_context(goal, given, domain):
        budget = min(1.0, remaining())
        if budget > 0:
            from .qsearch import try_arithmetic
            arith = try_arithmetic(goal, given, domain, time_budget=budget,
                                   poly_factor=poly_factor, poly_order=poly_order)
            if arith is not None:
                try:
                    verify(goal, arith['certificate'], given, domain,
                           descent_rules=descent_rules)
                except InvalidProof:
                    pass
                else:
                    arith_stats = dict(arith['stats'])
                    arith_stats.update(
                        tactic='arithmetic', tactics=['arithmetic'],
                        lemmas_proved=0, lemma_candidates_tried=0,
                        elapsed_s=round(time.monotonic() - started, 3))
                    return {'status': arith['status'],
                            'certificate': arith['certificate'],
                            'stats': arith_stats}

    def finish(status, node, tactic):
        if node is None:
            return {'status': 'unknown', 'certificate': None,
                    'stats': {**stats, 'elapsed_s': round(time.monotonic() - started, 3)}}
        cert = {'goal': problem.goal.source, 'given': problem.header()['given'],
                'domain': problem.domain, 'proof': node}
        try:
            verify(goal, cert, given, domain, descent_rules=descent_rules)
        except Exception as error:
            return {'status': 'unknown', 'certificate': None,
                    'stats': {**stats, 'reason': f'统一核验未通过：{error}', 'tactic': tactic,
                              'elapsed_s': round(time.monotonic() - started, 3)}}
        import json as _json
        return {'status': status, 'certificate': cert,
                'stats': {**stats, 'tactic': tactic,
                          'cert_bytes': len(_json.dumps(cert).encode()),
                          'elapsed_s': round(time.monotonic() - started, 3)}}

    try:
        problem = parse_problem(goal, given, domain)
    except Exception as error:
        return {'status': 'unknown', 'certificate': None,
                'stats': {**stats, 'reason': str(error)}}
    if problem.sums:
        return {'status': 'unknown', 'certificate': None,
                'stats': {**stats, 'reason': '不支持求和命题'}}
    if lemma_bank is not None:
        from .lemma_search import search
        # 在读取旧结果缓存前独立尝试，库引导的证明不写回任何共享缓存。
        stop = started + min(1.0, time_budget / 3)
        sink = None
        if lemma_batch is not None:
            sink = {'residual_used': 0, 'ranked': 0, 'lemma_candidates_tried': 0}
        found = search(problem, lemma_bank, deadline=stop, mode=lemma_mode,
                       lemma_trace=lemma_trace, lemma_residual=lemma_residual,
                       lemma_ranker=lemma_ranker, lemma_batch=lemma_batch,
                       lemma_reduce=lemma_reduce, lemma_match=lemma_match,
                       _stats_sink=sink)
        if found is not None:
            node, evidence = found
            stats.update(evidence)
            stats['tactics'].append('auxiliary')
            return finish('proved', node, 'auxiliary')
        # 保留旧入口的回退路径，重新传入剩余预算，不把回退计作迁移。
        fallback = prove_unified(goal, given, domain, remaining(), level, descent_rules=descent_rules)
        if sink is not None:
            fallback['stats'].update(sink)
        return fallback

    # 缓存严格按策略（level）隔离：禁止跨策略复用结果污染消融归因（补充第 7 项）
    # 显式批次仅增统计字段（无引理库时不改证明），按批次有无分开避免字段污染。
    cache_key = (goal, given, domain, level, lemma_batch is not None, descent_rules)
    if cache_key in _RESULT_CACHE:
        # 调用者可能修改证书或统计。首次返回与每次命中均不共享嵌套对象。
        cached = deepcopy(_RESULT_CACHE[cache_key])
        cached['stats']['cache_hit'] = True
        return cached

    def done(result):
        if result['status'] in ('proved', 'disproved'):
            _RESULT_CACHE[cache_key] = deepcopy(result)
        return result

    # A：第五阶段引擎（预留少量预算给后续战术）
    a_budget = time_budget if level == 'A' else max(1.0, time_budget - 5.0)
    a_result = prove_proposition(goal, given, domain, time_budget=a_budget)
    stats['tactics'].append('phase5')
    if a_result['status'] in ('proved', 'disproved'):
        cert = a_result['certificate']
        return done({'status': a_result['status'], 'certificate': cert,
                     'stats': {**stats, 'tactic': 'phase5',
                               'cert_bytes': a_result['stats'].get('cert_bytes'),
                               'elapsed_s': round(time.monotonic() - started, 3)}})
    if level == 'A':
        return done({'status': 'unknown', 'certificate': None,
                     'stats': {**stats, 'elapsed_s': round(time.monotonic() - started, 3)}})

    domains = _initial_domains(problem)
    poly = problem.goal.fact.p
    op = problem.goal.fact.op
    # B：加权 AM-GM / 缩放 / 通用递降
    if op == '>=':
        node = _try_wamgm(poly, domains, deadline)
        if node is not None:
            stats['tactics'].append('wamgm')
            return done(finish('proved', node, 'wamgm'))
    if op == '!=':
        node = _try_scaling(problem, poly, domains, deadline)
        if node is not None:
            stats['tactics'].append('scaling')
            return done(finish('proved', node, 'scaling'))
        node = _try_descent(problem, deadline,
                            'all' if level == 'C' else 'rhs', descent_rules)
        if node is not None:
            stats['tactics'].append('descent')
            return done(finish('proved', node, 'descent'))
        node = _try_nt_kernel(problem, deadline,
                              'C' if level == 'C' else 'B')
        if node is not None:
            stats['tactics'].append('nt_kernel')
            return done(finish('proved', node, 'nt_kernel'))
    if level == 'B':
        return done({'status': 'unknown', 'certificate': None,
                     'stats': {**stats, 'elapsed_s': round(time.monotonic() - started, 3)}})
    if level == 'D':
        node = _try_bidir_kernel(problem, deadline, 'D')
        if node is not None:
            stats['tactics'].append('bidir')
            return done(finish('proved', node, 'bidir'))

    # C：自动辅助引理发现
    stats['tactics'].append('lemma_discovery')
    givens_eq = [s.fact.p for s in problem.given if s.fact.op == '=']
    candidates = _lemma_candidates(poly, givens_eq, domains) if op == '>=' else []
    points = _sample_points(problem, domains)
    proven_ge, proven_eq = [], []
    for cand_poly, cand_op in candidates[:60]:
        if time.monotonic() > deadline:
            break
        if cand_op == '>=' and len(proven_ge) >= 12:
            continue
        if cand_op == '=' and len(proven_eq) >= 8:
            continue
        if len(proven_ge) >= 12 and len(proven_eq) >= 8:
            break
        stats['lemma_candidates_tried'] += 1
        if cand_op == '>=' and points:
            if any(evaluate(cand_poly, env) < 0 for env in points):
                continue
        proof_node = _prove_lemma(cand_poly, cand_op, problem, domains, deadline)
        if proof_node is None:
            continue
        if cand_op == '=':
            proven_eq.append((cand_poly, proof_node))
        else:
            proven_ge.append((cand_poly, proof_node))
    stats['lemmas_proved'] = len(proven_ge) + len(proven_eq)
    # C1：等式引理回灌后重试第五阶段引擎
    if proven_eq and remaining() > 1:
        aug_given = ','.join([s.source for s in problem.given]
                             + [show(p) + '=0' for p, _n in proven_eq])
        retry = prove_proposition(goal, aug_given, domain,
                                  time_budget=max(1.0, remaining() * 0.5))
        if retry['status'] == 'proved':
            node = retry['certificate']['proof']
            for lemma_poly, lemma_node in reversed(proven_eq):
                node = {'rule': 'lemma', 'lemma_poly': encode_poly(lemma_poly),
                        'lemma_op': '=', 'lemma_proof': lemma_node, 'child': node}
            return done(finish('proved', node, 'lemma_retry'))
    # C2：引理组合（等式系数自由、不等式系数非负、余项由引擎证书认证）
    if op == '>=' and (proven_ge or proven_eq or givens_eq):
        eq_polys = list(givens_eq) + [p for p, _n in proven_eq]
        ge_polys = [p for p, _n in proven_ge]
        combo = _find_combo(poly, domains, ge_polys, eq_polys, deadline)
        if combo is not None:
            remainder_cert = _Engine(deadline)._try_leaf(combo['remainder'], domains)
            if remainder_cert is not None:
                eq_coeffs = combo['coeffs'][:len(eq_polys)]
                subset = combo['ge_subset']
                sub_coeffs = combo['coeffs'][len(eq_polys):]
                node = {'rule': 'lemma_combo',
                        'eq_coeffs': [str(c) for c in eq_coeffs],
                        'ge_coeffs': [str(c) for c in sub_coeffs],
                        'remainder_poly': encode_poly(combo['remainder']),
                        'remainder_cert': remainder_cert}
                used_ge = [(ge_polys[i], proven_ge[i][1]) for i in subset]
                for lemma_poly, lemma_node in reversed(used_ge):
                    node = {'rule': 'lemma', 'lemma_poly': encode_poly(lemma_poly),
                            'lemma_op': '>=', 'lemma_proof': lemma_node, 'child': node}
                for lemma_poly, lemma_node in reversed(proven_eq):
                    node = {'rule': 'lemma', 'lemma_poly': encode_poly(lemma_poly),
                            'lemma_op': '=', 'lemma_proof': lemma_node, 'child': node}
                return done(finish('proved', node, 'lemma_combo'))
    return done({'status': 'unknown', 'certificate': None,
                 'stats': {**stats, 'elapsed_s': round(time.monotonic() - started, 3)}})
