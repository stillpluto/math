"""通用数论搜索：把 is_prime/gcd/divides 前提化为可由 qcheck 重放的证明节点。

接口（供 qsearch 主搜索接入）：
- direct(prover, gamma, params, goal) -> proof dict 或 None：
  常值谓词 predicate_value、定义展开 definition/unfold、素数下界 prime_bound、
  素数分解 prime_split（含 p=a*b 等式代入、因子=1 的 Or 结论及合数矛盾）、
  eq_combination、incompatible、整除 divides_intro 与 gcd 的整除投影 gcd_divides
  （字段 rule/ref/index，index=0 投影 t|a、1 投影 t|b；t 为正整数常数时
  结论为 atom(a,'|',t)，否则为 predicate('divides', t, a)）。
- facts(prover, gamma, params, goal) -> (formula, node) 生成器：
  只产生与当前 goal 变量相关、且经核验的中间公式供主程序 cut，
  跳过 goal 本身与 gamma 已有公式，避免重复和无关展开。

prover 为鸭子类型：需 domain、deadline（time.monotonic 绝对时刻或 None）、
atom_proof(gamma, params, goal)；可选 search(gamma, params, goal) 供 unfold。
正性证明先用 prover.atom_proof，失败再用 qorder_search.prove_positive。
所有返回节点都先用 qcheck._Verifier 自检，搜索失败只返回 None；
prover 的 _Budget/_Timeout 等控制流异常不捕获、直接向上抛出。
展开只在结论形状匹配时进行（definition/unfold），facts 不产无关全展开：
gcd/is_prime 前提只产投影/下界/分解析取，divides 前提仅在 goal 为
alpha-匹配的 Exists 时产其小展开。不按题目、变量名或特定常数分派。
"""
from __future__ import annotations

import time
from fractions import Fraction

from .qlinear import solve as _solve
from .statement import DOMAINS, add, mono, mul, scale
from .qformula import (And, Atom, Exists, FalseF, ForAll, Imp, Not, Or, Predicate,
                       atom, expand_predicate, formula_to_json, free_vars,
                       poly_to_json, poly_vars, predicate)
from .qshift_search import _Deadline, _divide, factor_pairs

_MAX_GAMMA = 512
_MAX_PRIME_PAIRS = 48
_MAX_QUOTIENTS = 64
_MAX_EQ_PREMISES = 24


# ---------------- 基础工具 ----------------

def _norm(p):
    return {k: Fraction(v) for k, v in dict(p).items() if v}


def _key(p):
    return tuple(sorted(_norm(p).items()))


def _integral(p):
    return all(v.denominator == 1 for v in _norm(p).values())


def _vars_ok(p, params):
    return set(poly_vars(p)) <= set(params)


def _deadline(prover):
    dl = getattr(prover, 'deadline', None)
    return dl if isinstance(dl, (int, float)) and not isinstance(dl, bool) else None


def _expired(prover):
    dl = _deadline(prover)
    return dl is not None and time.monotonic() >= dl


def _domain(prover):
    d = getattr(prover, 'domain', None)
    return d if isinstance(d, str) and d in DOMAINS else None


def _prepare(prover, gamma, params, goal):
    if _expired(prover):
        return None
    domain = _domain(prover)
    if domain is None or domain == 'real':
        return None
    if not isinstance(gamma, (tuple, list)) or isinstance(gamma, (str, bytes)):
        return None
    gamma = tuple(gamma)
    if len(gamma) > _MAX_GAMMA:
        return None
    if params is None:
        ordered = []
        for f in list(gamma) + [goal]:
            for v in free_vars(f):
                if v not in ordered:
                    ordered.append(v)
        params = tuple(ordered)
    else:
        params = tuple(params)
    return domain, gamma, params


def _accepts(node, gamma, params, goal, domain):
    """用 qcheck._Verifier 重放自检（职责归 qcheck，本模块不复制其判定）。"""
    if node is None:
        return False
    try:
        from . import qcheck
        # qcheck 多数 handler 成功时隐式返回 None、失败抛 ValueError；
        # 以未抛错且非 False 为通过。_Budget/_Timeout 不在此捕获。
        return qcheck._Verifier(domain).verify_node(node, gamma, params, goal) is not False
    except (_Deadline, ArithmeticError, KeyError, TypeError, ValueError):
        return False


def _divide_exact(P, A):
    """P/A 整除时返回商（经乘法复核），否则 None。"""
    P, A = _norm(P), _norm(A)
    if not A:
        return None
    q = _divide(P, A)
    return q if q is not None and mul(A, q) == P else None


def _atom_proof(prover, gamma, params, goal):
    fn = getattr(prover, 'atom_proof', None)
    if not callable(fn) or _expired(prover):
        return None
    # 不捕获异常：prover 的 _Budget/_Timeout 必须向上抛出，由主搜索统一处理
    return fn(gamma, params, goal)


def _positive_proof(prover, gamma, params, poly, domain):
    """证明 Atom(poly,'>')：先 atom_proof，后 qorder_search.prove_positive。

    结果按 (gamma, params, poly, domain) 缓存在 prover 实例上（非全局），
    避免主搜索反复调用时重复昂贵的正性搜索。
    """
    poly = _norm(poly)
    if not poly or not _integral(poly) or not _vars_ok(poly, params):
        return None
    cache = getattr(prover, '_qprime_positive_cache', {})
    key = (gamma, params, _key(poly), domain)
    if key not in cache:
        cache[key] = _positive_proof_inner(prover, gamma, params, poly, domain)
    return cache[key]


def _positive_proof_inner(prover, gamma, params, poly, domain):
    goal = atom(poly, '>')
    proof = _atom_proof(prover, gamma, params, goal)
    if proof is not None and _accepts(proof, gamma, params, goal, domain):
        return proof
    if _expired(prover):
        return None
    from .qorder_search import prove_positive
    proof = prove_positive(poly, gamma, domain, deadline=_deadline(prover))
    if proof is not None and _accepts(proof, gamma, params, goal, domain):
        return proof
    return None


def _eq_refs(gamma, params):
    out = []
    for i, g in enumerate(gamma):
        if isinstance(g, Atom) and g.op == '=' and g.modulus == 0 and _vars_ok(g.p, params):
            out.append((i, _norm(g.p)))
    return out


def _eq_combination(gamma, params, target):
    """eq_combination 节点：单前提多项式倍式，或多前提常数倍组合。"""
    target = _norm(target)
    if not _vars_ok(target, params):
        return None
    refs = _eq_refs(gamma, params)
    if not refs:
        return None
    # 单前提：target = multiplier * E_i
    for i, e in refs[:_MAX_EQ_PREMISES]:
        if not e:
            continue
        mult = _divide_exact(target, e)
        if mult is not None and _vars_ok(mult, params):
            node = {'rule': 'eq_combination',
                    'terms': [{'ref': i, 'multiplier': poly_to_json(mult)}]}
            return node
    # 代入第二个等式，例如从 P=U*V 与 V=1 推出 P=U。
    for i, e in refs[:_MAX_EQ_PREMISES]:
        if not e:
            continue
        for k in (1, -1):
            rest = add(target, e, -k)
            for j, h in refs[:_MAX_EQ_PREMISES]:
                if i == j or not h:
                    continue
                q = _divide_exact(rest, h)
                if q is not None:
                    return {'rule': 'eq_combination', 'terms': [
                        {'ref': i, 'multiplier': {'': str(k)}},
                        {'ref': j, 'multiplier': poly_to_json(q)}]}
    if not target:
        i = refs[0][0]
        return {'rule': 'eq_combination',
                'terms': [{'ref': i, 'multiplier': {}}]}
    # 常数倍组合：sum c_j E_j = target（精确线性求解）
    use = refs[:_MAX_EQ_PREMISES]
    universe = sorted(set(target) | {k for _, e in use for k in e})
    if len(universe) > 80:
        use = [(i, e) for i, e in use if set(e) & set(target)]
        universe = sorted(set(target) | {k for _, e in use for k in e})
    if not use or len(universe) > 80:
        return None
    rows = [[e.get(u, Fraction(0)) for _, e in use] for u in universe]
    rhs = [target.get(u, Fraction(0)) for u in universe]
    sol = _solve(rows, rhs)
    if sol is None:
        return None
    terms = [{'ref': use[j][0], 'multiplier': poly_to_json({'': sol[j]})}
             for j in range(len(use)) if sol[j]]
    if not terms or len(terms) > 32:
        return None
    # 复核
    total = {}
    by_ref = dict(use)
    for t in terms:
        total = add(total, mul(by_ref[t['ref']],
                               {k: Fraction(v) for k, v in t['multiplier'].items()}))
    return {'rule': 'eq_combination', 'terms': terms} if total == target else None


def _equation_proof(prover, gamma, params, target_poly, domain):
    """证明 Atom(target,'=')：atom_proof 优先，其次 eq_combination。"""
    goal = atom(_norm(target_poly), '=')
    if not _vars_ok(goal.p, params):
        return None
    proof = _atom_proof(prover, gamma, params, goal)
    if proof is not None and _accepts(proof, gamma, params, goal, domain):
        return proof
    node = _eq_combination(gamma, params, goal.p)
    if node is not None and _accepts(node, gamma, params, goal, domain):
        return node
    return None


# ---------------- gcd 整除投影 ----------------

def _gcd_expected(premise, index):
    a, b, t = premise.polys
    chosen = (a, b)[index]
    if set(t) == {''} and t.get('', Fraction(0)).denominator == 1 and t[''] > 0:
        return atom(chosen, '|', int(t['']))
    return predicate('divides', t, chosen)


def _gcd_projections(gamma, goal):
    """goal 为投影结论时产出 gcd_divides 节点。"""
    for i, g in enumerate(gamma):
        if not (isinstance(g, Predicate) and g.name == 'gcd' and len(g.polys) == 3):
            continue
        for idx in (0, 1):
            if goal == _gcd_expected(g, idx):
                yield {'rule': 'gcd_divides', 'ref': i, 'index': idx}


# ---------------- 素数分解 ----------------

def _prime_goal_factors(goal):
    if isinstance(goal, Or) and isinstance(goal.left, Atom) and isinstance(goal.right, Atom) \
            and goal.left.op == '=' and goal.right.op == '=':
        return add(dict(goal.left.p), {'': Fraction(1)}), add(dict(goal.right.p), {'': Fraction(1)})
    return None


def _prime_pairs(prover, gamma, params, p, goal):
    """候选 (A,B)（有序）来源：goal 析取、p 的因式分解、等式前提代入后的因式分解。"""
    pairs, seen = [], set()

    def push(A, B):
        A, B = _norm(A), _norm(B)
        if not A or not B or len(pairs) >= _MAX_PRIME_PAIRS:
            return
        if not (_integral(A) and _integral(B) and _vars_ok(A, params) and _vars_ok(B, params)):
            return
        key = (_key(A), _key(B))
        if key not in seen:
            seen.add(key)
            pairs.append((A, B))

    gf = _prime_goal_factors(goal)
    if gf is not None:
        push(*gf)
    try:
        for A, B in factor_pairs(dict(p), deadline=_deadline(prover)):
            push(A, B)
    except (ArithmeticError, TypeError, ValueError):
        pass
    if _expired(prover):
        return pairs
    eqs = _eq_refs(gamma, params)
    pvars = set(poly_vars(p))
    for _i, e in eqs[:_MAX_EQ_PREMISES]:
        if _expired(prover):
            break
        if not (set(poly_vars(e)) & pvars or (gf and set(poly_vars(e)) & (set(poly_vars(gf[0])) | set(poly_vars(gf[1]))))):
            continue
        # 优先消去原素数项，避免对仍含该项的无关多项式反复试分解。
        for X in sorted((add(p, e, -1), add(p, e, 1)), key=len):
            if not X:
                continue
            try:
                for A, B in factor_pairs(X, deadline=_deadline(prover)):
                    push(A, B)
            except (ArithmeticError, TypeError, ValueError):
                continue
    return pairs


def _prime_split_node(prover, gamma, params, ref, p, A, B, domain):
    pa = _positive_proof(prover, gamma, params, A, domain)
    if pa is None:
        return None
    pb = _positive_proof(prover, gamma, params, B, domain)
    if pb is None:
        return None
    eq = _equation_proof(prover, gamma, params, add(p, mul(A, B), -1), domain)
    if eq is None:
        return None
    return {'rule': 'prime_split', 'ref': ref,
            'factors': [poly_to_json(A), poly_to_json(B)],
            'positive': [pa, pb], 'equation': eq}


def _prime_split_formula(A, B):
    return Or(atom(add(A, {'': Fraction(1)}, -1), '='),
              atom(add(B, {'': Fraction(1)}, -1), '='))


def _false_via_prime(prover, gamma, params, domain):
    """合数矛盾：prime_split 析取的每个因子=1 分支在扩展 gamma 中均可证伪。"""
    for i, g in enumerate(gamma):
        if _expired(prover):
            return None
        if not (isinstance(g, Predicate) and g.name == 'is_prime'):
            continue
        (p,) = g.polys
        for A, B in _prime_pairs(prover, gamma, params, p, None):
            if any(f == {'': Fraction(1)} for f in (A, B)):
                continue
            node = _prime_split_node(prover, gamma, params, i, p, A, B, domain)
            if node is None:
                continue
            formula = _prime_split_formula(A, B)
            branches = []
            for side in (formula.left, formula.right):
                ext = gamma + (side,)
                proof = _false_proof(prover, ext, params, domain, allow_prime=False)
                if proof is None:
                    branches = None
                    break
                branches.append(proof)
            if branches is not None:
                node = {'rule': 'or_elim', 'formula': formula_to_json(formula),
                        'premise': node, 'left': branches[0], 'right': branches[1]}
                if _accepts(node, gamma, params, FalseF(), domain):
                    return node
    return None


def _incompatible_node(prover, gamma, params, domain):
    """等式前提 E=0 而 E>0 可证时，用 incompatible 证 FalseF。"""
    for i in reversed(range(len(gamma))):
        g = gamma[i]
        if not (isinstance(g, Atom) and g.op == '=' and g.modulus == 0):
            continue
        E = _norm(g.p)
        if not E:
            continue
        proof = _positive_proof(prover, gamma, params, E, domain)
        if proof is None:
            continue
        node = {'rule': 'incompatible', 'ref': i, 'proof': proof}
        if _accepts(node, gamma, params, FalseF(), domain):
            return node
    return None


def _false_proof(prover, gamma, params, domain, allow_prime=True):
    if allow_prime:
        via_prime = _false_via_prime(prover, gamma, params, domain)
        if via_prime:
            return via_prime
    proof = _atom_proof(prover, gamma, params, FalseF())
    if proof is not None and _accepts(proof, gamma, params, FalseF(), domain):
        return proof
    node = _incompatible_node(prover, gamma, params, domain)
    if node is not None:
        return node
    return None


# ---------------- 整除引进 ----------------

def _quotient_candidates(prover, gamma, params, d, c):
    out, seen = [], set()

    def push(q):
        q = _norm(q)
        if len(out) >= _MAX_QUOTIENTS or _key(q) in seen:
            return
        if not _integral(q) or not _vars_ok(q, params):
            return
        seen.add(_key(q))
        out.append(q)

    exact = _divide_exact(c, d)
    if exact is not None:
        push(exact)
    for _i, e in _eq_refs(gamma, params)[:_MAX_EQ_PREMISES]:
        if _expired(prover):
            break
        for num in (add(c, e, -1), add(c, e, 1), add(e, c, 1), add(e, c, -1)):
            q = _divide_exact(num, d)
            if q is not None:
                push(q)
        for X in (add(c, e, -1), add(c, e, 1)):
            try:
                for A, B in factor_pairs(X, deadline=_deadline(prover)):
                    if A == d:
                        push(B)
                    if B == d:
                        push(A)
            except (ArithmeticError, TypeError, ValueError):
                continue
    try:
        for A, B in factor_pairs(c, deadline=_deadline(prover)):
            if A == d:
                push(B)
            elif B == d:
                push(A)
            else:
                qa = _divide_exact(A, d)
                if qa is not None:
                    push(mul(qa, B))
                qb = _divide_exact(B, d)
                if qb is not None:
                    push(mul(qb, A))
    except (ArithmeticError, TypeError, ValueError):
        pass
    for cand in ({}, {'': Fraction(1)}, {'': Fraction(-1)}):
        push(cand)
    for v in params:
        push(mono(v))
        push(scale(mono(v), -1))
    monos = set()
    for src in (c, d):
        monos |= set(src)
    for _i, e in _eq_refs(gamma, params)[:_MAX_EQ_PREMISES]:
        monos |= set(e)
    for m in sorted(monos):
        if m:
            push({m: Fraction(1)})
            push({m: Fraction(-1)})
    return out


def _divides_node(prover, gamma, params, goal, domain):
    if isinstance(goal, Predicate) and goal.name == 'divides' and len(goal.polys) == 2:
        d, c = (_norm(goal.polys[0]), _norm(goal.polys[1]))
    elif isinstance(goal, Atom) and goal.op == '|' and goal.modulus > 0:
        d, c = {'': Fraction(goal.modulus)}, _norm(goal.p)
    else:
        return None
    if not (_integral(d) and _integral(c)):
        return None
    for q in _quotient_candidates(prover, gamma, params, d, c):
        if _expired(prover):
            return None
        eq = _equation_proof(prover, gamma, params, add(c, mul(d, q), -1), domain)
        if eq is None:
            continue
        node = {'rule': 'divides_intro', 'quotient': poly_to_json(q), 'equation': eq}
        if _accepts(node, gamma, params, goal, domain):
            return node
    return None


_EXPANSION_TOP = {'divides': Exists, 'is_prime': And, 'gcd': Or}


def _definition_node(gamma, params, goal, domain):
    """仅当 goal 顶层形状与某谓词展开一致时才计算该展开（避免无关全展开）。"""
    for i, g in enumerate(gamma):
        if not isinstance(g, Predicate):
            continue
        top = _EXPANSION_TOP.get(g.name)
        if top is None or not isinstance(goal, top):
            continue
        try:
            expanded = expand_predicate(g, domain, params)
        except (ArithmeticError, TypeError, ValueError):
            continue
        if expanded == goal:
            node = {'rule': 'definition', 'ref': i}
            if _accepts(node, gamma, params, goal, domain):
                return node
    return None


def _unfold_node(prover, gamma, params, goal, domain):
    """仅 divides 展开为小 Exists 时才 unfold；gcd/is_prime 的全展开不尝试。"""
    if not (isinstance(goal, Predicate) and goal.name == 'divides'):
        return None
    search = getattr(prover, 'search', None)
    if not callable(search) or _expired(prover):
        return None
    if getattr(prover, '_qprime_unfold_active', False):
        return None
    try:
        expanded = expand_predicate(goal, domain, params)
    except (ArithmeticError, TypeError, ValueError):
        return None
    try:
        prover._qprime_unfold_active = True
        proof = next(iter(search(gamma, params, expanded)), None)
    finally:
        # _Timeout/_Budget 不捕获：finally 复位保护标志后继续向上抛出
        try:
            prover._qprime_unfold_active = False
        except (AttributeError, TypeError):
            pass
    if proof is None:
        return None
    node = {'rule': 'unfold', 'proof': proof}
    return node if _accepts(node, gamma, params, goal, domain) else None


def _exists_alpha_match(expanded, goal):
    """expanded（divides 的 Exists 展开）与 goal 是否仅绑定变量名不同。

    divides 展开体为 Atom 等式多项式；把展开绑定变量改名为 goal 的绑定
    变量后与 goal 体逐项比较。goal 绑定变量已在体中自由出现则不匹配（捕获）。
    """
    if not (isinstance(expanded, Exists) and isinstance(goal, Exists)):
        return False
    e, k = expanded.var, goal.var
    body = expanded.body
    if not (isinstance(body, Atom) and body.op == '=' and isinstance(goal.body, Atom)):
        return False
    if k != e and k in ''.join(body.p):
        return False
    renamed = {}
    for mono_key, coeff in body.p.items():
        renamed[''.join(sorted(k if ch == e else ch for ch in mono_key))] = coeff
    return goal.body.op == '=' and goal.body.p == renamed and goal.body.modulus == body.modulus


# ---------------- 对外接口 ----------------

def direct(prover, gamma, params, goal):
    """从 gamma/params 直接构造 goal 的可重放证明节点，失败返回 None。"""
    try:
        prepared = _prepare(prover, gamma, params, goal)
        if prepared is None:
            return None
        domain, gamma, params = prepared

        # 常值数论谓词（判定归 qcheck._predicate_value，本模块不复制）
        if isinstance(goal, Predicate):
            from .qcheck import _predicate_value
            if _predicate_value(goal, {}) is True:
                node = {'rule': 'predicate_value'}
                if _accepts(node, gamma, params, goal, domain):
                    return node

        # gcd 整除投影（Predicate divides 或常数模 Atom）
        for node in _gcd_projections(gamma, goal):
            if _accepts(node, gamma, params, goal, domain):
                return node

        # 定义展开结论（goal 恰为某谓词前提的展开）
        node = _definition_node(gamma, params, goal, domain)
        if node is not None:
            return node

        # 素数下界
        if isinstance(goal, Atom) and goal.op == '>' and goal.modulus == 0:
            for i, g in enumerate(gamma):
                if isinstance(g, Predicate) and g.name == 'is_prime':
                    (p,) = g.polys
                    if goal.p == add(p, {'': Fraction(1)}, -1):
                        node = {'rule': 'prime_bound', 'ref': i}
                        if _accepts(node, gamma, params, goal, domain):
                            return node

        # 素数分解析取
        if isinstance(goal, Or):
            gf = _prime_goal_factors(goal)
            if gf is not None:
                A, B = _norm(gf[0]), _norm(gf[1])
                for i, g in enumerate(gamma):
                    if _expired(prover):
                        return None
                    if not (isinstance(g, Predicate) and g.name == 'is_prime'):
                        continue
                    (p,) = g.polys
                    node = _prime_split_node(prover, gamma, params, i, p, A, B, domain)
                    if node is not None and _accepts(node, gamma, params, goal, domain):
                        return node

        # 矛盾（含 incompatible 与合数矛盾）
        if isinstance(goal, FalseF):
            return _false_proof(prover, gamma, params, domain)

        # 等式目标（eq_combination 兜底）
        if isinstance(goal, Atom) and goal.op == '=' and goal.modulus == 0:
            node = _equation_proof(prover, gamma, params, goal.p, domain)
            if node is not None and _accepts(node, gamma, params, goal, domain):
                return node

        # 整除引进（变量整除 Predicate 或常数模 Atom）
        node = _divides_node(prover, gamma, params, goal, domain)
        if node is not None:
            return node

        # divides 小展开兜底（有重入保护；_Budget/_Timeout 不捕获）
        return _unfold_node(prover, gamma, params, goal, domain)
    except (_Deadline, ArithmeticError, KeyError, TypeError, ValueError):
        return None


def facts(prover, gamma, params, goal):
    """产生与 goal 相关的 (formula, node) 中间事实供主程序 cut。

    只在公式自由变量与 goal 自由变量相交（goal=FalseF 时只产素数分解析取）
    时产出；跳过与 goal 相同或已在 gamma 中的公式，避免重复与无关展开。
    """
    try:
        prepared = _prepare(prover, gamma, params, goal)
        if prepared is None:
            return
        domain, gamma, params = prepared
        goal_vars = set() if isinstance(goal, FalseF) else set(free_vars(goal))
        emitted = set()

        def emit(formula, node):
            key = repr(formula_to_json(formula))
            if key in emitted or formula == goal or formula in gamma:
                return None
            if node is None or not _accepts(node, gamma, params, formula, domain):
                return None
            emitted.add(key)
            return formula, node

        for i, g in enumerate(gamma):
            if _expired(prover):
                return
            if not isinstance(g, Predicate):
                continue
            gvars = set(free_vars(g))
            relevant = isinstance(goal, FalseF) or bool(gvars & goal_vars)
            if g.name == 'is_prime':
                (p,) = g.polys
                if relevant and not isinstance(goal, FalseF):
                    bound = atom(add(p, {'': Fraction(1)}, -1), '>')
                    got = emit(bound, {'rule': 'prime_bound', 'ref': i})
                    if got is not None:
                        yield got
                # 素数分解析取：前提与 goal 相关（或 goal 为矛盾、或等式前提把
                # p 与 goal 变量连通，如 p=a*b 使 goal a=1 相关）时才枚举因子，
                # 避免无关前提触发 factor_pairs 的代入枚举
                pvars = set(poly_vars(p))
                linked = relevant
                if not linked and not isinstance(goal, FalseF):
                    for _g2 in gamma:
                        if isinstance(_g2, Atom) and _g2.op == '=':
                            ev = set(free_vars(_g2))
                            if ev & pvars and ev & goal_vars:
                                linked = True
                                break
                seen_pairs = set()
                for A, B in (_prime_pairs(prover, gamma, params, p, goal) if linked else ()):
                    if _expired(prover):
                        return
                    # 常数因子 1 给出恒真析取，对 cut 无信息，跳过
                    if _norm(A) == {'': Fraction(1)} or _norm(B) == {'': Fraction(1)}:
                        continue
                    pair_key = tuple(sorted((_key(A), _key(B))))
                    if pair_key in seen_pairs:
                        continue
                    seen_pairs.add(pair_key)
                    fvars = set(poly_vars(A)) | set(poly_vars(B))
                    if not (isinstance(goal, FalseF) or fvars & goal_vars):
                        continue
                    formula = _prime_split_formula(A, B)
                    if formula == goal or formula in gamma:
                        continue
                    node = _prime_split_node(prover, gamma, params, i, p, A, B, domain)
                    got = emit(formula, node)
                    if got is not None:
                        yield got
                # is_prime 全展开（∀u,v）不作为 facts 产出：direct 只在结论
                # 形状匹配时走 definition，facts 只给下界/分解析取等廉价实例
            elif g.name == 'gcd' and len(g.polys) == 3:
                if relevant and not isinstance(goal, FalseF):
                    for idx in (0, 1):
                        formula = _gcd_expected(g, idx)
                        if not (set(free_vars(formula)) & goal_vars):
                            continue
                        got = emit(formula, {'rule': 'gcd_divides', 'ref': i, 'index': idx})
                        if got is not None:
                            yield got
                    # gcd 全展开含嵌套 ∀ 与多重 ∃，不作为 facts 产出；
                    # 仅投影结论与 definition 结论匹配时由 direct 处理
            elif g.name == 'divides':
                # divides 展开只是单个 Exists：仅当 goal 本身是 alpha-匹配的
                # Exists（商见证问题）时才产出，避免对无关结论展开
                if relevant and isinstance(goal, Exists):
                    try:
                        expanded = expand_predicate(g, domain, params)
                    except (ArithmeticError, TypeError, ValueError):
                        expanded = None
                    if expanded is not None and _exists_alpha_match(expanded, goal):
                        got = emit(expanded, {'rule': 'definition', 'ref': i})
                        if got is not None:
                            yield got
    except (_Deadline, ArithmeticError, KeyError, TypeError, ValueError):
        return
