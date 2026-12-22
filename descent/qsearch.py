"""量化命题搜索器：目标驱动自然演绎 + 线性解/简单项见证枚举。

搜索器只产出候选证书；返回前用 qcheck 独立重放，核验失败永不冒充结论。
失败的见证尝试只是搜索失败，不是反例；disproved 只来自经核验的具体赋值。
"""
from __future__ import annotations

import time
from math import isfinite, lcm
from fractions import Fraction
from itertools import combinations, product
from string import ascii_letters

from .qlinear import solve as _solve
from .statement import DOMAINS, add, mono, power, scale
from .qformula import (Atom, And, Exists, FalseF, ForAll, Imp, Not, Or,
                       Predicate, compile_context, all_vars, atom, check_domain, children, formula_to_json, free_vars, is_quantifier_free,
                       parse_formula, parse_given, poly_to_json, poly_vars, prepare, subst)
from . import qcheck


class _Budget(Exception):
    pass


class _Timeout(Exception):
    pass


def _clash(gamma):
    """已得到的两个不相容原子可关闭任意分支。"""
    atoms = [(i, f) for i, f in enumerate(gamma) if isinstance(f, Atom) and f.op != '|']
    for i, g in atoms:
        if any(qcheck._facts_incompatible(g.p, g.op, h.p, h.op) for _, h in atoms):
            return {'rule': 'atom', 'evidence': {'method': 'combination',
                    'terms': [{'ref': i, 'coeff': '1'}], 'squares': [], 'offset': '0'}}


def _domain_ok_obvious(term, domain):
    if domain == 'natural':
        return all(v >= 0 for v in term.values()), True
    if domain == 'positive':
        return (bool(term) and all(v >= 0 for v in term.values())
                and any(v > 0 for v in term.values())), True
    return True, False


class _Prover:
    def __init__(self, domain, deadline, node_budget=2048, witness_budget=96):
        self.domain = domain
        self.deadline = deadline
        self.nodes = 0
        self.candidates = 0
        self.node_budget = node_budget
        self.witness_budget = witness_budget
        self._atom_cache = {}
        self._qprime_positive_cache = {}
        self._promotions = {}

    def _tick(self):
        if self.nodes >= self.node_budget:
            raise _Budget('node_budget')
        self.nodes += 1
        if time.monotonic() > self.deadline:
            raise _Timeout()

    def fresh(self, gamma, params, goal, extra=()):
        forbidden = set(params) | set(extra)
        for g in gamma:
            forbidden |= set(all_vars(g))
        forbidden |= set(all_vars(goal))
        for ch in ascii_letters:
            if ch not in forbidden:
                return ch
        return None

    # ---------- 原子求解（生成可重放证据） ----------
    def _square_candidates(self, gamma, params, goal):
        cand, seen = [], set()

        def push(p):
            p = {k: v for k, v in p.items() if v}
            key = tuple(sorted(p.items()))
            if p and key not in seen and len(cand) < 24:
                seen.add(key)
                cand.append(p)

        for v in params:
            push(mono(v))
        monos = set()
        for g in list(gamma) + [goal]:
            if isinstance(g, Atom):
                monos |= set(g.p)
        for m in sorted(monos):
            if m:
                push({m: Fraction(1)})
        for v in params:
            push(add(mono(v), {'': Fraction(1)}))
            push(add(mono(v), {'': Fraction(1)}, -1))
        for a, b in combinations(params, 2):
            push(add(mono(a), mono(b), -1))
            push(add(mono(a), mono(b)))
        # 目标本身的平方根候选：单项式原子给出其底
        if isinstance(goal, Atom) and len(goal.p) == 1:
            (m, c), = goal.p.items()
            if c == 1 and m and len(set(m)) == 1 and len(m) % 2 == 0:
                push({m[0] * (len(m) // 2): Fraction(1)})
        return cand

    def _combination_evidence(self, gamma, params, target, goal_for_check, accept=None):
        """求 target 多项式=组合（原子+域事实+平方+常数）的证据。

        accept(op_ev) 为真才采纳；否则继续枚举其他子集（首个代数解的方向可能不够强）。
        """
        # 变量规格: (kind, payload, sign) sign: 'free'|'nonneg'
        specs = []
        for i, g in enumerate(gamma):
            if isinstance(g, Atom) and g.op not in ('|', '!='):
                specs.append(('ref', i, 'free' if g.op == '=' else 'nonneg'))
        if self.domain == 'natural':
            for v in params:
                specs.append(('domain', v, 'nonneg'))
        elif self.domain == 'positive':
            for v in params:
                specs.append(('domain', v, 'nonneg'))
                specs.append(('domain1', v, 'nonneg'))
        squares = self._square_candidates(gamma, params, goal_for_check if isinstance(goal_for_check, Atom) else atom(target, '>='))
        for sq in squares[:12]:
            specs.append(('square', sq, 'nonneg'))

        def spec_poly(spec):
            kind, payload, _ = spec
            if kind == 'ref':
                return gamma[payload].p
            if kind == 'domain':
                return mono(payload)
            if kind == 'domain1':
                return add(mono(payload), {'': Fraction(1)}, -1)
            return power(payload, 2)

        cols_all = [spec_poly(s) for s in specs]
        universe = sorted(set(target) | {k for c in cols_all for k in c} | {''})
        eq_idx = [i for i, s in enumerate(specs) if s[2] == 'free']
        other_idx = [i for i, s in enumerate(specs) if s[2] != 'free']

        def try_subset(idxs):
            cols = [cols_all[i] for i in idxs] + [{ '': Fraction(1)}]
            rows = [[c.get(u, Fraction(0)) for c in cols] for u in universe]
            rhs = [target.get(u, Fraction(0)) for u in universe]
            sol = _solve(rows, rhs)
            if sol is None:
                return None
            for j, i in enumerate(idxs):
                if specs[i][2] == 'nonneg' and sol[j] < 0:
                    return None
            if sol[-1] < 0:
                return None
            return idxs, sol

        def attempts():
            if isinstance(goal_for_check, Atom) and goal_for_check.op == '=':
                # 等式只能由等式线性组合得到，平方、正性和正偏移均不能参与。
                yield tuple(eq_idx)
                return
            # 按需生成组合，避免展开所有候选后才检查时间预算。
            for size in range(4):
                yield from combinations(other_idx, size)
            for count in range(1, min(3, len(eq_idx)) + 1):
                for eqs in combinations(eq_idx, count):
                    for size in range(3):
                        for sub in combinations(other_idx, size):
                            yield eqs + sub
            yield tuple(eq_idx + other_idx)

        for attempt_no, idxs in enumerate(attempts()):
            # 见证尝试期间还须限制单个子目标所消耗的线性求解次数。
            if self.candidates and attempt_no >= 128:
                return None, None
            if attempt_no % 32 == 31 and time.monotonic() > self.deadline:
                raise _Timeout()
            got = try_subset(idxs)
            if got is None:
                continue
            idxs, sol = got
            terms, sqs = [], []
            strict, weak = False, False
            for j, i in enumerate(idxs):
                if not sol[j]:
                    continue
                kind, payload, _ = specs[i]
                if kind == 'ref':
                    src = gamma[payload]
                    terms.append({'ref': payload, 'coeff': str(sol[j])})
                    if src.op in ('>', '>='):
                        weak = True
                        if src.op == '>':
                            strict = True
                elif kind in ('domain', 'domain1'):
                    terms.append({kind: payload, 'coeff': str(sol[j])})
                    weak = True
                    if kind == 'domain' and self.domain == 'positive':
                        strict = True
                else:
                    sqs.append({'poly': poly_to_json(payload), 'coeff': str(sol[j])})
                    weak = True
            offset = sol[-1]
            if offset:
                strict = True
            op_ev = '>' if strict else ('>=' if weak else '=')
            if accept is not None and not accept(op_ev):
                continue
            return {'method': 'combination', 'terms': terms, 'squares': sqs,
                    'offset': str(offset)}, op_ev
        return None, None

    def atom_proof(self, gamma, params, goal):
        key = (gamma, params, goal)
        if key in self._atom_cache:
            return self._atom_cache[key]
        result = self._atom_proof_inner(gamma, params, goal)
        self._atom_cache[key] = result
        return result

    def _atom_proof_inner(self, gamma, params, goal):
        if isinstance(goal, Atom):
            held = qcheck._holds_const(goal.p, goal.op, goal.modulus)
            if held is True:
                return {'rule': 'atom', 'evidence': {'method': 'identity'}}
            if goal.op == '|':
                # 仅接受恒等（已判）或与等式假设同多项式（0 可被整除）
                for i, g in enumerate(gamma):
                    if isinstance(g, Atom) and g.op == '=' and not g.p and not goal.p:
                        return {'rule': 'atom', 'evidence': {'method': 'combination', 'terms': [{'ref': i, 'coeff': '1'}], 'squares': [], 'offset': '0'}}
                return None
            # 单假设缩放
            for i, g in enumerate(gamma):
                if not isinstance(g, Atom) or g.op == '|':
                    continue
                if g.op == '!=' and goal.op != '!=':
                    continue
                k = qcheck._ratio(goal.p, g.p)
                if k is None:
                    continue
                if g.op in ('>=', '>') and k <= 0:
                    continue
                if g.op == '!=' and k == 0:
                    continue
                ev = {'method': 'combination', 'terms': [{'ref': i, 'coeff': str(k)}], 'squares': [], 'offset': '0'}
                if qcheck._fact_implies(scale(g.p, k), g.op, goal):
                    return {'rule': 'atom', 'evidence': ev}
            if goal.op == '=' and not any(isinstance(g, Atom) and g.op == '=' for g in gamma):
                return None
            ev, op_ev = self._combination_evidence(
                gamma, params, goal.p, goal,
                accept=lambda op: qcheck._fact_implies(goal.p, op, goal))
            if ev is not None:
                return {'rule': 'atom', 'evidence': ev}
            return None
        if isinstance(goal, FalseF):
            clash = _clash(gamma)
            if clash:
                return clash
            for i, g in enumerate(gamma):
                if not isinstance(g, Atom) or g.op == '|':
                    continue
                ev, op_ev = self._combination_evidence(
                    gamma, params, g.p, goal,
                    accept=lambda op, g=g: (qcheck._facts_incompatible(g.p, op, g.p, g.op)
                                            or qcheck._holds_const(g.p, op) is False))
                if ev is not None:
                    return {'rule': 'atom', 'evidence': ev}
            return None
        return None

    def domain_proof_for(self, gamma, params, term):
        """自然/正域下返回 (obvious, proof_node_or_None)。"""
        obvious, relevant = _domain_ok_obvious(term, self.domain)
        if not relevant:
            return obvious, None
        if obvious:
            return True, None
        want = atom(term, '>=' if self.domain == 'natural' else '>')
        proof = self.atom_proof(gamma, params, want)
        return (proof is not None), proof

    # ---------- 见证候选 ----------
    def _collect_atoms(self, f, out):
        if isinstance(f, Atom):
            out.append(f)
        for c in children(f):
            self._collect_atoms(c, out)

    def _linear_witnesses(self, body, var, params):
        atoms = []
        self._collect_atoms(body, atoms)
        out = []
        for a in atoms:
            if a.op != '=':
                continue
            coeff, rest = Fraction(0), {}
            ok = True
            for mono_key, c in a.p.items():
                if var in mono_key:
                    if mono_key != var:
                        ok = False
                        break
                    coeff += c
                else:
                    rest[mono_key] = c
            if not ok or coeff == 0:
                continue
            w = {k: -v / coeff for k, v in rest.items() if v}
            if self._term_usable(w, params):
                out.append(w)
        return out

    def _term_usable(self, w, params):
        return set(poly_vars(w)) <= set(params)

    def _simple_terms(self, params, extra_atoms=()):
        terms, seen = [], set()

        def push(p):
            p = {k: Fraction(v) for k, v in p.items() if v}
            key = tuple(sorted(p.items()))
            if key not in seen and len(terms) < 48:
                seen.add(key)
                terms.append(p)

        for c in (0, 1, -1, 2, -2, 3):
            push({'': Fraction(c)} if c else {})
        for v in params:
            push(mono(v))
        for v in params:
            push(add(mono(v), {'': Fraction(1)}))
            push(add(mono(v), {'': Fraction(1)}, -1))
            push(scale(mono(v), -1))
            push(scale(mono(v), 2))
            push(power(mono(v), 2))
        for a, b in combinations(params, 2):
            push(add(mono(a), mono(b)))
            push(add(mono(a), mono(b), -1))
        for a in extra_atoms:
            if isinstance(a, Atom):
                for k, c in a.p.items():
                    if c.denominator == 1 and abs(c) <= 5:
                        push({'': Fraction(c)})
                        push({'': Fraction(-c)})
        return [t for t in terms if self._term_usable(t, params)]

    def witness_candidates(self, body, var, params):
        atoms = []
        self._collect_atoms(body, atoms)
        out, seen = [], set()
        for w in self._linear_witnesses(body, var, params) + self._simple_terms(params, atoms):
            key = tuple(sorted(w.items()))
            if key not in seen:
                seen.add(key)
                out.append(w)
        return out

    def _promotion(self, gamma, target):
        from .qresidue import promote
        key = gamma, target
        if key not in self._promotions:
            self._promotions[key] = dict(promote(gamma, self.domain, target=target)).get(target)
        return self._promotions[key]

    def _projection(self, gamma):
        # 先把合取条件放回局部上下文，每个投影都必须在 cut 中重放。
        for i, g in enumerate(gamma):
            if isinstance(g, And):
                for comp, rule in ((g.left, 'and_elim_left'), (g.right, 'and_elim_right')):
                    if comp not in gamma:
                        return comp, {'rule': rule, 'formula': formula_to_json(g),
                                      'proof': {'rule': 'assumption', 'index': i}}

    def _facts(self, gamma, params, goal):
        if isinstance(goal, Exists) and gamma and self.domain != 'real':
            for w in self._linear_witnesses(goal.body, goal.var, params):
                modulus = lcm(*(c.denominator for c in w.values()))
                if modulus > 1:
                    target = atom(scale(w, modulus), '|', modulus)
                    if target not in gamma:
                        proof = self._promotion(gamma, target)
                        if proof:
                            yield target, proof
        if any(isinstance(g, Predicate) for g in gamma):
            from .qprime_search import facts
            yield from facts(self, gamma, params, goal)

    def _direct(self, gamma, params, goal):
        if isinstance(goal, Atom) and not goal.p and goal.op in ('=', '>=', '|'):
            return self.atom_proof(gamma, params, goal)
        if isinstance(goal, Atom) and goal.op == '|' and gamma:
            proof = self._promotion(gamma, goal)
            if proof:
                return proof
        if (isinstance(goal, Predicate) or any(isinstance(g, Predicate) for g in gamma)
                or (isinstance(goal, Atom) and (goal.op == '|' or
                    (goal.op == '=' and any(isinstance(g, Atom) and g.op == '=' for g in gamma))))):
            from .qprime_search import direct
            proof = direct(self, gamma, params, goal)
            if proof:
                return proof
        if isinstance(goal, (Atom, FalseF)):
            return _special(gamma, goal, self.domain, self.deadline)

    # ---------- 主搜索 ----------
    def search(self, gamma, params, goal, depth=0, path=frozenset()):
        self._tick()
        if depth > 30:
            return
        skey = (gamma, goal, params)
        if skey in path:
            return
        path = path | {skey}

        # 1) 假设 / 原子
        for i, g in enumerate(gamma):
            if g == goal:
                yield {'rule': 'assumption', 'index': i}
                return
        projection = self._projection(gamma)
        if projection is None:
            clash = _clash(gamma)
            if clash:
                yield clash if isinstance(goal, FalseF) else {'rule': 'false_elim', 'proof': clash}
                return
            proof = self._direct(gamma, params, goal)
            if proof is not None:
                yield proof
                return
        for fact, proof in ([projection] if projection else self._facts(gamma, params, goal)):
            if fact in gamma:
                continue
            for tail in self.search(gamma + (fact,), params, goal, depth + 1, path):
                yield {'rule': 'cut', 'formula': formula_to_json(fact), 'proof': proof, 'then': tail}
            return
        if isinstance(goal, (Atom, FalseF)):
            proof = self.atom_proof(gamma, params, goal)
            if proof is not None:
                yield proof
                return

        # 2) 前件为 ∃/∨ 的消去优先（蕴含前件 ∃ 消去等）
        yield from self._exists_elims(gamma, params, goal, depth, path)
        yield from self._or_elims(gamma, params, goal, depth, path)

        # 3) 否定消去先得到矛盾，需要其他结论时再用矛盾消去。
        for i, g in enumerate(gamma):
            if isinstance(g, Not):
                for pa in self.search(gamma, params, g.sub, depth + 1, path):
                    clash = {'rule': 'not_elim', 'formula': formula_to_json(g),
                             'proof': {'rule': 'assumption', 'index': i}, 'arg': pa}
                    yield clash if isinstance(goal, FalseF) else {'rule': 'false_elim', 'proof': clash}
                    return

        # 4) 结论方向引入
        yield from self._intros(gamma, params, goal, depth, path)

        # 5) cut：从前提导出全称实例或蕴含后件
        yield from self._cuts(gamma, params, goal, depth, path)

    def _exists_elims(self, gamma, params, goal, depth, path):
        for i, g in enumerate(gamma):
            if not isinstance(g, Exists) or ('elim', i) in path:
                continue
            e = self.fresh(gamma, params, goal, extra=(g.var,))
            if e is None:
                continue
            inst = subst(g.body, g.var, mono(e))
            # 保留假设的引用编号，同一分支只展开一次，避免不断引入同一个见证。
            subpath = path | {('elim', i)}
            for body_proof in self.search(gamma + (inst,), params + (e,), goal, depth + 1, subpath):
                yield {'rule': 'exists_elim', 'formula': formula_to_json(g),
                       'premise': {'rule': 'assumption', 'index': i}, 'eigen': e, 'body': body_proof}
                return

    def _or_elims(self, gamma, params, goal, depth, path):
        for i, g in enumerate(gamma):
            if not isinstance(g, Or) or ('elim', i) in path:
                continue
            subpath = path | {('elim', i)}
            for lp in self.search(gamma + (g.left,), params, goal, depth + 1, subpath):
                for rp in self.search(gamma + (g.right,), params, goal, depth + 1, subpath):
                    yield {'rule': 'or_elim', 'formula': formula_to_json(g),
                           'premise': {'rule': 'assumption', 'index': i}, 'left': lp, 'right': rp}
                    return

    def _intros(self, gamma, params, goal, depth, path):
        if isinstance(goal, And):
            for lp in self.search(gamma, params, goal.left, depth + 1, path):
                for rp in self.search(gamma, params, goal.right, depth + 1, path):
                    yield {'rule': 'and_intro', 'left': lp, 'right': rp}
                    return
        elif isinstance(goal, Or):
            for lp in self.search(gamma, params, goal.left, depth + 1, path):
                yield {'rule': 'or_intro_left', 'proof': lp}
                return
            for rp in self.search(gamma, params, goal.right, depth + 1, path):
                yield {'rule': 'or_intro_right', 'proof': rp}
                return
        elif isinstance(goal, Imp):
            if not set(free_vars(goal.left)) <= set(params):
                return
            for p in self.search(gamma + (goal.left,), params, goal.right, depth + 1, path):
                yield {'rule': 'imp_intro', 'proof': p}
                return
        elif isinstance(goal, Not):
            for p in self.search(gamma + (goal.sub,), params, FalseF(), depth + 1, path):
                yield {'rule': 'not_intro', 'proof': p}
                return
        elif isinstance(goal, ForAll):
            e = self.fresh(gamma, params, goal, extra=(goal.var,))
            if e is None:
                return
            if e in (set(free_vars(goal.body)) - {goal.var}):
                return
            inst = subst(goal.body, goal.var, mono(e))
            for p in self.search(gamma, params + (e,), inst, depth + 1, path):
                yield {'rule': 'forall_intro', 'eigen': e, 'proof': p}
                return
        elif isinstance(goal, Exists):
            for w in self.witness_candidates(goal.body, goal.var, params):
                if self.candidates >= self.witness_budget:
                    raise _Budget('witness_budget')
                self.candidates += 1
                ref = None
                if self.domain != 'real' and any(v.denominator != 1 for v in w.values()):
                    ref = next((i for i, g in enumerate(gamma) if isinstance(g, Atom)
                                and g.op == '|' and scale(w, g.modulus) == g.p), None)
                    if ref is None:
                        continue
                inst = subst(goal.body, goal.var, w)
                # 无前提时，统一多项式见证必须使每个等式合取项恒等。
                # 未通过只丢弃当前候选，不能据此否定存在性。
                if not gamma and _fails_identity(inst):
                    continue
                ok, dproof = self.domain_proof_for(gamma, params, w)
                if not ok:
                    continue
                for p in self.search(gamma, params, inst, depth + 1, path):
                    node = {'rule': 'exists_intro', 'witness': poly_to_json(w), 'proof': p}
                    if ref is not None:
                        node['integer_ref'] = ref
                    if dproof is not None:
                        node['domain_proof'] = dproof
                    yield node
                    return

    def _cuts(self, gamma, params, goal, depth, path):
        # 全称实例化
        atoms = []
        if isinstance(goal, Atom):
            atoms.append(goal)
        terms = self._simple_terms(params, atoms)
        for i, g in enumerate(gamma):
            if not isinstance(g, ForAll):
                continue
            for term in terms:
                if not self._term_usable(term, params):
                    continue
                ok, dproof = self.domain_proof_for(gamma, params, term)
                if not ok:
                    continue
                inst = subst(g.body, g.var, term)
                if inst in gamma:
                    continue
                if not set(free_vars(inst)) <= set(params):
                    continue
                elim = {'rule': 'forall_elim', 'term': poly_to_json(term),
                        'formula': formula_to_json(g), 'proof': {'rule': 'assumption', 'index': i}}
                if dproof is not None:
                    elim['domain_proof'] = dproof
                for tp in self.search(gamma + (inst,), params, goal, depth + 1, path):
                    yield {'rule': 'cut', 'formula': formula_to_json(inst), 'proof': elim, 'then': tp}
                    return
        # 蕴含消去
        for i, g in enumerate(gamma):
            if not isinstance(g, Imp):
                continue
            if g.right in gamma:
                continue
            for pa in self.search(gamma, params, g.left, depth + 1, path):
                elim = {'rule': 'imp_elim', 'formula': formula_to_json(g),
                        'major': {'rule': 'assumption', 'index': i}, 'minor': pa}
                for tp in self.search(gamma + (g.right,), params, goal, depth + 1, path):
                    yield {'rule': 'cut', 'formula': formula_to_json(g.right), 'proof': elim, 'then': tp}
                    return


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


def _counterexample(goal, given, domain, goal_f, given_fs, deadline):
    if any(not is_quantifier_free(g) for g in given_fs):
        return None
    names = []
    for f in list(given_fs) + [goal_f]:
        for v in free_vars(f):
            if v not in names:
                names.append(v)
    extra = _extra_binder(goal_f)
    if extra and extra not in names:
        names.append(extra)
    if len(names) > 6:
        return None
    if domain == 'positive':
        pool = [Fraction(1), Fraction(2), Fraction(3), Fraction(4)]
    elif domain == 'natural':
        pool = [Fraction(0), Fraction(1), Fraction(2), Fraction(3)]
    else:
        pool = [Fraction(-2), Fraction(-1), Fraction(0), Fraction(1), Fraction(2), Fraction(3)]
        if domain == 'real':
            pool.append(Fraction(1, 2))
    if len(names) > 4:
        pool = pool[:3]
    combos = 0
    for values in product(pool, repeat=len(names)):
        combos += 1
        if combos > 6000 or time.monotonic() > deadline:
            return None
        env = {k: str(v) for k, v in zip(names, values)}
        cert = {'goal': goal, 'given': given, 'domain': domain,
                'proof': {'kind': 'counterexample', 'env': env}}
        try:
            if qcheck.verify(goal, cert, given=given, domain=domain) is True:
                return cert
        except ValueError:
            continue
    return None


def _special(gamma, goal, domain, deadline):
    if time.monotonic() >= deadline:
        return None
    if isinstance(goal, Atom) and goal.op in ('>', '>='):
        if not any(isinstance(g, Atom) and max(map(len, g.p), default=0) >= 2 for g in gamma):
            return None
        from .qorder_search import propose
        return propose(gamma, goal, domain, deadline=min(deadline, time.monotonic() + 0.35))
    if isinstance(goal, FalseF) or (isinstance(goal, Atom) and goal.op == '!='):
        from . import qdescent_search, qshift_search
        return (qdescent_search.propose(gamma, goal, domain)
                or qshift_search.propose(gamma, goal, domain, deadline=deadline))


def try_arithmetic(goal, given='', domain='integer', time_budget=1.0):
    """普通命题只尝试新增的推理，不重复运行完整搜索或反例枚举。"""
    from .qformula import arithmetic_context
    if isinstance(given, (list, tuple)) and all(isinstance(x, str) for x in given):
        given = '\n'.join(given)
    start = time.monotonic()
    if not isinstance(goal, str) or not any(c in goal for c in '<>≥≤≠!|∣'):
        return None
    if not arithmetic_context(goal, given, domain):
        return None
    try:
        deadline = start + float(time_budget)
        f = parse_formula(goal)
        gamma = tuple(parse_given(given))
        if f.op == '|' and gamma:
            from .qresidue import promote
            node = dict(promote(gamma, domain, target=f)).get(f)
        else:
            node = _special(gamma, f, domain, deadline)
        if not node:
            return None
        _, _, _, vs = prepare(f, gamma)
        for v in reversed(vs):
            node = {'rule': 'forall_intro', 'eigen': v, 'proof': node}
        cert = dict(goal=goal, given=given, domain=domain, proof=dict(kind='proved', tree=node))
        if qcheck.verify(goal, cert, given, domain) is True:
            return dict(status='proved', certificate=cert,
                        stats=dict(time=time.monotonic() - start, nodes=1 + len(vs),
                                   candidates=0, reason='proved'))
    except (TypeError, ValueError):
        return None


def prove(goal, given='', domain='integer', time_budget=10.0, *,
          node_budget=2048, witness_budget=96):
    start = time.monotonic()
    stats = {'time': 0.0, 'nodes': 0, 'candidates': 0, 'reason': ''}
    try:
        budget = float(time_budget)
    except (TypeError, ValueError):
        stats['reason'] = '拒绝：time_budget 应为正数'
        return {'status': 'unknown', 'certificate': None, 'stats': stats}
    if not isfinite(budget) or budget <= 0:
        stats['reason'] = '拒绝：time_budget 必须为正数，无搜索时间'
        return {'status': 'unknown', 'certificate': None, 'stats': stats}
    deadline = start + min(budget, 120.0)
    try:
        if not isinstance(goal, str) or not isinstance(given, str):
            raise ValueError('goal/given 应为文本')
        if domain not in DOMAINS:
            raise ValueError('未知变量范围')
        if any(type(n) is not int or n < 1 for n in (node_budget, witness_budget)):
            raise ValueError('node_budget 和 witness_budget 必须是正整数')
        encoded, premises, _ = compile_context(goal, given)
        goal_f = parse_formula(encoded)
        given_fs = parse_given(premises)
        check_domain(domain, goal_f, *given_fs)
        if domain == 'positive' and isinstance(goal_f, Exists) and given_fs:
            from .qroots import try_prove
            node = try_prove(encoded, premises, domain)
            if node is not None:
                cert = dict(goal=goal, given=given, domain=domain, proof=node)
                if qcheck.verify(goal, cert, given, domain):
                    stats.update(time=time.monotonic() - start, reason='proved', nodes=1)
                    return dict(status='proved', certificate=cert, stats=stats)
        gamma, wrapped, params, _ = prepare(goal_f, given_fs)
    except ValueError as e:
        stats['reason'] = f'拒绝：{e}'
        return {'status': 'unknown', 'certificate': None, 'stats': stats}
    prover = _Prover(domain, deadline, node_budget, witness_budget)
    cert = None
    try:
        for proof in prover.search(gamma, params, wrapped):
            cert = {'goal': goal, 'given': given, 'domain': domain,
                    'proof': {'kind': 'proved', 'tree': proof}}
            break
    except _Budget as error:
        stats['reason'] = str(error)
    except _Timeout:
        stats['reason'] = '超时'
    except RecursionError:
        stats['reason'] = '搜索深度超限'
    except ValueError as error:
        stats['reason'] = str(error)
    if cert is not None:
        try:
            if qcheck.verify(goal, cert, given=given, domain=domain) is True:
                stats.update({'time': time.monotonic() - start, 'nodes': prover.nodes,
                              'candidates': prover.candidates, 'reason': 'proved'})
                return {'status': 'proved', 'certificate': cert, 'stats': stats}
            stats['reason'] = '内部核验未通过，放弃该证书'
        except ValueError as e:
            stats['reason'] = f'内部核验未通过，放弃该证书：{e}'
    # 失败见证不是反例：只接受经核验的具体赋值
    if not stats['reason'] and time.monotonic() < deadline:
        ccert = _counterexample(goal, given, domain, goal_f, given_fs, deadline)
        if ccert is not None:
            stats.update({'time': time.monotonic() - start, 'nodes': prover.nodes,
                          'candidates': prover.candidates, 'reason': 'disproved'})
            return {'status': 'disproved', 'certificate': ccert, 'stats': stats}
    if not stats['reason'] and time.monotonic() >= deadline:
        stats['reason'] = '超时'
    if not stats['reason']:
        stats['reason'] = 'unknown（当前搜索能力不足或命题可能为假，失败见证不构成反例）'
    stats.update({'time': time.monotonic() - start, 'nodes': prover.nodes,
                  'candidates': prover.candidates})
    return {'status': 'unknown', 'certificate': None, 'stats': stats}
