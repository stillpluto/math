"""量化命题搜索器：目标驱动自然演绎 + 线性解/简单项见证枚举。

搜索器只产出候选证书；返回前用 qcheck 独立重放，核验失败永不冒充结论。
失败的见证尝试只是搜索失败，不是反例；disproved 只来自经核验的具体赋值。
"""
from __future__ import annotations

import time
from collections import Counter
from math import isfinite, lcm
from fractions import Fraction
from itertools import combinations, product
from string import ascii_letters

from .qjoint import joint_witnesses
from .qlinear import solve as _solve
from .statement import DOMAINS, ONE, TooLarge, add, mono, mul, power, scale
from .qformula import (Atom, And, Exists, FalseF, ForAll, Imp, Not, Or,
                       Predicate, bound_vars, compile_context, all_vars, atom, check_domain, children, formula_to_json, free_vars, is_quantifier_free,
                       parse_formula, parse_given, poly_to_json, poly_vars, prepare, subst)
from . import qcheck


def _promotion_match(goal, promotions):
    """在 analyze 晋升中找恰证明 goal 的节点（常数整除谓词对应整除原子）。"""
    targets = [goal]
    if isinstance(goal, Predicate) and goal.name == 'divides' and len(goal.polys) >= 2:
        d_poly = {k: Fraction(v) for k, v in goal.polys[0].items() if v}
        if set(d_poly) <= {''}:
            dv = d_poly.get('', Fraction(0))
            if dv.denominator == 1 and dv > 0:
                targets.append(atom({k: Fraction(v) for k, v in goal.polys[1].items() if v},
                                    '|', int(dv)))
    for fact, proof in promotions:
        if fact in targets:
            return proof
    return None


class _Budget(Exception):
    pass


class _Timeout(Exception):
    pass


class _SubtreeBudget(Exception):
    """某个量词子树累计节点数超限时在 _tick 抛出，token 标明所属子树帧。"""

    def __init__(self, token):
        super().__init__('quantifier_budget')
        self.token = token


# 搜索资源默认值（与全局 node/witness 预算相互独立，用户拉高全局预算
# 不会自动放大这些单子树/单节点上限；均可由 prove() 参数单独调整）。
_DEFAULT_EXIST_CANDIDATES = 48
_DEFAULT_QUANTIFIER_NODES = 256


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
    def __init__(self, domain, deadline, node_budget=2048, witness_budget=96,
                 exists_budget=None, quantifier_budget=None, descent_rules=None):
        self.domain = domain
        self.deadline = deadline
        self.descent_rules = descent_rules
        self.nodes = 0
        self.candidates = 0
        self.node_budget = node_budget
        self.witness_budget = witness_budget
        # 每个 Exists 引入节点独立的候选上限；默认是独立的固定资源上限，
        # 不随用户拉高的全局 witness_budget 放大（全局仍是最后硬顶）。
        self.exists_budget = (_DEFAULT_EXIST_CANDIDATES
                              if exists_budget is None else exists_budget)
        # 量词子树（∀/∃ 引入点）累计节点硬限，同样独立于全局 node_budget。
        self.quantifier_budget = (_DEFAULT_QUANTIFIER_NODES
                                  if quantifier_budget is None else quantifier_budget)
        self.exists_nodes = 0
        self.budget_reasons = {'node_budget': 0, 'witness_budget': 0,
                               'exists_budget': 0, 'quick_reject': 0,
                               'degree_reject': 0, 'quantifier_budget': 0}
        self._qt_frames = []   # 活动量词子树帧：[token, 累计节点数]
        self._qt_token = 0
        self._atom_cache = {}
        self._qprime_positive_cache = {}
        self._promotions = {}
        self._residue_cache = {}
        self._kernel_cache = {}
        self._kernel_tries = 0
        self._kernel_failed = set()
        self._quick_env_cache = {}
        # 两类联合求解的缓存口径不同，须分开：_qjoint_cache 存 qjoint 的
        # 纯恒等见证组（键为参数/存在链/正文），_linjoint_cache 存线性稿
        # 模 gamma 等式理想的联合见证（键含 gamma）。
        self._qjoint_cache = {}
        self._linjoint_cache = {}

    def _push_qt(self):
        self._qt_token += 1
        self._qt_frames.append([self._qt_token, 0])
        return self._qt_token

    def _pop_qt(self, token):
        for i in range(len(self._qt_frames) - 1, -1, -1):
            if self._qt_frames[i][0] == token:
                del self._qt_frames[i]
                return

    def _tick(self):
        if self.nodes >= self.node_budget:
            self.budget_reasons['node_budget'] += 1
            raise _Budget('node_budget')
        self.nodes += 1
        for frame in self._qt_frames:
            frame[1] += 1
        if time.monotonic() > self.deadline:
            raise _Timeout()
        # 交替量词子树累计超限：最内层超限帧先被报告，外层帧在回溯中
        # 若继续累计也会被报告，由对应引入点局部剪枝（见 _intros）。
        for frame in reversed(self._qt_frames):
            if frame[1] > self.quantifier_budget:
                self.budget_reasons['quantifier_budget'] += 1
                raise _SubtreeBudget(frame[0])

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
            if goal.op == '=':
                return self._poly_eq_combination(gamma, params, goal.p)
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

    def _poly_eq_combination(self, gamma, params, target):
        """目标等式为 gamma 等式前提的多项式倍式组合时返回 eq_combination
        节点（乘子在参数一次基上系数匹配，相关等式闭包限界）。"""
        if time.monotonic() > self.deadline:
            raise _Timeout()
        eqs_all = [(i, g.p) for i, g in enumerate(gamma)
                   if isinstance(g, Atom) and g.op == '=' and g.modulus == 0
                   and set(poly_vars(g.p)) <= set(params)]
        if not eqs_all:
            return None
        frontier = set(poly_vars(target))
        relevant, remaining = [], list(eqs_all)
        changed = True
        while changed:
            changed = False
            for item in list(remaining):
                if set(poly_vars(item[1])) & frontier:
                    relevant.append(item)
                    frontier |= set(poly_vars(item[1]))
                    remaining.remove(item)
                    changed = True
        relevant.sort(key=lambda it: -it[0])
        eqs = relevant[:8]
        if not eqs:
            return None
        basis = [''] + [v for v in dict.fromkeys(params) if v in frontier]
        if not basis or (basis == [''] and frontier):
            basis = [''] + list(dict.fromkeys(params))
        nb = len(eqs) * len(basis)
        if nb > 200:
            return None
        cols = [[mul(e, mono(b)) for b in basis] for _i, e in eqs]
        universe = set(target)
        for p in cols:
            for q in p:
                universe.update(q)
        if len(universe) > 500:
            return None
        rows, rhs = [], []
        for u in sorted(universe):
            row = {}
            for ei, p in enumerate(cols):
                for bi, q in enumerate(p):
                    v = q.get(u)
                    if v:
                        row[ei * len(basis) + bi] = v
            rows.append(row)
            rhs.append(target.get(u, Fraction(0)))
        sol = self._solve_sparse(rows, rhs, nb)
        if sol is None:
            return None
        terms = []
        total = {}
        for ei, (ref_i, e) in enumerate(eqs):
            mw = {}
            for bi, b in enumerate(basis):
                v = sol[ei * len(basis) + bi]
                if v:
                    mw[b] = v
            if mw:
                terms.append({'ref': ref_i, 'multiplier': poly_to_json(mw)})
                total = add(total, mul(e, mw))
        if total != target or not (1 <= len(terms) <= 32):
            return None
        return {'rule': 'eq_combination', 'terms': terms}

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

    @staticmethod
    def _peel_exists(var, body, limit=3):
        bound, cur = [var], body
        while isinstance(cur, Exists) and len(bound) < limit:
            bound.append(cur.var)
            cur = cur.body
        return bound, cur

    @staticmethod
    def _eq_atoms_of(f, out):
        if isinstance(f, And):
            _Prover._eq_atoms_of(f.left, out)
            _Prover._eq_atoms_of(f.right, out)
        elif isinstance(f, Atom) and f.op == '=' and f.modulus == 0:
            out.append(f)

    def _solve_sparse(self, rows, rhs, ncols):
        """稀疏精确 Gauss-Jordan（自由变量取零）。不一致返回 None。"""
        m = len(rows)
        aug = [dict(r) for r in rows]
        b = list(rhs)
        piv = {}
        r = 0
        # 多趟 RREF：后续消元可能在先前自由列回填条目，直至无新主元
        while r < m:
            progress = False
            for c in range(ncols):
                if c in piv:
                    continue
                if c % 16 == 0 and time.monotonic() > self.deadline:
                    raise _Timeout()
                piv_i = None
                for i in range(r, m):
                    if c in aug[i] and (piv_i is None or len(aug[i]) < len(aug[piv_i])):
                        piv_i = i
                if piv_i is None:
                    continue
                aug[r], aug[piv_i] = aug[piv_i], aug[r]
                b[r], b[piv_i] = b[piv_i], b[r]
                pv = aug[r][c]
                if pv != 1:
                    aug[r] = {k: v / pv for k, v in aug[r].items()}
                    b[r] = b[r] / pv
                row_r = aug[r]
                for i in range(m):
                    if i != r and c in aug[i]:
                        fac = aug[i][c]
                        ri = aug[i]
                        for k, v in row_r.items():
                            nv = ri.get(k, Fraction(0)) - fac * v
                            if nv:
                                ri[k] = nv
                            elif k in ri:
                                del ri[k]
                        b[i] -= fac * b[r]
                piv[c] = r
                r += 1
                progress = True
                if r >= m:
                    break
            if not progress:
                break
        for i in range(m):
            if not aug[i] and b[i]:
                return None
        sol = [Fraction(0)] * ncols
        for c, i in piv.items():
            sol[c] = b[i]
        return sol

    def _joint_witnesses(self, gamma, params, body, var):
        """嵌套 ∃ 等式体的联合线性见证（系数匹配，模 gamma 等式理想）。

        未知量是每个见证多项式在参数单项式基上的系数，以及每个等式
        对应的 gamma 等式乘子；代入后逐项系数方程用精确线性求解。
        只产生候选：实例由后续 exists_intro/atom 重放核验，整数域要求
        见证整系数。无 gamma 等式且只有一个见证变量时不做（已有线性
        见证覆盖），避免无谓开销。
        """
        key = (gamma, params, body, var)
        if key in self._linjoint_cache:
            return self._linjoint_cache[key]
        result = self._joint_witnesses_inner(gamma, params, body, var)
        self._linjoint_cache[key] = result
        return result

    def _joint_witnesses_inner(self, gamma, params, body, var):
        if time.monotonic() > self.deadline:
            raise _Timeout()
        bound, cur = self._peel_exists(var, body)
        if isinstance(cur, Exists):
            return None
        eqs_gamma = [g.p for g in gamma if isinstance(g, Atom) and g.op == '='
                     and g.modulus == 0 and set(poly_vars(g.p)) <= set(params)][:6]
        if len(bound) < 2 and not eqs_gamma:
            return None
        atoms = []
        self._eq_atoms_of(cur, atoms)
        if not atoms or len(atoms) > 3:
            return None
        infos = []
        for a in atoms:
            coeffs = [dict() for _ in bound]
            const = {}
            ok = True
            for mn, c in a.p.items():
                hits = [(i, mn.count(v)) for i, v in enumerate(bound) if v in mn]
                if not hits:
                    const[mn] = c
                elif len(hits) == 1 and hits[0][1] == 1:
                    i = hits[0][0]
                    rest = mn.replace(bound[i], '')
                    coeffs[i][rest] = coeffs[i].get(rest, Fraction(0)) + c
                else:
                    ok = False
                    break
            if not ok:
                return None
            infos.append((coeffs, {k: v for k, v in const.items() if v}))
        plist = list(dict.fromkeys(params))
        # 相关等式闭包：从目标原子的非绑定变量出发，迭代纳入共享变量的等式
        seed = {ch for a in atoms for mn in a.p for ch in mn if ch not in bound}
        frontier = set(seed)
        remaining = [(i, g.p) for i, g in enumerate(gamma)
                     if isinstance(g, Atom) and g.op == '='
                     and g.modulus == 0
                     and set(poly_vars(g.p)) <= set(params)]
        relevant = []
        changed = True
        while changed:
            changed = False
            for item in list(remaining):
                if set(poly_vars(item[1])) & frontier:
                    relevant.append(item)
                    frontier |= set(poly_vars(item[1]))
                    remaining.remove(item)
                    changed = True
        # 上限内优先最新等式（行约化事实在 gamma 末尾追加）
        relevant.sort(key=lambda it: -it[0])
        eqs_gamma = [p for _i, p in relevant[:6]]
        frontier = set(seed)
        for e in eqs_gamma:
            frontier |= set(poly_vars(e))
        if len(bound) < 2 and not eqs_gamma:
            return None
        if not eqs_gamma:
            # 纯仿射恒等情形（无相关 gamma 等式介入）与 qjoint 的仿射路线
            # 重叠：正文为纯等式合取且规模在 qjoint 门限内时复用共享缓存
            # 的联合见证组，不再以本求解器重复求解同一恒等系统。qjoint
            # 门限外或正文含非等式成分时仍走下方模 gamma 等式求解。
            def _pure_eq_conj(f):
                if isinstance(f, And):
                    return _pure_eq_conj(f.left) and _pure_eq_conj(f.right)
                return isinstance(f, Atom) and f.op == '=' and f.modulus == 0

            if _pure_eq_conj(cur) and len(params) <= 6 \
                    and sum(len(a.p) for a in atoms) <= 64:
                tuples = self._qjoint_tuples(params, tuple(bound), cur)
                # 调用方以 joint[0] 取单个见证多项式：只回首个联合见证
                # 元组（多组共用同一首见证时天然去重），不得按组展开。
                return list(tuples[0]) if tuples else None

        def deg_basis(varlist, degree):
            out = ['']
            if degree >= 1:
                out += list(varlist)
            if degree >= 2:
                for i in range(len(varlist)):
                    for j in range(i, len(varlist)):
                        out.append(''.join(sorted(varlist[i] + varlist[j])))
            return out

        def attempt(wbasis, mbasis):
            nx = len(bound) * len(wbasis)
            nm = len(atoms) * len(eqs_gamma) * len(mbasis)
            if nx + nm > 400:
                return None
            xcols = [[mul(coeffs_i, mono(b)) for b in wbasis]
                     for coeffs, _ in infos for coeffs_i in coeffs]
            mcols = [[mul(e, mono(b)) for b in mbasis] for e in eqs_gamma]
            rows, rhs = [], []
            for ai, (coeffs, const) in enumerate(infos):
                universe = set(const)
                for ci in range(len(bound)):
                    for p in xcols[ai * len(bound) + ci]:
                        universe.update(p)
                for p in mcols:
                    for q in p:
                        universe.update(q)
                for u in sorted(universe):
                    row = {}
                    for ci in range(len(bound)):
                        base_i = ci * len(wbasis)
                        for bi, p in enumerate(xcols[ai * len(bound) + ci]):
                            v = p.get(u)
                            if v:
                                row[base_i + bi] = v
                    moff = nx + ai * len(eqs_gamma) * len(mbasis)
                    for ei, p in enumerate(mcols):
                        for bi, q in enumerate(p):
                            v = q.get(u)
                            if v:
                                row[moff + ei * len(mbasis) + bi] = -v
                    rows.append(row)
                    rhs.append(-const.get(u, Fraction(0)))
                if len(rows) > 700:
                    return None
            if time.monotonic() > self.deadline:
                raise _Timeout()
            sol = self._solve_sparse(rows, rhs, nx + nm)
            if sol is None:
                return None
            witnesses = []
            for ci in range(len(bound)):
                w = {}
                for bi, b in enumerate(wbasis):
                    v = sol[ci * len(wbasis) + bi]
                    if v:
                        w[b] = v
                witnesses.append({k: v for k, v in w.items() if v})
            if self.domain != 'real' and any(v.denominator != 1
                                             for w in witnesses for v in w.values()):
                return None
            # 直接代入复核（防线性求解装配错误）
            for ai, (coeffs, const) in enumerate(infos):
                total = dict(const)
                for ci in range(len(bound)):
                    total = add(total, mul(coeffs[ci], witnesses[ci]))
                moff = nx + ai * len(eqs_gamma) * len(mbasis)
                for ei, e in enumerate(eqs_gamma):
                    mw = {}
                    for bi, b in enumerate(mbasis):
                        v = sol[moff + ei * len(mbasis) + bi]
                        if v:
                            mw[b] = v
                    total = add(total, mul(e, mw), -1)
                if total:
                    return None
            if not all(self._term_usable(w, params) for w in witnesses):
                return None
            return witnesses

        got = attempt(deg_basis(plist, 2 if len(plist) <= 6 else 1),
                      deg_basis(plist, 1))
        if got is not None:
            return got
        # 第二层基：相关等式间共享变量的跨等式乘积（支持 s*l 型见证）
        rvars = sorted(frontier)
        if eqs_gamma and 0 < len(rvars) <= 16:
            evars = [set(poly_vars(e)) for e in eqs_gamma]
            cross = set()
            for i in range(len(evars)):
                for j in range(i + 1, len(evars)):
                    if evars[i] & evars[j]:
                        for p in evars[i] & set(rvars):
                            for q in evars[j] & set(rvars):
                                cross.add(''.join(sorted(p + q)))
            wbasis_b = deg_basis(rvars, 1) + sorted(
                cross - set(deg_basis(rvars, 1)))
            return attempt(wbasis_b, deg_basis(rvars, 1))
        return None

    def _const_witnesses(self, body, var):
        """常系数嵌套 ∃ 单等式的扩展欧几里得整数解候选（搜索侧提议）。"""
        bound, cur = self._peel_exists(var, body, limit=4)
        if isinstance(cur, Exists) or not isinstance(cur, Atom) \
                or cur.op != '=' or cur.modulus != 0:
            return []
        coeffs = [Fraction(0)] * len(bound)
        const = Fraction(0)
        for mn, c in cur.p.items():
            hits = [(i, mn.count(v)) for i, v in enumerate(bound) if v in mn]
            if not hits:
                if mn:
                    return []
                const += c
            elif len(hits) == 1 and hits[0][1] == 1 and mn == bound[hits[0][0]]:
                coeffs[hits[0][0]] += c
            else:
                return []
        if any(c.denominator != 1 for c in coeffs) or const.denominator != 1:
            return []

        def egcd(a, b):
            orr, r, os_, s, ot, t = a, b, 1, 0, 0, 1
            while r:
                q = orr // r
                orr, r = r, orr - q * r
                os_, s = s, os_ - q * s
                ot, t = t, ot - q * t
            if orr < 0:
                orr, os_, ot = -orr, -os_, -ot
            return orr, os_, ot

        g, vec = 0, [0] * len(bound)
        for idx, c in enumerate(coeffs):
            g, x, y = egcd(g, int(c))
            vec = [v * x for v in vec]
            vec[idx] = y
        rhs = -int(const)
        if g == 0:
            return [{}] if rhs == 0 else []
        if rhs % g:
            return []
        sol0 = vec[0] * (rhs // g)
        return [{'': Fraction(sol0)}] if sol0 else [{}]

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

    def witness_candidates(self, body, var, params, gamma=()):
        atoms = []
        self._collect_atoms(body, atoms)
        out, seen = [], set()
        extra = []
        if gamma:
            joint = self._joint_witnesses(gamma, params, body, var)
            if joint:
                extra.append(joint[0])
        extra += self._const_witnesses(body, var)
        # gamma 谓词参数中的单项式参数优先作候选：与结论体中同名谓词
        # 同一参数位置的单项式参数先行（如 gcd 的第三个参数），其余次之
        def _preds_of(f, out):
            if isinstance(f, Predicate):
                out.append(f)
            for c in children(f):
                _preds_of(c, out)

        body_preds = []
        _preds_of(body, body_preds)
        positional = []
        for bp in body_preds:
            for idx, p in enumerate(bp.polys):
                if p == mono(var) and idx < 3:
                    for g0 in gamma:
                        if isinstance(g0, Predicate) and g0.name == bp.name \
                                and len(g0.polys) > idx:
                            gp = g0.polys[idx]
                            if len(gp) == 1:
                                (mn, cc), = gp.items()
                                if cc == 1 and len(mn) == 1 and mn in params:
                                    positional.append(mono(mn))
        extra += positional
        for g0 in gamma:
            if isinstance(g0, Predicate):
                for p in g0.polys:
                    if len(p) == 1:
                        (mn, cc), = p.items()
                        if cc == 1 and len(mn) == 1 and mn in params:
                            extra.append(mono(mn))
        # 精确线性见证（变量单独出现时由等式直接解出）优先于 extra 中的
        # 猜测参数（位置/谓词单项式等）：后者先行会耗尽全局候选预算，
        # 使预算为 1 时精确见证不可达。失败仍按序回溯到 extra 与简单项。
        for w in self._linear_witnesses(body, var, params) + extra + self._simple_terms(params, atoms):
            key = tuple(sorted(w.items()))
            if key not in seen:
                seen.add(key)
                out.append(w)
        return out

    def _qjoint_tuples(self, params, chain, body):
        """qjoint 纯恒等联合见证组的共享缓存入口：同 (params, chain, body)
        在回溯中至多实际求解一次（空结果同样缓存）。纯仿射恒等情形下
        线性稿的联合候选与 _joint_proof 共用此入口，不重复求解。"""
        jkey = (params, chain, body)
        if jkey in self._qjoint_cache:
            return self._qjoint_cache[jkey]
        try:
            tuples = joint_witnesses(params, chain, body, self.domain,
                                     deadline=self.deadline)
        except (ValueError, TypeError, RecursionError):
            tuples = []
        self._qjoint_cache[jkey] = tuples
        return tuples

    def _joint_proof(self, gamma, params, chain, body, depth, path, local_remaining):
        """联合见证尝试: 返回 (证明节点或 None, 已消耗的本节点候选数)。

        一组 k 元联合见证含 k 个 witness, 按各层各一份计 k 个全局
        (及本节点) 候选 — 与逐层枚举可比, 不以 1 份跳过预算; 全局或
        本节点剩余额度不足 k 时不尝试该组, 直接回落原单变量枚举
        (其预算检查与熔断语义不变)。见证不满足域条件或实例无证明
        时只丢弃该组。联合求解失败不构成任何否定结论。
        """
        cost = len(chain)
        if cost > local_remaining or self.candidates + cost > self.witness_budget:
            # 额度不足整组 k 份：先跳过生成本身，直接回落原单变量枚举。
            return None, 0
        tuples = self._qjoint_tuples(params, chain, body)
        used = 0
        for tup in tuples:
            if used + cost > local_remaining:
                break
            if self.candidates + cost > self.witness_budget:
                # 全局额度不足整组 k 份: 不越界尝试, 回落原枚举
                # (由其候选检查产生 witness_budget 熔断)。
                break
            used += cost
            self.candidates += cost
            dproofs = []
            for w in tup:
                ok, dproof = self.domain_proof_for(gamma, params, w)
                if not ok:
                    break
                dproofs.append(dproof)
            else:
                inst = body
                for var, w in zip(chain, tup):
                    inst = subst(inst, var, w)
                for p in self.search(gamma, params, inst, depth + 1, path):
                    node = p
                    for var, w, dproof in zip(reversed(chain), reversed(tup),
                                              reversed(dproofs)):
                        node = {'rule': 'exists_intro', 'witness': poly_to_json(w),
                                'proof': node}
                        if dproof is not None:
                            node['domain_proof'] = dproof
                    return node, used
        return None, used

    @staticmethod
    def _ground(f, env):
        for v, val in env.items():
            f = subst(f, v, {'': val})
        return f

    def _quick_envs(self, gamma, params):
        """满足 gamma 且符合变量域的小赋值（按 (gamma, params) 缓存）。

        只用 qcheck 的保守真值判定 _truth 筛出确定满足前提的赋值；
        参数多于三个或域未知时返回空元组，表示预判不可用。
        """
        key = (gamma, params)
        if key in self._quick_env_cache:
            return self._quick_env_cache[key]
        pools = {
            'positive': (Fraction(1), Fraction(2), Fraction(3)),
            'natural': (Fraction(0), Fraction(1), Fraction(2)),
            'integer': (Fraction(0), Fraction(1), Fraction(2), Fraction(-1), Fraction(-2)),
            'real': (Fraction(0), Fraction(1), Fraction(2), Fraction(-1), Fraction(1, 2)),
        }
        pool = pools.get(self.domain, ())
        if len(params) == 3:
            pool = pool[:3]
        envs = []
        if params and len(params) <= 3 and pool:
            for values in product(pool, repeat=len(params)):
                if time.monotonic() > self.deadline:
                    raise _Timeout()
                env = dict(zip(params, values))
                if all(qcheck._truth(self._ground(g, env), {}) is True for g in gamma):
                    envs.append(env)
        result = tuple(envs)
        self._quick_env_cache[key] = result
        return result

    def _quick_reject(self, gamma, params, inst, w):
        """低阶多项式见证的快速预判：小赋值使实例可判定为假时才剪枝该候选。

        依据：params 是当前分支的全称特征变量，实例的证明必须对一切满足
        gamma 的赋值成立；某一允许赋值使实例为假（qcheck._falsity 只肯定
        证成时返回 True）即说明该候选在本分支无证明，只能淘汰候选本身，
        不能据此断定 Exists 目标或原命题为假。查不到这样的赋值时返回
        False，保留原有有限回溯搜索。
        """
        if max((len(m) for m in w), default=0) > 2 or not params:
            return False
        for env in self._quick_envs(gamma, params):
            if qcheck._falsity(self._ground(inst, env), {}) is True:
                return True
        return False

    def _degree_reject(self, gamma, body, var, w):
        """符号代数（最高次）预判：等式合取项的必要幂次条件不满足时剪枝。

        依据：把等式原子按见证变量 v 的次数分组为 Σ c_i(params)·v^i，
        最高次 d>=1。若某参数 u 满足 d·deg_u(w)+deg_u(c_d) 严格大于
        其余各项的 u 次数，则最高次项无法消去，代入后不可能成为恒等式。

        只有在参数可遍历整个正整数网格时才要求恒等（逐变量用非零
        多项式只有有限个根）。仅识别在该网格上显然成立的序前提。
        例如 n>=1 与 n<=1 能将 n 固定成常数，复合前提也可能隐含等式。
        此时保留候选，交给常规证明搜索。
        """
        for g in gamma:
            if (not isinstance(g, Atom) or g.op not in ('>', '>=')
                    or any(c < 0 for c in g.p.values()) or (not g.p and g.op == '>')):
                return False

        def required(f):
            if isinstance(f, And):
                yield from required(f.left)
                yield from required(f.right)
            elif isinstance(f, Atom) and f.op == '=' and var in ''.join(f.p):
                yield f

        for eq in required(body):
            coeffs = {}
            for mono_key, coeff in eq.p.items():
                if not coeff:
                    continue
                i = mono_key.count(var)
                rest = mono_key.replace(var, '')
                coeffs.setdefault(i, []).append(rest)
            if not coeffs or max(coeffs) < 1:
                continue
            d = max(coeffs)
            if not w:
                # w=0 时只剩常数项 c_0(params)，非零即非恒等。
                if coeffs.get(0):
                    return True
                continue
            probe_vars = set(poly_vars(w))
            for rest in coeffs.values():
                for m in rest:
                    probe_vars.update(m)
            for u in probe_vars:
                t = max(m.count(u) for m in w)
                top = d * t + max(m.count(u) for m in coeffs[d])
                if all(top > i * t + max(m.count(u) for m in rest)
                       for i, rest in coeffs.items() if i != d):
                    return True
        return False

    def _promotion(self, gamma, target):
        from .qresidue import promote
        key = gamma, target
        if key not in self._promotions:
            self._promotions[key] = dict(promote(gamma, self.domain, target=target)).get(target)
        return self._promotions[key]

    def _residue_analyze(self, gamma):
        """同余分析（同 gamma 只算一次）：返回 (clash, promotions)。"""
        if gamma not in self._residue_cache:
            from .ntresidue import ANALYZE_MAX_TOTAL_ASSIGNMENTS, analyze
            self._residue_cache[gamma] = analyze(
                gamma, self.domain, deadline=self.deadline,
                max_assignments=ANALYZE_MAX_TOTAL_ASSIGNMENTS)
        return self._residue_cache[gamma]

    def _projection(self, gamma):
        # 先把合取条件放回局部上下文，每个投影都必须在 cut 中重放。
        for i, g in enumerate(gamma):
            if isinstance(g, And):
                for comp, rule in ((g.left, 'and_elim_left'), (g.right, 'and_elim_right')):
                    if comp not in gamma:
                        return comp, {'rule': rule, 'formula': formula_to_json(g),
                                      'proof': {'rule': 'assumption', 'index': i}}

    def _facts(self, gamma, params, goal, promotions=()):
        emitted = set()
        if isinstance(goal, Exists) and gamma and self.domain != 'real':
            for w in self._linear_witnesses(goal.body, goal.var, params):
                modulus = lcm(*(c.denominator for c in w.values()))
                if modulus > 1:
                    target = atom(scale(w, modulus), '|', modulus)
                    if target not in gamma:
                        proof = self._promotion(gamma, target) \
                            or _promotion_match(target, promotions)
                        if proof:
                            emitted.add(target)
                            yield target, proof
        # analyze 回流：只引与当前结论相关的晋升（变量须在作用域内且与结论相交，
        # FalseF 时与 gamma 变量相交），控制冗余 cut；至多两条。
        if promotions:
            if isinstance(goal, FalseF):
                relevant_vars = {v for g in gamma for v in free_vars(g)}
            else:
                relevant_vars = set(free_vars(goal))
            generic = 0
            for fact, proof in promotions:
                if generic >= 2:
                    break
                if fact in gamma or fact in emitted:
                    continue
                fvars = set(poly_vars(fact.p))
                if not fvars <= set(params) or not fvars & relevant_vars:
                    continue
                emitted.add(fact)
                generic += 1
                yield fact, proof
        if any(isinstance(g, Predicate) for g in gamma):
            from .qprime_search import facts
            yield from facts(self, gamma, params, goal)

    def _divides_via_joint(self, gamma, params, goal):
        """Predicate/Atom 整除目标：联合求商多项式 q 使 c-d*q=0 模 gamma
        等式，再以 divides_intro 重放（自检通过才返回）。"""
        key = (gamma, params, goal)
        cache = getattr(self, '_divides_joint_cache', None)
        if cache is None:
            cache = self._divides_joint_cache = {}
        if key in cache:
            return cache[key]
        result = None
        try:
            if isinstance(goal, Predicate):
                dpoly, cpoly = goal.polys
            else:
                dpoly, cpoly = scale(ONE, goal.modulus), goal.p
            if all(v.denominator == 1 for p in (dpoly, cpoly) for v in p.values()) \
                    and set(poly_vars(dpoly)) | set(poly_vars(cpoly)) <= set(params):
                lvar = self.fresh(gamma, params, goal)
                if lvar is not None:
                    body = atom(add(cpoly, mul(dpoly, mono(lvar)), -1), '=')
                    joint = self._joint_witnesses(gamma, params, body, lvar)
                    if joint:
                        q = joint[0]
                        eq = self.atom_proof(
                            gamma, params,
                            atom(add(cpoly, mul(dpoly, q), -1), '='))
                        if eq is not None:
                            node = {'rule': 'divides_intro',
                                    'quotient': poly_to_json(q), 'equation': eq}
                            try:
                                if qcheck._Verifier(
                                        self.domain,
                                        self.descent_rules).verify_node(
                                        node, gamma, params, goal) is not False:
                                    result = node
                            except (ValueError, TypeError, KeyError,
                                    ArithmeticError):
                                result = None
        except _Timeout:
            raise
        cache[key] = result
        return result

    def _direct(self, gamma, params, goal):
        if isinstance(goal, Atom) and not goal.p and goal.op in ('=', '>=', '|'):
            return self.atom_proof(gamma, params, goal)
        if isinstance(goal, Atom) and goal.op == '|' and gamma:
            proof = self._promotion(gamma, goal)
            if proof:
                return proof
        # 整除目标的联合商构造：商多项式由联合见证求解、等式由多项式倍式
        # 组合重放（divides_intro），自检通过才返回。
        if (isinstance(goal, Predicate) and goal.name == 'divides'
                and len(goal.polys) == 2) or \
                (isinstance(goal, Atom) and goal.op == '|' and goal.modulus):
            node = self._divides_via_joint(gamma, params, goal)
            if node is not None:
                return node
        if (isinstance(goal, Predicate) or any(isinstance(g, Predicate) for g in gamma)
                or isinstance(goal, (Or, FalseF))
                or (isinstance(goal, Atom) and (goal.op == '|' or
                    (goal.op == '=' and any(isinstance(g, Atom) and g.op == '=' for g in gamma))))):
            from .qprime_search import direct
            proof = direct(self, gamma, params, goal)
            if proof:
                return proof
        # 通用递降路由只挂在 _direct（try_arithmetic 走 _special，不受影响）；
        # plan() 廉价形状门控后才启动有界的 gdescent 尝试，同分支结果缓存、
        # 同等式失败不再重试，总尝试次数随节点预算有界。
        key = (gamma, params, goal)
        if key not in self._kernel_cache:
            node = None
            from .kernel_route import build, plan
            info = plan(gamma, params, goal, self.domain)
            if info is not None:
                fresh = [c for c in info['candidates']
                         if str(c['equation']) not in self._kernel_failed]
                if fresh and self._kernel_tries < max(1, self.node_budget // 256):
                    self._kernel_tries += 1
                    info = {**info, 'candidates': fresh}
                    node = build(info, deadline=self.deadline,
                                 allowed_rules=self.descent_rules)
                    if node is None:
                        self._kernel_failed.update(
                            str(c['equation']) for c in fresh)
            self._kernel_cache[key] = node
        if self._kernel_cache[key] is not None:
            return self._kernel_cache[key]
        if isinstance(goal, (Atom, FalseF)):
            return _special(gamma, goal, self.domain, self.deadline, params)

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
        residue_promotions = ()
        if projection is None:
            clash = _clash(gamma)
            if clash:
                yield clash if isinstance(goal, FalseF) else {'rule': 'false_elim', 'proof': clash}
                return
            proof = self._direct(gamma, params, goal)
            if proof is not None:
                yield proof
                return
            # 同余剪枝+事实回流（每分支自动；_direct 优先以保留既有证书路径）。
            residue_clash, residue_promotions = self._residue_analyze(gamma)
            if residue_clash:
                yield residue_clash if isinstance(goal, FalseF) else {
                    'rule': 'false_elim', 'proof': residue_clash}
                return
            promo = _promotion_match(goal, residue_promotions)
            if promo is not None:
                yield promo
                return
        for fact, proof in ([projection] if projection
                            else self._facts(gamma, params, goal, residue_promotions)):
            if fact in gamma:
                continue
            for tail in self.search(gamma + (fact,), params, goal, depth + 1, path):
                yield {'rule': 'cut', 'formula': formula_to_json(fact), 'proof': proof, 'then': tail}
                return
            # 联结词目标在事实子树失败后仍可尝试其他事实与结论引入
            if not isinstance(goal, (And, Or)):
                return
        if isinstance(goal, (Atom, FalseF)):
            proof = self.atom_proof(gamma, params, goal)
            if proof is not None:
                yield proof
                return

        # 2) 前件为 ∃/∨ 的消去优先（蕴含前件 ∃ 消去等）
        yield from self._exists_elims(gamma, params, goal, depth, path)
        yield from self._or_elims(gamma, params, goal, depth, path)
        yield from self._divides_elims(gamma, params, goal, depth, path)
        # Exists 目标先试复用型行约化（直达见证），fresh 型留待普通引入之后；
        # 非 Exists 目标两型都先行，避免无谓枚举烧预算。
        yield from self._euclid_facts_elims(
            gamma, params, goal, depth, path,
            kinds={'reuse'} if isinstance(goal, Exists) else {'reuse', 'fresh'})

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

        # 4.5) fresh 型行约化事实（普通引入失败后）
        yield from self._euclid_facts_elims(gamma, params, goal, depth, path,
                                            kinds={'fresh'})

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

    def _euclid_facts_elims(self, gamma, params, goal, depth, path, kinds):
        """欧几里得行约化事实引入：对候选整数多项式对 (U,V) 经
        euclid_facts 续延节点在上下文加入 gcd(U,V)=g、g=U*s+V*t、
        U=g*h、V=g*k 四事实，主目标仍由后续普通规则证明。候选来自
        gcd 前提/goal 谓词/goal 等式系数；同一对与模式每分支至多
        一次、总数有界，失败只是回溯。"""
        if self.domain != 'integer' \
                or sum(1 for t in path if isinstance(t, tuple) and t
                       and t[0] == 'eufacts') >= 3:
            return
        # 未拆解的 And/Imp/ForAll 目标过早应用会绕过尚未引入的前提、并在
        # 扩展 gamma 上先行搜索整个合取/蕴含而烧尽全局候选预算；由引入
        # 后的子目标（具体的 gcd 值/线性组合上下文）按需生成。大上下文
        # 与深层节点不再介入，避免递归重复挤占原有预算。
        if isinstance(goal, (And, ForAll, Imp)) or len(gamma) > 48 or depth > 24:
            return
        from .qeuclid import build_facts, pair_candidates
        for U, V, mode in pair_candidates(gamma, goal, params):
            kind, G = mode
            if kind not in kinds:
                continue
            if kind == 'fresh' and not poly_vars(U) and not poly_vars(V):
                # 常数对的 gcd 值可由常系数构造直接得到，引入行约化
                # 事实只会新开搜索节点并重置节点候选计数，造成重复生成。
                continue
            token = ('eufacts', tuple(sorted(U.items())),
                     tuple(sorted(V.items())), kind,
                     tuple(sorted(G.items())) if G else None)
            if token in path:
                continue
            present = False
            for g0 in gamma:
                if not (isinstance(g0, Predicate) and g0.name == 'gcd'
                        and len(g0.polys) == 3 and g0.polys[0] == U
                        and g0.polys[1] == V):
                    continue
                gg = g0.polys[2]
                if kind == 'reuse' and gg != G:
                    continue
                for e0 in gamma:
                    if isinstance(e0, Atom) and e0.op == '=' and e0.modulus == 0:
                        if any(e0.p == add(add(gg, mul(U, mono(s)), -1),
                                           mul(V, mono(t)), -1)
                               for s in params for t in params):
                            present = True
                            break
                if present:
                    break
            if present:
                continue
            built = build_facts(gamma, params, goal, U, V, mode)
            if built is None:
                continue
            node0, gamma2, params2 = built
            for tail in self.search(gamma2, params2, goal, depth + 1,
                                    path | {token}):
                yield {**node0, 'then': tail}
                return

    def _divides_elims(self, gamma, params, goal, depth, path):
        """整除提取商消去：d|c 前提经 divides_elim 规则得到商的存在式，
        再用 exists_elim 引入新鲜符号（整数域一元商式；自然/正域差分两元式）。
        只对 Exists 目标、商式未出现、总数有界；失败只是回溯，不堵其他路径。"""
        if not isinstance(goal, Exists) or self.domain == 'real' \
                or sum(1 for t in path if isinstance(t, tuple) and t
                       and t[0] == 'divelim') >= 3:
            return
        gvars = set(free_vars(goal))
        for i, g in enumerate(gamma):
            dc = None
            if isinstance(g, Predicate) and g.name == 'divides' and len(g.polys) == 2:
                dc = g.polys
            elif isinstance(g, Atom) and g.op == '|' and g.modulus:
                dc = (scale(ONE, g.modulus), g.p)
            if dc is None:
                continue
            dpoly, cpoly = dc
            pvars = set(poly_vars(dpoly)) | set(poly_vars(cpoly))
            if not pvars <= set(params) or not pvars & gvars:
                continue
            if any(v.denominator != 1 for p in dc for v in p.values()):
                continue
            token = ('divelim', i, tuple(sorted(dpoly.items())),
                     tuple(sorted(cpoly.items())))
            if token in path:
                continue
            present = False
            for g0 in gamma:
                if isinstance(g0, Atom) and g0.op == '=' and g0.modulus == 0:
                    if any(add(g0.p, mul(dpoly, mono(v))) == cpoly for v in params):
                        present = True
                        break
                if isinstance(g0, Exists) and isinstance(g0.body, Atom) \
                        and g0.body.p == add(cpoly, mul(dpoly, mono(g0.var)), -1):
                    present = True
                    break
                if isinstance(g0, Exists) and isinstance(g0.body, Exists) \
                        and isinstance(g0.body.body, Atom) \
                        and g0.body.body.p == add(add(cpoly, mul(dpoly, mono(g0.var)), -1),
                                                  mul(dpoly, mono(g0.body.var)), 1):
                    present = True
                    break
            if present:
                continue
            k = self.fresh(gamma, params, goal)
            if k is None:
                continue
            if self.domain == 'integer':
                fact = Exists(k, atom(add(cpoly, mul(dpoly, mono(k)), -1), '='))
            else:
                k2 = self.fresh(gamma, params, goal, extra=(k,))
                if k2 is None:
                    continue
                fact = Exists(k, Exists(k2, atom(
                    add(add(cpoly, mul(dpoly, mono(k)), -1),
                        mul(dpoly, mono(k2)), 1), '=')))
            # 只 cut 商存在式；子树内既有 _exists_elims 按树序 gamma 消去它，
            # 前提下标与核验器逐步增长的上下文天然一致。
            subpath = path | {token}
            for body_proof in self.search(gamma + (fact,), params,
                                          goal, depth + 1, subpath):
                yield {'rule': 'cut', 'formula': formula_to_json(fact),
                       'proof': {'rule': 'divides_elim', 'ref': i},
                       'then': body_proof}
                return

    def _intros(self, gamma, params, goal, depth, path):
        if isinstance(goal, And):
            for lp in self.search(gamma, params, goal.left, depth + 1, path):
                for rp in self.search(gamma, params, goal.right, depth + 1, path):
                    yield {'rule': 'and_intro', 'left': lp, 'right': rp}
                    return
        elif isinstance(goal, Or):
            # 现成假设/显然恒真分支先行（零候选即可命中时不应先走复杂
            # 分支烧尽预算），其次含 Exists/Predicate 的分支；其余分支
            # 仍回溯另一分支（稳定排序保持同级左右次序）。
            def _rich(f):
                if isinstance(f, (Exists, Predicate)):
                    return True
                return any(_rich(c) for c in children(f))

            def _trivial(f):
                if f in gamma:
                    return True
                return isinstance(f, Atom) and qcheck._holds_const(
                    f.p, f.op, f.modulus) is True

            branches = [('left', goal.left), ('right', goal.right)]
            branches.sort(key=lambda kv: (0 if _trivial(kv[1]) else 1,
                                           0 if _rich(kv[1]) else 1))
            for side, sub in branches:
                for p in self.search(gamma, params, sub, depth + 1, path):
                    yield {'rule': f'or_intro_{side}', 'proof': p}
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
            token = self._push_qt()
            try:
                for p in self.search(gamma, params + (e,), inst, depth + 1, path):
                    yield {'rule': 'forall_intro', 'eigen': e, 'proof': p}
                    return
            except _SubtreeBudget as err:
                if err.token != token:
                    raise
                # 本全称子树累计节点超限：剪枝该子树，交由上层回溯。
            finally:
                self._pop_qt(token)
        elif isinstance(goal, Exists):
            self.exists_nodes += 1
            token = self._push_qt()
            try:
                local = 0
                melted = False
                chain = []
                _body = goal
                while isinstance(_body, Exists):
                    chain.append(_body.var)
                    _body = _body.body
                # 嵌套链优先 qjoint 纯恒等联合合成：逐层笛卡尔枚举会把全局
                # 候选预算耗在最深层；联合组至多消耗本节点 exists_budget 个
                # 候选，失败后回落单变量枚举（含线性稿模 gamma 等式的联合
                # 候选，其计数仍为每层一份）。不改任何预算上限。
                if len(chain) >= 2:
                    proof, used = self._joint_proof(
                        gamma, params, tuple(chain), _body, depth, path,
                        self.exists_budget)
                    local += used
                    if proof is not None:
                        yield proof
                        return
                for w in self.witness_candidates(goal.body, goal.var, params, gamma):
                    if self.candidates >= self.witness_budget:
                        self.budget_reasons['witness_budget'] += 1
                        raise _Budget('witness_budget')
                    if local >= self.exists_budget:
                        # 本 Exists 节点的独立候选熔断：只放弃该节点继续枚举
                        # 候选，回溯到上层其他分支；全局上限仍是最后硬顶。
                        self.budget_reasons['exists_budget'] += 1
                        melted = True
                        break
                    local += 1
                    self.candidates += 1
                    if self._degree_reject(gamma, goal.body, goal.var, w):
                        self.budget_reasons['degree_reject'] += 1
                        continue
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
                    if self._quick_reject(gamma, params, inst, w):
                        self.budget_reasons['quick_reject'] += 1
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
                # 单变量: 原枚举优先且短路不变; 仅当候选自然耗尽 (未触发
                # 本节点熔断、仍有剩余候选额度) 时补一次 qjoint 联合合成,
                # 覆盖原简单项之外的乘积单项式根等形态。其预算仍是本节点
                # exists_budget 的剩余部分, 不另开额度。
                if len(chain) == 1 and not melted and local < self.exists_budget:
                    proof, used = self._joint_proof(
                        gamma, params, tuple(chain), _body, depth, path,
                        self.exists_budget - local)
                    if proof is not None:
                        yield proof
                        return
            except _SubtreeBudget as err:
                if err.token != token:
                    raise
                # 本存在子树累计节点超限：剪枝该子树，交由上层回溯
                # （外层 ∃ 的下一个候选或其它规则仍可继续，故非反例）。
            finally:
                self._pop_qt(token)

    def _cuts(self, gamma, params, goal, depth, path):
        # 全称实例化：结论中出现的参数单项式优先实例化（更易命中相关
        # 全称前提的实例，如展开素数定义的因子实例），其余顺序不变。
        atoms = []
        self._collect_atoms(goal, atoms)
        terms = self._simple_terms(params, atoms)
        goal_monos = [mono(v) for v in free_vars(goal)]
        if goal_monos:
            terms.sort(key=lambda t: 0 if any(t == m for m in goal_monos) else 1)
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
                           descent_rules, info, qrep=True):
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


def _special(gamma, goal, domain, deadline, params=()):
    if time.monotonic() >= deadline:
        return None
    if isinstance(goal, Atom) and goal.op in ('>', '>='):
        if not any(isinstance(g, Atom) and max(map(len, g.p), default=0) >= 2 for g in gamma):
            return None
        from .qorder_search import propose
        return propose(gamma, goal, domain, deadline=min(deadline, time.monotonic() + 0.35))
    if isinstance(goal, FalseF) or (isinstance(goal, Atom) and goal.op == '!=') \
            or (isinstance(goal, Not) and isinstance(goal.sub, Atom)
                and goal.sub.op == '='):
        from . import qdescent_search, qhalf_search, qshift_search
        return (qhalf_search.propose(gamma, goal, domain, deadline=deadline, params=params)
                or qdescent_search.propose(gamma, goal, domain)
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
          node_budget=2048, witness_budget=96, exists_budget=None,
          quantifier_budget=None, descent_rules=None,
          recurrence=True, recurrence_budget=None, invariants=True,
          qrep=True, qrep_budget=None):
    """量化搜索。exists_budget 是每个 Exists 节点独立的候选上限，
    quantifier_budget 是每个交替量词子树在 _tick 中累计的独立节点上限；
    两者默认（None）都是独立于全局预算的固定资源上限，用户拉高全局
    node/witness 预算不会放大它们。熔断只剪枝该节点/子树并回溯。

    recurrence 为原搜索返回 unknown 后且总时间有余时的补救式递归
    见证搜索（默认开启，可调用时关闭消融）：其时间片不超过剩余
    时间与 recurrence_budget（默认上限 3 秒）中的较小者，不放大
    原全局/单节点预算；调用者任一预算显式小于默认值时不启动递归
    补救（reason='explicit_budget_small'），候选计数独立记在
    stats['recurrence']。
    递归搜索失败只是 UNKNOWN 侧信息，不构成反例；候选证书仍须经
    qcheck.verify 最终核对才可返回 proved。

    invariants 为辅助不变量补救（默认开启，False 同时关闭差分轨道与
    可变宽度区间分类两条新路线）：原策略与反例搜索均未解决、且有剩余
    总时间时触发，两条路线共用至多 2 秒的额外时间片且不越过总截止
    （区间适用时先限时尝试，见 qinvsearch.search_both）；调用者任一
    预算显式小于默认值时不启动；候选仍须经 qcheck.verify 按原题复核，
    内部核验失败记入 stats['invariants'] 且不返回该证书。搜索失败
    不构成反例。

    qrep 为事实图补救（默认开启，False 消融）：原搜索、递归/不变量补救与
    反例搜索均未解决、且有剩余总时间时触发；仅自然数域全称原题，时间片
    不超过剩余时间与 qrep_budget（默认 3 秒）的较小者，调用者任一预算显式
    小于默认值时不启动；候选仍须经 qcheck.verify 的 qrep_goal 容器按原题
    复核才可 proved。qrep_search 模块/接口缺失时 fail-closed 记
    unavailable，搜索失败只是 UNKNOWN 侧信息。qrep 与 descent_rules
    独立：后者只约束 kernel_descent 内递降规则，不开关本路线。

    qspec 为通用实例化补救（与 qrep 同开关、共用 qrep_budget 时间池
    按已耗扣减，qrep=False 即消融）：qrep 路线未闭合后，从原式自动
    抽取正定对角二次型 Q 与
    整系数一元多项式 P，搜索 P 非负证书并经 qrep 规划基引理
    ∀t∈N ∃w Q(w)=t，再由 qspec_goal 容器（见 qspec_check：全称实例化
    + 域包含 + 等式替换）独立重放。仅 natural/integer 域（整数域须
    覆盖负半轴，positive 见证域拒绝）；时间片由 qrep_budget 与剩余
    总截止共同限定，模块缺失 fail-closed，失败只是 UNKNOWN 侧信息。

    refute 为多层存在量词树反例搜索（原搜索与各证明补救均未闭合、
    且有剩余总时间时触发）：单参数、至少两层 ∃ 的整数系数等式型
    命题按域枚举小赋值，given 地面为真后构造带 env 的反证子树
    （模穷尽/符号两类，见 _refutation_tree），候选经 qcheck 按原题
    重放才可 disproved；整体至多 2 秒、单 env 至多 0.75 秒且不越
    总截止。原全局预算在默认额度内耗尽（witness/node_budget）时
    仍尝试，调用者任一预算显式小于默认值时不启动，现有快路径与
    legacy env 反例不变。失败只是 UNKNOWN 侧信息。"""
    start = time.monotonic()
    stats = {'time': 0.0, 'nodes': 0, 'candidates': 0, 'reason': '',
             'invariants': {'attempted': False, 'reason': 'not_started',
                            'rule': None,
                            'k': None, 'classes': 0, 'trials': 0,
                            'point_attempts': 0, 'enhance_attempts': 0,
                            'tracks': 0, 'leaves': 0, 'time': 0.0,
                            'interval': {'attempted': False,
                                         'reason': 'not_started',
                                         'trials': 0, 'time': 0.0},
                            'difference': {'attempted': False,
                                           'reason': 'not_started',
                                           'k': None, 'classes': 0,
                                           'trials': 0, 'point_attempts': 0,
                                           'enhance_attempts': 0,
                                           'tracks': 0, 'leaves': 0,
                                           'time': 0.0}},
             'recurrence': {'attempted': False, 'reason': 'not_started',
                            'mode': None, 'k': None, 'transforms': 0,
                            'base_attempts': 0, 'fit_attempts': 0,
                            'relation_attempts': 0,
                            'relation_status': 'not_run',
                            'time': 0.0},
             'qrep': {'attempted': False, 'reason': 'not_started',
                      'time': 0.0},
             'qspec': {'attempted': False, 'reason': 'not_started',
                       'time': 0.0},
             'refute': {'attempted': False, 'reason': 'not_started',
                        'combos': 0, 'tree_attempts': 0, 'cert_kind': None,
                        'time': 0.0},
             'exists_nodes': 0,
             'exists_budget': (_DEFAULT_EXIST_CANDIDATES
                               if exists_budget is None else exists_budget),
             'quantifier_budget': (_DEFAULT_QUANTIFIER_NODES
                                   if quantifier_budget is None else quantifier_budget),
             'reasons': {'node_budget': 0, 'witness_budget': 0,
                         'exists_budget': 0, 'quick_reject': 0,
                         'degree_reject': 0, 'quantifier_budget': 0}}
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
        if exists_budget is not None and (type(exists_budget) is not int or exists_budget < 1):
            raise ValueError('exists_budget 必须是正整数或 None')
        if quantifier_budget is not None and (type(quantifier_budget) is not int
                                              or quantifier_budget < 1):
            raise ValueError('quantifier_budget 必须是正整数或 None')
        if type(recurrence) is not bool:
            raise ValueError('recurrence 应为 bool')
        if type(invariants) is not bool:
            raise ValueError('invariants 应为 bool')
        if type(qrep) is not bool:
            raise ValueError('qrep 应为 bool')
        if qrep_budget is not None:
            if type(qrep_budget) is bool:
                raise ValueError('qrep_budget 应为正数或 None')
            try:
                _qb = float(qrep_budget)
            except (TypeError, ValueError):
                raise ValueError('qrep_budget 应为正数或 None') from None
            if not isfinite(_qb) or _qb <= 0:
                raise ValueError('qrep_budget 应为正数或 None')
        if recurrence_budget is not None:
            if type(recurrence_budget) is bool:
                raise ValueError('recurrence_budget 应为正数或 None')
            try:
                _rb = float(recurrence_budget)
            except (TypeError, ValueError):
                raise ValueError('recurrence_budget 应为正数或 None') from None
            if not isfinite(_rb) or _rb <= 0:
                raise ValueError('recurrence_budget 应为正数或 None')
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
    prover = _Prover(domain, deadline, node_budget, witness_budget,
                     exists_budget, quantifier_budget, descent_rules=descent_rules)

    def _sync():
        stats.update({'nodes': prover.nodes, 'candidates': prover.candidates,
                      'exists_nodes': prover.exists_nodes,
                      'reasons': dict(prover.budget_reasons)})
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
            if qcheck.verify(goal, cert, given=given, domain=domain,
                             descent_rules=descent_rules) is True:
                _sync()
                stats.update({'time': time.monotonic() - start, 'reason': 'proved'})
                return {'status': 'proved', 'certificate': cert, 'stats': stats}
            stats['reason'] = '内部核验未通过，放弃该证书'
        except ValueError as e:
            stats['reason'] = f'内部核验未通过，放弃该证书：{e}'
    # 原搜索未给出经核验的证明时，在剩余总时间内做独立限额的递归
    # 见证补救搜索；不适用情形快速跳过，搜索失败不构成反例。
    rec = stats['recurrence']
    if not recurrence:
        rec['reason'] = 'disabled'
    elif time.monotonic() >= deadline:
        rec['reason'] = 'no_time_remaining'
    elif domain not in ('natural', 'positive'):
        rec['reason'] = 'inapplicable:domain'
    elif gamma or params:
        # gamma/params 非空时契约不适用：不得丢弃前提另行搜索，
        # 明确记录后快速回退，不把无解当反例。
        rec['reason'] = 'inapplicable:params_present'
    elif (node_budget < 2048 or witness_budget < 96
          or (exists_budget is not None
              and exists_budget < _DEFAULT_EXIST_CANDIDATES)
          or (quantifier_budget is not None
              and quantifier_budget < _DEFAULT_QUANTIFIER_NODES)):
        # 调用者显式设了小于默认的预算：保留其语义，不以附加递归
        # 搜索越过该上限（时间预算另由子截止控制）。
        rec['reason'] = 'explicit_budget_small'
    else:
        from . import qrecsearch
        _cap = 3.0 if recurrence_budget is None else float(recurrence_budget)
        _now = time.monotonic()
        _sub_deadline = min(deadline, _now + _cap)
        _rec_stats = {}
        _rec_start = time.monotonic()
        try:
            _node = qrecsearch.search(wrapped, domain, deadline=_sub_deadline,
                                      stats=_rec_stats)
        except TooLarge as _err:
            # 真实超界保守回退：记 reason 后按 UNKNOWN 路径继续，
            # 不把超界冒充证明/反例；普通逻辑错误不捕获、照常冒出。
            rec.update(_rec_stats)
            rec['attempted'] = True
            rec['reason'] = ('resource_limit:TooLarge:%s' % _err)[:500]
            _node = None
        else:
            rec.update(_rec_stats)
        rec['time'] = time.monotonic() - _rec_start
        if _node is not None:
            _cert = {'goal': goal, 'given': given, 'domain': domain,
                     'proof': {'kind': 'proved', 'tree': _node}}
            try:
                if qcheck.verify(goal, _cert, given=given, domain=domain,
                                 descent_rules=descent_rules) is True:
                    _sync()
                    stats.update({'time': time.monotonic() - start,
                                  'reason': 'proved'})
                    return {'status': 'proved', 'certificate': _cert,
                            'stats': stats}
                rec['reason'] = 'verify_failed:内部核验未通过'
            except ValueError as _err:
                rec['reason'] = f'verify_failed:{_err}'
    # 失败见证不是反例：只接受经核验的具体赋值
    if not stats['reason'] and time.monotonic() < deadline:
        ccert = _counterexample(goal, given, domain, goal_f, given_fs, deadline)
        if ccert is not None:
            stats['refute'].update({'attempted': True,
                                    'reason': 'found_legacy',
                                    'cert_kind': 'legacy_env'})
            _sync()
            stats.update({'time': time.monotonic() - start, 'reason': 'disproved'})
            return {'status': 'disproved', 'certificate': ccert, 'stats': stats}
    # 辅助不变量补救：原证明与反例均未解决且有剩余总时间时触发，
    # 差分与区间两条路线共用至多 2 秒且不越过总截止；显式小预算与
    # 不适用域/前提时快速跳过。
    inv = stats['invariants']
    if not invariants:
        inv['reason'] = 'disabled'
    elif time.monotonic() >= deadline:
        inv['reason'] = 'no_time_remaining'
    elif domain not in ('natural', 'positive'):
        inv['reason'] = 'inapplicable:domain'
    elif gamma or params:
        inv['reason'] = 'inapplicable:params_present'
    elif (node_budget < 2048 or witness_budget < 96
          or (exists_budget is not None
              and exists_budget < _DEFAULT_EXIST_CANDIDATES)
          or (quantifier_budget is not None
              and quantifier_budget < _DEFAULT_QUANTIFIER_NODES)):
        inv['reason'] = 'explicit_budget_small'
    else:
        from . import qinvsearch
        _now = time.monotonic()
        _sub_deadline = min(deadline, _now + 2.0)
        _inv_stats = {}
        _inv_start = time.monotonic()
        try:
            _inode = qinvsearch.search_both(wrapped, domain,
                                            deadline=_sub_deadline,
                                            stats=_inv_stats)
        except TooLarge as _err:
            inv.update(_inv_stats)
            inv['attempted'] = True
            inv['reason'] = ('resource_limit:TooLarge:%s' % _err)[:500]
            _inode = None
        else:
            inv.update(_inv_stats)
        inv['time'] = time.monotonic() - _inv_start
        if _inode is not None:
            _icert = {'goal': goal, 'given': given, 'domain': domain,
                      'proof': {'kind': 'proved', 'tree': _inode}}
            try:
                if qcheck.verify(goal, _icert, given=given, domain=domain,
                                 descent_rules=descent_rules) is True:
                    _sync()
                    stats.update({'time': time.monotonic() - start,
                                  'reason': 'proved'})
                    return {'status': 'proved', 'certificate': _icert,
                            'stats': stats}
                inv['reason'] = 'verify_failed:内部核验未通过'
            except ValueError as _err:
                inv['reason'] = f'verify_failed:{_err}'
            if not stats['reason']:
                stats['reason'] = '内部核验未通过，放弃该证书（invariants）'
    # qrep 事实图补救：仅自然数域全称原题；模块/接口缺失 fail-closed，
    # 候选须经 qcheck.verify 的 qrep_goal 容器按原题复核。权重由当前
    # wrapped 原 AST 抽取，discover 显式传入 wrapped/given 列表，
    # 时间片由 qrep_budget 与剩余总截止共同限定。
    qr = stats['qrep']
    _head = wrapped
    while isinstance(_head, Imp):
        _head = _head.right
    # qrep/qspec 两条补救共用同一 qrep_budget 时间池：qrep 实际启动
    # 时记起点，其后 qspec 的切片 = 水池上限减去已耗（含 qrep 用时），
    # 再与总截止共同取小，避免两次补救各得一份满额切片。
    _rescue_cap = 3.0 if qrep_budget is None else float(qrep_budget)
    _rescue_start = None
    if not qrep:
        qr['reason'] = 'disabled'
    elif time.monotonic() >= deadline:
        qr['reason'] = 'no_time_remaining'
    elif domain != 'natural':
        qr['reason'] = 'inapplicable:domain'
    elif not isinstance(_head, ForAll):
        qr['reason'] = 'inapplicable:not_universal'
    elif (node_budget < 2048 or witness_budget < 96
          or (exists_budget is not None
              and exists_budget < _DEFAULT_EXIST_CANDIDATES)
          or (quantifier_budget is not None
              and quantifier_budget < _DEFAULT_QUANTIFIER_NODES)):
        qr['reason'] = 'explicit_budget_small'
    else:
        _cap = _rescue_cap
        _budget_s = min(_cap, deadline - time.monotonic())
        _qrep_start = time.monotonic()
        _rescue_start = _qrep_start
        if _budget_s <= 0:
            qr['reason'] = 'no_time_remaining'
        else:
            try:
                from . import qrep_search
                from .qrep_check import parse_universal_goal_ast, validate_weights
                _discover = getattr(qrep_search, 'discover', None)
                if not callable(_discover):
                    qr['reason'] = 'unavailable:qrep_search_missing_discover'
                else:
                    _weights = None
                    try:
                        _raw_weights = parse_universal_goal_ast(
                            wrapped, list(gamma), domain)['weights']
                    except ValueError as _err:
                        qr['reason'] = (f'inapplicable:statement_shape:{_err}')[:500]
                    else:
                        try:
                            # 共用约束（维数 1..6 等须与核验端一致）：超界是
                            # 本路线不适用，窄捕获 ValueError 后安全跳过，
                            # 不宽泛吞错、也不放行未知权重。
                            _weights = validate_weights(_raw_weights)
                        except ValueError as _err:
                            qr['reason'] = (
                                f'inapplicable:weights_not_supported'
                                f'(dim={len(_raw_weights)}):{_err}')[:500]
                    if _weights is not None:
                        qr['attempted'] = True
                        _sub_stats = {}
                        _found = _discover(
                            _weights, goal_ast=wrapped,
                            given_ast=list(gamma), domain=domain,
                            request='all_rep_nat', time_budget_s=_budget_s,
                            stats=_sub_stats)
                        qr['discover'] = {
                            k: _sub_stats[k] for k in
                            ('reason', 'failed_branch_reason', 'nodes',
                             'final_rules') if k in _sub_stats}
                        if _found is None:
                            qr['reason'] = 'not_found'
                        else:
                            _qnode = _found if (isinstance(_found, dict)
                                                 and _found.get('rule') == 'qrep_goal') \
                                else {'rule': 'qrep_goal', 'cert': _found}
                            _qcert = {'goal': goal, 'given': given,
                                      'domain': domain,
                                      'proof': {'kind': 'proved', 'tree': _qnode}}
                            try:
                                if qcheck.verify(goal, _qcert, given=given,
                                                 domain=domain,
                                                 descent_rules=descent_rules,
                                                 qrep=qrep) is True:
                                    qr['reason'] = 'found'
                                    qr['time'] = time.monotonic() - _qrep_start
                                    _sync()
                                    stats.update(
                                        {'time': time.monotonic() - start,
                                         'reason': 'proved'})
                                    return {'status': 'proved',
                                            'certificate': _qcert,
                                            'stats': stats}
                                qr['reason'] = 'verify_failed:内部核验未通过'
                            except ValueError as _err:
                                qr['reason'] = f'verify_failed:{_err}'
                            if not stats['reason']:
                                stats['reason'] = '内部核验未通过，放弃该证书（qrep）'
            except ImportError:
                qr['reason'] = 'unavailable:qrep_module_missing'
            except TooLarge as _err:
                qr['attempted'] = True
                qr['reason'] = ('resource_limit:TooLarge:%s' % _err)[:500]
            except TypeError as _err:
                qr['attempted'] = True
                qr['reason'] = (f'unavailable:discover_call_failed:{_err}')[:500]
            qr['time'] = time.monotonic() - _qrep_start
    # qspec 通用实例化补救：qrep 未闭合后尝试 Q(w)=P(n) 形状；与 qrep
    # 同开关且共用 qrep_budget 时间池（按 qrep 已耗扣减、与总截止取
    # 小）。恒等代换 P(n)=n（自然域）与 qrep 整题请求同一搜索：qrep
    # 已实际尝试同一规划且未证时不重复调用（仅限本补救入口，qspec
    # 模块直调不受影响）。抽取/规划失败快速跳过，候选须经
    # qcheck.verify 的 qspec_goal 容器按原题复核。
    qs = stats['qspec']
    if not qrep:
        qs['reason'] = 'disabled'
    elif time.monotonic() >= deadline:
        qs['reason'] = 'no_time_remaining'
    elif domain not in ('natural', 'integer'):
        qs['reason'] = 'inapplicable:domain'
    elif not isinstance(_head, ForAll):
        qs['reason'] = 'inapplicable:not_universal'
    elif (node_budget < 2048 or witness_budget < 96
          or (exists_budget is not None
              and exists_budget < _DEFAULT_EXIST_CANDIDATES)
          or (quantifier_budget is not None
              and quantifier_budget < _DEFAULT_QUANTIFIER_NODES)):
        qs['reason'] = 'explicit_budget_small'
    else:
        _spent = (0.0 if _rescue_start is None
                  else time.monotonic() - _rescue_start)
        _cap = _rescue_cap - _spent
        _budget_s = min(_cap, deadline - time.monotonic())
        _qspec_start = time.monotonic()
        if _budget_s <= 0:
            qs['reason'] = 'no_time_remaining'
        else:
            try:
                from . import qspec_search
                from .qspec_check import parse_spec_goal_ast, validate_weights
                _discover = getattr(qspec_search, 'discover', None)
                if not callable(_discover):
                    qs['reason'] = 'unavailable:qspec_search_missing_discover'
                else:
                    _weights = None
                    _spec_poly = None
                    try:
                        _spec = parse_spec_goal_ast(
                            wrapped, list(gamma), domain)
                        _raw_weights = _spec['weights']
                        _spec_poly = _spec['poly']
                    except ValueError as _err:
                        qs['reason'] = (f'inapplicable:statement_shape:{_err}')[:500]
                    else:
                        try:
                            _weights = validate_weights(_raw_weights)
                        except ValueError as _err:
                            qs['reason'] = (
                                f'inapplicable:weights_not_supported'
                                f'(dim={len(_raw_weights)}):{_err}')[:500]
                    if (_weights is not None and domain == 'natural'
                            and _spec_poly == [0, 1] and qr.get('attempted')):
                        # 恒等代换：qrep 已对同一整题结论实际规划未证，
                        # qspec 内部将重复同一基引理搜索，本入口跳过；
                        # qspec_search.discover 直调仍可处理恒等式。
                        qs['reason'] = 'duplicate_of_qrep_identity'
                    elif _weights is not None:
                        qs['attempted'] = True
                        _sub_stats = {}
                        _found = _discover(
                            _weights, goal_ast=wrapped,
                            given_ast=list(gamma), domain=domain,
                            time_budget_s=_budget_s, stats=_sub_stats)
                        qs['discover'] = {
                            k: _sub_stats[k] for k in
                            ('reason', 'poly_reason', 'shifts',
                             'base_request') if k in _sub_stats}
                        if _found is None:
                            qs['reason'] = 'not_found'
                        else:
                            _snode = _found if (isinstance(_found, dict)
                                                 and _found.get('rule') == 'qspec_goal') \
                                else {'rule': 'qspec_goal', 'cert': _found}
                            _scert = {'goal': goal, 'given': given,
                                      'domain': domain,
                                      'proof': {'kind': 'proved', 'tree': _snode}}
                            try:
                                if qcheck.verify(goal, _scert, given=given,
                                                 domain=domain,
                                                 descent_rules=descent_rules,
                                                 qrep=qrep) is True:
                                    qs['reason'] = 'found'
                                    qs['time'] = time.monotonic() - _qspec_start
                                    _sync()
                                    stats.update(
                                        {'time': time.monotonic() - start,
                                         'reason': 'proved'})
                                    return {'status': 'proved',
                                            'certificate': _scert,
                                            'stats': stats}
                                qs['reason'] = 'verify_failed:内部核验未通过'
                            except ValueError as _err:
                                qs['reason'] = f'verify_failed:{_err}'
                            if not stats['reason']:
                                stats['reason'] = '内部核验未通过，放弃该证书（qspec）'
            except ImportError:
                qs['reason'] = 'unavailable:qspec_module_missing'
            except TooLarge as _err:
                qs['attempted'] = True
                qs['reason'] = ('resource_limit:TooLarge:%s' % _err)[:500]
            except TypeError as _err:
                qs['attempted'] = True
                qs['reason'] = (f'unavailable:discover_call_failed:{_err}')[:500]
            qs['time'] = time.monotonic() - _qspec_start
    # 多层存在量词树反例：置于全部证明补救之后，未闭合且有剩余总时间
    # 时做严格限额的真实尝试。stats['reason'] 为 witness/node_budget
    # （默认额度内耗尽）时不跳过；任一预算显式小于默认值则保留其
    # 语义不启动（与各补救路线一致）；超时/内部核验失败同样不启动。
    rf = stats['refute']
    _explicit_small = (node_budget < 2048 or witness_budget < 96
                       or (exists_budget is not None
                           and exists_budget < _DEFAULT_EXIST_CANDIDATES)
                       or (quantifier_budget is not None
                           and quantifier_budget < _DEFAULT_QUANTIFIER_NODES))
    if _explicit_small:
        rf['reason'] = 'explicit_budget_small'
    elif stats['reason'] not in ('', 'witness_budget', 'node_budget'):
        rf['reason'] = 'blocked:prior_reason'
    elif time.monotonic() >= deadline:
        rf['reason'] = 'no_time_remaining'
    else:
        _rcert = _quantified_refutation(goal, given, domain, goal_f,
                                        given_fs, deadline, descent_rules, rf,
                                        qrep=qrep)
        if _rcert is not None:
            _sync()
            stats.update({'time': time.monotonic() - start,
                          'reason': 'disproved'})
            return {'status': 'disproved', 'certificate': _rcert,
                    'stats': stats}
    if not stats['reason'] and time.monotonic() >= deadline:
        stats['reason'] = '超时'
    if not stats['reason']:
        stats['reason'] = 'unknown（当前搜索能力不足或命题可能为假，失败见证不构成反例）'
    _sync()
    stats.update({'time': time.monotonic() - start})
    return {'status': 'unknown', 'certificate': None, 'stats': stats}
