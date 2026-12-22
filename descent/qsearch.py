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

    def _direct(self, gamma, params, goal):
        if isinstance(goal, Atom) and not goal.p and goal.op in ('=', '>=', '|'):
            return self.atom_proof(gamma, params, goal)
        if isinstance(goal, Atom) and goal.op == '|' and gamma:
            proof = self._promotion(gamma, goal)
            if proof:
                return proof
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
                for w in self.witness_candidates(goal.body, goal.var, params):
                    if self.candidates >= self.witness_budget:
                        self.budget_reasons['witness_budget'] += 1
                        raise _Budget('witness_budget')
                    if local >= self.exists_budget:
                        # 本 Exists 节点的独立候选熔断：只放弃该节点继续枚举
                        # 候选，回溯到上层其他分支；全局上限仍是最后硬顶。
                        self.budget_reasons['exists_budget'] += 1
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
          quantifier_budget=None, descent_rules=None):
    """量化搜索。exists_budget 是每个 Exists 节点独立的候选上限，
    quantifier_budget 是每个交替量词子树在 _tick 中累计的独立节点上限；
    两者默认（None）都是独立于全局预算的固定资源上限，用户拉高全局
    node/witness 预算不会放大它们。熔断只剪枝该节点/子树并回溯。"""
    start = time.monotonic()
    stats = {'time': 0.0, 'nodes': 0, 'candidates': 0, 'reason': '',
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
    # 失败见证不是反例：只接受经核验的具体赋值
    if not stats['reason'] and time.monotonic() < deadline:
        ccert = _counterexample(goal, given, domain, goal_f, given_fs, deadline)
        if ccert is not None:
            _sync()
            stats.update({'time': time.monotonic() - start, 'reason': 'disproved'})
            return {'status': 'disproved', 'certificate': ccert, 'stats': stats}
    if not stats['reason'] and time.monotonic() >= deadline:
        stats['reason'] = '超时'
    if not stats['reason']:
        stats['reason'] = 'unknown（当前搜索能力不足或命题可能为假，失败见证不构成反例）'
    _sync()
    stats.update({'time': time.monotonic() - start})
    return {'status': 'unknown', 'certificate': None, 'stats': stats}
