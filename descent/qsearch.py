"""量化命题搜索器：目标驱动自然演绎 + 线性解/简单项见证枚举。

搜索器只产出候选证书；返回前用 qcheck 独立重放，核验失败永不冒充结论。
失败的见证尝试只是搜索失败，不是反例；disproved 只来自经核验的具体赋值。
"""
from __future__ import annotations

import copy
import json
import time
from collections import Counter
from math import inf, isfinite, lcm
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
# discovery（默认关）单题全局行动配额：原子组合与分类行动总数有界，
# 行动摘要自然至多 16+4+4 条，无需另设记录上限；时间另按剩余总截止的
# 比例切片，不重开总截止。
_DISC_MAX_ATOM_ACTIONS = 16
_DISC_MAX_BRANCH_ACTIONS = 4
_DISC_MAX_AND_REUSE_ACTIONS = 4
_DISC_MAX_CALLBACKS = 24
# discovery_omit 单一研究消融（默认 None=全开）：仅允许关闭以下已实现
# 动作之一，错值/类型/门控不符在 prove 入口明确拒绝。
_DISCOVERY_OMIT_NAMES = ('project', 'conflict', 'conflict_joint',
                         'conflict_squares')
# _atom_cache 取值哨兵（模块私有，永不作为证书节点返回）：缺失表示从未
# 计算；待补试表示基础已失败、发现仅因临时挂起或子树中断未完成。
_ATOM_MISSING = object()
_ATOM_PENDING = object()


def _clash(gamma):
    """已得到的两个不相容原子可关闭任意分支。"""
    atoms = [(i, f) for i, f in enumerate(gamma) if isinstance(f, Atom) and f.op != '|']
    for i, g in atoms:
        if any(qcheck._facts_incompatible(g.p, g.op, h.p, h.op) for _, h in atoms):
            return {'rule': 'atom', 'evidence': {'method': 'combination',
                    'terms': [{'ref': i, 'coeff': '1'}], 'squares': [], 'offset': '0'}}


def _straight_est(f):
    """实例直达证明的节点估计（启发式，非严格界）。

    search 入口每层必 _tick 一次：And 累计两侧子树（本层 + 左 + 右），
    Or 只计一侧（取小），Imp 只计右支，Not 计 FalseF 叶，Exists/ForAll
    穿透正文，其余叶子（Atom/Predicate/FalseF）计 1。实际搜索的失败
    候选回溯、联合合成等捷径可使真实消耗或多或少于此估计；仅用于
    窄预算调度门控，不作证明或剪枝依据。
    """
    if isinstance(f, And):
        return 1 + _straight_est(f.left) + _straight_est(f.right)
    if isinstance(f, Or):
        return 1 + min(_straight_est(f.left), _straight_est(f.right))
    if isinstance(f, Imp):
        return 1 + _straight_est(f.right)
    if isinstance(f, Not):
        return 2
    if isinstance(f, (Exists, ForAll)):
        return 1 + _straight_est(f.body)
    return 1


def _domain_ok_obvious(term, domain):
    if domain == 'natural':
        return all(v >= 0 for v in term.values()), True
    if domain == 'positive':
        return (bool(term) and all(v >= 0 for v in term.values())
                and any(v > 0 for v in term.values())), True
    return True, False


def _conflict_actual_used(tree, meta):
    """由最终证书树实际 cut 与证据引用反推使用条件并与 meta 核对。

    cut 按树先序出现 = appended cut 序（外层最先包裹最后迭代的条件）；
    证据项 ref>=gamma_len
    指向 appended 序位置（单原子正文时 ref==gamma_len-1 指向条件 0，
    无 cut）。两个来源须同时与 meta['used_conditions'] 一致（集合），
    否则返回 None——不得只凭锥解自报归因（核验器可重新匹配前提，
    删一项仍通过不能反推归因）。
    """
    used = list(meta.get('used_conditions') or [])
    cut_formulas = list(meta.get('cut_formulas') or [])
    gamma_len = meta.get('gamma_len')
    if gamma_len is None or not used:
        return None
    cuts, atom_nodes = [], []

    def walk(node):
        if isinstance(node, dict):
            if node.get('rule') == 'cut':
                cuts.append(node.get('formula'))
            elif node.get('rule') == 'atom':
                atom_nodes.append(node)
            for v in node.values():
                walk(v)
        elif isinstance(node, (list, tuple)):
            for v in node:
                walk(v)

    walk(tree)
    dumps = lambda x: json.dumps(x, sort_keys=True)
    if len(cuts) != len(cut_formulas):
        return None
    if [dumps(c) for c in cuts] != [dumps(c) for c in cut_formulas]:
        return None
    refs = set()
    for atom_node in atom_nodes:
        ev = atom_node.get('evidence') or {}
        for term in ev.get('terms') or []:
            if isinstance(term, dict) and 'ref' in term:
                refs.add(term['ref'])
    used_from_refs = set()
    for ref in refs:
        if not isinstance(ref, int) or isinstance(ref, bool):
            return None
        if ref >= gamma_len:
            pos = ref - gamma_len
            if pos >= len(used):
                return None
            used_from_refs.add(used[pos])
        elif ref == gamma_len - 1 and not cut_formulas:
            used_from_refs.add(used[0])
        else:
            return None
    if used_from_refs != set(used):
        return None
    return sorted(set(used))


class _Prover:
    def __init__(self, domain, deadline, node_budget=2048, witness_budget=96,
                 exists_budget=None, quantifier_budget=None, descent_rules=None,
                 discovery=False, discovery_compose=True,
                 discovery_omit=None):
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
        # 单一原子缓存：节点或确定失败 None 直接复用；_ATOM_PENDING 只
        # 表示基础已失败而发现未完成（挂起/分类深度/子树中断），同键
        # 在允许上下文仅补试发现层、不重算基础；_ATOM_MISSING 表示
        # 本键从未计算（不入缓存）。discovery 开关在单个 _Prover 内
        # 不切换，故关闭时基础结果（含 None）直接作确定结论缓存。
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
        # discovery 集成（默认关）：开关只接受严格 bool（prove 入口校验）；
        # 行动计数/tick 与全局 node 及量词子树预算共享，强引用只保留
        # 有界行动节点，供终局与成功证书按对象身份做交集。
        self.discovery = discovery if type(discovery) is bool else False
        self.discovery_compose = (discovery_compose
                                  if type(discovery_compose) is bool else True)
        self.discovery_omit = (discovery_omit
                               if type(discovery_omit) is str
                               and discovery_omit in _DISCOVERY_OMIT_NAMES
                               else None)
        self._disc_suspend = 0
        self._disc_branch_depth = 0
        self._disc_atom_actions = 0
        self._disc_branch_actions = 0
        self._disc_callbacks = 0
        self._disc_local_added = 0
        self._disc_and_reuse_actions = 0
        self._joint_trial_depth = 0
        # 本节点新增局部见证成功生成的 exists_intro 节点强引用（有界）：
        # 终局按对象身份与成功证书交集计数，放弃分支的节点不在证书内。
        self._disc_local_nodes = []
        self._disc_records = []
        self._disc_gated = 0
        self._disc_errors = 0
        self._disc_time = 0.0
        _span = (deadline - time.monotonic()
                 if deadline is not None and isfinite(deadline) else inf)
        self._disc_time_cap = _span * 0.35 if isfinite(_span) else inf
        # qproject 调度诊断（仅 discovery=True 时实际启动）：started 为
        # 通过形状门控并真实检查的已计费候选数，nodes 为其 _tick 次数
        # (每候选 1)，reasons 只计排除原因，不冒充发现行动或引理。
        # skipped_no_env/skipped_budget 为未真实检查即保留原搜索的候选：
        # 前者无已确认 env 时必要条件恒 pass；后者剩余预算不足以同时容纳
        # 检查与估计的直达尝试成本（_straight_est）时为被门控的实例搜索
        # 预留，均不启动也不计 started。预筛耗时计入 time。
        self._proj = {'started': 0, 'rejected': 0, 'passed': 0,
                      'skipped_shape': 0, 'skipped_no_env': 0,
                      'skipped_budget': 0, 'nodes': 0, 'time': 0.0,
                      'reasons': {}}
        self._proj_env_cache = {}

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
        cached = self._atom_cache.get(key, _ATOM_MISSING)
        if cached is _ATOM_MISSING:
            result = self._atom_proof_inner(gamma, params, goal)
            if result is not None:
                self._atom_cache[key] = result
                return result
            if not self.discovery:
                # 单个 _Prover 内开关不切换：与旧实现一样把基础结果
                # （含 None）直接缓存，不再每回重新分派发现层。
                self._atom_cache[key] = None
                return None
            # 基础已失败；下面只试发现层。待补试命中时跳过基础重算。
        elif cached is not _ATOM_PENDING:
            # 确定结论（成功证据或完整失败）：安全复用，不重烧预算。
            return cached
        try:
            result = self._discovery_atom(gamma, params, goal)
        except _SubtreeBudget:
            # 子树超限中断不算完整失败：记待补试，外层帧退出后可补试。
            self._atom_cache[key] = _ATOM_PENDING
            raise
        except (_Budget, _Timeout):
            # 全局节点/时间预算耗尽单调不可逆：记确定失败后原样上抛。
            self._atom_cache[key] = None
            raise
        if result is _ATOM_PENDING and self._disc_branch_depth:
            # 分类行动的临时局部截止内：基础结果可能被局部片截断，
            # 不记待补试（也不覆盖既有待补试），恢复原截止后重新计算，
            # 保证后续普通路径不受截断缓存影响。
            return None
        self._atom_cache[key] = result
        return None if result is _ATOM_PENDING else result

    def _disc_append(self, summary, node):
        # 行动本身至多 16+4 次、每次至多记一条，不另设冗余记录上限。
        self._disc_records.append((copy.deepcopy(summary), node))

    def _discovery_atom(self, gamma, params, goal):
        """原子失败节点的局部组合行动：复用 qcombine.prove_atom，不复制算法。

        返回节点、确定失败 None，或 _ATOM_PENDING（正处见证挂起/分类
        深度而尚未尝试；发现关闭时唯一调用者 atom_proof 不会进入此
        处）。作用域不可用、配额门控、真正尝试后的成功/失败/拒绝均
        为确定结论，由 atom_proof 的单一缓存复用；单次尝试靠该缓存
        保证（本方法唯一调用者即 atom_proof）。预算/超时/子树异常与
        RecursionError/RuntimeError 原样上抛。
        """
        if not self.discovery or self._disc_suspend or self._disc_branch_depth:
            return _ATOM_PENDING
        if not isinstance(goal, Atom) or goal.modulus \
                or goal.op not in ('=', '>=', '>') or not goal.p:
            return None
        if len(gamma) > 32 or len(goal.p) > 32 \
                or not set(poly_vars(goal.p)) <= set(params):
            return None
        if goal.op == '>=':
            _obv, _rel = _domain_ok_obvious(goal.p, self.domain)
            if _obv and _rel:
                return None
        now = time.monotonic()
        remaining = self.deadline - now
        shared = self._disc_time_cap - self._disc_time
        if self._disc_atom_actions >= _DISC_MAX_ATOM_ACTIONS \
                or shared <= 0 or remaining <= 0.01:
            self._disc_gated += 1
            return None
        # 实际子截止取局部切片、共享时间剩余与总截止三者之小。
        slice_deadline = min(self.deadline,
                             now + min(1.0, remaining * 0.25, shared))
        if slice_deadline - now <= 0.01:
            self._disc_gated += 1
            return None
        self._disc_atom_actions += 1
        compose = self.discovery_compose
        try:
            try:
                from .qcombine import prove_atom
                node, info = prove_atom(
                    gamma, params, goal, self.domain, deadline=slice_deadline,
                    descent_rules=self.descent_rules, tick=self._tick,
                    compose=compose)
            except (ValueError, ArithmeticError) as err:
                # 只把确有依据的拒绝/资源类失败降为本行动失败并记账；
                # RecursionError 交原搜索深度处理，RuntimeError 等实现
                # 错误原样暴露，不吞成 UNKNOWN。
                self._disc_errors += 1
                self._disc_append(
                    {'kind': 'atom', 'reason': 'error:%s' % type(err).__name__,
                     'direct': False, 'compose': compose, 'proposed': 0,
                     'checked': 0, 'used': []}, None)
                return None
        finally:
            # 统一计时收尾：正常、拒绝、被剪枝与异常上抛均只计一次。
            self._disc_time += time.monotonic() - now
        if not isinstance(info, dict):
            info = {}
        used = info.get('used') if isinstance(info.get('used'), list) else []
        self._disc_append(
            {'kind': 'atom', 'reason': str(info.get('reason')),
             'direct': bool(info.get('direct')),
             'compose': bool(info.get('compose', compose)),
             'proposed': int(info.get('proposed') or 0),
             'checked': int(info.get('checked') or 0),
             'used': used[:8]}, node if isinstance(node, dict) else None)
        return node if isinstance(node, dict) else None

    def discovery_summary(self, cert=None):
        """终局 discovery 摘要（JSON）：按对象身份与成功证书做交集。

        行动节点强引用保留在 _disc_records 中，故 id 在本 Prover 存活期
        内稳定；交集之外的行动（中途成功、放弃分支、失败候选）只计入
        explored_unused，绝不冒充终局发现。局部见证只按本节点实际
        选中的新增候选生成的 exists_intro 节点身份计数（强引用保留），
        与行动节点分开统计，但实际进入终局时 status 同为 used_in_final。
        """
        cert_ids = set()
        if cert is not None:
            stack = [cert]
            while stack:
                obj = stack.pop()
                if isinstance(obj, dict):
                    cert_ids.add(id(obj))
                    stack.extend(obj.values())
                elif isinstance(obj, (list, tuple)):
                    stack.extend(obj)
        # 局部见证只按本节点实际选中新增候选生成的 exists_intro 节点
        # 身份计数：别分支同形 witness、已放弃分支的节点都不入账。
        local_used = sum(1 for nd in self._disc_local_nodes
                         if id(nd) in cert_ids)
        final_used, explored_unused, records = [], [], []
        for summary, node in self._disc_records:
            entry = copy.deepcopy(summary)
            records.append(entry)
            if node is not None and id(node) in cert_ids:
                final_used.append(copy.deepcopy(summary))
            else:
                explored_unused.append(copy.deepcopy(summary))
        triggered = bool(self._disc_records or self._disc_local_added)
        if not self.discovery:
            status = 'disabled'
        elif final_used or local_used:
            status = 'used_in_final'
        elif not triggered:
            status = 'not_triggered'
        elif cert is not None:
            status = 'explored_unused'
        else:
            status = 'failed'
        final_direct = sum(1 for e in final_used
                           if e.get('kind') == 'atom' and e.get('direct'))
        return {'enabled': bool(self.discovery),
                'compose': bool(self.discovery_compose),
                'omit': getattr(self, 'discovery_omit', None),
                'triggered': triggered, 'status': status,
                'atom_actions': self._disc_atom_actions,
                'branch_actions': self._disc_branch_actions,
                'branch_callbacks': self._disc_callbacks,
                'local_witnesses_added': self._disc_local_added,
                'and_reuse_actions': getattr(self, '_disc_and_reuse_actions', 0),
                'local_used_in_final': local_used,
                'gated': self._disc_gated, 'errors': self._disc_errors,
                'time': round(self._disc_time, 6),
                'final_used': final_used,
                'explored_unused': explored_unused,
                'final_direct': final_direct,
                'final_compose': len(final_used) - final_direct,
                'project': {**copy.deepcopy(getattr(self, '_proj', {})),
                            'node_budget': self.node_budget,
                            'witness_budget': self.witness_budget,
                            'exists_budget': self.exists_budget,
                            'quantifier_budget': self.quantifier_budget},
                'records': records}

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
            if goal.op == '>=' and self.domain in ('natural', 'integer'):
                from .qnonneg_search import propose
                return propose(goal, params, self.domain, self.deadline)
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
                self._joint_trial_depth = getattr(
                    self, '_joint_trial_depth', 0) + 1
                try:
                    for p in self.search(gamma, params, inst, depth + 1, path):
                        node = p
                        for var, w, dproof in zip(reversed(chain), reversed(tup),
                                                  reversed(dproofs)):
                            node = {'rule': 'exists_intro', 'witness': poly_to_json(w),
                                    'proof': node}
                            if dproof is not None:
                                node['domain_proof'] = dproof
                        return node, used
                finally:
                    self._joint_trial_depth -= 1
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

    def _proj_envs(self, gamma, params):
        """params>3 时 _quick_envs 按设计返回空；此处补有界角点赋值。

        只取每参数两个域内角点值（至多 6 参数、64 组合），逐组合以
        既有 _ground+_truth 精确确认满足 gamma 后缓存（与 _quick_envs
        同口径，不改其缓存与语义）。无确认赋值则返回空、保留原搜索。
        """
        key = (gamma, params)
        if key in self._proj_env_cache:
            return self._proj_env_cache[key]
        pools = {'positive': (Fraction(1), Fraction(2)),
                 'natural': (Fraction(0), Fraction(1)),
                 'integer': (Fraction(0), Fraction(1)),
                 'real': (Fraction(0), Fraction(1))}
        pool = pools.get(self.domain, ())
        envs = []
        if pool and len(params) <= 6:
            for values in product(pool, repeat=len(params)):
                if time.monotonic() > self.deadline:
                    raise _Timeout()
                env = dict(zip(params, values))
                if all(qcheck._truth(self._ground(g, env), {}) is True
                       for g in gamma):
                    envs.append(env)
        result = tuple(envs)
        self._proj_env_cache[key] = result
        return result

    def _project_reject(self, gamma, params, inst):
        """已计费见证的内层必要条件检查（仅 discovery=True 调用）。

        调用点在候选计费（_intros 的 candidates+=1）之后、域证明与
        实例搜索之前：候选已付 1 份 witness 计数，本检查再真实消耗
        1 个原 node（_tick，受同一 node/quantifier 预算与总截止约束，
        _Budget/_Timeout/_SubtreeBudget 原样上抛），不退还已计费用，
        也不在未计费候选上运行。返回 True 表示该候选被确定性必要
        条件排除（只排除候选本身）；形状不符记 skipped_shape 并保留
        原搜索。envs 只取已确认满足原域与全部 gamma 前提的赋值
        （_quick_envs 口径；params 为空时以 _truth 确认的空赋值；
        params>3 时 _proj_envs 的角点赋值同样逐个经 _truth 确认），
        且必须覆盖 gamma 全部自由变量；有限样本只作排除。nodes 按
        _tick 前后实际差记账：_tick 已扣节点后因总截止等中断抛出
        时，该节点同样计入。

        窄预算调度（不改变收费）：先无 tick 地算 envs 并按实例语法树
        估计直达尝试成本（_straight_est，启发式）。无确认 env 时地面
        检查对一切候选恒 pass，付任何 node 纯属浪费，记
        skipped_no_env 直接保留原搜索。全局剩余或任一活动量词帧剩余
        不足以同时容纳本次检查（1 tick）与估计的直达成本时记
        skipped_budget 保留原搜索：调度 tick 占掉直达尝试所需节点
        只会让通过的候选在实例搜索中途 _Budget 中止或量词子树
        _SubtreeBudget 剪枝（连后续候选一并丢失）；估计本身也涵盖
        仅剩最后一 tick 的情形（need>=2）。其余情形仍真实 _tick
        后检查，无退款、不提高任何预算上限。预筛耗时（envs 计算与
        成本估计）计入 project.time。
        """
        from .qproject import collect_units, necessary_reject_units
        units = collect_units(inst, params)
        if not units:
            self._proj['skipped_shape'] += 1
            return False
        _t0 = time.monotonic()
        try:
            if params:
                envs = self._quick_envs(gamma, params)
                if not envs and len(params) > 3:
                    envs = self._proj_envs(gamma, params)
            elif all(qcheck._truth(g, {}) is True for g in gamma):
                envs = ({},)
            else:
                envs = ()
            # 确认 env 必须覆盖 gamma 全部自由变量且值在原域内；
            # 覆盖不了（自由变量在 params 外）时无可行点，保留旧路。
            _gvars = set()
            for _g in gamma:
                _gvars.update(free_vars(_g))
            if not _gvars <= set(params):
                envs = ()
            elif envs:
                def _in_domain(val):
                    if self.domain == 'natural':
                        return val.denominator == 1 and val >= 0
                    if self.domain == 'positive':
                        return val.denominator == 1 and val > 0
                    if self.domain == 'integer':
                        return val.denominator == 1
                    return True
                envs = tuple(
                    env for env in envs
                    if all(_in_domain(v) for v in env.values()))
            if not envs:
                self._proj['skipped_no_env'] += 1
                return False
            _need = 1 + _straight_est(inst)
            if self.node_budget - self.nodes < _need or any(
                    self.quantifier_budget - c < _need
                    for _, c in self._qt_frames):
                self._proj['skipped_budget'] += 1
                return False
            self._proj['started'] += 1
            _nodes_before = self.nodes
            try:
                self._tick()
                reject, reason = necessary_reject_units(
                    gamma, params, units, self.domain, self.deadline, envs)
            finally:
                self._proj['nodes'] += self.nodes - _nodes_before
        finally:
            # 统一记账（只加一次）：含预筛中断（角点 envs 计算超时等）、
            # 跳过返回与真实检查路径；内层 finally 只记 nodes 差。
            self._proj['time'] += time.monotonic() - _t0
        if reject:
            self._proj['rejected'] += 1
            reasons = self._proj['reasons']
            reasons[reason] = reasons.get(reason, 0) + 1
            return True
        self._proj['passed'] += 1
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

    def _try_witness(self, gamma, params, goal, w, depth, path, branch=False,
                     local_new=False):
        """单个见证的真实尝试（常规枚举与分类回调共用同一逻辑）。

        顺序与旧枚举一致：次数预筛（degree/quick）、分数见证引用、
        恒等实例、域证明、实例搜索；成功返回 exists_intro 节点。
        整个尝试期间抑制 discovery 原子高代价调用（_disc_suspend），
        分类回调另加 _disc_branch_depth 防递归分类；计数由调用方负责。
        """
        self._disc_suspend += 1
        if branch:
            self._disc_branch_depth += 1
        try:
            if self._degree_reject(gamma, goal.body, goal.var, w):
                self.budget_reasons['degree_reject'] += 1
                return None
            ref = None
            if self.domain != 'real' and any(v.denominator != 1 for v in w.values()):
                ref = next((i for i, g in enumerate(gamma) if isinstance(g, Atom)
                            and g.op == '|' and scale(w, g.modulus) == g.p), None)
                if ref is None:
                    return None
            inst = subst(goal.body, goal.var, w)
            if not gamma and _fails_identity(inst):
                return None
            if self._quick_reject(gamma, params, inst, w):
                self.budget_reasons['quick_reject'] += 1
                return None
            # discovery 调度: 实例仍含内层存在合取时, 先用精确必要条件
            # 排除无望的已计费候选, 避免其内层枚举挤占后续外层候选。
            # discovery=False 时完全不进入, 旧行为逐项不变;
            # discovery_omit='project' 时仅关闭本检查(研究消融)。
            if self.discovery and self.discovery_omit != 'project':
                from .qproject import has_exists_conjunct
                if has_exists_conjunct(inst) \
                        and self._project_reject(gamma, params, inst):
                    return None
            ok, dproof = self.domain_proof_for(gamma, params, w)
            if not ok:
                return None
            for p in self.search(gamma, params, inst, depth + 1, path):
                node = {'rule': 'exists_intro', 'witness': poly_to_json(w),
                        'proof': p}
                if ref is not None:
                    node['integer_ref'] = ref
                if dproof is not None:
                    node['domain_proof'] = dproof
                if local_new and len(self._disc_local_nodes) < 256:
                    # 强引用本节点新增候选实际生成的 exists_intro 节点，
                    # 供终局按身份交集计数（放弃分支不会进入成功证书）。
                    self._disc_local_nodes.append(node)
                return node
            return None
        finally:
            self._disc_suspend -= 1
            if branch:
                self._disc_branch_depth -= 1

    def _discovery_branch(self, gamma, params, goal, depth, path, tried,
                          remaining_local, local_keys=frozenset()):
        """常规见证未解时的轻量分类行动：只复用 qbranch.prove_cases。

        每次回调都按真实见证计数（全局 witness 预算、本 Exists 节点
        exists_budget 剩余额度），并在新量词子树帧内搜索实例；该帧的
        quantifier_budget 超限只使本支失败。返回的 or_elim 节点须先以
        原 gamma/params/goal 经 _Verifier(qrep=False) 重放；最终证书再
        由 prove() 以原题 qcheck.verify(..., qrep=False) 复验。
        """
        if not self.discovery or not self.discovery_compose \
                or self._disc_branch_depth:
            return None
        now = time.monotonic()
        remaining = self.deadline - now
        shared = self._disc_time_cap - self._disc_time
        if self._disc_branch_actions >= _DISC_MAX_BRANCH_ACTIONS \
                or shared <= 0 \
                or remaining_local < 2 \
                or self.witness_budget - self.candidates < 2 or remaining <= 0.01:
            self._disc_gated += 1
            return None
        # 实际子截止取局部切片、共享时间剩余与总截止三者之小。
        slice_deadline = min(self.deadline,
                             now + min(2.0, remaining * 0.34, shared))
        if slice_deadline - now <= 0.01:
            self._disc_gated += 1
            return None
        self._disc_branch_actions += 1
        used = [0]
        paid = [0]
        requests = [0]
        branch_path = path | {('discbranch',)}
        saved_deadline = self.deadline

        def try_witness(egamma, w):
            # checked 按请求计（含拒付）；paid_callbacks / 全局
            # branch_callbacks 只按真正进入 _try_witness 的计费尝试计。
            # 本地容量/局部截止拒付返回 NotImplemented，由 qbranch 以
            # callback_limit 停止本行动；全局 witness 预算耗尽照常
            # 计数并上抛 _Budget，不在此降级。
            requests[0] += 1
            if self._disc_branch_depth or \
                    self._disc_callbacks >= _DISC_MAX_CALLBACKS:
                return NotImplemented
            if self.candidates >= self.witness_budget:
                self.budget_reasons['witness_budget'] += 1
                raise _Budget('witness_budget')
            if used[0] >= remaining_local:
                return NotImplemented
            if time.monotonic() > slice_deadline:
                return NotImplemented
            used[0] += 1
            self.candidates += 1
            self._disc_callbacks += 1
            paid[0] += 1
            token = self._push_qt()
            try:
                result = self._try_witness(
                    tuple(egamma), params, goal, dict(w), depth, branch_path,
                    branch=True,
                    local_new=tuple(sorted(dict(w).items())) in local_keys)
            except _SubtreeBudget as err:
                if err.token != token:
                    raise
                return None
            except _Timeout:
                # 局部片超时只退出本行动；真正全局超时原样上抛。
                if time.monotonic() >= saved_deadline:
                    raise
                return NotImplemented
            finally:
                self._pop_qt(token)
            if result is not None and time.monotonic() > slice_deadline:
                # 最后一次搜索跨过局部片才返回的节点不能入证，丢弃。
                return NotImplemented
            return result

        # 局部截止贯穿回调内的真实搜索（_tick/_combination_evidence
        # 看到的是切片截止）；finally 恢复调用者原截止。
        self.deadline = slice_deadline
        try:
            try:
                from .qbranch import prove_cases
                node, info = prove_cases(
                    gamma, params, goal, self.domain, list(tried),
                    deadline=slice_deadline, tick=self._tick,
                    try_witness=try_witness)
            except _Timeout:
                # 回调之间的 tick 超局部片：仅退出本行动；已达全局
                # 截止则是真正全局超时，继续上抛。
                if time.monotonic() >= saved_deadline:
                    raise
                self._disc_append(
                    {'kind': 'branch', 'reason': 'callback_limit',
                     'checked': requests[0], 'attempted': [], 'used': None,
                     'proposed': [], 'paid_callbacks': paid[0]}, None)
                return None
            except (ValueError, ArithmeticError) as err:
                # 同原子行动：只降确有依据的拒绝/资源失败；预算/子树
                # 异常、RecursionError 与 RuntimeError 等原样暴露
                # （qbranch 契约亦要求回调异常上抛）。
                self._disc_errors += 1
                self._disc_append(
                    {'kind': 'branch', 'reason': 'error:%s' % type(err).__name__,
                     'checked': requests[0], 'attempted': [], 'used': None,
                     'proposed': [], 'paid_callbacks': paid[0]}, None)
                return None
            if not isinstance(info, dict):
                info = {}
            summary = {'kind': 'branch', 'reason': str(info.get('reason')),
                       'checked': int(info.get('checked') or 0),
                       'attempted': info.get('attempted') or [],
                       'used': info.get('used'),
                       'proposed': info.get('proposed') or [],
                       'paid_callbacks': paid[0]}
            if node is not None and not isinstance(node, dict):
                node = None
            if node is not None:
                try:
                    qcheck._Verifier(self.domain, self.descent_rules,
                                     qrep=False).verify_node(node, gamma, params,
                                                             goal)
                except ValueError as err:
                    # 核验器的拒绝即 ValueError（_req 口径）：只丢弃该行动，
                    # 记 verify_failed 并清 used（不得遗留使用项）；
                    # 结构外异常（如 RuntimeError）暴露。
                    self._disc_errors += 1
                    summary['reason'] = 'verify_failed:%s' % type(err).__name__
                    summary['used'] = None
                    self._disc_append(summary, None)
                    return None
                if time.monotonic() > slice_deadline:
                    # 核验完成时已超局部片：节点不能入证，丢弃本行动，
                    # 记 deadline 并清 used；若已达全局截止则保留全局
                    # 超时语义（上抛 _Timeout，不降为局部丢弃）。
                    if time.monotonic() >= saved_deadline:
                        raise _Timeout()
                    summary['reason'] = 'deadline'
                    summary['used'] = None
                    self._disc_append(summary, None)
                    return None
            self._disc_append(summary, node)
            return node
        finally:
            # 恢复调用者原截止并统一计时收尾（含回调被剪枝、核验拒绝
            # 与异常上抛，只计一次；实际 node/witness 成本不退回）。
            self.deadline = saved_deadline
            self._disc_time += time.monotonic() - now

    @staticmethod
    def _pure_atom_conj(f):
        """纯原子/合取形状：Atom 或嵌套 And 的原子叶（无量词/谓词/析取）。

        复用新支只在此形状上启动：目标侧为纯原子时增广搜索至多付
        原子层行动，不会为帮助侧启动 Exists 见证枚举烧尽全局候选，
        避免左侧恒假/无关时新支堵死外层其他分支（如 Or 右支）。
        """
        if isinstance(f, Atom):
            return True
        if isinstance(f, And):
            return _Prover._pure_atom_conj(f.left) \
                and _Prover._pure_atom_conj(f.right)
        return False

    @staticmethod
    def _atom_conj_const(f, value):
        """纯原子合取的常量真/假判定（任一合取叶常量假即整体假）。"""
        if isinstance(f, Atom):
            return qcheck._holds_const(f.p, f.op, f.modulus) is value
        if isinstance(f, And):
            if value:
                return _Prover._atom_conj_const(f.left, value) \
                    and _Prover._atom_conj_const(f.right, value)
            return _Prover._atom_conj_const(f.left, value) \
                or _Prover._atom_conj_const(f.right, value)
        return False

    def _and_reuse_direction_ok(self, gamma, params, help_f, other_f):
        """复用方向的对称便宜门控（不依赖证明本身，不启动新搜索）。

        两侧须为纯原子/合取形状、共享自由变量、无常量假一侧且帮助
        侧非常量真；帮助公式不在 gamma 中（原搜索已能直接用）且其
        自由变量在当前作用域内（cut 核验要求）。左右两个方向共用
        本函数，只交换 help_f/other_f。
        """
        if help_f in gamma:
            return False
        if not self._pure_atom_conj(help_f) \
                or not self._pure_atom_conj(other_f):
            return False
        if not set(free_vars(help_f)) <= set(params):
            return False
        if self._atom_conj_const(help_f, True) \
                or self._atom_conj_const(help_f, False) \
                or self._atom_conj_const(other_f, False):
            return False
        return bool(set(free_vars(help_f)) & set(free_vars(other_f)))

    def _and_reuse_helpable(self, gamma, params, help_f, help_proof, other_f):
        """复用先证子目标作 cut 前提的适用性（子目标左右两侧对称）。

        在对称方向门控之上再查实际证明：非空且非假设型平凡证明。
        任一不合即放弃本方向，绝不为无用方向做量词枚举。
        """
        if help_proof is None:
            return False
        if isinstance(help_proof, dict) and help_proof.get('rule') == 'assumption':
            return False
        return self._and_reuse_direction_ok(gamma, params, help_f, other_f)

    def _and_reuse_finish(self, gamma, params, goal, depth, path, token,
                          help_f, help_proof, other_f, direction, make_then):
        """增广搜索另一侧并拼装 cut+and_intro（左右方向共用一段）。

        针对每个候选子证明拼 then 节点后，先以 _Verifier(qrep=False)
        在原 gamma/params/goal 自检；自检失败只丢该候选继续。自检
        成功后复查总截止：已过期则丢弃该迟到候选并上抛 _Timeout
        （不入证、不记使用）。成功才记 and_reuse 行动记录并 yield。
        预算/超时/子树异常原样上抛，无产出时正常结束不吞其他分支。
        """
        for other_proof in self.search(gamma + (help_f,), params, other_f,
                                       depth + 1, path | {token}):
            node = {'rule': 'cut', 'formula': formula_to_json(help_f),
                    'proof': help_proof, 'then': make_then(other_proof)}
            try:
                qcheck._Verifier(self.domain, self.descent_rules,
                                 qrep=False).verify_node(node, gamma, params, goal)
            except ValueError:
                continue
            if isinstance(self.deadline, (int, float)) \
                    and not isinstance(self.deadline, bool) \
                    and time.monotonic() > self.deadline:
                raise _Timeout()
            self._disc_append(
                {'kind': 'and_reuse', 'direction': direction,
                 'formula': formula_to_json(help_f)}, node)
            yield node
            return

    def _and_reuse(self, gamma, params, goal, depth, path, first_left):
        """合取失败后的有界中间结论复用（仅 discovery+compose）。

        常规 And 两侧独立搜索已失败时，复用首次成功的子证明作 cut
        前提再搜另一侧：左先证供右用（first_left 由常规循环捕获，不重
        搜整树）；左从未成功时才反向搜右一次取首次证明供左用。构造
        cut+and_intro 后先以 _Verifier(qrep=False) 在原 gamma/params/
        goal 自检，失败只放弃本方向。预算/超时/子树异常原样上抛，
        本方法无产出时调用方 search 继续其余分支（不吞其他路线）。
        见证试探期（挂起/分类深度/联合见证实例搜索）不进入，避免在
        逐候选实例上改变原有预算口径；总行动配额见
        _DISC_MAX_AND_REUSE_ACTIONS，path 令牌防同公式循环。两侧形状
        只限纯原子/合取，反向搜索右侧前先做共用的对称方向门控
        （_and_reuse_direction_ok），不合直接返回，不启动量词见证
        枚举；拼装自检与截止复查见 _and_reuse_finish。
        """
        if not self.discovery or not self.discovery_compose:
            return
        if self._disc_suspend or self._disc_branch_depth \
                or getattr(self, '_joint_trial_depth', 0):
            return
        token = ('andreuse', goal)
        if token in path:
            return
        if getattr(self, '_disc_and_reuse_actions', 0) \
                >= _DISC_MAX_AND_REUSE_ACTIONS:
            return
        # 左先证 -> 右：复用常规循环捕获的首次左证明，不重搜左侧。
        if first_left is not None:
            if not self._and_reuse_helpable(
                    gamma, params, goal.left, first_left, goal.right):
                return
            self._disc_and_reuse_actions += 1
            yield from self._and_reuse_finish(
                gamma, params, goal, depth, path, token,
                goal.left, first_left, goal.right, 'left_to_right',
                lambda rp: {'rule': 'and_intro',
                            'left': {'rule': 'assumption',
                                     'index': len(gamma)},
                            'right': rp})
            return
        # 右先证 -> 左：常规循环中左侧从未成功、右侧尚未被搜过，此时
        # 只搜右侧一次取首次证明；不成功即返回，不改其他分支。
        # 先以共用对称门控（不依赖证明）筛本方向，不合时在搜右侧之
        # 前直接返回，避免恒假左侧触发右侧量词枚举耗尽候选。
        if not self._and_reuse_direction_ok(
                gamma, params, goal.right, goal.left):
            return
        self._disc_and_reuse_actions += 1
        first_right = None
        for cand in self.search(gamma, params, goal.right, depth + 1, path):
            first_right = cand
            break
        if first_right is None or not self._and_reuse_helpable(
                gamma, params, goal.right, first_right, goal.left):
            return
        yield from self._and_reuse_finish(
            gamma, params, goal, depth, path, token,
            goal.right, first_right, goal.left, 'right_to_left',
            lambda lp: {'rule': 'and_intro', 'left': lp,
                        'right': {'rule': 'assumption',
                                  'index': len(gamma)}})

    def _intros(self, gamma, params, goal, depth, path):
        if isinstance(goal, And):
            _first_left = None
            for lp in self.search(gamma, params, goal.left, depth + 1, path):
                if _first_left is None:
                    _first_left = lp
                for rp in self.search(gamma, params, goal.right, depth + 1, path):
                    yield {'rule': 'and_intro', 'left': lp, 'right': rp}
                    return
            yield from self._and_reuse(gamma, params, goal, depth, path,
                                       _first_left)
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
        elif isinstance(goal, Atom) and goal.op == '!=' and goal.modulus == 0 and goal.p:
            # != 原子无 not_intro 形状：用既有 order_cover 三分
            # (p=0 ∨ p>0 ∨ -p>0) 桥接。等式支在 gamma+(p=0) 中经
            # _residue_analyze (ntresidue, 同 gamma 缓存/总截止/赋值
            # 上限) 得 residue_clash 后 false_elim；两严格支由单前提
            # atom 组合 (op_ev='>') 推出 !=。组合树须先经核验器自检
            # 才产出；实数域/无冲突/作用域外变量均不产出，不新增规则。
            # 本轮仅显式 discovery 启用：默认 (discovery=False) 行为
            # 不变；分类回调的临时局部截止内不进入（同 _discovery_atom
            # 的 _disc_branch_depth 门控，避免截断结果污染同 gamma 缓存）。
            if not self.discovery or self._disc_branch_depth:
                return
            if self.domain not in ('integer', 'natural', 'positive'):
                return
            if not set(poly_vars(goal.p)) <= set(params):
                return
            eq = atom(goal.p, '=')
            clash, _promos = self._residue_analyze(gamma + (eq,))
            if clash is None:
                return
            pos = atom(goal.p, '>')
            neg = atom(scale(goal.p, -1), '>')
            right_or = Or(pos, neg)
            gi = len(gamma)

            def _strict():
                return {'rule': 'atom', 'evidence': {
                    'method': 'combination',
                    'terms': [{'ref': gi + 1, 'coeff': '1'}],
                    'squares': [], 'offset': '0'}}

            tree = {'rule': 'or_elim', 'formula': formula_to_json(Or(eq, right_or)),
                    'premise': {'rule': 'order_cover'},
                    'left': {'rule': 'false_elim', 'proof': clash},
                    'right': {'rule': 'or_elim', 'formula': formula_to_json(right_or),
                              'premise': {'rule': 'assumption', 'index': gi},
                              'left': _strict(), 'right': _strict()}}
            if _false_ok(tree, gamma, params, self.domain,
                         self.descent_rules, goal=goal):
                # 自检耗时后复查总截止：迟到则不产出候选（同 _tick 口径）。
                if time.monotonic() > self.deadline:
                    raise _Timeout()
                yield tree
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
                # discovery 开时把 qbranch 局部见证追加在旧候选池之后
                # （去重、作用域检查，域合法性仍由逐个真实尝试决定）；
                # discovery 关时候选池与旧版逐项一致。_tried 保存本节点
                # 真实计费尝试过的候选（含被 degree/quick 预筛排除者）。
                _local_keys = set()
                # 共享时间达阈值、无候选额度、或旧池已必然耗尽本地/全局
                # 额度（局部见证紧随旧池不可能被取用）时不额外物化；
                # 物化耗时计入共享时间。旧候选池与旧序不变。
                if self.discovery and not self._disc_branch_depth \
                        and self._disc_time < self._disc_time_cap:
                    _pool = list(self.witness_candidates(
                        goal.body, goal.var, params, gamma))
                    _takeable = min(self.exists_budget - local,
                                    self.witness_budget - self.candidates)
                    if _takeable > len(_pool):
                        _seen_w = {tuple(sorted(w.items())) for w in _pool}
                        from .qbranch import local_witnesses as _local_wit
                        _lw_now = time.monotonic()
                        try:
                            for _lw in _local_wit(
                                    gamma, params, goal, self.domain,
                                    deadline=self.deadline):
                                _lk = tuple(sorted(_lw.items()))
                                if _lk in _seen_w or not self._term_usable(_lw, params):
                                    continue
                                _seen_w.add(_lk)
                                _local_keys.add(_lk)
                                _pool.append(_lw)
                                self._disc_local_added += 1
                        finally:
                            self._disc_time += time.monotonic() - _lw_now
                    # qwitness_poly 多项式见证：紧随旧池与 qbranch 局部
                    # 见证之后入池（优先级不变），共用 _local_keys 归因
                    # 与同一计费循环；仅当仍有可达额度且共享时间未耗尽
                    # 时生成，子截止取共享剩余与总截止之小，耗时计入
                    # _disc_time，迟到结果整批丢弃、不计 local_added。
                    _takeable_now = min(self.exists_budget - local,
                                        self.witness_budget - self.candidates)
                    _pw_now = time.monotonic()
                    _pw_shared = self._disc_time_cap - self._disc_time
                    _pw_remaining = (inf if self.deadline is None
                                     else self.deadline - _pw_now)
                    if _takeable_now > len(_pool) and _pw_shared > 0 \
                            and _pw_remaining > 0:
                        _pw_slice = _pw_now + min(_pw_shared, _pw_remaining)
                        from .qwitness_poly import poly_witnesses as _poly_wit
                        try:
                            _poly = _poly_wit(
                                goal.body, goal.var, params, gamma,
                                self.domain, deadline=_pw_slice)
                        finally:
                            self._disc_time += time.monotonic() - _pw_now
                        if time.monotonic() <= _pw_slice:
                            _seen_pw = {tuple(sorted(w.items()))
                                        for w in _pool}
                            for _pw in _poly:
                                _pk = tuple(sorted(_pw.items()))
                                if _pk in _seen_pw \
                                        or not self._term_usable(_pw, params):
                                    continue
                                _seen_pw.add(_pk)
                                _local_keys.add(_pk)
                                _pool.append(_pw)
                                self._disc_local_added += 1
                else:
                    _pool = self.witness_candidates(
                        goal.body, goal.var, params, gamma)
                _tried = []
                _joint_used = 0
                for w in _pool:
                    if self.candidates >= self.witness_budget:
                        self.budget_reasons['witness_budget'] += 1
                        if self.discovery:
                            # 预算已耗尽时分类不会获得机会：只记门控证据，
                            # 不重开预算（既有反例回退仍按 reason 继续）。
                            self._disc_gated += 1
                        raise _Budget('witness_budget')
                    if local >= self.exists_budget:
                        # 本 Exists 节点的独立候选熔断：只放弃该节点继续枚举
                        # 候选，回溯到上层其他分支；全局上限仍是最后硬顶。
                        self.budget_reasons['exists_budget'] += 1
                        melted = True
                        break
                    local += 1
                    self.candidates += 1
                    _tried.append(dict(w))
                    _wkey = tuple(sorted(w.items()))
                    _node = self._try_witness(
                        gamma, params, goal, w, depth, path,
                        local_new=_wkey in _local_keys)
                    if _node is not None:
                        yield _node
                        return
                # 单变量: 原枚举优先且短路不变; 仅当候选自然耗尽 (未触发
                # 本节点熔断、仍有剩余候选额度) 时补一次 qjoint 联合合成,
                # 覆盖原简单项之外的乘积单项式根等形态。其预算仍是本节点
                # exists_budget 的剩余部分, 不另开额度。
                if len(chain) == 1 and not melted and local < self.exists_budget:
                    proof, used = self._joint_proof(
                        gamma, params, tuple(chain), _body, depth, path,
                        self.exists_budget - local)
                    _joint_used = used
                    if proof is not None:
                        yield proof
                        return
                # discovery_compose 开且常规未解时才尝试轻量分类；其内部
                # 预测门控（互补证据）不成立时不做任何回调。分类回调计入
                # 本节点 exists_budget 与全局 witness 预算的剩余额度。
                if self.discovery and self.discovery_compose \
                        and len(chain) == 1 and not self._disc_branch_depth:
                    if melted:
                        # 本节点 exists_budget 已耗尽：分类无剩余额度可
                        # 用，只记门控证据，不为单题另开或放大预算。
                        self._disc_gated += 1
                    else:
                        _remaining = self.exists_budget - local - _joint_used
                        _bnode = self._discovery_branch(
                            gamma, params, goal, depth, path, _tried,
                            _remaining, frozenset(_local_keys))
                        if _bnode is not None:
                            yield _bnode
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


def instantiate(lemma, goal, coeffs, *, domain, descent_rules=None):
    """把调用方给出的无前提全称证书代入一元整系数多项式（系数从低到高）。

    只使用常规量化规则。返回可独立重放的证书，不能重放时抛 ValueError。
    不读取知识库，不接受实验表示图，也不把参数代换记为自主搜索。
    """
    from .qnonneg import check_coeffs
    from .qnonneg_search import propose

    if (domain not in ('natural', 'integer') or not isinstance(lemma, dict)
            or not isinstance(goal, str)):
        raise ValueError('需要自然数或整数域的全称证明')
    check_coeffs(coeffs)
    qcheck.verify(lemma.get('goal'), lemma, domain=domain,
                  descent_rules=descent_rules, qrep=False)
    if lemma['proof']['kind'] != 'proved' or lemma['given']:
        raise ValueError('引理必须是无前提的证明')

    def universal(text):
        encoded, _, _ = compile_context(text, '')
        _, wrapped, _, _ = prepare(parse_formula(encoded), [])
        if not isinstance(wrapped, ForAll):
            raise ValueError('需要全称命题')
        return wrapped

    source = universal(lemma['goal'])
    target = universal(goal)
    var = target.var
    term = {var * i: Fraction(c) for i, c in enumerate(coeffs) if c}
    formula = formula_to_json(source)
    elim = {'rule': 'forall_elim', 'formula': formula, 'term': poly_to_json(term),
            'proof': {'rule': 'assumption', 'index': 0}}
    if domain == 'natural' and any(c < 0 for c in coeffs):
        proof = propose(atom(term, '>='), (var,), domain, inf)
        if proof is None:
            raise ValueError('未证明代入项属于自然数域')
        elim['domain_proof'] = proof
    tree = {'rule': 'cut', 'formula': formula, 'proof': lemma['proof']['tree'],
            'then': {'rule': 'forall_intro', 'eigen': var, 'proof': elim}}
    cert = {'goal': goal, 'given': '', 'domain': domain,
            'proof': {'kind': 'proved', 'tree': tree}}
    qcheck.verify(goal, cert, domain=domain, descent_rules=descent_rules, qrep=False)
    return cert


def prove(goal, given='', domain='integer', time_budget=10.0, *,
          node_budget=2048, witness_budget=96, exists_budget=None,
          quantifier_budget=None, descent_rules=None,
          recurrence=True, recurrence_budget=None, invariants=True,
          qrep=False, qrep_budget=None,
          discovery=False, discovery_compose=True,
          discovery_omit=None):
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

    qrep=True 显式启用预设的表示法证明图及其代换实验。默认搜索
    不加载这两条路线，也不会读取历史证书。qrep_budget 只限时，不会
    启用实验。两条路线共用至多 3 秒（可调整），仍受全局截止限制。
    旧证书可单独交给 qcheck.verify 重放，不能计作默认搜索成果。

    refute 为多层存在量词树反例搜索（原搜索与各证明补救均未闭合、
    且有剩余总时间时触发）：单参数、至少两层 ∃ 的整数系数等式型
    命题按域枚举小赋值，given 地面为真后构造带 env 的反证子树
    （模穷尽/符号两类，见 _refutation_tree），候选经 qcheck 按原题
    重放才可 disproved；整体至多 2 秒、单 env 至多 0.75 秒且不越
    总截止。原全局预算在默认额度内耗尽（witness/node_budget）时
    仍尝试，调用者任一预算显式小于默认值时不启动，现有快路径与
    legacy env 反例保持不变。legacy env 通道在原位置
    （reason=='')保持旧门禁与截止；仅预算耗尽且全部下游路线
    未成功后，才以至多 2 秒/1000 组合的紧上限扩展重试（含多层
    显式外层 ∀ 前缀枚举），用量记入 stats['legacy']。失败只是
    UNKNOWN 侧信息。

    discovery=True（默认 False，须严格 bool）显式启用通用组合发现：
    普通原子方法未解后按作用域尝试 qcombine，Exists 常规见证未解后
    追加 qbranch 局部见证并在互补证据下尝试轻量分类；两者共用本题
    全局 node/witness/exists/quantifier 预算与总截止，不重开预算，
    见证遍历内部抑制原子组合调用。与 qrep=True 同时显式启用时明确
    拒绝（拒绝即 unknown，不自动启用任何预设方向）。
    discovery_compose=False 为局部消融：保留相同局部见证、基础组合
    与直接证据，禁止联合中间事实与分类。discovery_compose=True 时，
    常规合取两侧独立搜索失败后另有有界复用（至多 4 次，仅纯原子/
    合取子目标且共享自由变量、无常量假侧）：复用首次成功的子证明
    作 cut 前提搜另一侧，拼成 cut+and_intro 并自检；见证试探期内
    不启动，失败不吞其他分支，预算/超时原样上抛。
    stats['discovery'] 按行动
    节点与成功证书的对象身份交集区分未触发/失败/实际终局使用，
    并分计证明依赖与探索未用。

    discovery_omit 为单一研究消融参数（默认 None=全开，无其它开关）：
    仅允许 None 或 'project'/'conflict'/'conflict_joint'/
    'conflict_squares' 之一，分别只关闭嵌套必要性检查、整个联合
    反证、仅禁多条件同时使用、仅禁附加平方；非 None 时要求
    discovery=True、discovery_compose=True 且不与 qrep 混用，
    错值/类型/门控冲突均明确拒绝。不传该参数时行为与旧版全开
    单一入口一致，不改变默认搜索。

    联合矛盾反证（stats['conflict']，无新参数、默认随 discovery）：
    仅 discovery=True 且普通证明、旧反例与既有回退全部失败、仍有
    总时间且非显式小预算时追加至多 2 秒有界搜索（不重置任何累计
    预算、不另开总截止）；discovery_compose=False 时保留单条件+
    同工具池局部闭合而禁联合。候选须经 qcheck 按原题独立重放，
    且最终证书的实际 cut 与证据引用须与归因一致才记为反证。"""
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
             'legacy': {'attempted': False, 'reason': 'not_started',
                        'combos': 0, 'calls': 0, 'time': 0.0},
             'conflict': {'attempted': False, 'reason': 'not_started',
                          'omit': None, 'joint': None, 'squares': None,
                          'time': 0.0, 'env_attempts': 0, 'combos_seen': 0,
                          'cone_calls': 0, 'pivots': 0,
                          'used_conditions': [], 'condition_count': 0,
                          'domain': None, 'squares_used': [],
                          'square_count': 0, 'joint_used': False,
                          'domain_terms_used': [], 'stage': None,
                          'limit_reasons': [], 'offset': None,
                          'envs_reached': [], 'generator_counts': [],
                          'duplicate_attempts_skipped': 0,
                          'tool_pool_sequences': []},
             'discovery': {'enabled': False, 'compose': True, 'omit': None,
                           'triggered': False, 'status': 'disabled',
                           'atom_actions': 0, 'branch_actions': 0,
                           'branch_callbacks': 0,
                           'local_witnesses_added': 0, 'and_reuse_actions': 0,
                           'local_used_in_final': 0,
                           'gated': 0, 'errors': 0, 'time': 0.0,
                           'final_used': [], 'explored_unused': [],
                           'final_direct': 0, 'final_compose': 0,
                           'project': {'started': 0, 'rejected': 0,
                                       'passed': 0, 'skipped_shape': 0,
                                       'skipped_no_env': 0,
                                       'skipped_budget': 0,
                                       'nodes': 0, 'time': 0.0, 'reasons': {}},
                           'records': []},
             'exists_nodes': 0,
             'exists_budget': (_DEFAULT_EXIST_CANDIDATES
                               if exists_budget is None else exists_budget),
             'quantifier_budget': (_DEFAULT_QUANTIFIER_NODES
                                   if quantifier_budget is None else quantifier_budget),
             'reasons': {'node_budget': 0, 'witness_budget': 0,
                         'exists_budget': 0, 'quick_reject': 0,
                         'degree_reject': 0, 'quantifier_budget': 0}}
    # discovery_omit 严格校验（先于 time_budget 等其余校验，拒绝留真值）：
    # 非 None 时要求 discovery/compose 均为 True 且不与 qrep 混用。
    stats['discovery']['omit'] = (discovery_omit
                                  if type(discovery_omit) is str else None)
    stats['conflict']['omit'] = stats['discovery']['omit']
    _omit_reject = None
    if discovery_omit is not None:
        if type(discovery_omit) is not str \
                or discovery_omit not in _DISCOVERY_OMIT_NAMES:
            _omit_reject = ('discovery_omit 应为 None 或单一名称 '
                            'project/conflict/conflict_joint/conflict_squares')
        elif type(discovery) is not bool or not discovery:
            _omit_reject = 'discovery_omit 要求 discovery=True'
        elif type(discovery_compose) is not bool or not discovery_compose:
            _omit_reject = 'discovery_omit 要求 discovery_compose=True'
        elif qrep:
            _omit_reject = 'discovery_omit 不与 qrep 混用'
    if _omit_reject is not None:
        stats['conflict']['reason'] = 'rejected'
        stats['discovery']['enabled'] = (discovery
                                         if type(discovery) is bool else False)
        stats['discovery']['status'] = 'rejected_omit'
        stats['reason'] = f'拒绝：{_omit_reject}'
        return {'status': 'unknown', 'certificate': None, 'stats': stats}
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
        stats['discovery']['enabled'] = (discovery
                                         if type(discovery) is bool else False)
        stats['discovery']['compose'] = (
            discovery_compose if type(discovery_compose) is bool else True)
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
        if type(discovery) is not bool:
            raise ValueError('discovery 应为 bool')
        if type(discovery_compose) is not bool:
            raise ValueError('discovery_compose 应为 bool')
        if discovery and qrep:
            stats['discovery']['status'] = 'rejected_conflict'
            raise ValueError('discovery 与 qrep 不能同时启用')
        stats['discovery']['status'] = ('not_triggered' if discovery
                                        else 'disabled')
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
                if qcheck.verify(goal, cert, given, domain, qrep=qrep):
                    stats.update(time=time.monotonic() - start, reason='proved', nodes=1)
                    return dict(status='proved', certificate=cert, stats=stats)
        gamma, wrapped, params, _ = prepare(goal_f, given_fs)
    except ValueError as e:
        stats['reason'] = f'拒绝：{e}'
        return {'status': 'unknown', 'certificate': None, 'stats': stats}
    prover = _Prover(domain, deadline, node_budget, witness_budget,
                     exists_budget, quantifier_budget, descent_rules=descent_rules,
                     discovery=discovery, discovery_compose=discovery_compose,
                     discovery_omit=discovery_omit)

    def _sync(cert=None):
        stats.update({'nodes': prover.nodes, 'candidates': prover.candidates,
                      'exists_nodes': prover.exists_nodes,
                      'reasons': dict(prover.budget_reasons),
                      'discovery': prover.discovery_summary(cert)})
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
                             descent_rules=descent_rules, qrep=qrep) is True:
                _sync(cert)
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
                                 descent_rules=descent_rules, qrep=qrep) is True:
                    _sync(_cert)
                    stats.update({'time': time.monotonic() - start,
                                  'reason': 'proved'})
                    return {'status': 'proved', 'certificate': _cert,
                            'stats': stats}
                rec['reason'] = 'verify_failed:内部核验未通过'
            except ValueError as _err:
                rec['reason'] = f'verify_failed:{_err}'
    # 失败见证不是反例：只接受经核验的具体赋值。此处保持旧版
    # 位置与门禁：仅原搜索未给出失败原因(reason=='')时启动，
    # 显式小预算不改变此通道，截止与组合上限沿用 _counterexample
    # 默认口径。预算耗尽后的扩展回退置于全部下游路线之后（见文末）。
    if not stats['reason'] and time.monotonic() < deadline:
        ccert = _counterexample(goal, given, domain, goal_f, given_fs,
                                deadline, info=stats['legacy'])
        if ccert is not None:
            stats['refute'].update({'attempted': True,
                                    'reason': 'found_legacy',
                                    'cert_kind': 'legacy_env'})
            _sync(ccert)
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
                                 descent_rules=descent_rules, qrep=qrep) is True:
                    _sync(_icert)
                    stats.update({'time': time.monotonic() - start,
                                  'reason': 'proved'})
                    return {'status': 'proved', 'certificate': _icert,
                            'stats': stats}
                inv['reason'] = 'verify_failed:内部核验未通过'
            except ValueError as _err:
                inv['reason'] = f'verify_failed:{_err}'
            if not stats['reason']:
                stats['reason'] = '内部核验未通过，放弃该证书（invariants）'
    _explicit_small = (node_budget < 2048 or witness_budget < 96
                       or (exists_budget is not None
                           and exists_budget < _DEFAULT_EXIST_CANDIDATES)
                       or (quantifier_budget is not None
                           and quantifier_budget < _DEFAULT_QUANTIFIER_NODES))
    # 只有调用方明确选择实验，才允许加载预设路线。普通搜索与
    # 后续反例搜索均可独立运行，代换不能隐式启用表示法规划器。
    if not qrep or _explicit_small:
        for route in ('qrep', 'qspec'):
            stats[route]['reason'] = 'disabled' if not qrep else 'explicit_budget_small'
    else:
        from .qrep_experiment import candidates
        limit = 3.0 if qrep_budget is None else float(qrep_budget)
        end = min(deadline, time.monotonic() + limit)
        for route, node in candidates(wrapped, gamma, domain, end, stats):
            candidate = {'goal': goal, 'given': given, 'domain': domain,
                         'proof': {'kind': 'proved', 'tree': node}}
            try:
                verified = qcheck.verify(goal, candidate, given=given, domain=domain,
                                         descent_rules=descent_rules, qrep=qrep)
            except ValueError as err:
                stats[route]['reason'] = f'verify_failed:{err}'
            else:
                if verified is True:
                    _sync(candidate)
                    stats[route]['reason'] = 'found'
                    stats.update(time=time.monotonic() - start, reason='proved',
                                 proof_source='experimental_' + route)
                    return {'status': 'proved', 'certificate': candidate, 'stats': stats}
                stats[route]['reason'] = 'verify_failed:内部核验未通过'
            if not stats['reason']:
                stats['reason'] = f'内部核验未通过，放弃该证书（{route}）'

    # 多层存在量词树反例：置于全部证明补救之后，未闭合且有剩余总时间
    # 时做严格限额的真实尝试。stats['reason'] 为 witness/node_budget
    # （默认额度内耗尽）时不跳过；任一预算显式小于默认值则保留其
    # 语义不启动（与各补救路线一致）；超时/内部核验失败同样不启动。
    rf = stats['refute']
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
            _sync(_rcert)
            stats.update({'time': time.monotonic() - start,
                          'reason': 'disproved'})
            return {'status': 'disproved', 'certificate': _rcert,
                    'stats': stats}
    # 扩展回退（置于全部既有路线之后，保证不抢占）：原搜索在默认
    # 额度内耗尽 witness/node 预算、且不变式/qrep 显式路线与上方
    # 多层树反例均未成功时，才以紧上限(至多 2 秒、1000 组合且不越
    # 总截止)重试 legacy env 通道；任一预算显式小于默认值、原失败
    # 原因非预算耗尽(含超时/核验拒绝/真实错误)时不启动。不放大
    # 普通求证预算，调用次数与退出原因记入 stats['legacy']。
    legacy_info = stats['legacy']
    if not legacy_info['attempted']:
        if _explicit_small:
            legacy_info['reason'] = 'explicit_budget_small'
        elif stats['reason'] not in ('witness_budget', 'node_budget'):
            legacy_info['reason'] = 'blocked:prior_reason'
        elif time.monotonic() >= deadline:
            legacy_info['reason'] = 'no_time_remaining'
        else:
            _lcert = _counterexample(goal, given, domain, goal_f, given_fs,
                                     deadline, info=legacy_info,
                                     max_combos=1000, slice_seconds=2.0)
            if _lcert is not None:
                stats['refute'].update({'attempted': True,
                                        'reason': 'found_legacy',
                                        'cert_kind': 'legacy_env'})
                _sync(_lcert)
                stats.update({'time': time.monotonic() - start,
                              'reason': 'disproved'})
                return {'status': 'disproved', 'certificate': _lcert,
                        'stats': stats}
    # 联合条件矛盾（第二版集成）：置于普通证明与全部既有回退之后，
    # 仅 discovery 开启、非显式小预算、仍有时间且主搜索未被超时/
    # 核验失败阻断时追加至多 2 秒；不重置累计计数、不另开总截止。
    # compose=False 或 omit='conflict_joint' 时只用单条件子集（域
    # 事实/平方工具池不变）；omit='conflict_squares' 时禁平方列；
    # omit='conflict' 时整路关闭。候选与归因均须经原题重放与实际
    # cut/引用核对，stats 只记最终证书真正使用的条件。
    cf = stats['conflict']
    _cf_joint = bool(discovery) and bool(discovery_compose) \
        and discovery_omit not in ('conflict', 'conflict_joint')
    _cf_squares = bool(discovery) \
        and discovery_omit not in ('conflict', 'conflict_squares')
    cf['joint'] = _cf_joint
    cf['squares'] = _cf_squares
    if not discovery:
        cf['reason'] = 'disabled'
    elif discovery_omit == 'conflict':
        cf['reason'] = 'omit:conflict'
    elif _explicit_small:
        cf['reason'] = 'explicit_budget_small'
    elif stats['reason'] not in ('', 'witness_budget', 'node_budget'):
        cf['reason'] = 'blocked:prior_reason'
    elif time.monotonic() >= deadline:
        cf['reason'] = 'no_time_remaining'
    else:
        cf['domain'] = domain
        _cf_start = time.monotonic()
        _cf_stats = {'attempted': False, 'reason': 'not_started',
                     'env_attempts': 0, 'combos_seen': 0,
                     'cone_calls': 0, 'pivots': 0, 'limit_reasons': [],
                     'envs_reached': [], 'generator_counts': [],
                     'duplicate_attempts_skipped': 0,
                     'tool_pool_sequences': []}
        _cf_deadline = min(deadline, _cf_start + 2.0)
        _got = None
        try:
            from . import qconflict
            _got = qconflict.search_counterexample_tree(
                goal_f, given_fs, domain,
                deadline=_cf_deadline,
                joint=_cf_joint, squares=_cf_squares,
                descent_rules=descent_rules, stats=_cf_stats)
        except TooLarge as _err:
            _cf_stats['reason'] = (
                'resource_limit:TooLarge:%s' % _err)[:500]
            _got = None
        _cf_stats['time'] = time.monotonic() - _cf_start
        cf.update(_cf_stats)
        cf['joint'] = _cf_joint
        cf['squares'] = _cf_squares
        cf['omit'] = discovery_omit
        # 生成返回后复查硬截止：迟到候选不交付、不记 found/used，
        # 已付计数与 stats 原因保留，主搜索原失败原因不被覆盖。
        if _got is not None and time.monotonic() > _cf_deadline:
            cf['reason'] = 'deadline'
            _got = None
        if _got is not None:
            _env, _tree, _meta = _got
            _ccert = {'goal': goal, 'given': given, 'domain': domain,
                      'proof': {'kind': 'counterexample',
                                'env': {k: str(v) for k, v in _env.items()},
                                'tree': _tree}}
            try:
                _verified = qcheck.verify(
                    goal, _ccert, given=given, domain=domain,
                    descent_rules=descent_rules, qrep=False)
            except ValueError as _err:
                cf['reason'] = f'verify_failed:{_err}'
            else:
                if _verified is True and time.monotonic() > _cf_deadline:
                    # 终局验证耗时越过子截止：迟到结果不接纳、不归因。
                    cf['reason'] = 'deadline'
                elif _verified is True:
                    _actual = _conflict_actual_used(_tree, _meta)
                    if _actual is None:
                        cf['reason'] = 'verify_failed:attribution_mismatch'
                    else:
                        cf.update(_meta)
                        cf['used_conditions'] = _actual
                        cf['condition_count'] = len(_actual)
                        cf['joint_used'] = len(_actual) > 1
                        cf['reason'] = 'found'
                        _sync(_ccert)
                        stats.update({'time': time.monotonic() - start,
                                      'reason': 'disproved'})
                        return {'status': 'disproved',
                                'certificate': _ccert, 'stats': stats}
                else:
                    cf['reason'] = 'verify_failed:内部核验未通过'
            if not stats['reason'] \
                    and str(cf.get('reason', '')).startswith('verify_failed'):
                stats['reason'] = '内部核验未通过，放弃该证书（conflict）'
    if not stats['reason'] and time.monotonic() >= deadline:
        stats['reason'] = '超时'
    if not stats['reason']:
        stats['reason'] = 'unknown（当前搜索能力不足或命题可能为假，失败见证不构成反例）'
    _sync()
    stats.update({'time': time.monotonic() - start})
    return {'status': 'unknown', 'certificate': None, 'stats': stats}
