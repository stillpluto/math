"""表示存在性事实规划器（多路径反向搜索；局部搜索全部复用快照模块）。

规划不是“待证 key → 唯一预编步骤”的查表：每个结论签名有候选规则
列表，规划器按预算逐条尝试、失败回溯换路（不同输入实际走不同路线，
见基准中直接路线与嵌入路线的证据）。候选规则（签名含形式权重，
同一规则可用于任意正定对角形式）：

- 叶事实 compose/collision/balance_bound：直接调用快照
  ``qcompose_search`` / ``qcollision_search`` / ``qbalance_search``
  的 discover 并以各自 check 复验（balance 只接受
  kind=qbalance_bound，实例证书拒绝作通用引理）；
- ``div_quotient`` ← compose、`mul_closed`` ← compose、
  ``strict_descent`` ← balance+div_quotient+k_not_dvd_prime、
  ``prime_rep`` ← collision+strict_descent、
  ``all_rep_int`` ← const(0)+const(1)+prime_rep+mul_closed、
  ``sign_return`` ← all_rep_int：逐层拆分的原子规则（数学依据见
  qrep_check 中每条规则的说明），不再把整图合并为一步；
- 子形式嵌入（embed_nat/embed_int/embed_prime）：自动枚举单射
  坐标映射（其余坐标置零），子形式权重须逐项等于大形式映射坐标
  权重且维数严格更小——由此如 [1,1,1,1,1] 可经 [1,1,1,1] 子形式
  嵌入闭合，而其直接路线缺少通用 balance 界。核验器逐项验映射；
- 小常数直接构造：rep_const(W,m) 可由 zero_rep、单坐标平凡见证
  或有界非负枚举得到（任一命中即为该签名的一条候选路线）。

``capabilities`` 可禁用某类能力（compose/collision/balance/embed/
direct/trivial/zero/range_lemma），禁用后规划器改走其它路线或如实
失败（基准记录真实差异）。不硬编码矩阵、数值组合、题号或整条路线；
不生成具体实例冒充全称结论；返回前经 qrep_check.verify 自验。
"""
from __future__ import annotations

import math
import time
from itertools import permutations as _permutations
from itertools import product as _product

from .qformula import (compile_context, formula_from_json, formula_to_json,
                       parse_formula, parse_given)
from . import qbalance_check as _bal_check
from . import qbalance_search as _bal_search
from . import qcollision_check as _coll_check
from . import qcollision_search as _coll_search
from . import qcompose_check as _comp_check
from . import qcompose_search as _comp_search
from .qrep_check import parse_universal_goal_ast, validate_weights, verify

_VALID_CAPS = frozenset(['compose', 'collision', 'balance', 'embed',
                         'direct', 'trivial', 'zero', 'range_lemma'])
_REQUEST_ALIAS = {'descent_step': 'div_quotient'}
_REQUEST_NAMES = frozenset(['compose', 'collision_all', 'balance_bound',
                            'mul_closed', 'div_quotient', 'strict_descent',
                            'prime_rep_int', 'all_rep_int', 'all_rep_nat'])


class _Budget(Exception):
    pass


def _is_int(v):
    return type(v) is int


def _check_time(v, name='time_budget_s'):
    if isinstance(v, bool) or not isinstance(v, (int, float)) \
            or not math.isfinite(float(v)) or not (0 < float(v) <= 600):
        raise ValueError(f'{name} 不合法')
    return float(v)


def _check_budget_int(name, v, lo, hi):
    if not _is_int(v) or not (lo <= v <= hi):
        raise ValueError(f'{name} 不合法')
    return v


def _q(ws, vec):
    return sum(w * v * v for w, v in zip(ws, vec))


# ---------------- 原式准备（搜索侧解析，核验侧独立重检） ----------------

def _prepare_statement(goal, given, goal_ast, given_ast, domain, ws, stats):
    if goal_ast is not None:
        f = goal_ast
        if isinstance(f, dict):
            try:
                f = formula_from_json(f)
            except Exception:
                stats['reason'] = 'goal_ast_decode_failed'
                return None
        given_fs = []
        if given_ast is not None:
            if not isinstance(given_ast, (list, tuple)):
                raise ValueError('given_ast 须为列表或 None')
            for g in given_ast:
                if isinstance(g, dict):
                    try:
                        g = formula_from_json(g)
                    except Exception:
                        stats['reason'] = 'given_ast_decode_failed'
                        return None
                given_fs.append(g)
        elif given:
            if not isinstance(given, str):
                raise ValueError('given 须为文本')
            try:
                given_fs = parse_given(given)
            except Exception:
                stats['reason'] = 'given_parse_failed'
                return None
    elif goal is not None:
        if not isinstance(goal, str):
            raise ValueError('goal 须为文本')
        if given is not None and not isinstance(given, str):
            raise ValueError('given 须为文本')
        try:
            encoded, enc_given, _ = compile_context(goal, given or '')
            f = parse_formula(encoded)
            given_fs = parse_given(enc_given) if (enc_given or '').strip() else []
        except Exception:
            stats['reason'] = 'goal_parse_failed'
            return None
    else:
        return None
    try:
        ex = parse_universal_goal_ast(f, given_fs, domain)
    except Exception:
        stats['reason'] = 'statement_shape_not_recognized'
        return None
    if ex['weights'] != list(ws):
        stats['reason'] = 'statement_weights_mismatch'
        return None
    stats['extracted'] = ex
    from_text = goal_ast is None and goal is not None
    return {'goal_ast': formula_to_json(f),
            'given_ast': [formula_to_json(g) for g in given_fs],
            'domain': domain,
            'goal_text': goal if from_text else None,
            'given_text': (given or '') if from_text else None}


def _parse_request(request, ws):
    W = tuple(ws)
    if isinstance(request, str):
        if request == 'k_not_dvd_prime':
            return ('k_not_dvd_prime',)
        if request.startswith('rep_const_'):
            suffix = request[len('rep_const_'):]
            if suffix.isdigit():
                return ('rep_const', W, int(suffix))
            raise ValueError('request 不合法')
        name = _REQUEST_ALIAS.get(request, request)
        if name in _REQUEST_NAMES:
            return (name, W)
        raise ValueError('request 不合法')
    if isinstance(request, (list, tuple)) and request:
        name = _REQUEST_ALIAS.get(request[0], request[0]) \
            if isinstance(request[0], str) else None
        if name == 'k_not_dvd_prime' and len(request) == 1:
            return ('k_not_dvd_prime',)
        if name == 'rep_const' and len(request) == 3:
            wf = request[1]
            if type(wf) is not list or tuple(wf) != W \
                    or not all(_is_int(x) for x in wf):
                raise ValueError('request 形式与 weights 不一致')
            if not _is_int(request[2]) or request[2] < 0:
                raise ValueError('request m 不合法')
            return ('rep_const', W, request[2])
        if name in _REQUEST_NAMES and len(request) == 2:
            wf = request[1]
            if type(wf) is not list or tuple(wf) != W \
                    or not all(_is_int(x) for x in wf):
                raise ValueError('request 形式与 weights 不一致')
            return (name, W)
    raise ValueError('request 不合法')


def _parse_capabilities(capabilities):
    if capabilities is None:
        return set(_VALID_CAPS)
    if isinstance(capabilities, str) or not hasattr(capabilities, '__iter__'):
        raise ValueError('capabilities 须为能力名集合或 None')
    caps = set(capabilities)
    if not caps <= _VALID_CAPS or not all(type(x) is str for x in caps):
        raise ValueError('capabilities 含未知能力名')
    return caps


# ---------------- 多路径规划器 ----------------

class _Planner:
    def __init__(self, ws, *, supplied, stats, deadline, leaf_time_s, caps,
                 compose_max_nodes, collision_max_candidates,
                 balance_max_candidates, max_nodes, embed_max_attempts,
                 direct_max_m, direct_max_candidates):
        self.top = tuple(ws)
        self.supplied = supplied or {}
        self.stats = stats
        self.deadline = deadline
        self.leaf_time_s = leaf_time_s
        self.caps = caps
        self.compose_max_nodes = compose_max_nodes
        self.collision_max_candidates = collision_max_candidates
        self.balance_max_candidates = balance_max_candidates
        self.max_nodes = max_nodes
        self.embed_max_attempts = embed_max_attempts
        self.direct_max_m = direct_max_m
        self.direct_max_candidates = direct_max_candidates
        self.nodes = []
        self.memo = {}
        self.failed = set()
        self.in_progress = set()
        self._embed_cache = {}

    def _note(self, msg):
        """首个根因优先：回溯分支的后续失败不覆盖最初失败原因。"""
        if 'reason' not in self.stats:
            self.stats['reason'] = msg

    def _slice(self):
        left = self.deadline - time.monotonic()
        if left <= 0:
            return 0.0
        return min(self.leaf_time_s, left) if self.leaf_time_s else left

    @staticmethod
    def _conc_json(key):
        if key[0] == 'k_not_dvd_prime':
            return ['k_not_dvd_prime']
        if key[0] == 'rep_const':
            return ['rep_const', list(key[1]), key[2]]
        return [key[0], list(key[1])]

    def _add(self, rule, key, dep_ids, payload=None):
        if len(self.nodes) >= self.max_nodes:
            raise _Budget('node_budget_exceeded')
        nid = f"n{len(self.nodes)}"
        node = {'id': nid, 'rule': rule,
                'conclusion': self._conc_json(key), 'deps': list(dep_ids)}
        if payload:
            node.update(payload)
        self.nodes.append(node)
        return nid

    # --- 叶事实：supplied 严用直供，否则快照 discover + 复验 ---
    def _supplied_cert(self, kind, W):
        if kind not in self.supplied:
            return False, None
        entry = self.supplied[kind]
        if isinstance(entry, dict) and entry \
                and all(type(k) is tuple for k in entry):
            return W in entry, entry.get(W)
        return True, entry

    def _acquire(self, kind, W):
        Wl = list(W)
        present, cert = self._supplied_cert(kind, W)
        if present:
            src = 'supplied'
        else:
            src = 'search'
            sub = {}
            # 一次取剩余时间：<=0 时不得以 0 时限调用叶搜索
            # （qcollision 会抛 ValueError），直接记超时并安全返回。
            slice_s = self._slice()
            if slice_s <= 0:
                self._note('time_budget_exceeded')
                return None
            if kind == 'compose':
                cert = _comp_search.discover(
                    Wl, time_limit=slice_s,
                    max_nodes=self.compose_max_nodes, stats=sub)
            elif kind == 'collision':
                cert = _coll_search.discover(
                    Wl, time_limit=slice_s,
                    max_candidates=self.collision_max_candidates, stats=sub)
            else:  # balance_bound
                cert = _bal_search.discover(
                    Wl, time_limit_s=slice_s,
                    max_candidates=self.balance_max_candidates)
            if sub:
                self.stats.setdefault('leaf_search', {})[
                    f'{kind}:{Wl}'] = sub
            if cert is None:
                self._note(f'{kind}_fact_missing')
                return None
        if kind == 'balance_bound':
            if not (isinstance(cert, dict)
                    and cert.get('kind') == 'qbalance_bound'):
                self._note('balance_instance_not_generic')
                return None
            ok = _bal_check.verify(Wl, cert) is True
        elif kind == 'compose':
            ok = _comp_check.verify(Wl, cert) is True
        else:
            ok = _coll_check.verify(Wl, cert) is True
        if not ok:
            self._note(f'{kind}_fact_rejected')
            return None
        self.stats.setdefault('leaf_sources', {})[f'{kind}:{Wl}'] = src
        return cert

    def _embeddings(self, W):
        if W in self._embed_cache:
            return self._embed_cache[W]
        out, seen = [], set()
        for dsub in range(len(W) - 1, 0, -1):
            for mapping in _permutations(range(len(W)), dsub):
                sub = tuple(W[i] for i in mapping)
                if sub in seen:
                    continue
                seen.add(sub)
                out.append((sub, mapping))
        self._embed_cache[W] = out
        return out

    def _trivial_witness(self, W, m):
        if m == 0:
            return tuple(0 for _ in W)
        for i, wgt in enumerate(W):
            if m % wgt == 0:
                q = m // wgt
                s = math.isqrt(q)
                if s * s == q:
                    vec = [0] * len(W)
                    vec[i] = s
                    return tuple(vec)
        return None

    def _direct_witness(self, W, m):
        if m == 0:
            return tuple(0 for _ in W)
        bound = math.isqrt(m // min(W))
        self.stats.setdefault('direct_candidates', 0)
        for vec in _product(range(bound + 1), repeat=len(W)):
            self.stats['direct_candidates'] += 1
            if self.stats['direct_candidates'] > self.direct_max_candidates:
                self._note('direct_budget_exceeded')
                return None
            if self._slice() <= 0:
                self._note('time_budget_exceeded')
                return None
            if _q(W, vec) == m:
                return tuple(vec)
        return None

    # --- 候选规则生成器（懒生成：前条失败才求值后条） ---
    def _candidates(self, key):
        name = key[0]
        if name == 'k_not_dvd_prime':
            if 'range_lemma' in self.caps:
                yield ('k_not_dvd_prime', (), {})
            else:
                self._note('range_lemma_disabled')
            return
        W = key[1]
        Wl = list(W)
        if name == 'compose':
            if 'compose' in self.caps:
                cert = self._acquire('compose', W)
                if cert is not None:
                    yield ('compose_fact', (), {'cert': cert})
            return
        if name == 'collision_all':
            if 'collision' in self.caps:
                cert = self._acquire('collision', W)
                if cert is not None:
                    yield ('collision_fact', (), {'cert': cert})
            return
        if name == 'balance_bound':
            if 'balance' in self.caps:
                cert = self._acquire('balance_bound', W)
                if cert is not None:
                    yield ('balance_fact', (), {'cert': cert})
            return
        if name == 'mul_closed':
            yield ('mul_closed', (('compose', W),), {})
            return
        if name == 'div_quotient':
            yield ('div_quotient', (('compose', W),), {})
            return
        if name == 'strict_descent':
            yield ('strict_descent',
                   (('balance_bound', W), ('div_quotient', W),
                    ('k_not_dvd_prime',)), {})
            return
        if name == 'prime_rep_int':
            yield ('prime_rep',
                   (('collision_all', W), ('strict_descent', W)), {})
            if 'embed' in self.caps:
                for sub, mapping in self._embeddings(W):
                    yield ('embed_prime', (('prime_rep_int', sub),),
                           {'sub_weights': list(sub), 'mapping': list(mapping)})
            return
        if name == 'all_rep_int':
            yield ('all_rep_int',
                   (('rep_const', W, 0), ('rep_const', W, 1),
                    ('prime_rep_int', W), ('mul_closed', W)), {})
            if 'embed' in self.caps:
                for sub, mapping in self._embeddings(W):
                    yield ('embed_int', (('all_rep_int', sub),),
                           {'sub_weights': list(sub), 'mapping': list(mapping)})
            return
        if name == 'all_rep_nat':
            yield ('sign_return', (('all_rep_int', W),), {})
            if 'embed' in self.caps:
                for sub, mapping in self._embeddings(W):
                    yield ('embed_nat', (('all_rep_nat', sub),),
                           {'sub_weights': list(sub), 'mapping': list(mapping)})
            return
        if name == 'rep_const':
            m = key[2]
            if m == 0 and 'zero' in self.caps:
                yield ('zero_rep', (), {})
            if 'trivial' in self.caps:
                w = self._trivial_witness(W, m)
                if w is not None:
                    yield ('const_rep', (), {'m': m, 'w': list(w)})
            if 'direct' in self.caps and m <= self.direct_max_m:
                w = self._direct_witness(W, m)
                if w is not None:
                    yield ('const_rep', (), {'m': m, 'w': list(w)})
            self._note('const_rep_missing')
            return
        return

    def solve(self, key):
        """回溯搜索：逐条尝试候选规则，任一前提失败即换下一条。"""
        if key in self.memo:
            return self.memo[key]
        if key in self.failed:
            return None
        if key in self.in_progress:
            self._note('plan_cycle')
            return None
        self.in_progress.add(key)
        embed_attempts = 0
        try:
            for rule, dep_keys, payload in self._candidates(key):
                if rule.startswith('embed'):
                    embed_attempts += 1
                    if embed_attempts > self.embed_max_attempts:
                        self._note('embed_budget_exceeded')
                        break
                dep_ids, ok = [], True
                for dk in dep_keys:
                    did = self.solve(dk)
                    if did is None:
                        ok = False
                        break
                    dep_ids.append(did)
                if not ok:
                    continue
                nid = self._add(rule, key, dep_ids, payload)
                self.memo[key] = nid
                return nid
            self.failed.add(key)
            return None
        finally:
            self.in_progress.discard(key)


def _prune(nodes, root):
    by_id = {nd['id']: nd for nd in nodes}
    keep, stack = set(), [root]
    while stack:
        cur = stack.pop()
        if cur in keep:
            continue
        keep.add(cur)
        stack.extend(by_id[cur]['deps'])
    return [nd for nd in nodes if nd['id'] in keep]


def discover(weights, goal=None, *, given='', given_ast=None, goal_ast=None,
             domain='natural', request='all_rep_nat', supplied=None,
             capabilities=None, time_budget_s=30.0, leaf_time_budget_s=None,
             compose_max_nodes=250000, collision_max_candidates=400,
             balance_max_candidates=20000, max_nodes=256,
             embed_max_attempts=24, direct_max_m=1024,
             direct_max_candidates=20000, stats=None):
    """多路径规划所请求结论的符号化证明图（JSON dict）或 None。

    weights/预算/request/capabilities 畸形抛 ValueError；原式不认、
    全部候选路线失败（缺通用事实/禁用能力/预算耗尽）返回 None，
    stats 记 reason 与最终路线（final_rules）。请求整题结论必须
    给出原式（goal 文本或 goal_ast），否则返回 None。
    ``supplied`` 键 compose/collision/balance_bound 可为单个快照
    证书或以形式权重 tuple 为键的映射（严格模式，被拒不回落搜索
    该形式，但规划器可改走嵌入等其它路线）。
    """
    ws = validate_weights(weights)
    tb = _check_time(time_budget_s)
    leaf_tb = None if leaf_time_budget_s is None \
        else _check_time(leaf_time_budget_s, 'leaf_time_budget_s')
    _check_budget_int('compose_max_nodes', compose_max_nodes, 1, 10 ** 7)
    _check_budget_int('collision_max_candidates', collision_max_candidates,
                      0, 100000)
    _check_budget_int('balance_max_candidates', balance_max_candidates,
                      1, 10 ** 7)
    _check_budget_int('max_nodes', max_nodes, 1, 512)
    _check_budget_int('embed_max_attempts', embed_max_attempts, 0, 10000)
    _check_budget_int('direct_max_m', direct_max_m, 0, 10 ** 9)
    _check_budget_int('direct_max_candidates', direct_max_candidates,
                      0, 10 ** 7)
    caps = _parse_capabilities(capabilities)
    supports = {'balance': 'balance_bound'}
    if supplied is not None:
        if not isinstance(supplied, dict):
            raise ValueError('supplied 须为 dict 或 None')
        if 'balance' in supplied and 'balance_bound' not in supplied:
            supplied = {**supplied, 'balance_bound': supplied['balance']}
    req = _parse_request(request, ws)
    if stats is None:
        stats = {}
    stats.pop('reason', None)
    stats['request'] = req[0] if req[0] != 'rep_const' else list(req)
    stats['weights'] = list(ws)
    stats['capabilities'] = sorted(caps)

    statement = None
    if goal is not None or goal_ast is not None:
        statement = _prepare_statement(goal, given, goal_ast, given_ast,
                                       domain, ws, stats)
        if statement is None:
            return None
    if req[0] == 'all_rep_nat' and statement is None:
        stats['reason'] = 'full_statement_required'
        return None

    planner = _Planner(ws, supplied=supplied, stats=stats,
                       deadline=time.monotonic() + tb, leaf_time_s=leaf_tb,
                       caps=caps, compose_max_nodes=compose_max_nodes,
                       collision_max_candidates=collision_max_candidates,
                       balance_max_candidates=balance_max_candidates,
                       max_nodes=max_nodes,
                       embed_max_attempts=embed_max_attempts,
                       direct_max_m=direct_max_m,
                       direct_max_candidates=direct_max_candidates)
    try:
        root = planner.solve(req)
    except _Budget:
        stats['reason'] = 'node_budget_exceeded'
        return None
    if root is None:
        stats.setdefault('reason', 'no_plan_found')
        return None
    nodes = _prune(planner.nodes, root)
    cert = {'kind': 'qrep_plan', 'version': 2, 'weights': list(ws),
            'statement': statement,
            'request': (['rep_const', list(req[1]), req[2]]
                        if req[0] == 'rep_const'
                        else ([req[0]] if req[0] == 'k_not_dvd_prime'
                              else [req[0], list(req[1])])),
            'nodes': nodes, 'root': root}
    if not verify(ws, cert):
        stats['reason'] = 'self_check_failed'
        return None
    stats['nodes'] = len(nodes)
    stats['final_rules'] = [nd['rule'] for nd in nodes]
    if 'reason' in stats:
        # 失败分支留下的诊断不冒充本次成功的原因
        stats['failed_branch_reason'] = stats.pop('reason')
    return cert
