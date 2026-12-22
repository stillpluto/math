"""高层自主证明规划器（第十一阶段）。

在 NT 事实内核（prove_fact 纯前向饱和）之上构造证明树：
根动作（反证/最小反例/本原约化）、分类拆分（覆盖可独立核验）、
分支内局部推理、矛盾闭合与递降闭合尝试、部分证明树输出。

作用域：每个节点的 context 为沿路径的假设事实列表，叶子证书的
givens 必须与之严格一致（verify_tree 复核）；最小解假设只作为
minimal_counterexample 节点内部子树的假设，最终由良序消解节点
在证书内 discharge，不得出现在根 givens 中。
部分证明树永不标记为 PROVED：根状态 proved 当且仅当 verify_tree
通过且全部叶子闭合。
"""
import copy
import json
import time
from fractions import Fraction
from itertools import combinations

from . import ntcheck
from .ntkernel import _canon, _normalize_fact, prove_fact
from .proofcheck import decode_poly, encode_poly
from .proofengine import _coeff_ok
from .statement import add as _padd, mono

# 静态激活评分：各类事实被核验器规则消费的次数（近似，供排序）
_CONSUME = {
    'congruent': 7, 'divides': 11, 'not_divides': 5, 'valuation_mod': 4,
    'valuation_eq': 9, 'valuation_ge': 4, 'gcd_eq': 2, 'gcd_dvd': 5,
    'coprime': 5, 'ge': 4, 'eq': 6, 'eq_factored': 3, 'perfect_power': 4,
    'alloc_power': 2, 'nonzero': 3,
}


def _key(fact):
    return _canon(_normalize_fact(fact))


def _poly_of(fact, key='poly'):
    return decode_poly(fact[key])


def _is_posint_coeff_nonzero(poly, domains):
    if not poly or any(c < 0 for c in poly.values()):
        return False
    return all(domains.get(v) in ('posint', 'pos') for t in poly for v in set(t))


_INT_DOMAIN_KINDS = ('int', 'nnint', 'posint')
_POLY_FACT_KEYS = ('poly', 'expr', 'a', 'b', 'c', 'd', 'bound', 'divisor', 'value', 'modpoly')


def _fact_vars(fact):
    """事实中实际出现的变量（只看多项式字段与约束子事实，不把
    kind 名或字符串值当变量）"""
    out = set()
    if not isinstance(fact, dict):
        return out
    for key, val in fact.items():
        if key in _POLY_FACT_KEYS and isinstance(val, dict):
            out.update(ch for term in val for ch in term)
        elif key in ('factors', 'exprs') and isinstance(val, list):
            for item in val:
                if isinstance(item, dict):
                    out.update(ch for term in item for ch in term)
        elif key == 'constraints' and isinstance(val, list):
            for item in val:
                out.update(_fact_vars(item))
    return out


def _is_integer_valued(poly, domains):
    """多项式在给定域上恒为整数：系数整数且每个变量均为整数类域。
    数学依据：整数系数组合整数变量仍为整数；反例 x/2(x=1) 或
    实数域 0<x<1 不为整数。"""
    return (all(c.denominator == 1 for c in poly.values())
            and all(domains.get(v) in _INT_DOMAIN_KINDS
                    for term in poly for v in set(term)))


def _rename_fact(fact, perm):
    """按单字符变量置换重命名事实的多项式字段（递归 constraints）"""
    if not isinstance(fact, dict):
        return fact
    out = {}
    for key, val in fact.items():
        if key in _POLY_FACT_KEYS and isinstance(val, dict):
            out[key] = {''.join(perm.get(ch, ch) for ch in term): c
                        for term, c in val.items()}
        elif key in ('factors', 'exprs') and isinstance(val, list):
            out[key] = [{''.join(perm.get(ch, ch) for ch in term): c
                         for term, c in item.items()}
                        if isinstance(item, dict) else item for item in val]
        elif key == 'constraints' and isinstance(val, list):
            out[key] = [_rename_fact(item, perm) if isinstance(item, dict)
                        else item for item in val]
        else:
            out[key] = val
    return out


def _perm_invariant(perm, domains, context, goal):
    """对称置换合法性：双射（键域=值域、单射）且保持变量域、
    父上下文集合与目标。数学依据：置换重命名原分支证明后，
    前提集合与待证目标不变、域赋值不变时像分支同理成立。"""
    if not isinstance(perm, dict) or not perm:
        return False
    if any(not isinstance(k, str) or not isinstance(v, str)
           or len(k) != 1 or len(v) != 1 for k, v in perm.items()):
        return False
    if set(perm) != set(perm.values()):
        return False
    if any(k not in domains for k in perm):
        return False
    if any(domains.get(perm.get(v, v)) != d for v, d in domains.items()):
        return False
    if _key(_rename_fact(goal, perm)) != _key(goal):
        return False
    return sorted(_key(_rename_fact(f, perm)) for f in context) \
        == sorted(_key(f) for f in context)


LEAF_MODES = ('F', 'C', 'bidir')


class _Planner:
    def __init__(self, givens, target, domains, deadline, max_split_depth=3,
                 max_nodes=140, leaf_mode='C', probe_share=0.25):
        if leaf_mode not in LEAF_MODES:
            raise ValueError(f'leaf_mode 须为 {LEAF_MODES} 之一，得到 {leaf_mode!r}')
        self.givens = [_normalize_fact(g) for g in givens]
        self.target = _normalize_fact(target)
        self.base_domains = dict(domains)
        self.deadline = deadline
        self.started = time.monotonic()
        self.total_budget = max(0.0, deadline - self.started)
        self.max_split_depth = max_split_depth
        self.max_nodes = max_nodes
        self.leaf_mode = leaf_mode
        # 探测预算份额：探测总开销不得超过总预算的 probe_share，
        # 其余时间保留给正式叶子搜索（第十一阶段补充，严格预算）。
        self.probe_share = float(probe_share)
        self.nodes = []
        self._cache = {}
        self.probe_spent_s = 0.0
        self.formal_spent_s = 0.0
        self.leaf_calls = 0
        self.leaf_timeouts = 0
        self.max_overrun_s = 0.0

    # ---------- 基础工具 ----------
    def _remaining(self):
        return max(0.0, self.deadline - time.monotonic())

    def _new_node(self, kind, goal, context, domains, **extra):
        node = {'id': len(self.nodes), 'kind': kind, 'goal': goal,
                'context': list(context), 'domains': dict(domains),
                'status': 'unknown', 'children': []}
        node.update(extra)
        self.nodes.append(node)
        return node

    def stats(self):
        return {'leaf_mode': self.leaf_mode,
                'leaf_calls': self.leaf_calls,
                'leaf_timeouts': self.leaf_timeouts,
                'timeout_ratio': round(self.leaf_timeouts / max(1, self.leaf_calls), 4),
                'probe_spent_s': round(self.probe_spent_s, 3),
                'formal_spent_s': round(self.formal_spent_s, 3),
                'probe_share_limit': self.probe_share,
                'probe_budget_s': round(self.probe_share * self.total_budget, 3),
                'max_leaf_overrun_s': round(self.max_overrun_s, 3),
                'elapsed_s': round(time.monotonic() - self.started, 3),
                'remaining_s': round(self._remaining(), 3)}

    def _leaf(self, context, domains, goal, budget, purpose='formal'):
        cache_key = (tuple(_key(f) for f in context), _key(goal),
                     tuple(sorted(domains.items())), round(budget, 1))
        if cache_key in self._cache:
            return self._cache[cache_key]
        budget = max(0.3, min(budget, self._remaining()))
        _t0 = time.monotonic()
        try:
            if self.leaf_mode == 'bidir':
                from .bidir import prove_bidir
                result = prove_bidir(goal, list(context), dict(domains),
                                     time_budget=budget, mode='D')
            else:
                result = prove_fact(goal, list(context), dict(domains),
                                    time_budget=budget, mode=self.leaf_mode)
        except Exception as exc:  # 程序异常必须显式分类，不吞没
            _spend = time.monotonic() - _t0
            self.leaf_calls += 1
            if purpose == 'probe':
                self.probe_spent_s += _spend
            else:
                self.formal_spent_s += _spend
            out = {'status': 'error', 'certificate': None, 'derived': [],
                   'stats': {}, 'error': f'{type(exc).__name__}: {exc}'}
            self._cache[cache_key] = out
            return out
        _spend = time.monotonic() - _t0
        self.leaf_calls += 1
        if purpose == 'probe':
            self.probe_spent_s += _spend
        else:
            self.formal_spent_s += _spend
        self.max_overrun_s = max(self.max_overrun_s,
                                 float(result.get('stats', {}).get('overrun_s', 0.0) or 0.0))
        stats = result.get('stats', {})
        if result['status'] == 'proved':
            try:
                ntcheck.verify(result['certificate'],
                               expected_domains=dict(domains))
            except Exception as exc:
                out = {'status': 'error', 'certificate': None, 'derived': [],
                       'stats': stats, 'error': f'证书核验失败: {exc}'}
                self._cache[cache_key] = out
                return out
            derived = [s['fact'] for s in result['certificate']['steps']]
            out = {'status': 'proved', 'certificate': result['certificate'],
                   'derived': derived, 'stats': stats}
        else:
            if stats.get('applicator_errors'):
                status = 'error'
            elif stats.get('timed_out') or stats.get('elapsed_s', 0) >= budget * 0.95:
                status = 'timeout'
            else:
                status = 'unknown'
            out = {'status': status, 'certificate': None,
                   'derived': list(result.get('derived_facts') or []),
                   'stats': stats}
        if out['status'] == 'timeout':
            self.leaf_timeouts += 1
        self._cache[cache_key] = out
        return out

    # ---------- 根动作：最小反例与本原约化 ----------
    def _minimal_root(self, ctx_node):
        eq_fact = next((f for f in self.givens if f['kind'] == 'eq'), None)
        if eq_fact is None:
            return None
        poly = _poly_of(eq_fact)
        eq_vars = sorted({ch for t in poly for ch in t})
        # 良序最小元只对正整数成立；正实数域 (pos) 无最小元，不得建最小根
        if not eq_vars or not all(self.base_domains.get(v) == 'posint'
                                  for v in eq_vars):
            return None
        # 最小性针对主方程 + 其余全部原始约束；约束声明写入事实，
        # 核验器据此要求缩放后的解仍满足且在缩放下保持（补充项 5）。
        constraints = [copy.deepcopy(g) for g in self.givens if g is not eq_fact]
        minimal_fact = {'kind': 'minimal_solution', 'poly': eq_fact['poly'],
                        'constraints': constraints}
        node = self._new_node('minimal_counterexample', self.target, ctx_node,
                              self.base_domains, aux={'poly': eq_fact['poly'],
                                                       'vars': eq_vars,
                                                       'measure': 'sum'})
        sub_ctx = list(ctx_node) + [minimal_fact]
        prim_goal = {'kind': 'coprime', 'a': encode_poly(mono(eq_vars[0])),
                     'b': encode_poly(mono(eq_vars[1] if len(eq_vars) > 1 else eq_vars[0]))}
        prim = self._new_node('primitive_reduction', prim_goal,
                              sub_ctx, self.base_domains, aux={'attempts': []},
                              status='open')
        node['children'].append(prim['id'])
        derived_lemmas = []
        for a_var, b_var in combinations(eq_vars, 2):
            if self._remaining() <= 0:
                break
            goal = {'kind': 'coprime', 'a': encode_poly(mono(a_var)),
                    'b': encode_poly(mono(b_var))}
            out = self._leaf(sub_ctx, self.base_domains, goal,
                             min(6.0, max(1.0, self._remaining() * 0.15)))
            prim['aux']['attempts'].append(
                {'pair': [a_var, b_var], 'status': out['status']})
            if out['status'] == 'proved':
                child = self._new_node('derive', goal, sub_ctx, self.base_domains,
                                       status='proved', certificate=out['certificate'],
                                       derived=out['derived'])
                prim['children'].append(child['id'])
                derived_lemmas.append(goal)
        if derived_lemmas:
            prim['status'] = 'proved'
        return node, sub_ctx + derived_lemmas

    # ---------- 分类候选生成与评分 ----------
    def _candidate_splits(self, context, domains, derived_hints):
        ctx_keys = {_key(f) for f in context}
        all_facts = list(context) + [f for f in derived_hints
                                     if _key(f) not in ctx_keys]
        # 相关性计数
        expr_score = {}
        prime_score = {}

        def bump_expr(poly):
            marker = _canon(encode_poly(poly))
            expr_score[marker] = expr_score.get(marker, 0) + 1

        def bump_prime(p):
            prime_score[p] = prime_score.get(p, 0) + 1

        for fact in all_facts:
            for key in ('expr', 'a', 'b', 'poly'):
                value = fact.get(key)
                if isinstance(value, dict):
                    bump_expr(decode_poly(value))
            if fact['kind'] == 'eq_factored':
                for f in fact['factors']:
                    bump_expr(decode_poly(f))
            if fact['kind'] in ('divides', 'not_divides'):
                dpoly = decode_poly(fact['divisor'])
                if set(dpoly) <= {''}:
                    for p in ntcheck._prime_factors(int(dpoly[''])):
                        bump_prime(p)
            if fact['kind'].startswith('valuation'):
                bump_prime(int(fact['prime']))
            if fact['kind'] == 'eq':
                for coeff in decode_poly(fact['poly']).values():
                    if coeff.denominator == 1:
                        for p in ntcheck._prime_factors(int(coeff)):
                            bump_prime(p)
            if fact['kind'] == 'gcd_dvd':
                bpoly = decode_poly(fact['bound'])
                if set(bpoly) <= {''}:
                    for p in ntcheck._prime_factors(int(bpoly[''])):
                        bump_prime(p)
        if _key(self.target) not in ctx_keys:
            for key in ('expr', 'a', 'b', 'poly'):
                value = self.target.get(key)
                if isinstance(value, dict):
                    bump_expr(decode_poly(value))
                    expr_score[_canon(encode_poly(decode_poly(value)))] = \
                        expr_score.get(_canon(encode_poly(decode_poly(value))), 0) + 3
        # 结构式集合：变量、目标式、原上下文等式单项式的分解因子。
        # 任意派生式（垃圾多项式）不作分类对象，避免无意义分类。
        structural = []
        seen = set()

        def add_structural(poly):
            if not any(set(t) for t in poly):
                return
            m = _canon(encode_poly(poly))
            if m not in seen:
                seen.add(m)
                structural.append(poly)

        for v in sorted(domains):
            add_structural(mono(v))
        for key in ('expr', 'a', 'b', 'poly'):
            value = self.target.get(key)
            if isinstance(value, dict):
                add_structural(decode_poly(value))
        given_monomials = set()
        for f in context:
            if f['kind'] == 'eq':
                given_monomials.update(decode_poly(f['poly']))
        for f in all_facts:
            if f['kind'] == 'eq_factored' and \
                    set(decode_poly(f['expr'])) & given_monomials:
                for factor in f['factors']:
                    add_structural(decode_poly(factor))
        structural.sort(key=lambda e: (-expr_score.get(_canon(encode_poly(e)), 0),
                                       _canon(encode_poly(e))))
        exprs = structural[:6]
        primes = [p for p, _s in sorted(prime_score.items(),
                                         key=lambda kv: (-kv[1], kv[0]))[:5]]
        for p in (2, 3):
            if p not in primes:
                primes.append(p)
        candidates = []

        def static_score(branches, penalty=0.0):
            act = sum(_CONSUME.get(b['kind'], 1) for b in branches)
            return act - 2.0 * len(branches) - penalty

        # 整除二分
        for expr in exprs[:5]:
            for p in primes[:4]:
                branches = [
                    {'kind': 'divides', 'divisor': encode_poly({'': Fraction(p)}),
                     'expr': encode_poly(expr)},
                    {'kind': 'not_divides', 'divisor': encode_poly({'': Fraction(p)}),
                     'expr': encode_poly(expr)},
                ]
                candidates.append({'kind': 'divides_split',
                                   'aux': {'prime': p, 'expr': encode_poly(expr)},
                                   'branches': branches,
                                   'score': static_score(branches)})
        # 赋值剩余类分类（要求非零可由正系数域或上下文直接得到）
        hint_keys = {_key(f) for f in all_facts}
        gcd_primes = []
        for f in all_facts:
            if f['kind'] == 'gcd_dvd':
                bpoly = decode_poly(f['bound'])
                if set(bpoly) <= {''}:
                    for p in ntcheck._prime_factors(int(bpoly[''])):
                        if p not in gcd_primes:
                            gcd_primes.append(p)
        gcd_primes.sort(key=lambda p: (-prime_score.get(p, 0), p))
        valmod_primes = (gcd_primes[:2]
                         + [p for p in primes if p not in gcd_primes][:1]) \
            if gcd_primes else primes[:3]
        powers = sorted({int(f['power']) for f in all_facts
                         if f['kind'] == 'perfect_power'} or {3})
        # 分解因子且右端有完全幂事实时，赋值剩余类同时激活
        # factored_power 与 power_allocate 两类规则，静态加成。
        factored_power_exprs = set()
        pp_exprs = {_canon(f['expr']) for f in all_facts if f['kind'] == 'perfect_power'}
        for f in all_facts:
            if f['kind'] == 'eq_factored' and _canon(f['expr']) in pp_exprs:
                for factor in f['factors']:
                    factored_power_exprs.add(_canon(factor))
        for expr in exprs[:5]:
            nz_ok = _is_posint_coeff_nonzero(expr, domains) or \
                _key({'kind': 'nonzero', 'poly': encode_poly(expr)}) in ctx_keys
            if not nz_ok:
                continue
            for p in valmod_primes:
                for k in powers[:2]:
                    if k > 4:
                        continue
                    branches = [{'kind': 'valuation_mod', 'prime': p,
                                 'expr': encode_poly(expr), 'modulus': k,
                                 'residue': r} for r in range(k)]
                    bonus = 6.0 if _canon(encode_poly(expr)) in factored_power_exprs else 0.0
                    candidates.append({'kind': 'valuation_mod_split',
                                       'aux': {'prime': p, 'expr': encode_poly(expr),
                                               'modulus': k},
                                       'branches': branches,
                                       'score': static_score(branches) + 4.0 + bonus})
        # gcd 分类
        seen_gcd = set()
        for fact in all_facts:
            if fact['kind'] != 'gcd_dvd':
                continue
            bpoly = decode_poly(fact['bound'])
            if set(bpoly) != {''}:
                continue
            bound = int(bpoly[''])
            if bound < 2 or bound > 36:
                continue
            marker = (_canon(fact['a']), _canon(fact['b']), bound)
            if marker in seen_gcd:
                continue
            seen_gcd.add(marker)
            divisors = [d for d in range(1, bound + 1) if bound % d == 0]
            branches = [{'kind': 'gcd_eq', 'a': fact['a'], 'b': fact['b'],
                         'value': encode_poly({'': Fraction(d)})}
                        for d in divisors]
            candidates.append({'kind': 'gcd_split',
                               'aux': {'a': fact['a'], 'b': fact['b'], 'bound': bound},
                               'branches': branches,
                               'score': static_score(branches)})
        # 剩余类分类
        for expr in exprs[:4]:
            for m in (2, 3):
                branches = [{'kind': 'congruent', 'expr': encode_poly(expr),
                             'modulus': m, 'residue': r} for r in range(m)]
                candidates.append({'kind': 'residue_split',
                                   'aux': {'expr': encode_poly(expr), 'modulus': m},
                                   'branches': branches,
                                   'score': static_score(branches)})
        # 符号分类（仅整值表达式：整数系数且全部变量为整数类域，
        # 否则 e>=1/e=0/e<=-1 不覆盖如 e=1/2 的取值）
        int_exprs = [e for e in exprs if _is_integer_valued(e, domains)
                     and any(domains.get(v) == 'int' for t in e for v in set(t))]
        for expr in int_exprs[:3]:
            ge1 = _padd(expr, {'': Fraction(-1)})
            ge2 = _padd({t: -c for t, c in expr.items()}, {'': Fraction(-1)})
            branches = [
                {'kind': 'ge', 'poly': encode_poly(ge1)},
                {'kind': 'eq', 'poly': encode_poly(expr)},
                {'kind': 'ge', 'poly': encode_poly(ge2)},
            ]
            candidates.append({'kind': 'sign_split',
                               'aux': {'expr': encode_poly(expr)},
                               'branches': branches,
                               'score': static_score(branches)})
        # 已被上下文决定的分类不再重复生成
        candidates = [c for c in candidates
                      if not any(_key(b) in ctx_keys for b in c['branches'])]
        candidates.sort(key=lambda c: (-c['score'], len(c['branches']),
                                       c['kind'], _canon(c['aux'])))
        return candidates[:16]

    def _probe_split(self, cand, context, domains, goal, probe_budget_total):
        per_branch = max(0.4, probe_budget_total / max(1, len(cand['branches'])))
        results = []
        closed = 0
        progress = 0
        ctx_keys = {_key(f) for f in context}
        key_kinds = ('alloc_power', 'valuation_mod', 'valuation_eq', 'gcd_eq',
                     'perfect_power', 'divides')
        for branch_fact in cand['branches']:
            if self._remaining() <= 0:
                results.append(None)
                continue
            # 探测额度逐分支核查（总探测不得超过 probe_share×总预算；
            # 叶子预算下限 0.3，故额度低于 0.3 时直接跳过剩余分支）
            allow_left = self.probe_share * self.total_budget - self.probe_spent_s
            if allow_left < 0.3:
                results.append(None)
                continue
            out = self._leaf(list(context) + [branch_fact], domains, goal,
                             min(per_branch, allow_left, self._remaining()),
                             purpose='probe')
            results.append(out)
            if out['status'] == 'proved':
                # 实质闭合（多步证书）权重高于单步平凡闭合（空枚举排除）
                steps = len(out['certificate']['steps']) if out.get('certificate') else 0
                closed += 3 if steps > 1 else 1
            else:
                seen_new = set()
                for f in out.get('derived', []):
                    if f.get('kind') in key_kinds and _key(f) not in ctx_keys:
                        seen_new.add(_key(f))
                progress += min(3, len(seen_new))
        return closed, results, progress

    # ---------- 对称性 ----------
    def _symmetry_perm(self, context, goal, domains=None):
        # 只考虑域内实际出现的变量，且两变量域种类须相同（保持域）；
        # 上下文集合与目标须在置换下不变（与 verify_tree 的复用核查同口径）
        domains = self.base_domains if domains is None else domains
        variables = sorted((set(domains)
                            & {v for f in list(context) + [goal]
                               for v in _fact_vars(f)}))
        for u, v in combinations(variables, 2):
            if domains.get(u) != domains.get(v):
                continue
            if _perm_invariant({u: v, v: u}, domains, context, goal):
                return {u: v, v: u}
        return None

    @staticmethod
    def _apply_perm_fact(fact, perm):
        return _rename_fact(fact, perm)

    # ---------- 递降尝试 ----------
    def _try_descent(self, context, domains, derived_hints, parent_node):
        """尝试构造更小解并以 contradiction_minimal_smaller 闭合；
        叶子无法导出像方程时记录为 open 原因，不伪造闭合。"""
        min_fact = next((f for f in context if f['kind'] == 'minimal_solution'), None)
        eq_fact = next((f for f in context if f['kind'] == 'eq'
                        and decode_poly(f['poly']) == decode_poly(min_fact['poly'])), None) \
            if min_fact else None
        if min_fact is None or eq_fact is None:
            return None
        poly = decode_poly(eq_fact['poly'])
        eq_vars = sorted({ch for t in poly for ch in t})
        hints = list(context) + list(derived_hints)
        # 收集整除提示: prime -> 可被整除的变量集
        div_by_prime = {}
        for f in hints:
            if f['kind'] != 'divides':
                continue
            dpoly = decode_poly(f['divisor'])
            if set(dpoly) != {''}:
                continue
            expr = decode_poly(f['expr'])
            if len(expr) == 1 and list(expr.values())[0] == 1 and len(next(iter(expr))) == 1:
                var = next(iter(expr))
                for p in ntcheck._prime_factors(int(dpoly[''])):
                    div_by_prime.setdefault(p, set()).add(var)
        for prime in sorted(div_by_prime):
            subset = sorted(div_by_prime[prime] & set(eq_vars))
            if set(subset) != set(eq_vars):
                continue
            # 像变量取正整数域须原变量为正整数（链接等式 var=p*image
            # 与 var>0 蕴含 image>=1）；其余域不得声明像变量正整数性
            if not all(domains.get(v) == 'posint' for v in subset):
                continue
            used = set(domains) | set(eq_vars)
            image_vars = []
            for _v in subset:
                for ch in 'tuvwxyzabcdefghijklmnopqrs':
                    if ch not in used and ch not in image_vars:
                        image_vars.append(ch)
                        used.add(ch)
                        break
                else:
                    return None
            node = self._new_node('descent_close', {'kind': 'false'}, context,
                                  domains, status='open',
                                  aux={'poly': eq_fact['poly'], 'vars': subset,
                                       'image_vars': image_vars, 'prime': prime,
                                       'reason': '未尝试'})
            parent_node['children'].append(node['id'])
            ext_domains = dict(domains)
            for iv in image_vars:
                ext_domains[iv] = 'posint'
            node['domains'] = ext_domains
            intro = self._new_node('introduce_vars', {'kind': 'ge',
                                                      'poly': encode_poly(mono(image_vars[0]))},
                                   list(context), ext_domains, status='proved',
                                   aux={'vars': subset, 'image_vars': image_vars})
            node['children'].append(intro['id'])
            ext_ctx = list(context)
            mapping = dict(zip(subset, image_vars))
            link_facts = []
            ok_all = True
            for var, ivar in zip(subset, image_vars):
                # link 多项式: var - prime*ivar（ivar 为单字符新鲜变量名）
                link = {'kind': 'eq',
                        'poly': encode_poly({var: Fraction(1), ivar: Fraction(-prime)})}
                out = self._leaf(ext_ctx, ext_domains, link,
                                 min(4.0, max(0.5, self._remaining() * 0.1)))
                child = self._new_node('derive', link, ext_ctx, ext_domains,
                                       status=out['status'],
                                       certificate=out.get('certificate'),
                                       derived=out.get('derived', []))
                node['children'].append(child['id'])
                if out['status'] != 'proved':
                    ok_all = False
                    node['aux']['reason'] = f'商链接未导出: {var}={prime}{ivar}'
                    break
                ext_ctx.append(link)
                link_facts.append(link)
            if not ok_all:
                continue
            image_poly = {}
            for term, coeff in poly.items():
                nt = ''.join(mapping.get(ch, ch) for ch in term)
                image_poly[nt] = image_poly.get(nt, Fraction(0)) + coeff
            image_poly = {t: c for t, c in image_poly.items() if c}
            image_fact = {'kind': 'eq', 'poly': encode_poly(image_poly)}
            out = self._leaf(ext_ctx, ext_domains, image_fact,
                             min(6.0, max(0.5, self._remaining() * 0.15)))
            child = self._new_node('derive', image_fact, ext_ctx, ext_domains,
                                   status=out['status'],
                                   certificate=out.get('certificate'),
                                   derived=out.get('derived', []))
            node['children'].append(child['id'])
            if out['status'] != 'proved':
                node['aux']['reason'] = '像方程未由叶子导出（无等式代入规则）'
                continue
            ext_ctx.append(image_fact)
            diff = {'': Fraction(-1)}
            for v in subset:
                diff[v] = diff.get(v, Fraction(0)) + 1
            for iv in image_vars:
                diff[iv] = diff.get(iv, Fraction(0)) - 1
            ge_fact = {'kind': 'ge', 'poly': encode_poly(diff)}
            out = self._leaf(ext_ctx, ext_domains, ge_fact,
                             min(4.0, max(0.5, self._remaining() * 0.1)))
            child = self._new_node('derive', ge_fact, ext_ctx, ext_domains,
                                   status=out['status'],
                                   certificate=out.get('certificate'),
                                   derived=out.get('derived', []))
            node['children'].append(child['id'])
            if out['status'] != 'proved':
                node['aux']['reason'] = '大小关系未导出'
                continue
            ext_ctx.append(ge_fact)
            aux = {'poly': eq_fact['poly'], 'vars': subset, 'image_vars': image_vars}
            # 链接等式（同一素数）是附加约束缩放保持的证据，须传入核验器；
            # verify_tree 的 descent_close 复核亦经子节点目标收集同样前提。
            premises = [min_fact, eq_fact, image_fact, ge_fact] + link_facts
            _constraints_ok = True
            for _cf in min_fact.get('constraints') or []:
                _match = next((f for f in context
                               if _key(f) == _key(_normalize_fact(_cf))), None)
                if _match is None:
                    _constraints_ok = False
                    break
                premises.append(_match)
            if not _constraints_ok:
                node['aux']['reason'] = '最小解附加约束不在上下文中，拒绝递降闭合'
                continue
            derived = ntcheck.derive('contradiction_minimal_smaller', premises,
                                     aux, ext_domains)
            if derived == {'kind': 'false'}:
                node['status'] = 'proved'
                node['aux']['reason'] = '更小解构造并经良序原理闭合'
                return node
            node['aux']['reason'] = '闭合规则未通过核验器复核'
        return None

    # ---------- 主递归 ----------
    def _solve_node(self, context, domains, goal, depth, parent_id):
        node = self._new_node('goal', goal, context, domains, status='unknown')
        if parent_id is not None:
            self.nodes[parent_id]['children'].append(node['id'])
        if len(self.nodes) >= self.max_nodes:
            node['status'] = 'unknown'
            node['reason'] = '节点预算耗尽'
            return node
        budget = min(6.0, max(0.8, self._remaining() * 0.15))
        out = self._leaf(context, domains, goal, budget)
        node['status'] = out['status']
        node['certificate'] = out.get('certificate')
        node['derived'] = out.get('derived', [])
        node['stats'] = out.get('stats', {})
        if out.get('error'):
            node['error'] = out['error']
        if out['status'] == 'proved':
            node['kind'] = 'leaf'
            return node
        if self._remaining() <= 0.3 or depth >= self.max_split_depth:
            node['reason'] = ('达到最大分类深度' if depth >= self.max_split_depth
                              else '时间预算耗尽')
            return node
        # 递降尝试（仅根层、最小上下文且目标为 false 时，避免每分支重复尝试）
        if depth == 0 and goal['kind'] == 'false' and any(
                f['kind'] == 'minimal_solution' for f in context):
            descent_node = self._try_descent(context, domains,
                                             out.get('derived', []), node)
            if descent_node is not None and descent_node['status'] == 'proved':
                node['status'] = 'proved'
                node['kind'] = 'descent_root'
                return node
        # 自主分类
        derived_hints = out.get('derived', [])
        candidates = self._candidate_splits(context, domains, derived_hints)
        if not candidates:
            node['reason'] = '无可用分类候选'
            return node
        # 探测/正式预算分离：探测总开销上限 probe_share × 总预算；
        # 探测额度用尽时按静态评分选择分类（fallback），不再消耗时间探测，
        # 正式叶子搜索始终保有剩余预算。
        probe_allowance = self.probe_share * self.total_budget - self.probe_spent_s
        best = None
        best_key = None
        probe_results = {}
        if probe_allowance > 0.4 and self._remaining() > 0.5:
            probe_total = min(12.0, max(1.0, self._remaining() * 0.25),
                              probe_allowance)
            for cand in candidates[:4]:
                if self._remaining() <= 0.5:
                    break
                allow_left = self.probe_share * self.total_budget - self.probe_spent_s
                if allow_left <= 0.3:
                    break
                closed, results, progress = self._probe_split(
                    cand, context, domains, goal,
                    min(probe_total / 4.0, allow_left))
                probe_results[_canon(cand['aux']) + cand['kind']] = results
                key = (closed + progress, closed, -len(cand['branches']),
                       cand['score'])
                if best_key is None or key > best_key:
                    best_key = key
                    best = cand
        if best is None:
            best = candidates[0]
            best_key = (0, 0, -len(best['branches']), best['score'])
            node['split_probe'] = 'static-fallback（探测额度用尽）'
        node['kind'] = 'split'
        node['status'] = 'partial'
        node['split'] = {'kind': best['kind'], 'aux': best['aux'],
                         'probe_closed': best_key[1], 'probe_score': best_key[0]}
        perm = self._symmetry_perm(context, goal, domains)
        branch_nodes = []
        for bi, branch_fact in enumerate(best['branches']):
            if len(self.nodes) >= self.max_nodes or self._remaining() <= 0.3:
                bnode = self._new_node('branch', goal,
                                       list(context) + [branch_fact], domains,
                                       status='timeout' if self._remaining() <= 0.3 else 'unknown',
                                       assumption=branch_fact,
                                       reason='未展开（预算/节点上限）')
                node['children'].append(bnode['id'])
                branch_nodes.append(bnode)
                continue
            # 对称性约化：与已解分支互为变量置换像且父目标/上下文不变
            reused = None
            if perm is not None and bi > 0:
                for b0 in branch_nodes:
                    first_fact = b0.get('assumption')
                    if first_fact is not None and \
                            _key(self._apply_perm_fact(first_fact, perm)) == _key(branch_fact):
                        reused = b0
                        break
            if reused is not None:
                bnode = self._new_node('symmetry_reuse', goal,
                                       list(context) + [branch_fact], domains,
                                       status=reused['status'],
                                       assumption=branch_fact,
                                       aux={'perm': perm, 'reuse_of': reused['id']})
                node['children'].append(bnode['id'])
                branch_nodes.append(bnode)
                continue
            bnode = self._new_node('branch', goal,
                                   list(context) + [branch_fact], domains,
                                   assumption=branch_fact)
            node['children'].append(bnode['id'])
            sub = self._solve_node(list(context) + [branch_fact], domains,
                                   goal, depth + 1, bnode['id'])
            bnode['status'] = sub['status']
            bnode['reason'] = sub.get('reason')
            branch_nodes.append(bnode)
        if all(b['status'] == 'proved' for b in branch_nodes):
            node['status'] = 'proved'
        return node

    def solve(self):
        root_ctx = list(self.givens)
        minimal_wrap = None
        ctx = root_ctx
        if self.target['kind'] == 'false':
            wrapped = self._minimal_root(root_ctx)
            if wrapped is not None:
                minimal_wrap, ctx = wrapped
        goal_node = self._solve_node(ctx, self.base_domains, self.target, 0,
                                     minimal_wrap['id'] if minimal_wrap else None)
        # _solve_node 已把 goal_node 挂到 minimal 节点；若无 minimal 则为根
        if minimal_wrap is not None:
            # minimal 节点的直接孩子应为本原约化 + goal_node
            if goal_node['id'] not in minimal_wrap['children']:
                minimal_wrap['children'].append(goal_node['id'])
            minimal_wrap['status'] = goal_node['status'] \
                if goal_node['status'] == 'proved' else 'partial' \
                if goal_node['status'] in ('unknown', 'timeout', 'error') else goal_node['status']
            if goal_node['status'] == 'proved':
                minimal_wrap['status'] = 'proved'
            root = minimal_wrap
        else:
            root = goal_node
        tree = {'kind': 'root', 'givens': self.givens, 'target': self.target,
                'domains': self.base_domains, 'root': root['id'],
                'nodes': self.nodes,
                'search_stats': self.stats(),
                'status': root['status']}
        ok, fully, errors = verify_tree(tree)
        tree['verified_structure'] = ok
        tree['fully_proved'] = bool(ok and fully)
        tree['verify_errors'] = errors
        tree['status'] = 'proved' if tree['fully_proved'] else root['status'] \
            if root['status'] == 'proved' else 'partial'
        if root['status'] == 'error' and not tree['fully_proved']:
            tree['status'] = 'partial'
        return tree


def _expected_branches(split_kind, aux, context, domains):
    """返回 (期望分支假设列表, 错误信息)；覆盖由构造保证，验证器复核集合。"""
    if split_kind == 'divides_split':
        p, expr = aux['prime'], aux['expr']
        return [
            {'kind': 'divides', 'divisor': encode_poly({'': Fraction(p)}), 'expr': expr},
            {'kind': 'not_divides', 'divisor': encode_poly({'': Fraction(p)}), 'expr': expr},
        ], None
    if split_kind == 'valuation_mod_split':
        p, expr, k = aux['prime'], aux['expr'], int(aux['modulus'])
        if k < 1:
            return None, 'valuation_mod 分类模数必须为正'
        # 非零前提：上下文已有或正系数域可导出
        nz_fact = {'kind': 'nonzero', 'poly': expr}
        if _key(nz_fact) not in {_key(f) for f in context}:
            poly = decode_poly(expr)
            if not _is_posint_coeff_nonzero(poly, domains):
                derived = ntcheck.derive('nonzero_of_posint_coeff', [],
                                         {'poly': expr}, domains)
                if derived is None:
                    return None, 'valuation_mod 分类缺少非零前提'
        return [{'kind': 'valuation_mod', 'prime': p, 'expr': expr,
                 'modulus': k, 'residue': r} for r in range(k)], None
    if split_kind == 'gcd_split':
        bound = int(aux['bound'])
        if not any(f['kind'] == 'gcd_dvd' and f['a'] == aux['a'] and f['b'] == aux['b']
                   and decode_poly(f['bound']) == {'': Fraction(bound)}
                   for f in context):
            return None, 'gcd 分类缺少 gcd 界前提'
        divisors = [d for d in range(1, bound + 1) if bound % d == 0]
        return [{'kind': 'gcd_eq', 'a': aux['a'], 'b': aux['b'],
                 'value': encode_poly({'': Fraction(d)})} for d in divisors], None
    if split_kind == 'residue_split':
        expr, m = aux['expr'], int(aux['modulus'])
        if m < 1:
            return None, 'residue 分类模数必须为正'
        return [{'kind': 'congruent', 'expr': expr, 'modulus': m, 'residue': r}
                for r in range(m)], None
    if split_kind == 'sign_split':
        expr = decode_poly(aux['expr'])
        # 覆盖条件：expr 须整值（整系数+整数类域变量），此时
        # expr>=1 / expr=0 / expr<=-1 穷尽全部整数取值；实数域或
        # 分数系数时 0<expr<1 落空，分类不合法（数学依据同上）
        if not _is_integer_valued(expr, domains):
            return None, 'sign_split 表达式非整值，分支不覆盖全部取值'
        from .statement import add as _add
        ge1 = _add(expr, {'': Fraction(-1)})
        ge2 = _add({t: -c for t, c in expr.items()}, {'': Fraction(-1)})
        return [
            {'kind': 'ge', 'poly': encode_poly(ge1)},
            {'kind': 'eq', 'poly': aux['expr']},
            {'kind': 'ge', 'poly': encode_poly(ge2)},
        ], None
    return None, f'未知分类种类 {split_kind}'


def verify_tree(tree):
    """独立复核证明树（第十一阶段补充第 2 项重构）。

    原则：禁止仅凭 status 接受证明。根节点必须与原始命题
    （givens/target/domains）逐字绑定；每个节点的上下文必须是
    父上下文的前缀扩展，局部假设只能由分支包装节点引入；
    父子目标（goal）必须一致（本原约化/递降内部节点除外并有
    各自的绑定规则）；非递降子树的变量域必须与父节点一致；
    所有声称 proved 的叶子必须有经 ntcheck 重放的证书，
    introduce_vars/symmetry_reuse 必须有可核对的构造依据。
    返回 (结构合法, 全部闭合, 错误列表)：结构合法指绑定与依据
    无矛盾（部分树可结构合法但未闭合）；任一节点声称 proved
    而依据缺失/不符即记错误，fully_proved 必为 False。"""
    errors = []
    try:
        nodes_list = tree['nodes']
        givens = [_normalize_fact(f) for f in tree['givens']]
        target_key = _key(_normalize_fact(tree['target']))
        domains0 = dict(tree['domains'])
    except Exception as exc:
        return False, False, [f'证明树字段不完整: {exc}']
    nodes = {}
    for node in nodes_list:
        if node.get('id') in nodes:
            errors.append(f"节点 id 重复: {node.get('id')}")
        nodes[node.get('id')] = node
    root = nodes.get(tree.get('root'))
    if root is None:
        return False, False, errors + ['根节点缺失']

    def context_of(node):
        return [_normalize_fact(f) for f in node.get('context', [])]

    def keys_of(facts):
        return [_key(f) for f in facts]

    def check_leaf(node):
        cert = node.get('certificate')
        if cert is None:
            return False
        try:
            idx = ntcheck.verify(
                cert, expected_domains=dict(node.get('domains', {})))
        except Exception as exc:
            errors.append(f"节点 {node['id']} 叶子证书核验失败: {exc}")
            return False
        if keys_of(cert['givens']) != keys_of(context_of(node)):
            errors.append(f"节点 {node['id']} 叶子 givens 与作用域不一致")
            return False
        facts = list(cert['givens']) + [s['fact'] for s in cert['steps']]
        if _key(facts[idx]) != _key(node['goal']):
            errors.append(f"节点 {node['id']} 叶子目标与节点目标不一致")
            return False
        return True

    def gate(node, basis_ok, basis_desc):
        """status=proved 必须有依据；返回是否闭合。"""
        if node.get('status') == 'proved' and not basis_ok:
            errors.append(f"节点 {node['id']} 声称 proved 但{basis_desc}")
        return bool(basis_ok and node.get('status') == 'proved')

    visiting = set()

    def walk_children(node, parent_ctx, parent_goal_key, parent_domains,
                      in_descent=False, child_allowed=None):
        results = []
        for cid in node.get('children', []):
            child = nodes.get(cid)
            if child is None:
                errors.append(f"节点 {node['id']} 子节点 {cid} 缺失")
                results.append(False)
                continue
            allowed = (child_allowed or {}).get(cid, frozenset())
            results.append(walk(child, parent_ctx, parent_goal_key,
                                parent_domains, in_descent=in_descent,
                                allowed_extra_keys=allowed))
        return results

    def walk(node, parent_ctx, parent_goal_key, parent_domains,
             in_descent=False, allowed_extra_keys=frozenset()):
        nid = node.get('id')
        kind = node.get('kind')
        if nid in visiting:
            errors.append(f"节点 {nid} 存在循环引用")
            return False
        visiting.add(nid)
        try:
            return _walk_inner(node, parent_ctx, parent_goal_key,
                               parent_domains, in_descent, allowed_extra_keys)
        finally:
            visiting.discard(nid)

    def _walk_inner(node, parent_ctx, parent_goal_key, parent_domains,
                    in_descent=False, allowed_extra_keys=frozenset()):
        nid = node.get('id')
        kind = node.get('kind')
        ctx = context_of(node)
        if not ctx:
            ctx = list(parent_ctx)
        domains = dict(node.get('domains', {}))
        # 上下文前缀绑定：本节点上下文 = 父上下文 + 本地新增假设
        if keys_of(ctx)[:len(parent_ctx)] != keys_of(parent_ctx):
            errors.append(f"节点 {nid} 上下文不是父上下文的扩展")
            return False
        extra = ctx[len(parent_ctx):]
        # 上下文新增事实只能由分支包装/最小假设/递降链接等机制引入，
        # 不得在普通父子边上凭空加入（尤其不得把目标本身加入 givens 自证）
        if {_key(f) for f in extra} - set(allowed_extra_keys):
            errors.append(f"节点 {nid} 上下文新增事实未经合法引入机制")
            return False
        goal_key = _key(_normalize_fact(node.get('goal', {})))
        # 父子目标绑定（本原约化、derive、introduce 与递降内部除外）
        if kind not in ('primitive_reduction', 'derive', 'introduce_vars') \
                and not in_descent and goal_key != parent_goal_key:
            errors.append(f"节点 {nid} 目标与父节点目标不一致")
            return False
        # 变量域绑定（递降子树用期望扩展域，见 descent_close）
        if not in_descent and kind != 'descent_close' \
                and domains != parent_domains and parent_domains is not None:
            errors.append(f"节点 {nid} 变量域与父节点不一致")
            return False
        if kind == 'leaf':
            ok = check_leaf(node)
            if node.get('certificate') is None and node.get('status') == 'proved':
                errors.append(f"节点 {nid} 声称 proved 但无证书")
                return False
            return gate(node, ok, '证书不可重放')
        if kind == 'derive':
            ok = check_leaf(node)
            if node.get('certificate') is None and node.get('status') == 'proved':
                errors.append(f"节点 {nid} 声称 proved 但无证书")
                return False
            return gate(node, ok, '证书不可重放')
        if kind == 'introduce_vars':
            aux = node.get('aux', {})
            vars_ = list(aux.get('vars', []))
            image_vars = list(aux.get('image_vars', []))
            ctx_vars = {v for f in parent_ctx for v in _fact_vars(f)}
            basis = (len(vars_) == len(image_vars) and len(image_vars) >= 1
                     and all(domains.get(iv) == 'posint' for iv in image_vars)
                     and not (set(image_vars) & ctx_vars)
                     and goal_key == _key({'kind': 'ge',
                                           'poly': encode_poly(mono(image_vars[0]))})
                     if image_vars else False)
            if not basis:
                errors.append(f"节点 {nid} 引入变量构造依据不成立")
                return False
            return gate(node, True, '依据不成立')
        if kind == 'primitive_reduction':
            results = []
            for cid in node.get('children', []):
                child = nodes.get(cid)
                if child is None:
                    errors.append(f"节点 {nid} 子节点 {cid} 缺失")
                    results.append(False)
                    continue
                if child.get('kind') != 'derive':
                    errors.append(f"节点 {cid} 不是本原约化派生节点")
                    results.append(False)
                    continue
                results.append(walk(child, ctx, goal_key, domains))
            basis = bool(results) and all(results)
            return gate(node, basis, '无全部闭合的派生叶子')
        if kind == 'minimal_counterexample':
            aux = node.get('aux', {})
            # 最小声明绑定：aux 多项式须为父上下文中的主方程，其变量
            # 恰为方程变量且全为正整数（良序最小元只对正整数成立，
            # 正实数域无最小元），度量为变量和
            try:
                aux_poly = decode_poly(aux.get('poly') or {})
            except Exception:
                aux_poly = None
            eq_matches = []
            if aux_poly:
                for f in parent_ctx:
                    if f.get('kind') != 'eq':
                        continue
                    try:
                        if decode_poly(f.get('poly') or {}) == aux_poly:
                            eq_matches.append(f)
                    except Exception:
                        continue
            if not eq_matches:
                errors.append(f"节点 {nid} 最小解方程与上下文不一致")
                return False
            eq_key = _key(eq_matches[0])
            aux_vars = list(aux.get('vars') or [])
            poly_vars = {ch for t in aux_poly for ch in t}
            if set(aux_vars) != poly_vars \
                    or len(aux_vars) != len(set(aux_vars)) \
                    or not all(domains.get(v) == 'posint' for v in aux_vars) \
                    or aux.get('measure', 'sum') != 'sum':
                errors.append(f"节点 {nid} 最小解变量/度量/域绑定不一致")
                return False
            # 最小性约束绑定：子上下文中的 minimal_solution 声明须与
            # "主方程之外的全部父上下文事实"一致（缺省 constraints=[]
            # 为旧格式的全局最小语义，与仅有主方程时一致）
            expected_constraints = []
            skipped_eq = False
            for fact in parent_ctx:
                if not skipped_eq and _key(fact) == eq_key:
                    skipped_eq = True
                    continue
                expected_constraints.append(_key(fact))

            def _min_binding(child):
                """返回 (合法, min 事实键)：子上下文在最小节点上下文
                之后须恰以同一 minimal_solution（多项式=主方程、约束=
                预期集合）开头，新增引理只能在其后"""
                child_ctx = context_of(child)
                if keys_of(child_ctx)[:len(ctx)] != keys_of(ctx):
                    return False, None
                extras = child_ctx[len(ctx):]
                min_facts = [f for f in extras
                             if f.get('kind') == 'minimal_solution']
                if len(min_facts) != 1 or not extras \
                        or _key(extras[0]) != _key(min_facts[0]):
                    return False, None
                try:
                    if decode_poly(min_facts[0].get('poly') or {}) != aux_poly:
                        return False, None
                except Exception:
                    return False, None
                constraints = min_facts[0].get('constraints') or []
                if not isinstance(constraints, (list, tuple)) \
                        or any(not isinstance(c, dict) for c in constraints):
                    return False, None
                actual = sorted(_key(_normalize_fact(c)) for c in constraints)
                if sorted(expected_constraints) != actual:
                    return False, None
                return True, _key(min_facts[0])

            main_results = []
            proved_lemmas = set()
            child_ids = list(node.get('children', []))
            for cid in child_ids:
                if cid not in nodes:
                    errors.append(f"节点 {nid} 子节点 {cid} 缺失")
                    main_results.append(False)
            # 先行复核本原约化：其派生引理只有在该子树真正闭合时
            # 才可进入主分支上下文（未证引理不得污染主分支）
            for cid in child_ids:
                child = nodes.get(cid)
                if child is None or child.get('kind') != 'primitive_reduction':
                    continue
                ok_min, min_key = _min_binding(child)
                if not ok_min:
                    errors.append(
                        f"节点 {cid} 最小解假设与父上下文约束不一致")
                    continue
                prim_closed = walk(child, ctx, goal_key, domains,
                                   allowed_extra_keys=frozenset({min_key}))
                if prim_closed:
                    for _dcid in child.get('children', []):
                        _dchild = nodes.get(_dcid)
                        if _dchild is not None \
                                and _dchild.get('kind') == 'derive':
                            proved_lemmas.add(_key(_normalize_fact(
                                _dchild.get('goal', {}))))
            for cid in child_ids:
                child = nodes.get(cid)
                if child is None or child.get('kind') == 'primitive_reduction':
                    continue
                ok_min, min_key = _min_binding(child)
                if not ok_min:
                    errors.append(
                        f"节点 {cid} 最小解假设与父上下文约束不一致")
                    main_results.append(False)
                    continue
                result = walk(child, ctx, goal_key, domains,
                              allowed_extra_keys=frozenset(
                                  {min_key} | proved_lemmas))
                main_results.append(result)
            basis = bool(main_results) and all(main_results)
            return gate(node, basis, '最小反例子树未全部闭合（不得 discharge）')
        if kind == 'descent_close':
            aux = node.get('aux', {})
            # 像变量新鲜性：须为未在父域中出现的单个字符变量（不得把
            # 父作用域已有变量覆写为 posint），且与原变量不交、无重复
            if not isinstance(aux.get('image_vars'), list) \
                    or not isinstance(aux.get('vars'), list) \
                    or any(not isinstance(v, str) or len(v) != 1
                           for v in aux.get('image_vars') + aux.get('vars')) \
                    or len(set(aux['image_vars'])) != len(aux['image_vars']) \
                    or set(aux['image_vars']) & set(aux['vars']) \
                    or set(aux['image_vars']) & set(parent_domains or {}):
                errors.append(f"节点 {nid} 像变量不新鲜或与原变量/父域重名")
                return False
            image_vars = list(aux.get('image_vars', []))
            expected_domains = dict(parent_domains)
            for iv in image_vars:
                expected_domains[iv] = 'posint'
            if domains != expected_domains:
                errors.append(f"节点 {nid} 递降域不是父域加像变量正整数域")
                return False
            premises = list(ctx)
            derive_results = []
            intro_results = []
            # 顺序依赖：derive 子节点只能假设排在它之前的 derive 目标
            # （生成器 ext_ctx 逐条追加已导出链接）；假设自身/后续节点
            # 即循环引用，allowed_extra_keys 不包含之而被拒绝。
            # 缺失子节点、孙节点冒充前提一律记错，不静默跳过。
            preceding_keys = []
            # 像变量绑定跟踪：同一像变量只能被一个 derive 子节点作为
            # 新见证引入（_INTRODUCING_RULES 给出 ∃iv∈ℤ）；此后任何
            # 子节点都必须在自身 domains 中显式声明该变量（进入
            # ntcheck 外层域），禁止在另一子节点以同名再次引入出
            # 互不相关的局部见证（shadowing）。introduce_vars 只是
            # 递降作用域声明，不算绑定。
            bound_image_vars = set()
            _introducing = ('extract_root', 'quotient_substitute',
                            'substitute_mod', 'extract_alloc_root')

            def _note_bound(child):
                goal = child.get('goal', {})
                bound_image_vars.update(
                    _fact_vars(goal) & set(image_vars))
                cert = child.get('certificate') or {}
                for step in cert.get('steps') or []:
                    if isinstance(step, dict) \
                            and step.get('rule') in _introducing:
                        new_var = (step.get('aux') or {}).get('new_var')
                        if new_var in image_vars:
                            bound_image_vars.add(new_var)

            for cid in node.get('children', []):
                if cid not in nodes:
                    errors.append(f"节点 {nid} 子节点 {cid} 缺失")
                    derive_results.append(False)
                    continue
                child = nodes[cid]
                # 子节点域绑定：原变量域须与递降域一致；未绑定的像
                # 变量可省略（由该子节点首次引入）或弱化为 int；已绑
                # 定像变量必须显式出现，不得再次作为新见证被引入
                _cdom = dict(child.get('domains', {}))
                _missing_bound = {v for v in bound_image_vars if v not in _cdom}
                _dom_ok = set(_cdom) <= set(domains) and all(
                    _cdom.get(v) in (None, d, 'int') if v in image_vars
                    else _cdom.get(v) == d for v, d in domains.items())
                if not _dom_ok or _missing_bound:
                    errors.append(f"节点 {cid} 递降子节点变量域与递降域不一致")
                    if _missing_bound:
                        errors.append(
                            f"节点 {cid} 未显式绑定先前引入的像变量 "
                            f"{sorted(_missing_bound)}（禁止同名重复引入）")
                    derive_results.append(False)
                    if child.get('kind') == 'derive':
                        preceding_keys.append(
                            _key(_normalize_fact(child.get('goal', {}))))
                        premises.append(_normalize_fact(child.get('goal', {})))
                        _note_bound(child)
                    continue
                if child.get('kind') == 'derive':
                    result = walk(child, ctx, goal_key, domains,
                                  in_descent=True,
                                  allowed_extra_keys=frozenset(preceding_keys))
                    derive_results.append(result)
                    child_goal = _normalize_fact(child.get('goal', {}))
                    premises.append(child_goal)
                    preceding_keys.append(_key(child_goal))
                    _note_bound(child)
                elif child.get('kind') == 'introduce_vars':
                    _iaux = child.get('aux', {})
                    if list(_iaux.get('vars', [])) != list(aux.get('vars', [])) \
                            or list(_iaux.get('image_vars', [])) != image_vars:
                        errors.append(f"节点 {cid} 引入变量与递降像变量不一致")
                        intro_results.append(False)
                        continue
                    intro_results.append(
                        walk(child, ctx, goal_key, domains, in_descent=True))
                else:
                    errors.append(f"节点 {cid} 不是递降子节点")
                    derive_results.append(False)
            intro_ok = bool(intro_results) and all(intro_results)
            # 像变量正整数性：局部引入只给出 ∃iv∈ℤ，不能升格为
            # posint。进入良序闭合前，每个像变量须有前提证据：
            # 链接等式 v=k*iv（v 为父域正整数变量、整数 k>=1，
            # 故 iv=v/k 为正整数），或显式 ge(iv-1) 类事实
            def _image_positive(iv):
                for _f in premises:
                    if _f.get('kind') not in ('eq', 'ge'):
                        continue
                    try:
                        _p = decode_poly(_f.get('poly') or {})
                    except Exception:
                        continue
                    if _f['kind'] == 'eq' and len(_p) == 2 and iv in _p:
                        _other = next(t for t in _p if t != iv)
                        if len(_other) == 1 \
                                and (parent_domains or {}).get(_other) == 'posint' \
                                and _p[_other] > 0 and _p[iv] < 0:
                            _k = -_p[iv] / _p[_other]
                            if _k >= 1 and _k.denominator == 1:
                                return True
                    elif _f['kind'] == 'ge' and set(_p) <= {iv, ''} \
                            and _p.get(iv, Fraction(0)) > 0 \
                            and _p.get('', Fraction(0)) <= -_p[iv]:
                        return True
                return False

            _unproved_pos = [iv for iv in image_vars
                             if not _image_positive(iv)]
            if _unproved_pos:
                errors.append(
                    f"节点 {nid} 像变量 {_unproved_pos} 缺少正整数性依据"
                    f"（链接 v=k*iv 或 ge(iv-1)）")
            derive_ok = False
            try:
                derived = ntcheck.derive('contradiction_minimal_smaller',
                                         premises, aux, domains)
                derive_ok = derived == {'kind': 'false'}
            except Exception as exc:
                errors.append(f"节点 {nid} 递降复核异常: {exc}")
            if not derive_ok:
                errors.append(f"节点 {nid} 递降闭合未通过核验器")
            basis = derive_ok and not _unproved_pos and intro_ok \
                and bool(derive_results) and all(derive_results)
            return gate(node, basis, '递降闭合依据不完整')
        if kind in ('split', 'descent_root'):
            split = node.get('split') or {}
            coverage_ok = True
            if kind == 'split':
                expected, err = _expected_branches(
                    split.get('kind'), split.get('aux', {}), ctx, domains)
                if err:
                    errors.append(f"节点 {nid} 分类覆盖错误: {err}")
                    return False
                branch_facts = []
                for cid in node.get('children', []):
                    child = nodes.get(cid)
                    if child is None:
                        errors.append(f"节点 {nid} 分支 {cid} 缺失")
                        coverage_ok = False
                        continue
                    if child.get('kind') in ('branch', 'symmetry_reuse'):
                        branch_facts.append(
                            _normalize_fact(child.get('assumption', {})))
                        # symmetry_reuse 的置换双射/域/目标/上下文不变性
                        # 由其自身走访复核（见下方 symmetry_reuse 分支）
                    else:
                        extra_child = [f for f in context_of(child)
                                       if _key(f) not in set(keys_of(ctx))]
                        branch_facts.extend(extra_child[:1])
                if sorted(keys_of(branch_facts)) != sorted(keys_of(expected)):
                    errors.append(f"节点 {nid} 分类分支与期望覆盖不一致")
                    return False
            child_allowed = {}
            for _cid in node.get('children', []):
                _child = nodes.get(_cid)
                if _child is not None and _child.get('kind') in (
                        'branch', 'symmetry_reuse') and _child.get('assumption') is not None:
                    child_allowed[_cid] = {
                        _key(_normalize_fact(_child['assumption']))}
            results = walk_children(node, ctx, goal_key, domains,
                                    child_allowed=child_allowed)
            basis = coverage_ok and bool(results) and all(results)
            if kind == 'descent_root':
                basis = basis and any(
                    nodes[c].get('kind') == 'descent_close'
                    for c in node.get('children', []) if c in nodes)
            return gate(node, basis, '子分支未全部闭合')
        if kind == 'goal':
            if node.get('certificate') is not None:
                ok = check_leaf(node)
                return gate(node, ok, '证书不可重放')
            if node.get('children'):
                results = walk_children(node, ctx, goal_key, domains,
                                        in_descent=in_descent)
                return gate(node, bool(results) and all(results),
                            '子证明未全部闭合')
            if node.get('status') == 'proved':
                errors.append(f"节点 {nid} 声称 proved 但无证书且无子证明")
            return False
        if kind == 'branch':
            assumption = node.get('assumption')
            if assumption is not None:
                if len(extra) != 1 or _key(extra[0]) != \
                        _key(_normalize_fact(assumption)):
                    errors.append(f"节点 {nid} 分支假设与上下文新增事实不一致")
                    return False
            if not node.get('children'):
                if node.get('status') == 'proved':
                    errors.append(f"节点 {nid} 分支无子证明却声称 proved")
                return False
            results = walk_children(node, ctx, goal_key, domains,
                                    in_descent=in_descent)
            return gate(node, bool(results) and all(results),
                        '分支子证明未全部闭合')
        if kind == 'symmetry_reuse':
            aux = node.get('aux', {})
            perm = aux.get('perm') or {}
            reused = nodes.get(aux.get('reuse_of'))
            if reused is None or not perm:
                errors.append(f"节点 {nid} 对称复用缺少被复用节点或置换")
                return False
            if reused.get('kind') not in ('branch', 'symmetry_reuse'):
                errors.append(f"节点 {nid} 对称复用目标不是已解分支")
                return False
            # 双射与不变性：perm 须为变量域上的双射、保持各变量域种类、
            # 父上下文集合与目标事实（重命名证明的前提/目标不变才可复用）
            if not _perm_invariant(perm, domains, parent_ctx,
                                   _normalize_fact(node.get('goal', {}))):
                errors.append(
                    f"节点 {nid} 对称置换非双射或不保持域/目标/父上下文")
                return False
            if _key(_rename_fact(reused.get('assumption', {}), perm)) != \
                    _key(_normalize_fact(node.get('assumption', {}))):
                errors.append(f"节点 {nid} 对称置换不映射分支假设")
                return False
            reused_closed = walk(
                reused, parent_ctx, parent_goal_key, parent_domains,
                in_descent=in_descent,
                allowed_extra_keys={
                    _key(_normalize_fact(reused.get('assumption', {})))}
                if reused.get('assumption') is not None else frozenset())
            return gate(node, reused_closed, '被复用分支未闭合')
        if kind == 'root':
            results = walk_children(node, ctx, goal_key, domains,
                                    in_descent=in_descent)
            return gate(node, bool(results) and all(results),
                        '子证明未全部闭合')
        errors.append(f"节点 {nid} 未知种类 {kind}")
        return False

    # 根绑定：上下文 = 原始 givens，目标 = 原始 target，域 = 原始 domains
    root_ctx = context_of(root)
    if keys_of(root_ctx) != keys_of(givens):
        errors.append('根节点上下文与原始命题 givens 不一致')
    if _key(_normalize_fact(root.get('goal', {}))) != target_key:
        errors.append('根节点目标与原始命题 target 不一致')
    if dict(root.get('domains', {})) != domains0:
        errors.append('根节点变量域与原始命题 domains 不一致')
    fully = walk(root, givens, target_key, domains0)
    structure_ok = not errors
    if root.get('status') == 'proved' and not fully:
        if '根节点' not in ' '.join(errors):
            errors.append('根状态为 proved 但子树未全部闭合')
        structure_ok = False
    return structure_ok, bool(fully and structure_ok), errors


def prove_tree(givens, target, domains, time_budget=60.0, max_split_depth=3,
               leaf_mode='C', probe_share=0.25):
    deadline = time.monotonic() + float(time_budget)
    planner = _Planner(givens, target, domains, deadline,
                       max_split_depth=max_split_depth, leaf_mode=leaf_mode,
                       probe_share=probe_share)
    return planner.solve()


def summarize_tree(tree):
    counts = {}
    open_reasons = []
    discovered = []
    for node in tree['nodes']:
        counts[node['status']] = counts.get(node['status'], 0) + 1
        if node['status'] not in ('proved',):
            reason = node.get('reason') or node.get('error') or ''
            open_reasons.append({'id': node['id'], 'kind': node['kind'],
                                 'status': node['status'], 'reason': reason,
                                 'goal': node.get('goal')})
        if node['status'] == 'proved':
            for fact in node.get('derived', []) or []:
                if fact.get('kind') in ('alloc_power', 'valuation_mod', 'valuation_eq',
                                        'gcd_eq', 'gcd_dvd', 'coprime', 'perfect_power'):
                    discovered.append(fact)
    seen = set()
    uniq = []
    for f in discovered:
        k = _key(f)
        if k not in seen:
            seen.add(k)
            uniq.append(f)
    return {'status': tree['status'], 'fully_proved': tree.get('fully_proved', False),
            'search_stats': tree.get('search_stats', {}),
            'node_counts_by_status': counts, 'total_nodes': len(tree['nodes']),
            'open_nodes': open_reasons, 'discovered_key_facts': uniq,
            'verify_errors': tree.get('verify_errors', [])}


def dump_tree(tree, path):
    with open(path, 'w', encoding='utf-8') as fh:
        json.dump(tree, fh, ensure_ascii=False, indent=1, default=str)
