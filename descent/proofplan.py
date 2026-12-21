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
from .ntkernel import _canon, _normalize_fact, _vars_in_fact, prove_fact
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
                ntcheck.verify(result['certificate'])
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
        if not eq_vars or not all(self.base_domains.get(v) in ('posint', 'pos')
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
        # 符号分类（仅整数域表达式）
        int_exprs = [e for e in exprs
                     if any(domains.get(v) == 'int' for t in e for v in set(t))]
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
    def _symmetry_perm(self, context, goal):
        variables = sorted({v for f in list(context) + [goal]
                            for v in _vars_in_fact(f)})
        base_ctx = sorted(_key(f) for f in context)
        base_goal = _key(goal)
        for u, v in combinations(variables, 2):
            def rename(fact):
                out = {}
                for k, val in fact.items():
                    if isinstance(val, dict):
                        out[k] = {''.join(v if ch == u else u if ch == v else ch
                                           for ch in term): c
                                  for term, c in val.items()}
                    elif isinstance(val, list) and val and isinstance(val[0], dict):
                        out[k] = [{''.join(v if ch == u else u if ch == v else ch
                                            for ch in term): c
                                   for term, c in item.items()} for item in val]
                    else:
                        out[k] = val
                return out
            if sorted(_key(rename(f)) for f in context) == base_ctx \
                    and _key(rename(goal)) == base_goal:
                return {u: v, v: u}
        return None

    @staticmethod
    def _apply_perm_fact(fact, perm):
        out = {}
        for k, val in fact.items():
            if isinstance(val, dict):
                out[k] = {''.join(perm.get(ch, ch) for ch in term): c
                          for term, c in val.items()}
            elif isinstance(val, list) and val and isinstance(val[0], dict):
                out[k] = [{''.join(perm.get(ch, ch) for ch in term): c
                           for term, c in item.items()} for item in val]
            else:
                out[k] = val
        return out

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
            premises = [min_fact, eq_fact, image_fact, ge_fact]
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
        perm = self._symmetry_perm(context, goal)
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


def _rename_fact(fact, perm):
    out = {}
    for k, val in fact.items():
        if isinstance(val, dict):
            out[k] = {''.join(perm.get(ch, ch) for ch in term): c
                      for term, c in val.items()}
        elif isinstance(val, list) and val and isinstance(val[0], dict):
            out[k] = [{''.join(perm.get(ch, ch) for ch in term): c
                       for term, c in item.items()} for item in val]
        else:
            out[k] = val
    return out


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
        return [{'kind': 'congruent', 'expr': expr, 'modulus': m, 'residue': r}
                for r in range(m)], None
    if split_kind == 'sign_split':
        expr = decode_poly(aux['expr'])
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
    """复核证明树结构与覆盖；返回 (结构合法, 全部闭合, 错误列表)。
    fully_proved 当且仅当结构合法且根状态为 proved、所有叶子闭合。"""
    errors = []
    nodes = {n['id']: n for n in tree['nodes']}
    givens = tree['givens']
    domains0 = tree['domains']
    root = nodes.get(tree['root'])
    if root is None:
        return False, False, ['根节点缺失']

    def context_of(node):
        return [_normalize_fact(f) for f in node.get('context', [])]

    def check_leaf(node):
        cert = node.get('certificate')
        if cert is None:
            return False
        try:
            idx = ntcheck.verify(cert)
        except Exception as exc:
            errors.append(f"节点 {node['id']} 叶子证书核验失败: {exc}")
            return False
        if [_key(f) for f in cert['givens']] != [_key(f) for f in context_of(node)]:
            errors.append(f"节点 {node['id']} 叶子 givens 与作用域不一致")
            return False
        facts = list(cert['givens']) + [s['fact'] for s in cert['steps']]
        if _key(facts[idx]) != _key(node['goal']):
            errors.append(f"节点 {node['id']} 叶子目标与节点目标不一致")
            return False
        return True

    def walk(node, parent_ctx):
        # 返回该子树是否全部闭合（proved）
        ctx = context_of(node)
        if not ctx:
            ctx = list(parent_ctx)
        kind = node['kind']
        if kind == 'leaf':
            ok = check_leaf(node)
            return ok and node['status'] == 'proved'
        if kind == 'derive':
            ok = check_leaf(node)
            return ok and node['status'] == 'proved'
        if kind == 'introduce_vars':
            return node['status'] == 'proved'
        if kind == 'primitive_reduction':
            child_ok = [walk(nodes[c], ctx) for c in node['children']
                        if c in nodes]
            return node['status'] == 'proved' and all(child_ok) if child_ok else False
        if kind == 'minimal_counterexample':
            # discharge：主子树（非 primitive_reduction 的孩子）全部闭合
            # 且根状态 proved；primitive 子树的叶子仍被复核（错误会记录），
            # 但其成败不决定 discharge（本原约化是可选推进手段）。
            main_results = []
            for c in node['children']:
                if c not in nodes:
                    errors.append(f"节点 {node['id']} 子节点 {c} 缺失")
                    continue
                result = walk(nodes[c], ctx)
                if nodes[c]['kind'] != 'primitive_reduction':
                    main_results.append(result)
            return node['status'] == 'proved' and bool(main_results) and all(main_results)
        if kind == 'descent_close':
            # 收集后代 derive 目标 + 上下文，复核闭合规则
            premises = list(ctx)
            stack = list(node['children'])
            seen = set()
            while stack:
                cid = stack.pop()
                if cid in seen or cid not in nodes:
                    continue
                seen.add(cid)
                child = nodes[cid]
                if child['kind'] == 'derive':
                    if not check_leaf(child):
                        return False
                    premises.append(_normalize_fact(child['goal']))
                stack.extend(child.get('children', []))
            try:
                derived = ntcheck.derive('contradiction_minimal_smaller', premises,
                                         node['aux'], node.get('domains', domains0))
            except Exception as exc:
                errors.append(f"节点 {node['id']} 递降复核异常: {exc}")
                return False
            if derived != {'kind': 'false'}:
                errors.append(f"节点 {node['id']} 递降闭合未通过核验器")
                return False
            return node['status'] == 'proved'
        if kind in ('split', 'descent_root'):
            split = node.get('split') or {}
            expected, err = (None, None)
            if kind == 'split':
                expected, err = _expected_branches(split.get('kind'), split.get('aux', {}),
                                                   ctx, node.get('domains', domains0))
                if err:
                    errors.append(f"节点 {node['id']} 分类覆盖错误: {err}")
                    return False
                # 分支假设集合必须与期望一致
                branch_facts = []
                for c in node['children']:
                    child = nodes.get(c)
                    if child is None:
                        errors.append(f"节点 {node['id']} 分支 {c} 缺失")
                        continue
                    if child['kind'] == 'branch':
                        branch_facts.append(_normalize_fact(child.get('assumption', {})))
                    elif child['kind'] == 'symmetry_reuse':
                        branch_facts.append(_normalize_fact(child.get('assumption', {})))
                        perm = child.get('aux', {}).get('perm', {})
                        if sorted(_key(_rename_fact(f, perm)) for f in ctx) != \
                                sorted(_key(f) for f in ctx):
                            errors.append(f"节点 {child['id']} 对称置换不保持父上下文")
                        if _key(child['goal']) != _key(node['goal']):
                            errors.append(f"节点 {child['id']} 对称目标不一致")
                    else:
                        # goal 子节点直接挂载（无 branch 包装）时以其首个假设差为准
                        extra = [f for f in context_of(child) if _key(f) not in
                                 {_key(x) for x in ctx}]
                        branch_facts.extend(extra[:1])
                if sorted(_key(f) for f in branch_facts) != \
                        sorted(_key(f) for f in expected):
                    errors.append(f"节点 {node['id']} 分类分支与期望覆盖不一致")
                    return False
            child_ok = []
            for c in node['children']:
                if c in nodes:
                    child_ok.append(walk(nodes[c], ctx))
            closed = node['status'] == 'proved' and all(child_ok)
            return closed
        if kind == 'goal':
            # 叶子已由 _solve_node 的 leaf 步骤处理；此处用其后代/状态判定
            if node.get('certificate'):
                ok = check_leaf(node)
                return ok and node['status'] == 'proved'
            if node['children']:
                return all(walk(nodes[c], ctx) for c in node['children'] if c in nodes)
            return node['status'] == 'proved'
        if kind == 'branch':
            if node['children']:
                return all(walk(nodes[c], ctx) for c in node['children'] if c in nodes)
            # 无后代的分支：其状态来自 _solve_node 叶子结果（certificate 在 goal 子节点）
            return node['status'] == 'proved'
        if kind == 'symmetry_reuse':
            return node['status'] == 'proved'
        if kind == 'root':
            return node['status'] == 'proved'
        errors.append(f"节点 {node['id']} 未知种类 {kind}")
        return False

    fully = walk(root, list(givens))
    structure_ok = not errors
    if root['status'] == 'proved' and not fully:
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
