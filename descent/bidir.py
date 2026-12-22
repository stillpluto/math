"""双向 AND/OR 证明搜索（第十阶段）。

每条规则显式给出后向产生式：由目标事实反推出候选前提集合
（AND），多个规则之间是 OR。搜索递归证明子目标，
已证明事实与失败状态按规范签名记忆化；触发不了的规则
通过把缺失前提变成子目标继续，而不是直接跳过。
模式 C 为双向搜索；模式 D 在失败时增加赋值剩余类
分类拆分（每个分支局部推导 false，合起来由 case_false
规则在核验器中复核覆盖完备性）。
"""
import copy
import time
from fractions import Fraction
from itertools import combinations

from . import ntcheck
from . import ntkernel as _ntk
from .ntkernel import (_State, _apply_contradictions, _apply_coprime_and_gcd_eq,
                       _apply_coprime_bridges, _apply_divides_congruent,
                       _apply_divides_congruent_bridges, _apply_extract_alloc,
                       _apply_factorization, _apply_gcd_bounds, _apply_gcd_reduce,
                       _apply_ge_of_ge_eq, _apply_ge_square,
                       _apply_gcd_reduce_prime, _apply_ge_domain,
                       _apply_mod_enum, _apply_nonzero_posint, _apply_perfect_power_of_pow,
                       _apply_perfect_powers, _apply_power_allocate,
                       _apply_quotient_substitute, _apply_substitutions,
                       _apply_valuation_bridges, _apply_valuation_ge_bridges,
                       _apply_valuation_ge_of_dvd, _apply_valuation_mod,
                       _apply_valuation_mod_bridges, _apply_valuations, _canon,
                       _divide, _factor_poly, _normalize_fact, _poly_power_root,
                       _vars_in_fact, _alpha_match)
from .proofcheck import decode_poly, encode_poly
from .proofengine import _coeff_ok, _monomials, _mono_of, _rref_solve, _vars_of
from .statement import add, mono, mul_unchecked, power, scale

_FORWARD = [
    _apply_factorization, _apply_gcd_bounds, _apply_gcd_reduce,
    _apply_gcd_reduce_prime, _apply_ge_domain, _apply_nonzero_posint,
    _apply_mod_enum, _apply_valuation_bridges, _apply_valuation_ge_bridges,
    _apply_valuations, _apply_valuation_mod, _apply_valuation_mod_bridges,
    _apply_valuation_ge_of_dvd, _apply_perfect_powers,
    _apply_power_allocate, _apply_extract_alloc, _apply_coprime_and_gcd_eq,
    _apply_divides_congruent, _apply_substitutions, _apply_quotient_substitute,
    _apply_perfect_power_of_pow, _apply_divides_congruent_bridges,
    _apply_ge_square, _apply_ge_of_ge_eq, _apply_coprime_bridges,
    _apply_contradictions,
]

from .ntkernel import _apply_dvd_of_pow  # noqa: E402
_FORWARD.insert(10, _apply_dvd_of_pow)


def _fact_vars(fact):
    return _vars_in_fact(fact)





def _extract_cert(state, givens, domains, target_index):
    needed = set()
    stack = [target_index]
    while stack:
        idx = stack.pop()
        if idx in needed or idx < len(givens):
            continue
        needed.add(idx)
        stack.extend(state.steps[idx - len(givens)]['premises'])
    remap = {i: i for i in range(len(givens))}
    steps = []
    for idx in sorted(needed):
        step = state.steps[idx - len(givens)]
        remap[idx] = len(givens) + len(steps)
        steps.append({'rule': step['rule'], 'fact': step['fact'],
                      'premises': [remap.get(p, p) for p in step['premises']],
                      'aux': step['aux']})
    # 域只保留证书实际用到的变量（未用声明不得进入子证书，补充第 5 项）
    used_vars = set()
    for fact in list(givens) + [step['fact'] for step in steps]:
        used_vars.update(_vars_in_fact(fact))
    used_domains = {v: domains[v] for v in sorted(used_vars) if v in domains}
    return {'givens': givens, 'domains': used_domains, 'steps': steps,
            'target': remap[target_index]}


class _Solver:
    def __init__(self, givens, domains, deadline, mode='C', forward=True):
        self.givens = [_normalize_fact(g) for g in givens]
        self.deadline = deadline
        self.mode = mode
        self.state = _ntk._State(self.givens, dict(domains), 800)
        # 前向饱和以全部原始变量作相关域；后向 _add 不走此过滤。
        self.state.mode = 'C'
        self.memo = {}
        self.forward_errors = 0
        self.visiting = set()
        self.nodes = 0
        self.open_goals = []
        self.original_vars = set(domains)
        for given in self.givens:
            self.original_vars |= _vars_in_fact(given)
        self.state.target_vars = set(self.original_vars)
        if forward:
            self._forward_saturate()

    def _forward_saturate(self):
        forward_deadline = min(self.deadline,
                                time.monotonic() + 0.65 * max(0.0, self.deadline - time.monotonic()))
        # applicator 内部循环同样受截止时间约束（严格预算）
        self.state.deadline = forward_deadline
        target = self.state.target
        order = _ntk._euclid_applicators(target.get('kind')) + _FORWARD
        key = _ntk._canon(target)
        for _round in range(6):
            self.state._saturate_round = _round
            added = 0
            for applicator in order:
                if key in self.state.keys:
                    return
                if time.monotonic() > forward_deadline or len(self.state.facts) >= 800:
                    return
                try:
                    added += applicator(self.state)
                except Exception:
                    self.forward_errors = getattr(self, 'forward_errors', 0) + 1
                    continue
            if not added:
                break

    def _facts_fingerprint(self):
        n = len(self.state.facts)
        cached = getattr(self, '_fp_cache', None)
        if cached is not None and cached[0] == n:
            return cached[1]
        import hashlib
        h = hashlib.sha256()
        for fact in self.state.facts:
            h.update(_canon(fact).encode('utf-8'))
        fp = h.hexdigest()
        self._fp_cache = (n, fp)
        return fp

    def _find(self, goal, alpha=False):
        for i, fact in enumerate(self.state.facts):
            if fact == goal:
                return i
        if alpha:
            for i, fact in enumerate(self.state.facts):
                if _alpha_match(fact, goal, self.original_vars):
                    return i
        return None

    def _add(self, rule, premise_indices, aux, claimed):
        derived = ntcheck.derive(
            rule, [self.state.facts[i] for i in premise_indices], aux, self.state.domains)
        if derived is None or derived != claimed:
            return None
        existing = self._find(claimed)
        if existing is not None:
            return existing
        self.state.steps.append({'rule': rule, 'fact': claimed,
                                 'premises': list(premise_indices), 'aux': aux})
        self.state.facts.append(claimed)
        self.state.keys.add(_canon(claimed))
        if rule in ('extract_root', 'substitute_mod', 'extract_alloc_root',
                    'quotient_substitute'):
            new_var = aux.get('new_var')
            if new_var:
                self.state.domains[new_var] = aux.get('domain', 'int')
        return len(self.state.facts) - 1

    def _context_facts(self, kind):
        return [(i, f) for i, f in enumerate(self.state.facts) if f['kind'] == kind]

    def _eq_templates(self):
        # 模枚举只用原始变量等式：含新变量的等式会使枚举变量爆炸，
        # 且省略它们只弱化枚举、不影响结论成立。
        return [f for _i, f in self._context_facts('eq')
                if _vars_in_fact(f) <= self.original_vars]

    def _filter_templates(self):
        seen = set()
        out = []
        for kind in ('congruent', 'divides', 'not_divides', 'coprime', 'gcd_eq',
                     'valuation_ge', 'valuation_eq'):
            for _i, fact in self._context_facts(kind):
                if not _vars_in_fact(fact) <= self.original_vars:
                    continue
                marker = _canon(fact)
                if marker not in seen:
                    seen.add(marker)
                    out.append(fact)
        return out

    def solve(self, goal, depth, top=False):
        self.nodes += 1
        if self.nodes > 8000:
            raise _Budget('节点预算用尽')
        if time.monotonic() > self.deadline:
            return None
        goal = _normalize_fact(goal)
        found = self._find(goal, alpha=top)
        if found is not None:
            return found
        key = _canon(goal)
        if key in self.visiting:
            return None
        memo_hit = self.memo.get(key)
        # 失败记忆必须绑定状态内容指纹（仅长度不足以隔离不同事实内容）：
        # 后向候选依赖当前事实集，事实内容变化后同一深度应允许重试；
        # 预算耗尽造成的失败不写入记忆（见下方）。
        if memo_hit is not None and memo_hit[0] >= depth \
                and memo_hit[1] == self._facts_fingerprint():
            return None
        self.visiting.add(key)
        result = None
        try:
            candidate_iter = iter(self._backward_candidates(goal))
        except Exception:
            candidate_iter = iter(())
        for rule, premise_templates, aux in _safe_candidates(candidate_iter, self):
            if time.monotonic() > self.deadline:
                break
            indices = []
            feasible = True
            for template in premise_templates:
                template = _normalize_fact(template)
                pidx = self._find(template)
                if pidx is None and depth > 0:
                    pidx = self.solve(template, depth - 1)
                if pidx is None:
                    feasible = False
                    break
                indices.append(pidx)
            if not feasible:
                continue
            derived = ntcheck.derive(
                rule, [self.state.facts[i] for i in indices], aux, self.state.domains)
            if derived is None:
                continue
            if derived == goal:
                result = self._add(rule, indices, aux, goal)
                if result is not None:
                    break
            elif _alpha_match(derived, goal, self.original_vars):
                result = self._add(rule, indices, aux, derived)
                if result is not None:
                    break
        self.visiting.discard(key)
        if result is None:
            if time.monotonic() <= self.deadline:
                self.memo[key] = (depth, self._facts_fingerprint())
            if len(self.open_goals) < 30 and goal not in self.open_goals:
                self.open_goals.append(goal)
        return result

    def _eq_facts(self):
        return [(i, decode_poly(f['poly'])) for i, f in self.state.find('eq')]

    def _backward_candidates(self, goal):
        kind = goal['kind']
        if kind == 'valuation_ge':
            prime, expr, bound = goal['prime'], goal['expr'], goal['bound']
            expr_poly = decode_poly(expr)
            for k in (2, 3):
                root = _poly_power_root(expr_poly, k)
                if root is not None and bound % k == 0:
                    yield ('valuation_ge_pow',
                           [{'kind': 'valuation_ge', 'prime': prime,
                             'expr': encode_poly(root), 'bound': bound // k}],
                           {'power': k})
            yield ('valuation_ge_of_dvd',
                   [{'kind': 'divides', 'divisor': encode_poly({'': Fraction(prime ** bound)}),
                     'expr': expr}], {'prime': prime, 'bound': bound})
            for b2 in (bound, bound + 1, bound + 2):
                yield ('valuation_ge_of_eq',
                       [{'kind': 'valuation_eq', 'prime': prime, 'expr': expr,
                         'bound': b2}], {'bound': bound})
            for s in (2, 3, 4, 6, 8):
                yield ('valuation_ge_of_dvd',
                       [{'kind': 'divides', 'divisor': encode_poly({'': Fraction(prime ** bound * s)}),
                         'expr': expr}], {'prime': prime, 'bound': bound})
            factors = _factor_poly(expr_poly)
            if factors and len(factors) >= 2 and bound <= 8:
                first, rest = factors[0], _poly_prod(factors[1:])
                for s1 in range(bound + 1):
                    yield ('valuation_ge_product',
                           [{'kind': 'valuation_ge', 'prime': prime,
                             'expr': encode_poly(first), 'bound': s1},
                            {'kind': 'valuation_ge', 'prime': prime,
                              'expr': encode_poly(rest), 'bound': bound - s1}], {})
        elif kind == 'valuation_eq':
            yield from self._bw_valuation_eq(goal)
        elif kind == 'valuation_mod':
            yield from self._bw_valuation_mod(goal)
        elif kind == 'congruent':
            yield from self._bw_congruent(goal)
        elif kind == 'divides':
            yield from self._bw_divides(goal)
        elif kind == 'coprime':
            for bound in (1, 2, 3, 4, 5, 6, 8, 9, 12):
                from .ntcheck import _prime_factors
                premises = [{'kind': 'gcd_dvd', 'a': goal['a'], 'b': goal['b'],
                             'bound': encode_poly({'': Fraction(bound)})}]
                for prime in _prime_factors(bound):
                    premises.append({'kind': 'not_divides',
                                     'divisor': encode_poly({'': Fraction(prime)}),
                                     'expr': goal['a']})
                yield ('coprime_of_gcd_bound', premises, {'primes': _prime_factors(bound)})
            yield ('coprime_of_gcd_eq_one',
                   [{'kind': 'gcd_eq', 'a': goal['a'], 'b': goal['b'],
                     'value': encode_poly({'': Fraction(1)})}], {})
            a_poly = decode_poly(goal['a'])
            b_poly = decode_poly(goal['b'])
            if len(a_poly) == 1 and len(b_poly) == 1:
                (a_term, a_coeff), = a_poly.items()
                (b_term, b_coeff), = b_poly.items()
                if len(a_term) == 1 and len(b_term) == 1 and a_coeff == b_coeff == 1:
                    for _ei, eq_fact in self._context_facts('eq'):
                        eq_poly_c = decode_poly(eq_fact['poly'])
                        degrees = {len(t) for t in eq_poly_c}
                        if len(degrees) != 1:
                            continue
                        exponent = next(iter(degrees))
                        for c_var in sorted(_vars_of(eq_poly_c)):
                            if c_var in (a_term, b_term):
                                continue
                            yield ('coprime_of_minimal_solution',
                                   [eq_fact, {'kind': 'minimal_solution',
                                              'poly': eq_fact['poly']}],
                                   {'a': a_term, 'b': b_term, 'c': c_var,
                                    'exponent': exponent})
        elif kind == 'gcd_dvd':
            yield from self._bw_gcd_dvd(goal)
        elif kind == 'gcd_eq':
            value = decode_poly(goal['value'])
            if set(value) == {''}:
                g = int(value[''])
                for mult in (1, 2, 3, 4, 6):
                    c = g * mult
                    yield ('gcd_eq_of_bound',
                           [{'kind': 'gcd_dvd', 'a': goal['a'], 'b': goal['b'],
                             'bound': encode_poly({'': Fraction(c)})},
                            {'kind': 'divides', 'divisor': encode_poly({'': Fraction(g)}),
                             'expr': goal['a']},
                            {'kind': 'divides', 'divisor': encode_poly({'': Fraction(g)}),
                             'expr': goal['b']}], {'value': g})
        elif kind == 'perfect_power':
            yield from self._bw_perfect_power(goal)
        elif kind == 'alloc_power':
            yield from self._bw_alloc(goal)
        elif kind == 'eq':
            yield from self._bw_eq(goal)
        elif kind == 'eq_factored':
            yield from self._bw_factored(goal)
        elif kind == 'exists_divides':
            eq_templates = self._eq_templates() + self._filter_templates()
            for enum_modulus in (goal['prime'], goal['prime'] ** 2):
                if enum_modulus > 27:
                    continue
                variables = sorted({v for f in eq_templates for v in _vars_in_fact(f)})
                yield ('mod_enum_exists', eq_templates,
                       {'prime': goal['prime'], 'enum_modulus': enum_modulus,
                        'exprs': goal['exprs'], 'variables': variables})
        elif kind == 'not_divides':
            eq_templates = self._eq_templates() + self._filter_templates()
            prime = int(decode_poly(goal['divisor'])['']) \
                if set(decode_poly(goal['divisor'])) == {''} else 0
            for enum_modulus in (prime, prime * prime):
                if enum_modulus > 27 or enum_modulus < 2:
                    continue
                variables = sorted({v for f in eq_templates for v in _vars_in_fact(f)})
                yield ('mod_enum_not_divides', eq_templates,
                       {'prime': prime, 'enum_modulus': enum_modulus,
                        'expr': goal['expr'], 'variables': variables})
            divisor_poly = decode_poly(goal['divisor'])
            if set(divisor_poly) == {''}:
                d_val = int(divisor_poly[''])
                if d_val > 1:
                    if d_val <= 13:
                        for big_mod in (d_val, 2 * d_val, 3 * d_val):
                            for r in range(big_mod):
                                if r % d_val:
                                    yield ('not_divides_of_congruent',
                                           [{'kind': 'congruent', 'expr': goal['expr'],
                                             'modulus': big_mod, 'residue': r}],
                                           {'prime': d_val})
                    expr_poly_n = decode_poly(goal['expr'])
                    for b_poly in _bw_pool(self):
                        if not b_poly or b_poly == expr_poly_n:
                            continue
                        yield ('not_divides_of_coprime_add',
                               [{'kind': 'coprime', 'a': goal['expr'],
                                 'b': encode_poly(b_poly)},
                                {'kind': 'divides',
                                 'divisor': encode_poly({'': Fraction(d_val)}),
                                 'expr': encode_poly(add(expr_poly_n, b_poly))}],
                               {'prime': d_val, 'which': 0})
                        yield ('not_divides_of_coprime_add',
                               [{'kind': 'coprime', 'a': encode_poly(b_poly),
                                 'b': goal['expr']},
                                {'kind': 'divides',
                                 'divisor': encode_poly({'': Fraction(d_val)}),
                                 'expr': encode_poly(add(expr_poly_n, b_poly))}],
                               {'prime': d_val, 'which': 1})
        elif kind == 'not_congruent':
            eq_templates = self._eq_templates() + self._filter_templates()
            for enum_modulus in (goal['modulus'], 2 * goal['modulus'], 3 * goal['modulus']):
                if enum_modulus > 27:
                    continue
                variables = sorted({v for f in eq_templates for v in _vars_in_fact(f)})
                yield ('mod_enum_not_congruent', eq_templates,
                       {'enum_modulus': enum_modulus, 'modulus': goal['modulus'],
                        'residue': goal['residue'], 'expr': goal['expr'],
                        'variables': variables})
        elif kind == 'not_both_divides':
            eq_templates = self._eq_templates() + self._filter_templates()
            for enum_modulus in (goal['prime'], goal['prime'] ** 2):
                if enum_modulus > 27:
                    continue
                variables = sorted({v for f in eq_templates for v in _vars_in_fact(f)})
                yield ('mod_enum_not_both', eq_templates,
                       {'prime': goal['prime'], 'enum_modulus': enum_modulus,
                        'exprs': goal['exprs'], 'variables': variables})
        elif kind == 'exactly_one_divides':
            yield ('exactly_one_of_exists',
                   [{'kind': 'exists_divides', 'prime': goal['prime'],
                     'exprs': goal['exprs']},
                    {'kind': 'not_both_divides', 'prime': goal['prime'],
                     'exprs': goal['exprs']}], {})
        elif kind == 'nonzero':
            yield ('nonzero_of_posint_coeff', [], {'poly': goal['poly']})
            for k in (2, 3):
                root = _poly_power_root(decode_poly(goal['poly']), k)
                if root is not None:
                    yield ('nonzero_of_pow',
                           [{'kind': 'nonzero', 'poly': encode_poly(root)}],
                           {'power': k})
            context_primes = []
            all_val = (self._context_facts('valuation_eq')
                       + self._context_facts('valuation_ge')
                       + self._context_facts('valuation_mod'))
            for _vi, vf in all_val:
                if vf.get('expr') == goal['poly'] and vf['prime'] not in context_primes:
                    context_primes.append(vf['prime'])
            for _vi, vf in all_val:
                if vf['prime'] not in context_primes:
                    context_primes.append(vf['prime'])
            ordered_primes = context_primes + [p for p in (2, 3, 5)
                                               if p not in context_primes]
            seen_templates = set()
            for prime in ordered_primes:
                for bound in (1, 0, 2):
                    if (prime, bound) in seen_templates:
                        continue
                    seen_templates.add((prime, bound))
                    yield ('nonzero_of_valuation_eq',
                           [{'kind': 'valuation_eq', 'prime': prime,
                             'expr': goal['poly'], 'bound': bound}], {})
        elif kind == 'ge':
            yield ('ge_of_domain', [], {'poly': goal['poly']})
            goal_poly = decode_poly(goal['poly'])
            root = _poly_power_root(goal_poly, 2)
            if root is not None:
                yield ('ge_of_square', [], {'root': encode_poly(root)})
            ge_polys = []
            _seen_ge = set()
            for _gi, gf in self._context_facts('ge'):
                gp = decode_poly(gf['poly'])
                marker = _canon(encode_poly(gp))
                if marker not in _seen_ge:
                    _seen_ge.add(marker)
                    ge_polys.append(gp)
            for p_poly in ge_polys:
                for sign, eq_poly in ((1, add(goal_poly, p_poly, -1)),
                                      (-1, add(p_poly, goal_poly, -1))):
                    if not eq_poly:
                        continue
                    yield ('ge_of_ge_eq',
                           [{'kind': 'ge', 'poly': encode_poly(p_poly)},
                            {'kind': 'eq', 'poly': encode_poly(eq_poly)}],
                           {'sign': sign})
        elif kind == 'false':
            yield from self._bw_false(goal)

    def _bw_valuation_eq(self, goal):
        prime, expr, bound = goal['prime'], decode_poly(goal['expr']), goal['bound']
        if set(expr) == {''} and int(expr['']) != 0:
            yield ('valuation_eq_of_constant', [],
                   {'prime': prime, 'value': int(expr[''])})
        if bound <= 8:
            yield ('valuation_eq_of_ge_not_dvd',
                   [{'kind': 'valuation_ge', 'prime': prime, 'expr': goal['expr'],
                     'bound': bound},
                    {'kind': 'not_divides',
                     'divisor': encode_poly({'': Fraction(prime ** (bound + 1))}),
                     'expr': goal['expr']}], {})
        if bound == 0:
            yield ('valuation_eq_zero_of_not_divides',
                   [{'kind': 'not_divides',
                     'divisor': encode_poly({'': Fraction(prime)}), 'expr': goal['expr']},
                    {'kind': 'nonzero', 'poly': goal['expr']}], {})
        # 恒等和式: expr = a + b, 一项赋值下界严格更大, 另一项赋值恰为 bound。
        # 先试已有前提事实支撑的分解，再试其余分解。
        present_ge = {}
        present_eq = set()
        for _vi, vf in self._context_facts('valuation_ge'):
            present_ge.setdefault((vf['prime'], _canon(vf['expr'])), []).append(int(vf['bound']))
        for _vi, vf in self._context_facts('valuation_eq'):
            present_eq.add((vf['prime'], _canon(vf['expr']), int(vf['bound'])))
        sum_pool = _bw_sum_pool(self)
        sum_keys = {tuple(sorted(encode_poly(p).items())) for p in sum_pool}
        identity_candidates = []
        for a_poly in sum_pool:
            b_poly = add(expr, a_poly, -1)
            if not b_poly:
                continue
            if tuple(sorted(encode_poly(b_poly).items())) not in sum_keys:
                continue
            orientations = [
                (encode_poly(a_poly), encode_poly(b_poly)),
                (encode_poly(b_poly), encode_poly(a_poly)),
            ]
            for ge_expr, eq_expr in orientations:
                score = 0
                if any(bd >= bound + 1
                       for bd in present_ge.get((prime, _canon(ge_expr)), [])):
                    score += 1
                if (prime, _canon(eq_expr), bound) in present_eq:
                    score += 1
                identity_candidates.append((score, ge_expr, eq_expr))
        for score, ge_expr, eq_expr in identity_candidates:
            if score < 1:
                continue
            yield ('valuation_eq_of_ge_and_eq_sum',
                   [{'kind': 'valuation_ge', 'prime': prime,
                     'expr': ge_expr, 'bound': bound + 1},
                    {'kind': 'valuation_eq', 'prime': prime,
                     'expr': eq_expr, 'bound': bound}],
                   {'expr': goal['expr']})
        neg_expr = {t: -c for t, c in expr.items()}
        yield ('valuation_neg',
               [{'kind': 'valuation_eq', 'prime': prime,
                 'expr': encode_poly(neg_expr), 'bound': bound}], {})
        for score, ge_expr, eq_expr in identity_candidates:
            if score >= 1:
                continue
            yield ('valuation_eq_of_ge_and_eq_sum',
                   [{'kind': 'valuation_ge', 'prime': prime,
                     'expr': ge_expr, 'bound': bound + 1},
                    {'kind': 'valuation_eq', 'prime': prime,
                     'expr': eq_expr, 'bound': bound}],
                   {'expr': goal['expr']})
        for k in (2, 3):
            root = _ntk._poly_power_root(expr, k) if hasattr(_ntk, '_poly_power_root') else None
            if root is not None and bound % k == 0:
                yield ('valuation_pow',
                       [{'kind': 'valuation_eq', 'prime': prime,
                         'expr': encode_poly(root), 'bound': bound // k}], {'power': k})
        factors = _ntk._factor_poly(expr)
        if factors and len(factors) >= 2:
            first, rest = factors[0], _poly_prod(factors[1:])
            for s1 in range(bound + 1):
                yield ('valuation_product',
                       [{'kind': 'valuation_eq', 'prime': prime,
                         'expr': encode_poly(first), 'bound': s1},
                        {'kind': 'valuation_eq', 'prime': prime,
                         'expr': encode_poly(rest), 'bound': bound - s1}], {})
        for _i, eq_fact in self._context_facts('eq'):
            eq_poly = decode_poly(eq_fact['poly'])
            for a_poly in _collect_context_polys(self):
                b_poly = add(add(expr, eq_poly, -1), a_poly, -1)
                for t in (bound + 1, bound + 2):
                    yield ('valuation_sum_eq',
                           [{'kind': 'valuation_eq', 'prime': prime,
                             'expr': encode_poly(a_poly), 'bound': bound},
                            {'kind': 'valuation_eq', 'prime': prime,
                             'expr': encode_poly(b_poly), 'bound': t},
                             eq_fact], {})
    def _bw_valuation_mod(self, goal):
        prime = goal['prime']
        modulus = int(goal['modulus'])
        residue = int(goal['residue'])
        # valuation_mod_of_factored_power：目标因子出现在已分解的完全幂等式中
        for _i, factored in self._context_facts('eq_factored'):
            if goal['expr'] not in factored['factors']:
                continue
            index = factored['factors'].index(goal['expr'])
            others = [f for j, f in enumerate(factored['factors']) if j != index]
            if len(others) > 2 or modulus ** max(1, len(others)) > 81:
                continue
            k_candidates = []
            for _pi, pf in self._context_facts('perfect_power'):
                if pf['expr'] == factored['expr']:
                    k_candidates.append(int(pf['power']))
            for k in (2, 3):
                if k not in k_candidates:
                    k_candidates.append(k)
            for k in k_candidates:
                if k % modulus:
                    continue
                assignments = [()]
                for _other in others:
                    assignments = [a + (r,) for a in assignments for r in range(modulus)]
                for assignment in assignments:
                    if (-sum(assignment)) % modulus != residue % modulus:
                        continue
                    premises = [factored,
                                {'kind': 'perfect_power', 'expr': factored['expr'],
                                 'power': k},
                                {'kind': 'nonzero', 'poly': goal['expr']}]
                    for other, r in zip(others, assignment):
                        premises.append({'kind': 'nonzero', 'poly': other})
                        premises.append({'kind': 'valuation_mod', 'prime': prime,
                                         'expr': other, 'modulus': modulus, 'residue': r})
                    yield ('valuation_mod_of_factored_power', premises,
                           {'prime': prime, 'factor_index': index, 'modulus': modulus})

        for b in (residue, residue + modulus, residue + 2 * modulus):
            yield ('valuation_mod_of_eq',
                   [{'kind': 'valuation_eq', 'prime': prime,
                     'expr': goal['expr'], 'bound': b}], {'modulus': modulus})
        expr_poly = decode_poly(goal['expr'])
        # valuation_mod_of_product：目标式 = a*q 的因子分解
        if modulus <= 6:
            pool = _bw_pool(self)
            pool_keys = {tuple(sorted(encode_poly(p).items())) for p in pool}
            variables = sorted(_vars_of(expr_poly))
            if len(variables) <= 4:
                for a_poly in pool:
                    if not a_poly or a_poly == expr_poly:
                        continue
                    if len(a_poly) > 4 or max((len(t) for t in a_poly), default=0) > 4:
                        continue
                    q_poly = _safe_divide(expr_poly, a_poly, variables)
                    if q_poly is None or not q_poly:
                        continue
                    if tuple(sorted(encode_poly(q_poly).items())) not in pool_keys \
                            and len(q_poly) > 4:
                        continue
                    for r1 in range(modulus):
                        yield ('valuation_mod_of_product',
                               [{'kind': 'valuation_mod', 'prime': prime,
                                 'expr': encode_poly(a_poly), 'modulus': modulus,
                                 'residue': r1},
                                {'kind': 'valuation_mod', 'prime': prime,
                                 'expr': encode_poly(q_poly), 'modulus': modulus,
                                 'residue': (residue - r1) % modulus},
                                {'kind': 'nonzero', 'poly': encode_poly(a_poly)},
                                {'kind': 'nonzero', 'poly': encode_poly(q_poly)}], {})
    def _bw_congruent(self, goal):
        modulus, residue, expr = goal['modulus'], goal['residue'], decode_poly(goal['expr'])
        eq_templates = self._eq_templates()
        enum_templates = eq_templates + self._filter_templates()
        variables = sorted({v for f in enum_templates for v in _vars_in_fact(f)})
        for enum_modulus in (modulus, 2 * modulus, 3 * modulus):
            if enum_modulus <= 27:
                yield ('mod_enum_congruent', enum_templates,
                       {'enum_modulus': enum_modulus, 'modulus': modulus,
                        'residue': residue, 'expr': goal['expr'], 'variables': variables})
        if modulus <= 12:
            pool = _bw_pool(self)
            variables_all = sorted(_vars_of(expr))
            if len(variables_all) <= 4:
                for a_poly in pool:
                    if not a_poly or a_poly == expr:
                        continue
                    if len(a_poly) > 4 or max((len(t) for t in a_poly), default=0) > 4:
                        continue
                    q_poly = _safe_divide(expr, a_poly, variables_all)
                    if q_poly is None or not q_poly:
                        continue
                    for r1 in range(modulus):
                        for r2 in range(modulus):
                            if (r1 * r2) % modulus == residue % modulus:
                                yield ('congruent_mul',
                                       [{'kind': 'congruent', 'expr': encode_poly(a_poly),
                                         'modulus': modulus, 'residue': r1},
                                        {'kind': 'congruent', 'expr': encode_poly(q_poly),
                                         'modulus': modulus, 'residue': r2}], {})
            for mid in pool:
                other = add(mid, expr, -1)
                if not other:
                    continue
                for r1 in range(modulus):
                    yield ('congruent_sub',
                           [{'kind': 'congruent', 'expr': encode_poly(mid),
                             'modulus': modulus, 'residue': r1},
                            {'kind': 'congruent', 'expr': encode_poly(other),
                             'modulus': modulus,
                             'residue': (r1 - residue) % modulus}], {})

        for multiple in (2, 3, 4):
            big_mod = modulus * multiple
            if big_mod > 64:
                continue
            for big_residue in range(residue, big_mod, modulus):
                yield ('congruent_reduce',
                       [{'kind': 'congruent', 'expr': goal['expr'],
                         'modulus': big_mod, 'residue': big_residue}],
                       {'modulus': modulus})
        for a_poly in _collect_context_polys(self):
            b_poly = add(expr, a_poly, -1)
            if not b_poly:
                continue
            for r1 in range(modulus):
                yield ('congruent_add',
                       [{'kind': 'congruent', 'expr': encode_poly(a_poly),
                         'modulus': modulus, 'residue': r1},
                        {'kind': 'congruent', 'expr': encode_poly(b_poly),
                         'modulus': modulus, 'residue': (residue - r1) % modulus}], {})
    def _bw_divides(self, goal):
        divisor, expr = decode_poly(goal['divisor']), decode_poly(goal['expr'])
        all_vars = sorted(set(_vars_of(divisor)) | set(_vars_of(expr)))
        if len(all_vars) <= 4:
            quotient = _safe_divide(expr, divisor, all_vars)
            if quotient is not None:
                yield ('divides_of_multiple', [],
                       {'divisor': goal['divisor'], 'expr': goal['expr'],
                        'factor': encode_poly(quotient)})
        const = divisor.get('', None) if set(divisor) <= {''} else None
        if const is not None:
            modulus = int(const)
            yield ('divides_of_congruent',
                   [{'kind': 'congruent', 'expr': goal['expr'], 'modulus': modulus,
                     'residue': 0}], {})
            yield ('divides_weaken',
                   [{'kind': 'divides', 'expr': goal['expr'],
                     'divisor': encode_poly({'': Fraction(modulus * 2)})}],
                   {'divisor': goal['divisor']})
        for mid in _collect_context_polys(self):
            yield ('divides_trans',
                   [{'kind': 'divides', 'divisor': goal['divisor'],
                     'expr': encode_poly(mid)},
                    {'kind': 'divides', 'divisor': encode_poly(mid),
                     'expr': goal['expr']}], {})
            other = add(expr, mid, -1)
            if other:
                yield ('divides_add',
                       [{'kind': 'divides', 'divisor': goal['divisor'],
                         'expr': encode_poly(mid)},
                        {'kind': 'divides', 'divisor': goal['divisor'],
                         'expr': encode_poly(other)}], {})
        if len(all_vars) <= 4:
            pool = _bw_pool(self)
            for a_poly in pool:
                if not a_poly:
                    continue
                if len(a_poly) > 4 or max((len(t) for t in a_poly), default=0) > 4:
                    continue
                q_poly = _safe_divide(expr, a_poly, all_vars)
                if q_poly is not None and q_poly:
                    yield ('divides_mul',
                           [{'kind': 'divides', 'divisor': goal['divisor'],
                             'expr': encode_poly(a_poly)}],
                           {'factor': encode_poly(q_poly)})
            for mid in pool:
                other = add(mid, expr, -1)
                if other:
                    yield ('divides_sub',
                           [{'kind': 'divides', 'divisor': goal['divisor'],
                             'expr': encode_poly(mid)},
                            {'kind': 'divides', 'divisor': goal['divisor'],
                             'expr': encode_poly(other)}], {})
                total = add(expr, mid)
                yield ('divides_sub',
                       [{'kind': 'divides', 'divisor': goal['divisor'],
                         'expr': encode_poly(total)},
                        {'kind': 'divides', 'divisor': goal['divisor'],
                         'expr': encode_poly(mid)}], {})
        for k in (2, 3):
            d_root = _ntk._poly_power_root(divisor, k) if hasattr(_ntk, '_poly_power_root') else None
            e_root = _ntk._poly_power_root(expr, k) if hasattr(_ntk, '_poly_power_root') else None
            if d_root is not None and e_root is not None:
                yield ('dvd_of_pow_dvd',
                       [{'kind': 'divides', 'divisor': encode_poly(divisor),
                         'expr': encode_poly(expr)}],
                       {'power': k, 'divisor': encode_poly(d_root),
                        'expr': encode_poly(e_root)})

    def _bw_gcd_dvd(self, goal):
        a_poly, b_poly = decode_poly(goal['a']), decode_poly(goal['b'])
        bound = decode_poly(goal['bound'])
        bezout = _find_bezout(a_poly, b_poly, bound)
        if bezout is not None:
            u_poly, v_poly = bezout
            yield ('gcd_bound', [], {'a': goal['a'], 'b': goal['b'],
                                     'bound': goal['bound'],
                                     'u': encode_poly(u_poly), 'v': encode_poly(v_poly)})
        if set(bound) == {''}:
            const = int(bound[''])
            for u_poly in _collect_context_polys(self):
                v_poly = add(a_poly, u_poly, -1)
                if not v_poly:
                    continue
                big_bound = mul_unchecked(mul_unchecked(u_poly, v_poly), {'': Fraction(const)})
                yield ('gcd_reduce_coprime',
                       [{'kind': 'gcd_dvd', 'a': goal['a'], 'b': goal['b'],
                         'bound': encode_poly(big_bound)},
                        {'kind': 'coprime', 'a': encode_poly(u_poly),
                         'b': encode_poly(v_poly)}],
                       {'const': const, 'u': encode_poly(u_poly),
                        'v': encode_poly(v_poly), 'a': goal['a'], 'b': goal['b']})

            if const == 1:
                yield ('gcd_dvd_of_coprime',
                       [{'kind': 'coprime', 'a': goal['a'], 'b': goal['b']}], {})
            for prime in (2, 3, 5, 7, 11, 13):
                if const % prime == 0:
                    continue
                for s in (1, 2, 3):
                    big = const * prime ** s
                    if big > 432:
                        continue
                    yield ('gcd_dvd_reduce_prime',
                           [{'kind': 'gcd_dvd', 'a': goal['a'], 'b': goal['b'],
                             'bound': encode_poly({'': Fraction(big)})},
                            {'kind': 'not_divides',
                             'divisor': encode_poly({'': Fraction(prime)}),
                             'expr': goal['a']}],
                           {'prime': prime})

    def _bw_perfect_power(self, goal):
        root = _poly_power_root(decode_poly(goal['expr']), int(goal['power']))
        if root is not None:
            yield ('perfect_power_of_pow', [],
                   {'expr': goal['expr'], 'power': int(goal['power']),
                    'root': encode_poly(root)})
        for _i, factored in self._context_facts('eq_factored'):
            if goal['expr'] not in factored['factors']:
                continue
            index = factored['factors'].index(goal['expr'])
            premises = [factored,
                        {'kind': 'perfect_power', 'expr': factored['expr'],
                         'power': goal['power']}]
            for j, other in enumerate(factored['factors']):
                if j != index:
                    premises.append({'kind': 'coprime', 'a': factored['factors'][index],
                                     'b': other})
            yield ('perfect_power_extract', premises, {'factor_index': index})

    def _bw_alloc(self, goal):
        for _i, factored in self._context_facts('eq_factored'):
            if goal['expr'] not in factored['factors']:
                continue
            index = factored['factors'].index(goal['expr'])
            k = goal['power']
            premises = [factored,
                        {'kind': 'perfect_power', 'expr': factored['expr'], 'power': k}]
            context_bounds = {}
            for _gi, gf in self._context_facts('gcd_dvd'):
                context_bounds[tuple(sorted([_canon(gf['a']), _canon(gf['b'])]))] = gf
            missing = []
            for a in range(len(factored['factors'])):
                for b in range(a + 1, len(factored['factors'])):
                    key = tuple(sorted([_canon(factored['factors'][a]), _canon(factored['factors'][b])]))
                    if key in context_bounds:
                        premises.append(context_bounds[key])
                    else:
                        missing.append((a, b))
            bound_choices = [1, 2, 3, 4, 6, 8, 9, 12] if missing else [None]
            const_value = int(decode_poly(goal['constant'])[''])
            others = [f for j, f in enumerate(factored['factors']) if j != index]
            for choice in bound_choices:
                extra = []
                for a, b in missing:
                    extra.append({'kind': 'gcd_dvd', 'a': factored['factors'][a],
                                  'b': factored['factors'][b],
                                  'bound': encode_poly({'': Fraction(choice)})})
                from .ntcheck import _prime_factors, _vp_int
                bad_primes = set(_prime_factors(const_value))
                if choice:
                    bad_primes.update(_prime_factors(choice))
                for gf in context_bounds.values():
                    bound_poly = decode_poly(gf['bound'])
                    if set(bound_poly) == {''}:
                        bad_primes.update(_prime_factors(int(bound_poly[''])))
                variants = [[]]
                if bad_primes:
                    pinned = [{'kind': 'valuation_mod', 'prime': p,
                               'expr': goal['expr'], 'modulus': k,
                               'residue': _vp_int(const_value, p) % k}
                              for p in sorted(bad_primes)]
                    variants.append(pinned)
                    if others and len(others) <= 3:
                        combos = [[]]
                        for prime in sorted(bad_primes):
                            per_prime = []
                            assignments = [()]
                            for _o in others:
                                assignments = [a + (r,) for a in assignments
                                               for r in range(k)]
                            for assignment in assignments:
                                if (-sum(assignment)) % k != _vp_int(const_value, prime) % k:
                                    continue
                                per_prime.append(
                                    [{'kind': 'valuation_mod', 'prime': prime,
                                      'expr': other, 'modulus': k, 'residue': r}
                                     for other, r in zip(others, assignment)])
                            combos = [c + variant for c in combos for variant in per_prime]
                            if len(combos) > 48:
                                break
                        if len(combos) <= 48:
                            variants.extend(combos)
                for variant in variants:
                    yield ('power_allocate', premises + extra + variant,
                           {'factor_index': index, 'constant': const_value})

    def _bw_eq(self, goal):
        poly = decode_poly(goal['poly'])
        if not poly:
            yield ('eq_linear_combination', [], {'coeffs': []})
            return
        eq_facts = self._context_facts('eq')
        if eq_facts:
            monomials_all = sorted(set(poly) | set().union(*[set(decode_poly(f['poly']))
                                                             for _i, f in eq_facts]))
            rows = [[decode_poly(f['poly']).get(m, Fraction(0)) for _i, f in eq_facts]
                    for m in monomials_all]
            rhs = [poly.get(m, Fraction(0)) for m in monomials_all]
            solved = _rref_solve(rows, rhs, len(eq_facts))
            if solved is not None:
                coeffs = solved[0]
                yield ('eq_linear_combination', [f for _i, f in eq_facts],
                       {'coeffs': [str(c) for c in coeffs]})
            for _i, fact in eq_facts:
                base = decode_poly(fact['poly'])
                for exp in _monomials(sorted(_vars_of(poly)), 2):
                    factor_mono = _mono_of(exp, sorted(_vars_of(poly)))
                    factor = mono(factor_mono) if factor_mono else {'': Fraction(1)}
                    if mul_unchecked(base, factor) == poly:
                        yield ('eq_multiply', [fact],
                               {'factor': encode_poly(factor)})
        fresh = [v for v in _vars_of(poly) if v not in self.original_vars]
        for var in fresh:
            for k in (2, 3, 4):
                term = var * k
                if term in poly and poly[term] < 0:
                    rest = {t: c for t, c in poly.items() if t != term}
                    const = -poly[term]
                    yield ('extract_alloc_root',
                           [{'kind': 'alloc_power', 'expr': encode_poly(rest),
                             'power': k, 'constant': encode_poly({'': const})}],
                           {'new_var': var})
                    if const == 1:
                        yield ('extract_root',
                               [{'kind': 'perfect_power', 'expr': encode_poly(rest),
                                 'power': k}], {'new_var': var})
        for var in _vars_of(poly):
            if var in self.original_vars and len(poly) >= 2:
                others = {t: c for t, c in poly.items() if t != var}
                fresh_vars = [v for v in _vars_of(others) if v not in self.original_vars]
                if len(fresh_vars) == 1 and poly.get(var) == 1:
                    t = fresh_vars[0]
                    coeff_t = others.get(t)
                    residue = -others.get('', Fraction(0))
                    if coeff_t is not None and coeff_t < 0 and residue.denominator == 1:
                        yield ('substitute_mod',
                               [{'kind': 'congruent', 'expr': encode_poly({var: Fraction(1)}),
                                 'modulus': int(-coeff_t), 'residue': int(residue)}],
                               {'new_var': t})

    def _bw_factored(self, goal):
        expr = decode_poly(goal['expr'])
        factors = _ntk._factor_poly(expr)
        if factors:
            sorted_factors = sorted(factors, key=lambda f: str(sorted(encode_poly(f).items())))
            yield ('factor_eq', [], {'factors': [encode_poly(f) for f in sorted_factors],
                                     'expr': goal['expr']})
        product = _poly_prod([decode_poly(f) for f in goal['factors']])
        from .statement import add as _add
        diff = _add(product, expr, -1)
        for _i, fact in self._context_facts('eq'):
            if decode_poly(fact['poly']) == diff:
                yield ('factor_eq', [fact],
                       {'factors': goal['factors'], 'expr': goal['expr']})

    def _bw_false(self, goal):
        cong = self._context_facts('congruent')
        for (i, fi), (j, fj) in combinations(cong, 2):
            if fi['expr'] == fj['expr'] and fi['modulus'] == fj['modulus'] \
                    and fi['residue'] != fj['residue']:
                yield ('contradiction_congruent', [fi, fj], {})
        for i, fi in self._context_facts('divides'):
            for j, fj in self._context_facts('not_divides'):
                if fi['divisor'] == fj['divisor'] and fi['expr'] == fj['expr']:
                    yield ('contradiction_divides', [fi, fj], {})
        for i, fn in self._context_facts('nonzero'):
            for j, fe in self._context_facts('eq'):
                if fn['poly'] == fe['poly']:
                    yield ('contradiction_nonzero_eq', [fn, fe], {})
        vmods = self._context_facts('valuation_mod')
        for (i, fi), (j, fj) in combinations(vmods, 2):
            if fi['prime'] == fj['prime'] and fi['expr'] == fj['expr'] \
                    and fi['modulus'] == fj['modulus'] \
                    and fi['residue'] % fi['modulus'] != fj['residue'] % fj['modulus']:
                yield ('contradiction_valuation_mod', [fi, fj], {})
        enum_templates = self._eq_templates() + self._filter_templates()
        enum_vars = sorted({v for f in enum_templates for v in _vars_in_fact(f)})
        if enum_templates and len(enum_vars) <= 4:
            for enum_modulus in (2, 3, 4, 5, 7, 8, 9, 16, 25, 27):
                if enum_modulus ** len(enum_vars) <= 300000:
                    yield ('contradiction_mod_enum_empty', enum_templates,
                           {'enum_modulus': enum_modulus, 'variables': enum_vars})
        vars_ = sorted(self.original_vars)
        for a_var, b_var in combinations(vars_, 2):
            for prime in (2, 3, 5, 7):
                yield ('contradiction_coprime_dvd',
                       [{'kind': 'coprime', 'a': encode_poly(mono(a_var)),
                         'b': encode_poly(mono(b_var))},
                        {'kind': 'divides', 'divisor': encode_poly({'': Fraction(prime)}),
                         'expr': encode_poly(mono(a_var))},
                        {'kind': 'divides', 'divisor': encode_poly({'': Fraction(prime)}),
                         'expr': encode_poly(mono(b_var))}], {})

    def _try_nonzero_direct(self, expr_str):
        poly = decode_poly(expr_str)
        derived = ntcheck.derive('nonzero_of_posint_coeff', [], {'poly': expr_str},
                                 self.state.domains)
        if derived is not None:
            return self._add('nonzero_of_posint_coeff', [], {'poly': expr_str}, derived)
        for i, fact in self._context_facts('valuation_eq'):
            if fact['expr'] == expr_str:
                return self._add('nonzero_of_valuation_eq', [i], {},
                                 {'kind': 'nonzero', 'poly': expr_str})
        return None

    def try_case_split(self):
        attempts = getattr(self, 'case_attempts', [])
        self.case_attempts = attempts
        exprs = []
        seen = set()
        for _i, factored in self._context_facts('eq_factored'):
            for factor in factored['factors']:
                if set(factor) == {''}:
                    continue
                key = str(sorted(factor.items()))
                if key not in seen:
                    seen.add(key)
                    exprs.append(factor)
        exprs.sort(key=lambda e: (max((len(t) for t in e), default=0), len(e)))
        primes = {2, 3}
        for _i, gf in self._context_facts('gcd_dvd'):
            bound = decode_poly(gf['bound'])
            from math import gcd as _gcd
            content = 0
            for coeff in bound.values():
                if coeff.denominator == 1:
                    content = _gcd(content, abs(int(coeff)))
            if content > 1:
                from .ntcheck import _prime_factors
                primes.update(_prime_factors(content))
            if set(bound) == {''}:
                from .ntcheck import _prime_factors
                primes.update(_prime_factors(int(bound[''])))
        powers = {f['power'] for _i, f in self._context_facts('perfect_power')}
        for expr_str in exprs[:6]:
            nz = self._try_nonzero_direct(expr_str)
            if nz is None:
                continue
            for prime in sorted(primes)[:3]:
                for k in sorted(powers or {2, 3})[:2]:
                    branches = {}
                    feasible = True
                    for residue in range(k):
                        vm_fact = {'kind': 'valuation_mod', 'prime': prime,
                                   'expr': expr_str, 'modulus': k, 'residue': residue}
                        branch = _branch_solver(self, vm_fact)
                        try:
                            bidx = branch.solve({'kind': 'false'}, depth=5)
                        except _Budget:
                            bidx = None
                        if bidx is None:
                            attempts.append({'expr': expr_str, 'prime': prime,
                                             'modulus': k, 'failed_residue': residue})
                            feasible = False
                            break
                        branches[str(residue)] = _extract_cert(
                            branch.state, self.givens + [vm_fact], branch.state.domains, bidx)
                    if not feasible:
                        continue
                    step = {'rule': 'case_false', 'fact': {'kind': 'false'},
                            'premises': [nz],
                            'aux': {'prime': prime, 'expr': expr_str, 'modulus': k,
                                    'branches': branches}}
                    self.state.steps.append(step)
                    self.state.facts.append({'kind': 'false'})
                    self.state.keys.add(_canon({'kind': 'false'}))
                    return len(self.state.facts) - 1
        return None



def _collect_context_polys(solver):
    seen = set()
    out = []
    for fact in solver.state.facts:
        for key in ('poly', 'expr', 'a', 'b', 'bound', 'divisor'):
            value = fact.get(key)
            if isinstance(value, dict):
                marker = tuple(sorted(value.items()))
                if marker not in seen:
                    seen.add(marker)
                    out.append(decode_poly(value))
        if fact['kind'] == 'eq_factored':
            for factor in fact['factors']:
                marker = tuple(sorted(factor.items()))
                if marker not in seen:
                    seen.add(marker)
                    out.append(decode_poly(factor))
    return out


def _bw_pool(solver):
    """后向分解用的上下文多项式池：事实中出现的式子 + 小式两两乘积。
    状态事实只增不改，按事实数缓存（事实增长后自动失效）。"""
    cache_key = len(solver.state.facts)
    cached = getattr(solver, '_bw_pool_cache', None)
    if cached is not None and cached[0] == cache_key:
        return list(cached[1])
    base = _collect_context_polys(solver)
    seen = {tuple(sorted(encode_poly(p).items())) for p in base}
    pool = list(base)
    small = [p for p in base if len(p) <= 3
             and max((len(t) for t in p), default=0) <= 3]
    added_products = 0
    for p, q in combinations(small, 2):
        if added_products >= 48:
            break
        prod = mul_unchecked(p, q)
        marker = tuple(sorted(encode_poly(prod).items()))
        if marker in seen:
            continue
        if max((len(t) for t in prod), default=0) > 6 or len(prod) > 6:
            continue
        seen.add(marker)
        pool.append(prod)
        added_products += 1
    solver._bw_pool_cache = (cache_key, list(pool))
    return pool


def _bw_sum_pool(solver):
    """和式分解池：在 _bw_pool 基础上加小整数倍式。"""
    cache_key = len(solver.state.facts)
    cached = getattr(solver, '_bw_sum_pool_cache', None)
    if cached is not None and cached[0] == cache_key:
        return list(cached[1])
    pool = _bw_pool(solver)
    seen = {tuple(sorted(encode_poly(p).items())) for p in pool}
    out = list(pool)
    for p in pool:
        if len(out) >= 240:
            break
        if len(p) > 3 or max((len(t) for t in p), default=0) > 4:
            continue
        for scale in (-3, -2, -1, 2, 3):
            scaled = {t: c * scale for t, c in p.items()}
            marker = tuple(sorted(encode_poly(scaled).items()))
            if marker not in seen:
                seen.add(marker)
                out.append(scaled)
    solver._bw_sum_pool_cache = (cache_key, list(out))
    return out


def _safe_candidates(candidate_iter, solver=None):
    """后向候选生成出错时视为无候选（搜索不完备），不让异常穿透到入口；
    节点预算异常必须原样向上抛。错误种类记入 solver 统计（区分程序异常
    与搜索失败），不静默吞没。"""
    while True:
        try:
            item = next(candidate_iter)
        except StopIteration:
            return
        except _Budget:
            raise
        except Exception as exc:
            if solver is not None:
                kinds = getattr(solver, '_candidate_error_kinds', None)
                if kinds is None:
                    kinds = {}
                    solver._candidate_error_kinds = kinds
                key = type(exc).__name__
                kinds[key] = kinds.get(key, 0) + 1
            return
        yield item


def _safe_divide(poly, factor, variables):
    if not poly or not factor:
        return None
    try:
        return _divide(poly, factor, variables)
    except Exception:
        return None


def _poly_prod(polys):
    out = {'': Fraction(1)}
    for p in polys:
        out = mul_unchecked(out, p)
    return out


def _find_bezout(a_poly, b_poly, bound):
    variables = sorted(set(_vars_of(a_poly)) | set(_vars_of(b_poly)))
    monos = _monomials(variables, 2)
    mono_names = [_mono_of(e, variables) for e in monos]
    product_monos = set(bound)
    for base in (a_poly, b_poly):
        for term in base:
            for mono_str in mono_names:
                product_monos.add(''.join(sorted(term + mono_str)))
    rows, rhs = [], []
    for target in sorted(product_monos):
        row = []
        for base in (a_poly, b_poly):
            for mono_str in mono_names:
                total = Fraction(0)
                for term, coeff in base.items():
                    if ''.join(sorted(term + mono_str)) == target:
                        total += coeff
                row.append(total)
        rows.append(row)
        rhs.append(bound.get(target, Fraction(0)))
    solved = _rref_solve(rows, rhs, 2 * len(mono_names))
    if solved is None:
        return None
    coeffs = solved[0]
    u = {m: c for m, c in zip(mono_names, coeffs[:len(mono_names)]) if c}
    v = {m: c for m, c in zip(mono_names, coeffs[len(mono_names):]) if c}
    if add(mul_unchecked(u, a_poly), mul_unchecked(v, b_poly)) == bound:
        return u, v
    return None


def _branch_solver(parent, vm_fact):
    branch_givens = parent.givens + [vm_fact]
    obj = object.__new__(_Solver)
    obj.givens = branch_givens
    obj.deadline = min(parent.deadline, time.monotonic() + 8.0)
    obj.mode = 'C'
    obj.memo = {}
    obj.forward_errors = 0
    obj.visiting = set()
    obj.nodes = 0
    obj.open_goals = []
    obj.original_vars = set(parent.original_vars)
    import copy as _copy
    state = _ntk._State(branch_givens, dict(parent.state.domains), 400)
    state.mode = 'A'
    # 主派生事实平移进分支（索引整体后移一位）
    offset = 1
    state.facts = list(branch_givens) + _copy.deepcopy(parent.state.facts[len(parent.givens):])
    state.steps = []
    for step in parent.state.steps:
        new_step = _copy.deepcopy(step)
        new_step['premises'] = [p if p < len(parent.givens) else p + offset
                                for p in step['premises']]
        state.steps.append(new_step)
    state.keys = {_canon(f) for f in state.facts}
    state.domains = dict(parent.state.domains)
    obj.state = state
    return obj


class _Budget(Exception):
    pass


def prove_bidir(target, givens, domains, time_budget=25.0, mode='C'):
    started = time.monotonic()
    deadline = started + time_budget
    solver = _Solver(givens, domains, deadline, mode, forward=False)
    target = _normalize_fact(target)
    solver.state.target = target
    solver._forward_saturate()
    try:
        idx = solver.solve(target, depth=8, top=True)
    except _Budget:
        idx = None
    # 后向成功推出的中间事实回灌前向饱和，再重试（事实传递闭环）；
    # 事实数未增长则停止，避免空转。UNKNOWN 不在此缓存。
    retries = 0
    while idx is None and retries < 2 and time.monotonic() < deadline - 0.2:
        before = len(solver.state.facts)
        solver.memo = {}
        solver._forward_saturate()
        if len(solver.state.facts) <= before:
            break
        retries += 1
        try:
            idx = solver.solve(target, depth=8, top=True)
        except _Budget:
            break
    if idx is None and mode == 'D' and time.monotonic() < deadline - 0.2:
        try:
            idx = solver.try_case_split()
        except _Budget:
            idx = None
    _cand_err = getattr(solver, '_candidate_error_kinds', {})
    _elapsed = time.monotonic() - started
    stats = {'nodes': solver.nodes, 'facts': len(solver.state.facts),
             'timed_out': bool(_elapsed > time_budget),
             'budget_s': round(float(time_budget), 3),
             'overrun_s': round(max(0.0, _elapsed - float(time_budget)), 3),
             'open_goals': solver.open_goals[:10],
             'candidate_errors': sum(_cand_err.values()),
             'candidate_error_kinds': _cand_err,
             'forward_errors': getattr(solver, 'forward_errors', 0),
             'retries': retries,
             'case_attempts': getattr(solver, 'case_attempts', []),
             'elapsed_s': round(time.monotonic() - started, 3)}
    if idx is None:
        return {'status': 'unknown', 'certificate': None, 'stats': stats,
                'derived_facts': solver.state.facts}
    cert = _extract_cert(solver.state, solver.givens, solver.state.domains, idx)
    try:
        ntcheck.verify(cert, expected_domains=dict(domains))
    except Exception as error:
        return {'status': 'unknown', 'certificate': None,
                'stats': {**stats, 'reason': f'内部核验未通过：{error}'}}
    stats['useful_facts'] = len(cert['steps'])
    return {'status': 'proved', 'certificate': cert, 'stats': stats}
