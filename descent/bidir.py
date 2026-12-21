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
                       _apply_divides_congruent, _apply_extract_alloc,
                       _apply_factorization, _apply_gcd_bounds, _apply_gcd_reduce,
                       _apply_gcd_reduce_prime, _apply_ge_domain,
                       _apply_mod_enum, _apply_nonzero_posint, _apply_perfect_powers,
                       _apply_power_allocate, _apply_quotient_substitute,
                       _apply_substitutions, _apply_valuation_ge_of_dvd,
                       _apply_valuation_mod, _apply_valuations, _canon,
                       _factor_poly, _normalize_fact, _poly_power_root,
                       _vars_in_fact, _alpha_match)
from .proofcheck import decode_poly, encode_poly
from .proofengine import _coeff_ok, _monomials, _mono_of, _rref_solve, _vars_of
from .statement import add, mono, mul_unchecked, power, scale

_FORWARD = [
    _apply_factorization, _apply_gcd_bounds, _apply_gcd_reduce,
    _apply_gcd_reduce_prime, _apply_ge_domain, _apply_nonzero_posint,
    _apply_mod_enum, _apply_valuations, _apply_valuation_mod,
    _apply_valuation_ge_of_dvd, _apply_dvd_of_pow if False else _apply_perfect_powers,
    _apply_power_allocate, _apply_extract_alloc, _apply_coprime_and_gcd_eq,
    _apply_divides_congruent, _apply_substitutions, _apply_quotient_substitute,
    _apply_contradictions,
]
# _apply_dvd_of_pow 在上方列表中占位（实际由下方条件追加，避免条件表达式绕弯）
_FORWARD = [
    _apply_factorization, _apply_gcd_bounds, _apply_gcd_reduce,
    _apply_gcd_reduce_prime, _apply_ge_domain, _apply_nonzero_posint,
    _apply_mod_enum, _apply_valuations, _apply_valuation_mod,
    _apply_valuation_ge_of_dvd, _apply_perfect_powers,
    _apply_power_allocate, _apply_extract_alloc, _apply_coprime_and_gcd_eq,
    _apply_divides_congruent, _apply_substitutions, _apply_quotient_substitute,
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
    return {'givens': givens, 'domains': domains, 'steps': steps,
            'target': remap[target_index]}


class _Solver:
    def __init__(self, givens, domains, deadline, mode='C', forward=True):
        self.givens = [_normalize_fact(g) for g in givens]
        self.deadline = deadline
        self.mode = mode
        self.state = _ntk._State(self.givens, dict(domains), 400)
        self.state.mode = 'A'
        self.memo = {}
        self.visiting = set()
        self.nodes = 0
        self.open_goals = []
        self.original_vars = set(domains)
        for given in self.givens:
            self.original_vars |= _vars_in_fact(given)
        if forward:
            self._forward_saturate()

    def _forward_saturate(self):
        forward_deadline = min(self.deadline,
                                time.monotonic() + 0.35 * max(0.0, self.deadline - time.monotonic()))
        for _round in range(4):
            added = 0
            for applicator in _FORWARD:
                if time.monotonic() > forward_deadline or len(self.state.facts) >= 160:
                    return
                try:
                    added += applicator(self.state)
                except Exception:
                    continue
            if not added:
                break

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
        if self.memo.get(key, -1) >= depth:
            return None
        self.visiting.add(key)
        result = None
        for rule, premise_templates, aux in self._backward_candidates(goal):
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
            self.memo[key] = depth
            if len(self.open_goals) < 30 and goal not in self.open_goals:
                self.open_goals.append(goal)
        return result

    def _eq_facts(self):
        return [(i, decode_poly(f['poly'])) for i, f in self.state.find('eq')]

    def _backward_candidates(self, goal):
        kind = goal['kind']
        if kind == 'valuation_ge':
            prime, expr, bound = goal['prime'], goal['expr'], goal['bound']
            for b2 in (bound, bound + 1, bound + 2):
                yield ('valuation_ge_of_eq',
                       [{'kind': 'valuation_eq', 'prime': prime, 'expr': expr,
                         'bound': b2}], {'bound': bound})
            for s in (1, 2, 3, 4, 6, 8):
                yield ('valuation_ge_of_dvd',
                       [{'kind': 'divides', 'divisor': encode_poly({'': Fraction(prime ** bound * s)}),
                         'expr': expr}], {'prime': prime, 'bound': bound})
        elif kind == 'valuation_eq':
            yield from self._bw_valuation_eq(goal)
        elif kind == 'valuation_mod':
            modulus = goal['modulus']
            for b in (goal['residue'], goal['residue'] + modulus,
                      goal['residue'] + 2 * modulus):
                yield ('valuation_mod_of_eq',
                       [{'kind': 'valuation_eq', 'prime': goal['prime'],
                         'expr': goal['expr'], 'bound': b}], {'modulus': modulus})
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
            eq_templates = [f for _i, f in self._context_facts('eq')]
            for enum_modulus in (goal['prime'], goal['prime'] ** 2):
                if enum_modulus > 27:
                    continue
                variables = sorted({v for f in eq_templates for v in _vars_in_fact(f)})
                yield ('mod_enum_exists', eq_templates,
                       {'prime': goal['prime'], 'enum_modulus': enum_modulus,
                        'exprs': goal['exprs'], 'variables': variables})
        elif kind == 'not_divides':
            eq_templates = [f for _i, f in self._context_facts('eq')]
            prime = int(decode_poly(goal['divisor'])[''])
            for enum_modulus in (prime, prime * prime):
                if enum_modulus > 27:
                    continue
                variables = sorted({v for f in eq_templates for v in _vars_in_fact(f)})
                yield ('mod_enum_not_divides', eq_templates,
                       {'prime': prime, 'enum_modulus': enum_modulus,
                        'expr': goal['expr'], 'variables': variables})
        elif kind == 'not_congruent':
            eq_templates = [f for _i, f in self._context_facts('eq')]
            for enum_modulus in (goal['modulus'], 2 * goal['modulus'], 3 * goal['modulus']):
                if enum_modulus > 27:
                    continue
                variables = sorted({v for f in eq_templates for v in _vars_in_fact(f)})
                yield ('mod_enum_not_congruent', eq_templates,
                       {'enum_modulus': enum_modulus, 'modulus': goal['modulus'],
                        'residue': goal['residue'], 'expr': goal['expr'],
                        'variables': variables})
        elif kind == 'not_both_divides':
            eq_templates = [f for _i, f in self._context_facts('eq')]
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
            for prime in (2, 3, 5):
                for bound in (0, 1, 2):
                    yield ('nonzero_of_valuation_eq',
                           [{'kind': 'valuation_eq', 'prime': prime,
                             'expr': goal['poly'], 'bound': bound}], {})
        elif kind == 'ge':
            yield ('ge_of_domain', [], {'poly': goal['poly']})
        elif kind == 'false':
            yield from self._bw_false(goal)

    def _bw_valuation_eq(self, goal):
        prime, expr, bound = goal['prime'], decode_poly(goal['expr']), goal['bound']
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

    def _bw_congruent(self, goal):
        modulus, residue, expr = goal['modulus'], goal['residue'], decode_poly(goal['expr'])
        eq_templates = [f for _i, f in self._context_facts('eq')]
        variables = sorted({v for f in eq_templates for v in _vars_in_fact(f)})
        for enum_modulus in (modulus, 2 * modulus, 3 * modulus):
            if enum_modulus <= 27:
                yield ('mod_enum_congruent', eq_templates,
                       {'enum_modulus': enum_modulus, 'modulus': modulus,
                        'residue': residue, 'expr': goal['expr'], 'variables': variables})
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

    def _bw_perfect_power(self, goal):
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
            for choice in bound_choices:
                extra = []
                for a, b in missing:
                    extra.append({'kind': 'gcd_dvd', 'a': factored['factors'][a],
                                  'b': factored['factors'][b],
                                  'bound': encode_poly({'': Fraction(choice)})})
                yield ('power_allocate', premises + extra,
                       {'factor_index': index,
                        'constant': int(decode_poly(goal['constant'])[''])})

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
    solver = _Solver(givens, domains, deadline, mode)
    target = _normalize_fact(target)
    try:
        idx = solver.solve(target, depth=8, top=True)
    except _Budget:
        idx = None
    if idx is None and mode == 'D':
        try:
            idx = solver.try_case_split()
        except _Budget:
            idx = None
    stats = {'nodes': solver.nodes, 'facts': len(solver.state.facts),
             'open_goals': solver.open_goals[:10],
             'case_attempts': getattr(solver, 'case_attempts', []),
             'elapsed_s': round(time.monotonic() - started, 3)}
    if idx is None:
        return {'status': 'unknown', 'certificate': None, 'stats': stats,
                'derived_facts': solver.state.facts}
    cert = _extract_cert(solver.state, solver.givens, solver.state.domains, idx)
    try:
        ntcheck.verify(cert)
    except Exception as error:
        return {'status': 'unknown', 'certificate': None,
                'stats': {**stats, 'reason': f'内部核验未通过：{error}'}}
    stats['useful_facts'] = len(cert['steps'])
    return {'status': 'proved', 'certificate': cert, 'stats': stats}
