"""通用初等数论推理内核：统一事实表示 + 饱和搜索（第八阶段）。

事实是任意整数多项式之间的等式、整除、同余、互素、gcd 界、
完全幂、素因子赋值、非零断言。搜索器只负责生成候选与调度；
每条事实的加入都先经 ntcheck.derive 复核，证书是步骤子图，
由 ntcheck.verify 独立重放。不含任何针对特定命题的规则。
"""
import time
from fractions import Fraction
from itertools import combinations, product

from . import ntcheck
from .proofcheck import decode_poly, encode_poly
from .proofengine import (_coeff_ok, _monomials, _mono_of, _rref_solve,
                          _solve_unique, _vars_of)
from .statement import add, mono, mul_unchecked, power, scale

_INT_KINDS = ('int', 'nnint', 'pos', 'posint')


def _canon(fact):
    import json
    return json.dumps(fact, sort_keys=True)


def _pair_key(a, b):
    import json
    return tuple(sorted([json.dumps(a, sort_keys=True), json.dumps(b, sort_keys=True)]))


def _poly_of(fact, key='poly'):
    return decode_poly(fact[key])


class _State:
    def __init__(self, givens, domains, max_facts=300):
        self.max_facts = max_facts
        self.focus = []
        self.facts = list(givens)
        self.keys = {_canon(f) for f in self.facts}
        self.domains = dict(domains)
        self.steps = []
        self.applied_subst = set()
        self.applied_roots = set()
        self.applied_alloc = set()
        self.applied_quotient = set()
        self.mode = 'A'
        self.target_vars = set()

    def add(self, rule, premise_indices, aux, claimed):
        if self.mode == 'C' and not _fact_relevant(claimed, self):
            return False
        derived = ntcheck.derive(rule, [self.facts[i] for i in premise_indices],
                                 aux, self.domains)
        if derived is None or derived != claimed:
            return False
        key = _canon(claimed)
        if key in self.keys or len(self.facts) >= self.max_facts:
            return False
        self.steps.append({'rule': rule, 'fact': claimed,
                           'premises': list(premise_indices), 'aux': aux})
        self.facts.append(claimed)
        self.keys.add(key)
        if rule in ('extract_root', 'substitute_mod',
                    'extract_alloc_root', 'quotient_substitute'):
            self.domains[aux['new_var']] = aux.get('domain', 'int')
        return True

    def find(self, kind):
        return [(i, f) for i, f in enumerate(self.facts) if f['kind'] == kind]


def _factor_poly(poly):
    """试除小系数线性因子，返回因子列表（乘积等于原多项式）或 None。"""
    from math import gcd
    if not poly:
        return None
    coeffs = list(poly.values())
    if any(c.denominator != 1 for c in coeffs):
        return None
    content = 0
    for c in coeffs:
        content = gcd(content, abs(int(c)))
    factors = []
    work = dict(poly)
    if content > 1:
        factors.append({'': Fraction(content)})
        work = scale(work, Fraction(1, content))
    variables = _vars_of(work)
    for _round in range(6):
        if len(max(work, key=len)) <= 1 and len(work) <= 2:
            break
        found = None
        for factor in _linear_trials(variables):
            quotient = _divide(work, factor, variables)
            if quotient is not None:
                found = (factor, quotient)
                break
        if found is None:
            break
        factors.append(found[0])
        work = found[1]
    if len(work) > 1 or work.get('', Fraction(0)) not in (Fraction(0), Fraction(1)):
        factors.append(work)
    elif work and work != {'': Fraction(1)}:
        factors.append(work)
    if len(factors) < 2:
        return None
    product = {'': Fraction(1)}
    for factor in factors:
        product = mul_unchecked(product, factor)
    return factors if product == poly else None


def _linear_trials(variables):
    forms = []
    for size in (1, 2, 3):
        if size > len(variables):
            continue
        for support in combinations(variables, size):
            ranges = [range(-2, 3)] * size if size <= 2 else [range(-1, 2)] * size
            for coeffs in product(*ranges):
                if not any(coeffs):
                    continue
                first = next(c for c in coeffs if c)
                if first < 0:
                    continue
                from math import gcd
                g = 0
                for c in coeffs:
                    g = gcd(g, abs(c))
                if g > 1:
                    continue
                poly = {}
                for var, coeff in zip(support, coeffs):
                    if coeff:
                        poly[var] = Fraction(coeff)
                if len(poly) == 1 and list(poly.values())[0] == 1:
                    continue  # 变量本身不是有意义的因子发现
                forms.append(poly)
    for var in variables:
        for const in range(-3, 4):
            if const:
                forms.append({var: Fraction(1), '': Fraction(const)})
    return forms


def _divide(poly, factor, variables):
    degree = max(len(t) for t in poly)
    if degree < 1:
        return None
    basis = _monomials(variables, degree - 1)
    basis_monos = [_mono_of(e, variables) for e in basis]
    all_monos = sorted(set(poly) | {
        _mono_of(tuple(a + b for a, b in zip(_exp_of(fm, variables), _exp_of(bm, variables))),
                 variables)
        for fm in factor for bm in basis_monos})
    rows = []
    rhs = []
    for target in all_monos:
        row = [Fraction(0)] * len(basis_monos)
        for j, bm in enumerate(basis_monos):
            total = Fraction(0)
            for fm, fc in factor.items():
                prod = _mono_of(tuple(a + b for a, b in zip(_exp_of(fm, variables),
                                                            _exp_of(bm, variables))), variables)
                if prod == target:
                    total += fc
            row[j] = total
        rows.append(row)
        rhs.append(poly.get(target, Fraction(0)))
    coeffs = _solve_unique(rows, rhs)
    if coeffs is None:
        return None
    quotient = {b: c for b, c in zip(basis_monos, coeffs) if c}
    return quotient if mul_unchecked(factor, quotient) == poly else None


def _exp_of(term, variables):
    return tuple(term.count(v) for v in variables)


def _apply_factorization(state):
    added = 0
    eq_facts = state.find('eq')
    # 来自等式事实: 选一项作 expr, 剩余部分试分解
    for idx, fact in eq_facts:
        poly = decode_poly(fact['poly'])
        for term, coeff in list(poly.items()):
            expr = {term: -coeff}
            target = add(poly, expr)
            if target == {}:
                continue
            factors = _factor_poly(target)
            if factors is None:
                continue
            factors = sorted(factors, key=lambda f: str(sorted(encode_poly(f).items())))
            claimed = {'kind': 'eq_factored',
                       'factors': [encode_poly(f) for f in factors],
                       'expr': encode_poly(expr)}
            if state.add('factor_eq', [idx],
                         {'factors': [encode_poly(f) for f in factors],
                          'expr': encode_poly(expr)}, claimed):
                added += 1
    # 独立表达式的分解恒等式（无前提）
    exprs = _collect_polys(state)
    for expr in exprs:
        if decode_poly(expr) == {}:
            continue
        factors = _factor_poly(decode_poly(expr))
        if factors is None:
            continue
        factors = sorted(factors, key=lambda f: str(sorted(encode_poly(f).items())))
        claimed = {'kind': 'eq_factored',
                   'factors': [encode_poly(f) for f in factors], 'expr': expr}
        if state.add('factor_eq', [], {'factors': claimed['factors'], 'expr': expr},
                     claimed):
            added += 1
    return added


def _collect_polys(state):
    polys = set()
    for fact in state.facts:
        for key in ('poly', 'expr', 'a', 'b', 'bound', 'divisor'):
            if key in fact and isinstance(fact[key], dict):
                polys.add(tuple(sorted(fact[key].items())))
        if fact['kind'] == 'eq_factored':
            for factor in fact['factors']:
                polys.add(tuple(sorted(factor.items())))
    return [encode_poly(dict(p)) for p in sorted(polys)]


def _apply_gcd_bounds(state):
    added = 0
    polys = []
    seen = set()
    for fact in state.facts:
        source = []
        if fact['kind'] == 'eq_factored':
            source = [decode_poly(f) for f in fact['factors']]
        elif fact['kind'] in ('divides', 'perfect_power', 'congruent'):
            source = [decode_poly(fact['expr'])]
        for p in source:
            key = tuple(sorted(p.items()))
            if key not in seen and max((len(t) for t in p), default=0) >= 1:
                seen.add(key)
                polys.append(p)
    for a_poly, b_poly in combinations(polys, 2):
        variables = sorted(set(_vars_of(a_poly)) | set(_vars_of(b_poly)))
        if not variables or len(variables) > 4:
            continue
        monos2 = _monomials(variables, 2)
        mono_names = [_mono_of(e, variables) for e in monos2]
        bound_candidates = [{'' : Fraction(c)} for c in (1, 2, 3, 4, 5, 6)]
        for mono_str in mono_names:
            for c in (1, 2, 3):
                bound_candidates.append({mono_str: Fraction(c)} if mono_str
                                        else {'': Fraction(c)})
        for bound in bound_candidates:
            # 未知数: u 的系数 (monos2) + v 的系数 (monos2)
            product_monos = set(bound)
            for base in (a_poly, b_poly):
                for term in base:
                    for m in mono_names:
                        product_monos.add(''.join(sorted(term + m)))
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
                continue
            coeffs, _basis = solved
            u = {m: c for m, c in zip(mono_names, coeffs[:len(mono_names)]) if c}
            v = {m: c for m, c in zip(mono_names, coeffs[len(mono_names):]) if c}
            # 规范化到整数原始系数
            from math import gcd
            all_coeffs = list(u.values()) + list(v.values()) + list(bound.values())
            lcm = 1
            for c in all_coeffs:
                lcm = lcm * c.denominator // gcd(lcm, c.denominator)
            scale_factor = Fraction(lcm)
            u2 = scale(u, scale_factor)
            v2 = scale(v, scale_factor)
            bound2 = scale(bound, scale_factor)
            if not u2 or not v2:
                continue
            claimed = {'kind': 'gcd_dvd', 'a': encode_poly(a_poly),
                       'b': encode_poly(b_poly), 'bound': encode_poly(bound2)}
            aux = {'a': encode_poly(a_poly), 'b': encode_poly(b_poly),
                   'bound': encode_poly(bound2), 'u': encode_poly(u2),
                   'v': encode_poly(v2)}
            if state.add('gcd_bound', [], aux, claimed):
                added += 1
                if added >= 40:
                    return added
    return added


def _apply_gcd_reduce(state):
    added = 0
    import json as _json
    coprime_pairs = {tuple(sorted([_json.dumps(f['a'], sort_keys=True),
                                    _json.dumps(f['b'], sort_keys=True)]))
                     for _i, f in state.find('coprime')}
    for idx, fact in state.find('gcd_dvd'):
        bound = decode_poly(fact['bound'])
        a_poly = decode_poly(fact['a'])
        # 把 bound 分解为常数 * u * v
        from math import gcd as _gcd
        coeffs = list(bound.values())
        content = 0
        for c in coeffs:
            if c.denominator != 1:
                break
            content = _gcd(content, abs(int(c)))
        else:
            primitive = scale(bound, Fraction(1, content)) if content else bound
            factors = _factor_poly(primitive) or [primitive]
            mono_factors = [f for f in factors if set(f) <= set(''.join(f)) and len(f) == 1]
            candidates = []
            if len(factors) >= 2:
                # (常数)(其余因子乘积) 的各种二分
                rest = factors[1:]
                candidates.append((rest[0], _poly_prod(rest[1:]) if len(rest) > 1 else {'': Fraction(1)}))
                candidates.append((rest[-1], _poly_prod(rest[:-1])))
            var_terms = [t for t in primitive if len(t) == 1]
            for mono_str in var_terms:
                candidates.append((mono(mono_str), primitive))
            if len(primitive) == 1:
                (mono_str, mono_coeff), = primitive.items()
                if mono_coeff == 1:
                    for split in product(*[range(mono_str.count(v) + 1)
                                            for v in sorted(set(mono_str))]):
                        if not any(split) or all(split[i] == mono_str.count(v)
                                                 for i, v in enumerate(sorted(set(mono_str)))):
                            continue
                        u_poly = {}
                        v_poly = {}
                        for var, take in zip(sorted(set(mono_str)), split):
                            if take:
                                u_poly[var * take] = Fraction(1)
                            rest = mono_str.count(var) - take
                            if rest:
                                v_poly[var * rest] = Fraction(1)
                        candidates.append((u_poly, v_poly))
            for u_poly, v_poly in candidates:
                if encode_poly(u_poly) == encode_poly(v_poly):
                    continue
                if add(u_poly, v_poly) != a_poly:
                    continue
                pair = tuple(sorted([_json.dumps(encode_poly(u_poly), sort_keys=True),
                                     _json.dumps(encode_poly(v_poly), sort_keys=True)]))
                if pair not in coprime_pairs:
                    continue
                claimed = {'kind': 'gcd_dvd', 'a': fact['a'], 'b': fact['b'],
                           'bound': encode_poly({'': Fraction(content)})}
                import json as _json2
                pair_key = tuple(sorted([_json2.dumps(encode_poly(u_poly), sort_keys=True),
                                         _json2.dumps(encode_poly(v_poly), sort_keys=True)]))
                coprime_idx = next(i for i, f in state.find('coprime')
                                   if tuple(sorted([_json2.dumps(f['a'], sort_keys=True),
                                                    _json2.dumps(f['b'], sort_keys=True)])) == pair_key)
                aux = {'const': content, 'u': encode_poly(u_poly),
                       'v': encode_poly(v_poly), 'a': encode_poly(a_poly),
                       'b': encode_poly(decode_poly(fact['b']))}
                if state.add('gcd_reduce_coprime', [idx, coprime_idx], aux, claimed):
                    added += 1
    return added


def _poly_prod(polys):
    out = {'': Fraction(1)}
    for p in polys:
        out = mul_unchecked(out, p)
    return out


def _apply_mod_enum(state):
    added = 0
    eq_facts = state.find('eq')
    eq_polys = []
    for _i, fact in eq_facts:
        poly = decode_poly(fact['poly'])
        if any(c.denominator != 1 for c in poly.values()):
            return 0
        eq_polys.append(poly)
    eq_indices = [i for i, _f in eq_facts]
    expr_polys = []
    seen_expr = set()
    for fact in state.facts:
        for key in ('expr', 'a', 'b'):
            if key in fact and isinstance(fact[key], dict):
                marker = _canon(fact[key])
                if marker not in seen_expr:
                    seen_expr.add(marker)
                    expr_polys.append(decode_poly(fact[key]))
    for poly in state.focus:
        marker = _canon(encode_poly(poly)) if False else _canon(encode_poly(poly))
        if marker not in seen_expr:
            seen_expr.add(marker)
            expr_polys.append(poly)
    variables = sorted({v for poly in eq_polys + expr_polys for v in _vars_of(poly)
                        if state.domains.get(v) in _INT_KINDS})
    if not variables or len(variables) > 4:
        return 0
    for var in variables:
        expr_polys.append(mono(var))
    for i, vi in enumerate(variables):
        for vj in variables[i + 1:]:
            expr_polys.append(add(mono(vi), mono(vj)))
            expr_polys.append(add(mono(vi), mono(vj), -1))
    # 去重表达式
    uniq = []
    for poly in expr_polys:
        marker = encode_poly(poly)
        marker = tuple(sorted(marker.items()))
        if poly and marker not in seen_expr:
            seen_expr.add(marker)
            uniq.append(poly)
    expr_polys = uniq

    def tuples_for(modulus):
        return list(ntcheck._residue_tuples(eq_polys, variables, modulus))

    def values_of(expr, tuples):
        out = []
        for env in tuples:
            total = 0
            for term, coeff in expr.items():
                prod = int(coeff)
                for var, residue in env.items():
                    prod *= residue ** term.count(var)
                total += prod
            out.append(total)
        return out

    moduli = [m for m in (2, 3, 4, 5, 7, 8, 9, 16, 25, 27)
              if m ** len(variables) <= 200000]
    # 第一遍：congruent（唯一值）
    for modulus in moduli:
        tuples = tuples_for(modulus)
        if not tuples:
            continue
        for expr in expr_polys:
            values = values_of(expr, tuples)
            for divisor in [d for d in range(2, modulus + 1) if modulus % d == 0]:
                residues = {v % divisor for v in values}
                if len(residues) == 1:
                    residue = residues.pop()
                    claimed = {'kind': 'congruent', 'expr': encode_poly(expr),
                               'modulus': divisor, 'residue': residue}
                    aux = {'enum_modulus': modulus, 'modulus': divisor,
                           'residue': residue, 'expr': encode_poly(expr),
                           'variables': variables}
                    if state.add('mod_enum_congruent', eq_indices, aux, claimed):
                        added += 1
    # 第二遍：not_congruent（限量）
    not_added = 0
    for modulus in moduli:
        tuples = tuples_for(modulus)
        if not tuples:
            continue
        for expr in expr_polys:
            values = values_of(expr, tuples)
            for divisor in [d for d in range(2, min(modulus, 8) + 1) if modulus % d == 0]:
                residues = {v % divisor for v in values}
                for missing in range(divisor):
                    if missing not in residues and not_added < 40:
                        claimed = {'kind': 'not_congruent', 'expr': encode_poly(expr),
                                   'modulus': divisor, 'residue': missing}
                        aux = {'enum_modulus': modulus, 'modulus': divisor,
                               'residue': missing, 'expr': encode_poly(expr),
                               'variables': variables}
                        if state.add('mod_enum_not_congruent', eq_indices, aux, claimed):
                            added += 1
                            not_added += 1
    # 第三遍：素数存在/排除/非同整除
    for prime in (2, 3, 5, 7, 11, 13):
        for enum_modulus in (prime, prime * prime):
            if enum_modulus > 27 or enum_modulus ** len(variables) > 200000:
                continue
            ptuples = tuples_for(enum_modulus)
            if not ptuples:
                continue
            subsets = [tuple([mono(v)]) for v in variables]
            subsets += [tuple(mono(v) for v in pair)
                        for pair in combinations(variables, 2)]
            subsets.append(tuple(mono(v) for v in variables))
            for expr in expr_polys:
                subsets.append((expr,))
            for subset in subsets:
                ok_exists = True
                ok_not_both = len(subset) == 2
                for env in ptuples:
                    hits = []
                    for expr in subset:
                        total = 0
                        for term, coeff in expr.items():
                            prod = int(coeff)
                            for var, residue in env.items():
                                prod *= residue ** term.count(var)
                            total += prod
                        hits.append(total % prime == 0)
                    if not any(hits):
                        ok_exists = False
                    if len(subset) == 2 and all(hits):
                        ok_not_both = False
                if ok_exists and len(subset) >= 2:
                    claimed = {'kind': 'exists_divides', 'prime': prime,
                               'exprs': [encode_poly(e) for e in subset]}
                    aux = {'prime': prime, 'enum_modulus': enum_modulus,
                           'exprs': claimed['exprs'], 'variables': variables}
                    if state.add('mod_enum_exists', eq_indices, aux, claimed):
                        added += 1
                if ok_not_both and len(subset) == 2:
                    claimed = {'kind': 'not_both_divides', 'prime': prime,
                               'exprs': [encode_poly(e) for e in subset]}
                    aux = {'prime': prime, 'enum_modulus': enum_modulus,
                           'exprs': claimed['exprs'], 'variables': variables}
                    if state.add('mod_enum_not_both', eq_indices, aux, claimed):
                        added += 1
            for expr in expr_polys:
                never = True
                for env in ptuples:
                    total = 0
                    for term, coeff in expr.items():
                        prod = int(coeff)
                        for var, residue in env.items():
                            prod *= residue ** term.count(var)
                        total += prod
                    if total % prime == 0:
                        never = False
                        break
                if never:
                    claimed = {'kind': 'not_divides',
                               'divisor': encode_poly({'': Fraction(prime)}),
                               'expr': encode_poly(expr)}
                    aux = {'prime': prime, 'enum_modulus': enum_modulus,
                           'expr': encode_poly(expr), 'variables': variables}
                    if state.add('mod_enum_not_divides', eq_indices, aux, claimed):
                        added += 1
    return added



def _apply_valuations(state):
    added = 0
    val_facts = state.find('valuation_eq')
    for (i, fi), (j, fj) in combinations(val_facts, 2):
        if fi['prime'] != fj['prime']:
            continue
        expr = mul_unchecked(decode_poly(fi['expr']), decode_poly(fj['expr']))
        if max((len(t) for t in expr), default=0) > 8:
            continue
        claimed = {'kind': 'valuation_eq', 'prime': fi['prime'],
                   'expr': encode_poly(expr), 'bound': fi['bound'] + fj['bound']}
        if state.add('valuation_product', [i, j], {}, claimed):
            added += 1
    for i, fact in val_facts:
        base = decode_poly(fact['expr'])
        for k in (2, 3):
            expr = power(base, k)
            if max((len(t) for t in expr), default=0) > 8:
                continue
            claimed = {'kind': 'valuation_eq', 'prime': fact['prime'],
                       'expr': encode_poly(expr), 'bound': fact['bound'] * k}
            if state.add('valuation_pow', [i], {'power': k}, claimed):
                added += 1
        claimed_ge = {'kind': 'valuation_ge', 'prime': fact['prime'],
                      'expr': fact['expr'], 'bound': fact['bound']}
        if state.add('valuation_ge_of_eq', [i], {}, claimed_ge):
            added += 1
        claimed_nz = {'kind': 'nonzero', 'poly': fact['expr']}
        if state.add('nonzero_of_valuation_eq', [i], {}, claimed_nz):
            added += 1
    eq_facts = state.find('eq')
    for (i, fi), (j, fj) in combinations(val_facts, 2):
        if fi['prime'] != fj['prime']:
            continue
        for k, feq in eq_facts:
            c_poly = add(decode_poly(feq['poly']), decode_poly(fi['expr']), 1)
            c_poly = add(c_poly, decode_poly(fj['expr']), 1)
            if fi['bound'] != fj['bound']:
                claimed = {'kind': 'valuation_eq', 'prime': fi['prime'],
                           'expr': encode_poly(c_poly),
                           'bound': min(fi['bound'], fj['bound'])}
                if state.add('valuation_sum_eq', [i, j, k], {}, claimed):
                    added += 1
            else:
                claimed = {'kind': 'valuation_ge', 'prime': fi['prime'],
                           'expr': encode_poly(c_poly), 'bound': fi['bound']}
                if state.add('valuation_ge_sum', [i, j, k], {}, claimed):
                    added += 1
    return added


def _apply_perfect_powers(state):
    added = 0
    for fi_idx, factored in state.find('eq_factored'):
        for pi, power_fact in state.find('perfect_power'):
            if power_fact['expr'] != factored['expr']:
                continue
            for index in range(len(factored['factors'])):
                claimed = {'kind': 'perfect_power', 'expr': factored['factors'][index],
                           'power': power_fact['power']}
                premise_idx = [fi_idx, pi]
                for j, other in enumerate(factored['factors']):
                    if j == index:
                        continue
                    import json as _json3
                    def _pk(a, b):
                        return tuple(sorted([_json3.dumps(a, sort_keys=True),
                                             _json3.dumps(b, sort_keys=True)]))
                    match = next((i for i, f in state.find('coprime')
                                  if _pk(f['a'], f['b']) == _pk(factored['factors'][index], other)),
                                 None)
                    if match is None:
                        premise_idx = None
                        break
                    premise_idx.append(match)
                if premise_idx is None:
                    continue
                if state.add('perfect_power_extract', premise_idx,
                             {'factor_index': index}, claimed):
                    added += 1
    for i, fact in state.find('perfect_power'):
        if i in state.applied_roots:
            continue
        used = set(state.domains) | {ch for f in state.facts
                                      for key in ('poly', 'expr', 'a', 'b')
                                      if isinstance(f.get(key), dict)
                                      for ch in ''.join(f[key])}
        new_var = _fresh_name(used)
        if new_var is None:
            continue
        state.applied_roots.add(i)
        k = fact['power']
        body = {new_var * k: Fraction(1)} if k else {'': Fraction(1)}
        poly = add(decode_poly(fact['expr']), body, -1)
        claimed = {'kind': 'eq', 'poly': encode_poly(poly)}
        state.add('extract_root', [i], {'new_var': new_var}, claimed)
        added += 1
    return added


def _apply_coprime_and_gcd_eq(state):
    added = 0
    for idx, fact in state.find('gcd_dvd'):
        bound = decode_poly(fact['bound'])
        if set(bound) <= {''} and bound.get('', Fraction(0)).denominator == 1:
            d = int(bound.get('', Fraction(0)))
            if d:
                from .ntcheck import _prime_factors
                primes = _prime_factors(d)
                premises = [idx]
                ok = True
                for prime in primes:
                    match = next((i for i, f in state.find('not_divides')
                                  if decode_poly(f['divisor']) == {'': Fraction(prime)}
                                  and f['expr'] == fact['a']), None)
                    if match is None:
                        ok = False
                        break
                    premises.append(match)
                if ok:
                    claimed = {'kind': 'coprime', 'a': fact['a'], 'b': fact['b']}
                    if state.add('coprime_of_gcd_bound', premises, {'primes': primes},
                                 claimed):
                        added += 1
                # gcd_eq: 找公约数 g整除界且 g 整除两式
                divisors = [g for g in range(1, abs(d) + 1) if d % g == 0]
                for g in divisors:
                    premises_g = [idx]
                    feasible = True
                    for target in (fact['a'], fact['b']):
                        match = next((i for i, f in state.find('divides')
                                      if decode_poly(f['divisor']) == {'': Fraction(g)}
                                      and f['expr'] == target), None)
                        if match is None:
                            feasible = False
                            break
                        premises_g.append(match)
                    if not feasible:
                        continue
                    claimed = {'kind': 'gcd_eq', 'a': fact['a'], 'b': fact['b'],
                               'value': encode_poly({'': Fraction(g)})}
                    if state.add('gcd_eq_of_bound', premises_g, {'value': g}, claimed):
                        added += 1
    return added


def _apply_divides_congruent(state):
    added = 0
    for i, fact in state.find('congruent'):
        if fact['residue'] == 0:
            claimed = {'kind': 'divides',
                       'divisor': encode_poly({'': Fraction(fact['modulus'])}),
                       'expr': fact['expr']}
            if state.add('divides_of_congruent', [i], {}, claimed):
                added += 1
    div_facts = state.find('divides')
    for (i, fi), (j, fj) in combinations(div_facts, 2):
        if fi['divisor'] == fj['divisor']:
            expr = add(decode_poly(fi['expr']), decode_poly(fj['expr']))
            claimed = {'kind': 'divides', 'divisor': fi['divisor'],
                       'expr': encode_poly(expr)}
            if state.add('divides_add', [i, j], {}, claimed):
                added += 1
        if fi['expr'] == fj['divisor']:
            claimed = {'kind': 'divides', 'divisor': fi['divisor'], 'expr': fj['expr']}
            if state.add('divides_trans', [i, j], {}, claimed):
                added += 1
        if fj['expr'] == fi['divisor']:
            claimed = {'kind': 'divides', 'divisor': fj['divisor'], 'expr': fi['expr']}
            if state.add('divides_trans', [j, i], {}, claimed):
                added += 1
    cong_facts = state.find('congruent')
    for (i, fi), (j, fj) in combinations(cong_facts, 2):
        if fi['modulus'] != fj['modulus']:
            continue
        modulus = fi['modulus']
        expr = add(decode_poly(fi['expr']), decode_poly(fj['expr']))
        claimed = {'kind': 'congruent', 'expr': encode_poly(expr), 'modulus': modulus,
                   'residue': (fi['residue'] + fj['residue']) % modulus}
        if state.add('congruent_add', [i, j], {}, claimed):
            added += 1
    for i, fact in state.find('exists_divides'):
        match = next((j for j, f in state.find('not_both_divides')
                      if f['prime'] == fact['prime'] and f['exprs'] == fact['exprs']), None)
        if match is not None:
            claimed = {'kind': 'exactly_one_divides', 'prime': fact['prime'],
                       'exprs': fact['exprs']}
            if state.add('exactly_one_of_exists', [i, match], {}, claimed):
                added += 1
    return added


def _apply_substitutions(state):
    added = 0
    for i, fact in state.find('congruent'):
        key = (_canon(fact['expr']), fact['modulus'], fact['residue'])
        if key in state.applied_subst:
            continue
        expr = decode_poly(fact['expr'])
        if len(expr) != 1:
            continue
        (term, coeff), = expr.items()
        if coeff != 1 or len(term) != 1:
            continue
        var = term
        if state.target_vars and var not in state.target_vars:
            continue
        used = set(state.domains) | {ch for f in state.facts
                                      for k in ('poly', 'expr', 'a', 'b')
                                      if isinstance(f.get(k), dict)
                                      for ch in ''.join(f[k])}
        new_var = _fresh_name(used)
        if new_var is None:
            continue
        state.applied_subst.add(key)
        body = add({new_var: Fraction(fact['modulus'])},
                   {'': Fraction(fact['residue'])})
        poly = add(mono(var), body, -1)
        claimed = {'kind': 'eq', 'poly': encode_poly(poly)}
        if state.add('substitute_mod', [i], {'new_var': new_var}, claimed):
            added += 1
    return added


def _weaken_to_target(state, target):
    """目标的弱化形式已在事实中时补一步弱化规则。"""
    if target['kind'] == 'valuation_ge':
        for i, fact in state.find('valuation_eq'):
            if fact['prime'] == target['prime'] and fact['expr'] == target['expr'] \
                    and fact['bound'] >= target['bound']:
                claimed = {'kind': 'valuation_ge', 'prime': fact['prime'],
                           'expr': fact['expr'], 'bound': target['bound']}
                state.add('valuation_ge_of_eq', [i], {'bound': target['bound']}, claimed)
                return
    if target['kind'] == 'congruent':
        for i, fact in state.find('congruent'):
            if fact['expr'] == target['expr'] \
                    and fact['modulus'] % target['modulus'] == 0 \
                    and fact['residue'] % target['modulus'] == target['residue']:
                state.add('congruent_reduce', [i], {'modulus': target['modulus']},
                          target)
                return
    if target['kind'] == 'divides':
        for i, fact in state.find('divides'):
            if fact['expr'] != target['expr']:
                continue
            big = decode_poly(fact['divisor'])
            small = decode_poly(target['divisor'])
            if set(big) <= {''} and set(small) <= {''} \
                    and int(big.get('', Fraction(0))) % int(small.get('', Fraction(1))) == 0:
                state.add('divides_weaken', [i], {'divisor': target['divisor']}, target)
                return



_STRUCTURAL_KINDS = {'eq', 'eq_factored', 'gcd_dvd', 'perfect_power', 'alloc_power',
                     'valuation_eq', 'valuation_ge', 'coprime', 'gcd_eq', 'false'}


def _vars_in_fact(fact):
    out = set()
    def walk(value):
        if isinstance(value, dict):
            if value and all(isinstance(v, str) for v in value.values()):
                for term in value:
                    out.update(term)
            else:
                for item in value.values():
                    walk(item)
        elif isinstance(value, list):
            for item in value:
                walk(item)
    walk(fact)
    return out


def _fact_relevant(fact, state):
    if fact.get('kind') in _STRUCTURAL_KINDS:
        return True
    return bool(_vars_in_fact(fact) & state.target_vars)


def _fresh_name(used):
    for ch in 'tuvwxyzabcdefghijklmnopqrs':
        if ch not in used:
            return ch
    return None


def _apply_ge_domain(state):
    added = 0
    for poly_str in _collect_polys(state):
        poly = decode_poly(poly_str)
        if not poly or not _coeff_ok(poly, state.domains):
            continue
        claimed = {'kind': 'ge', 'poly': poly_str}
        if state.add('ge_of_domain', [], {'poly': poly_str}, claimed):
            added += 1
    return added


def _apply_power_allocate(state):
    added = 0
    for fi, factored in state.find('eq_factored'):
        for pi, power_fact in state.find('perfect_power'):
            if power_fact['expr'] != factored['expr']:
                continue
            k = int(power_fact['power'])
            factors = factored['factors']
            pair_premises = {}
            bounds = {}
            feasible = True
            for i in range(len(factors)):
                for j in range(i + 1, len(factors)):
                    match = None
                    for gi, gf in state.find('gcd_dvd'):
                        if _pair_key(gf['a'], gf['b']) == _pair_key(factors[i], factors[j]):
                            bound_poly = decode_poly(gf['bound'])
                            if set(bound_poly) <= {''}:
                                match = (gi, gf)
                                bounds[(i, j)] = bound_poly
                                break
                    if match is None:
                        feasible = False
                        break
                    pair_premises[(i, j)] = match
                if not feasible:
                    break
            if not feasible:
                continue
            bad_primes = set()
            for bound_poly in bounds.values():
                from .ntcheck import _prime_factors
                bad_primes.update(_prime_factors(int(bound_poly[''])))
            for index in range(len(factors)):
                residues = {}
                ok = True
                for prime in bad_primes:
                    pair_bounds = {}
                    for (i, j), bound_poly in bounds.items():
                        from .ntcheck import _vp_int
                        value = _vp_int(int(bound_poly['']), prime)
                        pair_bounds[(i, j)] = value
                        pair_bounds[(j, i)] = value
                    val_eq = {}
                    val_ge = {}
                    val_mod = {}
                    val_premises = []
                    for vi, vf in state.find('valuation_mod'):
                        if vf['prime'] == prime and vf['expr'] in factors:
                            val_mod[factors.index(vf['expr'])] = vf['residue']
                            val_premises.append(vi)
                    for vi, vf in state.find('valuation_eq') + state.find('valuation_ge'):
                        if vf['prime'] != prime or vf['expr'] not in factors:
                            continue
                        val_premises.append(vi)
                        if vf['kind'] == 'valuation_eq':
                            val_eq[factors.index(vf['expr'])] = vf['bound']
                        else:
                            val_ge[factors.index(vf['expr'])] = vf['bound']
                    from .ntcheck import _alloc_feasible_residues
                    feasible_tuples = _alloc_feasible_residues(
                        len(factors), k, pair_bounds, val_eq, val_ge, prime, val_mod)
                    possible = {t[index] for t in feasible_tuples}
                    if len(possible) != 1:
                        ok = False
                        break
                    residues[prime] = possible.pop()
                if not ok:
                    continue
                constant = 1
                for prime, residue in residues.items():
                    constant *= prime ** residue
                premises = [fi, pi] + [m[0] for m in pair_premises.values()]
                # 加入相关赋值前提
                for vi, vf in state.find('valuation_eq') + state.find('valuation_ge'):
                    if vf['prime'] in bad_primes and vf['expr'] in factors:
                        premises.append(vi)
                if k % 2 == 0:
                    ge_match = next((i for i, f in state.find('ge')
                                     if f['poly'] == factors[index]), None)
                    if ge_match is None:
                        continue
                    premises.append(ge_match)
                claimed = {'kind': 'alloc_power', 'expr': factors[index],
                           'power': k, 'constant': encode_poly({'': Fraction(constant)})}
                aux = {'factor_index': index, 'constant': constant}
                if state.add('power_allocate', premises, aux, claimed):
                    added += 1
    return added


def _apply_extract_alloc(state):
    added = 0
    for idx, fact in state.find('alloc_power'):
        if idx in state.applied_alloc:
            continue
        state.applied_alloc.add(idx)
        if state.target_vars and not (_vars_in_fact(fact) & state.target_vars):
            continue
        used = set(state.domains) | _vars_in_fact(fact)
        new_var = _fresh_name(used)
        if new_var is None:
            continue
        if new_var is None:
            continue
        const_poly = decode_poly(fact['constant'])
        const_value = const_poly.get('', Fraction(1))
        body = scale(power(mono(new_var), fact['power']), const_value)
        poly = add(decode_poly(fact['expr']), body, -1)
        claimed = {'kind': 'eq', 'poly': encode_poly(poly)}
        if state.add('extract_alloc_root', [idx], {'new_var': new_var}, claimed):
            added += 1
    return added


def _apply_gcd_reduce_prime(state):
    added = 0
    for idx, fact in state.find('gcd_dvd'):
        bound = decode_poly(fact['bound'])
        if set(bound) != {''}:
            continue
        d = int(bound[''])
        if d == 0:
            continue
        from .ntcheck import _prime_factors
        for prime in _prime_factors(d):
            match = next((i for i, f in state.find('not_divides')
                          if decode_poly(f['divisor']) == {'': Fraction(prime)}
                          and f['expr'] == fact['a']), None)
            if match is None:
                continue
            new_bound = abs(d)
            while new_bound % prime == 0:
                new_bound //= prime
            claimed = {'kind': 'gcd_dvd', 'a': fact['a'], 'b': fact['b'],
                       'bound': encode_poly({'': Fraction(new_bound)})}
            if state.add('gcd_dvd_reduce_prime', [idx, match], {'prime': prime}, claimed):
                added += 1
    return added


def _apply_valuation_ge_of_dvd(state):
    added = 0
    for idx, fact in state.find('divides'):
        divisor = decode_poly(fact['divisor'])
        if set(divisor) != {''}:
            continue
        d = int(divisor[''])
        if d == 0:
            continue
        from .ntcheck import _prime_factors, _vp_int
        for prime in _prime_factors(d):
            bound = _vp_int(d, prime)
            claimed = {'kind': 'valuation_ge', 'prime': prime,
                       'expr': fact['expr'], 'bound': bound}
            if state.add('valuation_ge_of_dvd', [idx],
                         {'prime': prime, 'bound': bound}, claimed):
                added += 1
    return added


def _poly_power_root(poly, k):
    if len(poly) != 1:
        return None
    (term, coeff), = poly.items()
    if any(term.count(v) % k for v in set(term)):
        return None
    if coeff.denominator != 1 or coeff < 0:
        return None
    root_coeff = round(int(coeff) ** (1.0 / k)) if coeff else 0
    # 用整数精确判定（小数值直接试根）
    root_coeff = next((r for r in range(0, int(coeff) + 1) if r ** k == int(coeff)), None)
    if root_coeff is None:
        return None
    root_term = ''.join(sorted(ch * (term.count(ch) // k) for ch in set(term)))
    return {root_term: Fraction(root_coeff)} if root_term else {'': Fraction(root_coeff)}


def _apply_dvd_of_pow(state):
    added = 0
    for idx, fact in state.find('divides'):
        divisor = decode_poly(fact['divisor'])
        expr = decode_poly(fact['expr'])
        for k in (2, 3):
            d_root = _poly_power_root(divisor, k)
            e_root = _poly_power_root(expr, k)
            if d_root is None or e_root is None:
                continue
            claimed = {'kind': 'divides', 'divisor': encode_poly(d_root),
                       'expr': encode_poly(e_root)}
            aux = {'power': k, 'divisor': encode_poly(d_root), 'expr': encode_poly(e_root)}
            if state.add('dvd_of_pow_dvd', [idx], aux, claimed):
                added += 1
    return added


def _apply_quotient_substitute(state):
    added = 0
    for idx, fact in state.find('divides'):
        if idx in state.applied_quotient:
            continue
        divisor = decode_poly(fact['divisor'])
        if len(divisor) != 1 and set(divisor) != {''}:
            continue
        state.applied_quotient.add(idx)
        if state.target_vars and not (_vars_in_fact(fact) & state.target_vars):
            continue
        used = set(state.domains) | _vars_in_fact(fact)
        new_var = _fresh_name(used)
        if new_var is None:
            continue
        body = mul_unchecked(divisor, mono(new_var))
        poly = add(decode_poly(fact['expr']), body, -1)
        claimed = {'kind': 'eq', 'poly': encode_poly(poly)}
        if state.add('quotient_substitute', [idx],
                     {'new_var': new_var, 'domain': 'int'}, claimed):
            added += 1
    return added


def _apply_contradictions(state):
    added = 0
    cong = state.find('congruent')
    for (i, fi), (j, fj) in combinations(cong, 2):
        if fi['expr'] == fj['expr'] and fi['modulus'] == fj['modulus'] \
                and fi['residue'] != fj['residue']:
            if state.add('contradiction_congruent', [i, j], {}, {'kind': 'false'}):
                added += 1
    divs = state.find('divides')
    notdivs = state.find('not_divides')
    for i, fi in divs:
        for j, fj in notdivs:
            if fi['divisor'] == fj['divisor'] and fi['expr'] == fj['expr']:
                if state.add('contradiction_divides', [i, j], {}, {'kind': 'false'}):
                    added += 1
    for i, fn in state.find('nonzero'):
        for j, fe in state.find('eq'):
            if fn['poly'] == fe['poly']:
                if state.add('contradiction_nonzero_eq', [i, j], {}, {'kind': 'false'}):
                    added += 1
    for ci, cop in state.find('coprime'):
        for fi, fdiv in divs:
            for fj, fdiv2 in divs:
                if fdiv['divisor'] != fdiv2['divisor']:
                    continue
                if _pair_key(fdiv['expr'], fdiv2['expr']) == _pair_key(cop['a'], cop['b']) \
                        and fdiv['expr'] != fdiv2['expr']:
                    if state.add('contradiction_coprime_dvd', [ci, fi, fj], {},
                                 {'kind': 'false'}):
                        added += 1
    return added



def _normalize_poly(poly):
    return {''.join(sorted(k)): v for k, v in poly.items() if Fraction(v)}


def _normalize_fact(fact):
    out = {}
    for key, value in fact.items():
        if key in ('poly', 'expr', 'a', 'b', 'bound', 'divisor', 'value') \
                and isinstance(value, dict):
            out[key] = _normalize_poly(value)
        elif key in ('factors', 'exprs') and isinstance(value, list):
            out[key] = [_normalize_poly(p) for p in value]
        else:
            out[key] = value
    return out


def _rename_vars(fact, mapping):
    out = {}
    for key, value in fact.items():
        if key in ('poly', 'expr', 'a', 'b', 'bound', 'divisor', 'value') \
                and isinstance(value, dict):
            out[key] = {''.join(mapping.get(ch, ch) for ch in mono): coeff
                        for mono, coeff in value.items()}
        elif key in ('factors', 'exprs') and isinstance(value, list):
            out[key] = [{''.join(mapping.get(ch, ch) for ch in mono): coeff
                         for mono, coeff in p.items()} for p in value]
        else:
            out[key] = value
    return out



def _alpha_match(fact, target, original_vars):
    fact_new = sorted(_vars_in_fact(fact) - original_vars)
    target_new = sorted(_vars_in_fact(target) - original_vars)
    if len(fact_new) != len(target_new):
        return False
    mapping = dict(zip(fact_new, target_new))
    return _rename_vars(fact, mapping) == target



def _apply_nonzero_posint(state):
    added = 0
    for poly_str in _collect_polys(state):
        poly = decode_poly(poly_str)
        if not poly or any(c < 0 for c in poly.values()):
            continue
        if not all(state.domains.get(v) == 'posint' for term in poly for v in set(term)):
            continue
        claimed = {'kind': 'nonzero', 'poly': poly_str}
        if state.add('nonzero_of_posint_coeff', [], {'poly': poly_str}, claimed):
            added += 1
    return added


def _apply_valuation_mod(state):
    added = 0
    for idx, fact in state.find('valuation_eq'):
        for modulus in (2, 3):
            claimed = {'kind': 'valuation_mod', 'prime': fact['prime'],
                       'expr': fact['expr'], 'modulus': modulus,
                       'residue': fact['bound'] % modulus}
            if state.add('valuation_mod_of_eq', [idx], {'modulus': modulus}, claimed):
                added += 1
    return added


def prove_fact(target, givens, domains, time_budget=20.0, max_facts=300, mode='A'):
    started = time.monotonic()
    deadline = started + time_budget
    givens = [_normalize_fact(g) for g in givens]
    target = _normalize_fact(target)
    state = _State(givens, domains, max_facts)
    for _key in ('expr', 'a', 'b', 'poly'):
        if isinstance(target.get(_key), dict):
            state.focus.append(decode_poly(target[_key]))
    target_key = _canon(target)
    state.mode = mode
    state.target_vars = _vars_in_fact(target)
    if not state.target_vars:
        for _given in givens:
            state.target_vars |= _vars_in_fact(_given)
    phase8_applicators = [
        _apply_factorization, _apply_gcd_bounds, _apply_gcd_reduce,
        _apply_mod_enum, _apply_valuations, _apply_perfect_powers,
        _apply_coprime_and_gcd_eq, _apply_divides_congruent,
        _apply_substitutions,
    ]
    new_applicators = [
        _apply_ge_domain, _apply_nonzero_posint, _apply_valuation_mod,
        _apply_gcd_reduce_prime, _apply_valuation_ge_of_dvd,
        _apply_dvd_of_pow, _apply_power_allocate, _apply_extract_alloc,
        _apply_quotient_substitute, _apply_contradictions,
    ]
    applicators = phase8_applicators if mode == 'A' else phase8_applicators + new_applicators
    utility = {fn.__name__: 0 for fn in applicators}
    if mode == 'C':
        boost = {
            'perfect_power': ('_apply_power_allocate', '_apply_extract_alloc',
                              '_apply_perfect_powers'),
            'alloc_power': ('_apply_power_allocate', '_apply_extract_alloc'),
            'divides': ('_apply_mod_enum', '_apply_divides_congruent',
                        '_apply_valuation_ge_of_dvd'),
            'valuation_eq': ('_apply_valuations', '_apply_gcd_reduce_prime'),
            'valuation_ge': ('_apply_valuations', '_apply_valuation_ge_of_dvd'),
            'gcd_dvd': ('_apply_gcd_bounds', '_apply_gcd_reduce'),
            'gcd_eq': ('_apply_coprime_and_gcd_eq',),
            'coprime': ('_apply_coprime_and_gcd_eq', '_apply_gcd_bounds'),
            'false': ('_apply_contradictions', '_apply_mod_enum'),
            'congruent': ('_apply_mod_enum', '_apply_divides_congruent'),
        }.get(target.get('kind'), ())
        for name in boost:
            utility[name] = 1000
    last_useful = {fn.__name__: 0 for fn in applicators}
    default_order = {fn.__name__: i for i, fn in enumerate(applicators)}
    rounds = 0
    stats_errors = 0
    while time.monotonic() < deadline and len(state.facts) < max_facts:
        rounds += 1
        added = 0
        if mode == 'A' or rounds % 3 == 0:
            order = list(applicators)
        else:
            order = sorted(applicators,
                           key=lambda fn: (-utility[fn.__name__], default_order[fn.__name__]))
        for applicator in order:
            if mode in ('B', 'C') and rounds % 3 != 0 \
                    and rounds - last_useful[applicator.__name__] > 2:
                continue
            before = len(state.facts)
            try:
                added += applicator(state)
            except Exception:
                stats_errors += 1
            relevant = sum(1 for f in state.facts[before:] if _fact_relevant(f, state))
            utility[applicator.__name__] += relevant
            if relevant:
                last_useful[applicator.__name__] = rounds
            if len(state.facts) >= max_facts or time.monotonic() > deadline:
                break
        if added == 0 and (mode == 'A' or rounds % 3 == 0):
            break
    _weaken_to_target(state, target)
    target_index = next((i for i, f in enumerate(state.facts) if _canon(f) == target_key),
                        None)
    if target_index is None:
        original_vars = set(domains)
        for _given in givens:
            original_vars |= _vars_in_fact(_given)
        target_index = next(
            (i for i, f in enumerate(state.facts)
             if _alpha_match(_normalize_fact(f), target, original_vars)), None)
    kinds = {}
    for fact in state.facts:
        kinds[fact['kind']] = kinds.get(fact['kind'], 0) + 1
    stats = {'facts': len(state.facts), 'rounds': rounds, 'kinds': kinds,
             'elapsed_s': round(time.monotonic() - started, 3), 'applicator_errors': stats_errors}
    if target_index is None:
        return {'status': 'unknown', 'certificate': None, 'stats': stats,
                'derived_facts': state.facts}
    # 提取依赖子图并重编号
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
        new_step = {'rule': step['rule'], 'fact': step['fact'],
                    'premises': [remap.get(p, p) for p in step['premises']],
                    'aux': step['aux']}
        remap[idx] = len(givens) + len(steps)
        steps.append(new_step)
    cert = {'givens': givens, 'domains': domains, 'steps': steps,
            'target': remap[target_index]}
    try:
        ntcheck.verify(cert)
    except Exception as error:
        return {'status': 'unknown', 'certificate': None,
                'stats': {**stats, 'reason': f'内部核验未通过：{error}'},
                'derived_facts': state.facts}
    return {'status': 'proved', 'certificate': cert, 'stats': stats}
