"""通用初等数论推理内核：统一事实表示 + 饱和搜索（第八阶段）。

事实是任意整数多项式之间的等式、整除、同余、互素、gcd 界、
完全幂、素因子赋值、非零断言。搜索器只负责生成候选与调度；
每条事实的加入都先经 ntcheck.derive 复核，证书是步骤子图，
由 ntcheck.verify 独立重放。不含任何针对特定命题的规则。
"""
import time
from fractions import Fraction
from itertools import combinations, product

from . import ntcheck, ntresidue
from .ntfacts import _canon, _normalize_fact
from .proofcheck import decode_poly, encode_poly
from .proofengine import (_coeff_ok, _monomials, _mono_of, _rref_solve,
                          _solve_unique, _vars_of)
from .statement import TooLarge, add, degree_in, mono, mul_unchecked, power, pseudo_divmod, scale

_INT_KINDS = ('int', 'nnint', 'posint')


def _pair_key(a, b):
    import json
    return tuple(sorted([json.dumps(a, sort_keys=True), json.dumps(b, sort_keys=True)]))


class _State:
    def __init__(self, givens, domains, max_facts=300):
        self.max_facts = max_facts
        self.focus = []
        self.target = {}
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
        self.deadline = None
        self._problem_vars = set(domains)
        for _g in givens:
            self._problem_vars |= _vars_in_fact(_g)

    def expired(self):
        return self.deadline is not None and time.monotonic() > self.deadline

    def add(self, rule, premise_indices, aux, claimed, force=False):
        if self.expired():
            return False
        if self.mode == 'C' and not _fact_relevant(claimed, self):
            return False
        derived = ntcheck.derive(rule, [self.facts[i] for i in premise_indices],
                                 aux, self.domains)
        if derived is None or derived != claimed:
            return False
        key = _canon(claimed)
        if key in self.keys or (len(self.facts) >= self.max_facts and not force):
            return False
        self.steps.append({'rule': rule, 'fact': claimed,
                           'premises': list(premise_indices), 'aux': aux})
        self.facts.append(claimed)
        self.keys.add(key)
        if rule in ('extract_root', 'substitute_mod',
                    'extract_alloc_root', 'quotient_substitute'):
            # 见证域只能来自前提的存在性（整数根/商/带余参数），不得信任 aux 自行加强
            self.domains[aux['new_var']] = 'int'
        return True

    def find(self, kind):
        return [(i, f) for i, f in enumerate(self.facts) if f['kind'] == kind]


def _factor_poly(poly, expired=None):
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
            if expired and expired():
                return None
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
    if getattr(state, '_saturate_round', 0) >= 3:
        return 0
    added = 0
    eq_facts = state.find('eq')
    # 来自等式事实: 选一项作 expr, 剩余部分试分解
    for idx, fact in eq_facts:
        if added >= 20 or state.expired():
            return added
        poly = decode_poly(fact['poly'])
        for term, coeff in list(poly.items()):
            expr = {term: -coeff}
            target = add(poly, expr)
            if target == {}:
                continue
            factors = _factor_poly(target, state.expired)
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
        if added >= 20 or state.expired():
            return added
        if decode_poly(expr) == {}:
            continue
        factors = _factor_poly(decode_poly(expr), state.expired)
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
        if fact['kind'] in ('cong_poly', 'gcd_eq_pair'):
            continue  # 不把派生同余式和 gcd 等式再次送入全局试除分解
        for key in ('poly', 'expr', 'a', 'b', 'bound', 'divisor'):
            if key in fact and isinstance(fact[key], dict):
                polys.add(tuple(sorted(fact[key].items())))
        if fact['kind'] == 'eq_factored':
            for factor in fact['factors']:
                polys.add(tuple(sorted(factor.items())))
    return [encode_poly(dict(p)) for p in sorted(polys)]


def _apply_gcd_bounds(state):
    if getattr(state, '_saturate_round', 0) >= 2:
        return 0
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
            if key not in seen and 1 <= max((len(t) for t in p), default=0) <= 3:
                seen.add(key)
                polys.append(p)
    attempts = 0
    # 同一分解式中的因子对优先尝试（结构上最可能产生有用的界）
    factored_pair_keys = set()
    for fact in state.facts:
        if fact['kind'] == 'eq_factored':
            for f1, f2 in combinations(fact['factors'], 2):
                factored_pair_keys.add(tuple(sorted([_canon(f1), _canon(f2)])))

    def _pair_rank(pair):
        key = tuple(sorted([_canon(encode_poly(pair[0])), _canon(encode_poly(pair[1]))]))
        return 0 if key in factored_pair_keys else 1

    ordered_pairs = sorted(combinations(polys, 2), key=_pair_rank)
    for a_poly, b_poly in ordered_pairs:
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
            attempts += 1
            if attempts > 2500 or (attempts % 8 == 0 and state.expired()):
                return added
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
                if added >= 25:
                    return added
    return added


def _apply_gcd_reduce(state):
    added = 0
    import json as _json
    coprime_pairs = {tuple(sorted([_json.dumps(f['a'], sort_keys=True),
                                    _json.dumps(f['b'], sort_keys=True)]))
                     for _i, f in state.find('coprime')}
    for idx, fact in state.find('gcd_dvd'):
        if added >= 20 or state.expired():
            return added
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
            factors = _factor_poly(primitive, state.expired) or [primitive]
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


def _euclid_enabled(kind):
    return kind in ('gcd_dvd', 'gcd_eq_pair', 'gcd_eq', 'coprime', 'cong_poly', 'alloc_power')


def _cong_enabled(kind):
    return kind in ('cong_poly', 'divides')


def _euclid_applicators(kind):
    # 只在目标消费这些事实时展开。否则同余闭包和互素变体会挤占原搜索预算。
    rules = []
    if _euclid_enabled(kind):
        rules.extend((_apply_poly_euclid, _apply_coprime_euclid, _apply_gcd_elim))
    if _cong_enabled(kind):
        rules.append(_apply_cong_poly)
    return rules


def _apply_poly_euclid(state):
    """多项式伪带余除法约化：对候选数对计算带余除式，一次生成三条已核验事实：
    cong_poly（符号同余 scale*dividend ≡ remainder (mod divisor)）、
    gcd_dvd（Bezout 界 gcd(divisor,dividend) | remainder）、
    scale 为 ±1 时的 gcd_eq_pair 符号等式。生成算法只供候选，
    每条事实在加入前都由 ntcheck.derive 按恒等式独立复核。"""
    if getattr(state, '_saturate_round', 0) >= 3:
        return 0
    tried = getattr(state, '_euclid_tried', None)
    if tried is None:
        tried = set()
        state._euclid_tried = tried
    pairs = []
    seen_pairs = set()

    def _push(divisor_enc, dividend_enc):
        key = (_canon(divisor_enc), _canon(dividend_enc))
        if key not in seen_pairs and divisor_enc != dividend_enc:
            seen_pairs.add(key)
            pairs.append((divisor_enc, dividend_enc))

    if state.target.get('kind') in ('gcd_dvd', 'gcd_eq', 'gcd_eq_pair', 'coprime'):
        _push(state.target['a'], state.target['b'])
    if state.target.get('kind') == 'cong_poly':
        _push(state.target['modpoly'], state.target['a'])
    for _idx, fact in state.find('eq_factored'):
        factors = fact['factors']
        for i in range(len(factors)):
            for j in range(len(factors)):
                if i != j:
                    _push(factors[i], factors[j])
    for _idx, fact in state.find('gcd_dvd'):
        # 余式已作为 bound 出现时，继续对 (a, bound) 做下一轮欧几里得步
        _push(fact['a'], fact['bound'])
        _push(fact['b'], fact['bound'])
        _push(fact['bound'], fact['a'])
        _push(fact['bound'], fact['b'])
    collected = []
    for enc in _collect_polys(state):
        poly = decode_poly(enc)
        is_const = set(poly) <= {''}
        if not is_const \
                and max((len(t) for t in poly), default=0) <= 16 \
                and len(poly) <= 60:
            collected.append(enc)
    collected.sort(key=lambda e: (sum(len(t) for t in decode_poly(e)),
                                  len(decode_poly(e))))
    for divisor_enc in collected[:14]:
        for dividend_enc in collected[:14]:
            _push(divisor_enc, dividend_enc)
    added = 0
    for divisor_enc, dividend_enc in pairs:
        if added >= 24 or state.expired():
            return added
        divisor = decode_poly(divisor_enc)
        dividend = decode_poly(dividend_enc)
        if not divisor or not dividend:
            continue
        if any(c.denominator != 1 for c in divisor.values()) \
                or any(c.denominator != 1 for c in dividend.values()):
            continue
        for var in sorted({ch for term in divisor for ch in term}):
            deg_div = degree_in(divisor, var)
            if deg_div < 1 or degree_in(dividend, var) < deg_div:
                continue
            tkey = (_canon(divisor_enc), _canon(dividend_enc), var)
            if tkey in tried:
                continue
            tried.add(tkey)
            try:
                result = pseudo_divmod(dividend, divisor, var)
            except TooLarge:
                continue
            if result is None:
                continue
            scale_poly, quotient, remainder, exponent = result
            if not remainder:
                continue  # 整除情形由 divides_of_multiple/既有规则处理，不产生 gcd 界
            # 只接受有进展的余式：总次数下降，或余式为单项式（主元已消去，
            # 如 (x+y) 整除余因子得 n*y^(n-1) 型单项式）；
            # 避免 (x, x^n+y^n-z^2) 型余式污染后续试除分解
            if len(remainder) > 1 and max((len(t) for t in remainder), default=0) \
                    >= max((len(t) for t in dividend), default=0):
                continue
            if len(remainder) > 60 or len(quotient) > 200:
                continue
            aux = {'dividend': dividend_enc, 'divisor': divisor_enc,
                   'quotient': encode_poly(quotient),
                   'remainder': encode_poly(remainder),
                   'scale': encode_poly(scale_poly),
                   'exponent': exponent, 'var': var}
            lhs = mul_unchecked(scale_poly, dividend)
            claimed_cong = {'kind': 'cong_poly', 'a': encode_poly(lhs),
                            'b': encode_poly(remainder), 'modpoly': divisor_enc}
            if state.add('poly_pseudo_divmod', [], aux, claimed_cong):
                added += 1
            # remainder = scale*dividend - quotient*divisor：Bezout 界
            neg_q = {t: -c for t, c in quotient.items()}
            claimed_bound = {'kind': 'gcd_dvd', 'a': divisor_enc, 'b': dividend_enc,
                             'bound': encode_poly(remainder)}
            aux_bound = {'a': divisor_enc, 'b': dividend_enc,
                         'bound': encode_poly(remainder),
                         'u': encode_poly(neg_q), 'v': encode_poly(scale_poly)}
            if state.add('gcd_bound', [], aux_bound, claimed_bound):
                added += 1
            # scale 为 ±1 时可给更强的符号等式 gcd(divisor,dividend)=gcd(divisor,remainder)
            scale_const = scale_poly.get('', None) if set(scale_poly) <= {''} else None
            if scale_const in (Fraction(1), Fraction(-1)):
                claimed_eq = {'kind': 'gcd_eq_pair', 'a': divisor_enc,
                              'b': dividend_enc, 'c': divisor_enc,
                              'd': encode_poly(remainder)}
                aux_eq = {'a': divisor_enc, 'b': dividend_enc,
                          'mult': encode_poly(neg_q), 'sign': int(scale_const)}
                if state.add('gcd_eq_euclid', [], aux_eq, claimed_eq):
                    added += 1
            if added >= 24:
                return added
    return added


def _apply_cong_poly(state):
    """符号同余的传播：与整除事实互转，以及同模下的加/减/乘/乘方。"""
    added = 0
    for idx, fact in list(state.find('divides')):
        if added >= 24 or state.expired():
            return added
        divisor = decode_poly(fact['divisor'])
        if not divisor or any(c.denominator != 1 for c in divisor.values()):
            continue  # 零模数与非整系数除式被严格排除
        claimed = {'kind': 'cong_poly', 'a': fact['expr'],
                   'b': encode_poly({}), 'modpoly': fact['divisor']}
        if state.add('cong_poly_of_divides', [idx],
                     {'a': fact['expr'], 'b': encode_poly({})}, claimed):
            added += 1
    def _cong_small(fact):
        return all(max((len(t) for t in decode_poly(fact[k])), default=0) <= 16
                   and len(decode_poly(fact[k])) <= 48 for k in ('a', 'b'))

    congs = [(i, f) for i, f in state.find('cong_poly') if _cong_small(f)]
    congs.sort(key=lambda item: (max((len(t) for t in decode_poly(item[1]['a'])),
                                     default=0), item[0]))
    congs = congs[:28]
    for idx, fact in congs:
        if added >= 24 or state.expired():
            return added
        mod = decode_poly(fact['modpoly'])
        if not mod:
            continue
        expr = add(decode_poly(fact['a']), decode_poly(fact['b']), -1)
        claimed = {'kind': 'divides', 'divisor': fact['modpoly'],
                   'expr': encode_poly(expr)}
        if state.add('divides_of_cong_poly', [idx], {}, claimed):
            added += 1
    for (i, fi), (j, fj) in combinations(congs, 2):
        if added >= 24 or state.expired():
            return added
        if decode_poly(fi['modpoly']) != decode_poly(fj['modpoly']):
            continue
        a1, b1 = decode_poly(fi['a']), decode_poly(fi['b'])
        a2, b2 = decode_poly(fj['a']), decode_poly(fj['b'])
        for rule, a_out, b_out in (
                ('cong_poly_add', add(a1, a2), add(b1, b2)),
                ('cong_poly_sub', add(a1, a2, -1), add(b1, b2, -1)),
                ('cong_poly_mul', mul_unchecked(a1, a2), mul_unchecked(b1, b2))):
            claimed = {'kind': 'cong_poly', 'a': encode_poly(a_out),
                       'b': encode_poly(b_out), 'modpoly': fi['modpoly']}
            if state.add(rule, [i, j], {}, claimed):
                added += 1
    for idx, fact in congs:
        if added >= 24 or state.expired():
            return added
        deg_a = max((len(t) for t in decode_poly(fact['a'])), default=0)
        for k in (2, 3):
            if deg_a * k > 32:
                continue
            claimed = {'kind': 'cong_poly',
                       'a': encode_poly(power(decode_poly(fact['a']), k)),
                       'b': encode_poly(power(decode_poly(fact['b']), k)),
                       'modpoly': fact['modpoly']}
            if state.add('cong_poly_pow', [idx], {'power': k}, claimed):
                added += 1
    return added


def _apply_coprime_euclid(state):
    """由 coprime(a,b) 生成欧几里得变形后的互素事实（乘子取常数 ±1 与一次单项式）。"""
    added = 0
    for idx, fact in list(state.find('coprime')):
        if added >= 20 or state.expired():
            return added
        a = decode_poly(fact['a'])
        b = decode_poly(fact['b'])
        if any(c.denominator != 1 for c in a.values()) \
                or any(c.denominator != 1 for c in b.values()):
            continue
        if max((len(t) for t in list(a) + list(b)), default=0) > 8:
            continue
        variables = sorted({ch for t in list(a) + list(b) for ch in t})
        mults = [{'' : Fraction(1)}, {'': Fraction(-1)}]
        for var in variables:
            mults.append(mono(var))
            mults.append(scale(mono(var), Fraction(-1)))
        for mult in mults:
            cand_b = add(b, mul_unchecked(mult, a))
            claimed = {'kind': 'coprime', 'a': fact['a'], 'b': encode_poly(cand_b)}
            if state.add('coprime_euclid', [idx],
                         {'a': fact['a'], 'b': encode_poly(cand_b),
                          'mult': encode_poly(mult)}, claimed):
                added += 1
            cand_a = add(a, mul_unchecked(mult, b))
            claimed2 = {'kind': 'coprime', 'a': encode_poly(cand_a), 'b': fact['b']}
            if state.add('coprime_euclid', [idx],
                         {'a': encode_poly(cand_a), 'b': fact['b'],
                          'mult': encode_poly(mult)}, claimed2):
                added += 1
            if added >= 20:
                return added
    return added


def _bound_factor_candidates(bound, expired):
    """界多项式的候选因子分解 (factor, rest)（乘积恒等式由核验器复核）：
    单项式界的全部单项式因子，以及试除分解得到的因子。"""
    out = []
    seen = set()

    def _push(factor, rest):
        if not factor or not rest:
            return
        key = (tuple(sorted(factor.items())), tuple(sorted(rest.items())))
        if key not in seen and mul_unchecked(factor, rest) == bound:
            seen.add(key)
            out.append((factor, rest))

    if len(bound) == 1:
        (term, coeff), = bound.items()
        if term:
            variables = sorted(set(term))
            total = 1
            for var in variables:
                total *= term.count(var) + 1
            if total <= 256:
                ranges = [range(term.count(v) + 1) for v in variables]
                splits = []
                for exps in product(*ranges):
                    if not any(exps):
                        continue
                    f_term = ''.join(v * e for v, e in zip(variables, exps))
                    r_term = ''.join(v * (term.count(v) - e)
                                     for v, e in zip(variables, exps))
                    splits.append((len(f_term), f_term, r_term))
                splits.sort(reverse=True)
                for _deg, f_term, r_term in splits:
                    _push({f_term: Fraction(1)},
                          {r_term: coeff} if r_term else {'': coeff})
            else:
                _push({term: Fraction(1)}, {'': coeff})
    # 试除分解只对小次数界做：高次界的昂贵试除没有信息增益（单项式候选已覆盖主要情形）
    factors = None
    if 1 < len(bound) <= 12 and max(map(len, bound)) <= 6:
        factors = _factor_poly(bound, expired)
    if factors and len(factors) >= 2:
        for i in range(len(factors)):
            rest = _poly_prod([f for j, f in enumerate(factors) if j != i])
            _push(factors[i], rest)
            _push(rest, factors[i])
    return out


def _apply_gcd_elim(state):
    """用互素性消除 gcd 界/gcd 等式中的冗余因子，并做界的传递与等式传播。"""
    added = 0
    coprime_keys = {}
    cop_list = list(state.find('coprime'))
    for i, f in cop_list:
        coprime_keys[_pair_key(f['a'], f['b'])] = i

    def _power_match(factor, target_encs):
        """找 coprime(target, base) 使 factor == base^k（k>=1）；返回 (idx, base_enc, k)。"""
        f_deg = max((len(t) for t in factor), default=0)
        for ci, cf in cop_list:
            for side_enc, other_enc in ((cf['a'], cf['b']), (cf['b'], cf['a'])):
                if side_enc not in target_encs:
                    continue
                base = decode_poly(other_enc)
                if not base:
                    continue
                prod = base
                k = 1
                while k <= 64:
                    if prod == factor:
                        return ci, encode_poly(base), k
                    if max((len(t) for t in prod), default=0) >= f_deg:
                        break
                    prod = mul_unchecked(prod, base)
                    k += 1
        return None

    # gcd_dvd 界消去冗余因子（常数界已由既有规则处理）
    for idx, fact in list(state.find('gcd_dvd')):
        if added >= 24 or state.expired():
            return added
        bound = decode_poly(fact['bound'])
        if not bound or set(bound) <= {''}:
            continue
        for factor, rest in _bound_factor_candidates(bound, state.expired):
            found = _power_match(factor, (fact['a'], fact['b']))
            if found is None:
                continue
            match, base_enc, power_k = found
            claimed = {'kind': 'gcd_dvd', 'a': fact['a'], 'b': fact['b'],
                       'bound': encode_poly(rest)}
            if state.add('gcd_dvd_elim_coprime_factor', [idx, match],
                         {'factor': encode_poly(factor), 'rest': encode_poly(rest),
                          'base': base_enc, 'power': power_k}, claimed):
                added += 1
                break  # 候选按因子次数降序：取一次最大消除，避免中间界泛滥
    # gcd 界的传递：gcd(a,b)|mid 与 gcd(a,mid)|bound
    bounds = list(state.find('gcd_dvd'))
    for (i, fi), (j, fj) in combinations(bounds, 2):
        if added >= 24 or state.expired():
            return added
        for first, second in ((fi, fj), (fj, fi)):
            if first['a'] == second['a'] and first['bound'] == second['b']:
                claimed = {'kind': 'gcd_dvd', 'a': first['a'], 'b': first['b'],
                           'bound': second['bound']}
                src = i if first is fi else j
                dst = j if first is fi else i
                if state.add('gcd_dvd_trans', [src, dst], {}, claimed):
                    added += 1
    # gcd 等式右端消去冗余因子，并把界/互素沿等式传播
    for idx, fact in list(state.find('gcd_eq_pair')):
        if added >= 24 or state.expired():
            return added
        d_poly = decode_poly(fact['d'])
        if d_poly and not set(d_poly) <= {''}:
            for factor, rest in _bound_factor_candidates(d_poly, state.expired):
                found = _power_match(factor, (fact['c'],))
                if found is None:
                    continue
                match, base_enc, power_k = found
                claimed = {'kind': 'gcd_eq_pair', 'a': fact['a'], 'b': fact['b'],
                           'c': fact['c'], 'd': encode_poly(rest)}
                if state.add('gcd_eq_pair_elim_coprime', [idx, match],
                             {'factor': encode_poly(factor), 'rest': encode_poly(rest),
                              'base': base_enc, 'power': power_k}, claimed):
                    added += 1
                    break  # 同上：每条等式只取一次最大消除
        symm = {'kind': 'gcd_eq_pair', 'a': fact['c'], 'b': fact['d'],
                'c': fact['a'], 'd': fact['b']}
        if state.add('gcd_eq_pair_symm', [idx], {}, symm):
            added += 1
        match = coprime_keys.get(_pair_key(fact['c'], fact['d']))
        if match is not None:
            claimed = {'kind': 'coprime', 'a': fact['a'], 'b': fact['b']}
            if state.add('coprime_of_gcd_eq_pair', [idx, match], {}, claimed):
                added += 1
        for gi, gf in list(state.find('gcd_dvd')):
            if gf['a'] == fact['c'] and gf['b'] == fact['d']:
                claimed = {'kind': 'gcd_dvd', 'a': fact['a'], 'b': fact['b'],
                           'bound': gf['bound']}
                if state.add('gcd_dvd_of_gcd_eq_pair', [idx, gi], {}, claimed):
                    added += 1
    return added


def _poly_prod(polys):
    out = {'': Fraction(1)}
    for p in polys:
        out = mul_unchecked(out, p)
    return out


def _apply_mod_enum(state):
    if getattr(state, '_saturate_round', 0) >= 2:
        return 0
    added = 0
    _int_vars = {v for v, d in state.domains.items() if d in _INT_KINDS}
    eq_facts = state.find('eq')
    eq_polys = []
    eq_indices = []
    _eq_vars = set()
    for _i, fact in eq_facts:
        poly = decode_poly(fact['poly'])
        if any(c.denominator != 1 for c in poly.values()):
            continue
        pvars = set(_vars_of(poly))
        if not pvars <= _int_vars:
            continue  # 混合域等式不进剩余类枚举（核验端亦拒绝非整数域）
        if eq_polys and len(_eq_vars | pvars) > 4:
            continue
        _eq_vars |= pvars
        eq_polys.append(poly)
        eq_indices.append(_i)
    expr_polys = []
    seen_expr = set()

    def _push_expr(poly):
        if not set(_vars_of(poly)) <= _int_vars:
            return
        marker = _canon(encode_poly(poly))
        if marker not in seen_expr:
            seen_expr.add(marker)
            expr_polys.append(poly)

    for fact in state.facts:
        for key in ('expr', 'a', 'b'):
            if key in fact and isinstance(fact[key], dict):
                _push_expr(decode_poly(fact[key]))
        if fact['kind'] == 'eq_factored':
            for factor in fact['factors']:
                _push_expr(decode_poly(factor))
    for poly in state.focus:
        _push_expr(poly)
    variables = sorted({v for poly in eq_polys + expr_polys for v in _vars_of(poly)
                        if state.domains.get(v) in _INT_KINDS})
    if not variables or len(variables) > 4:
        return 0
    # 非等式事实作为剩余类过滤条件传入同一枚举（事实跨模块传递）；
    # 只纳入变量已在枚举变量集合内的事实，避免变量数膨胀。
    _filter_kinds = ('congruent', 'divides', 'not_divides', 'coprime', 'gcd_eq',
                     'valuation_ge', 'valuation_eq')
    filter_facts = []
    filter_indices = []
    seen_filter = set()
    for idx, fact in enumerate(state.facts):
        if fact['kind'] not in _filter_kinds:
            continue
        if not _vars_in_fact(fact) <= set(variables):
            continue
        marker = _canon(fact)
        if marker in seen_filter:
            continue
        seen_filter.add(marker)
        filter_facts.append(fact)
        filter_indices.append(idx)
    eq_indices = eq_indices + filter_indices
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

    _tuples_cache = {}

    def tuples_for(modulus):
        # None 表示过期/超预算跳过（未知），与 []（真空集）严格区分：
        # 空集才可触发 contradiction_mod_enum_empty，None 者只跳过该模数。
        if state.expired():
            return None
        if modulus in _tuples_cache:
            return _tuples_cache[modulus]
        try:
            tuples = ntresidue.nt_legal_tuples(
                eq_polys, variables, modulus, filter_facts,
                deadline=state.deadline, max_assignments=200000)
        except ntresidue.BudgetExceeded:
            tuples = None
        _tuples_cache[modulus] = tuples
        return tuples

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
    # 第一遍：congruent（唯一值）；达上限只跳出本遍，不饿死后续遍
    pass1_done = False
    pass1_added = 0
    for modulus in moduli:
        if pass1_done or state.expired():
            break
        tuples = tuples_for(modulus)
        if tuples is None:
            continue
        if not tuples:
            if filter_facts and state.add(
                    'contradiction_mod_enum_empty', eq_indices,
                    {'enum_modulus': modulus, 'variables': variables},
                    {'kind': 'false'}):
                return added + 1
            continue
        for expr in expr_polys:
            if pass1_done or state.expired():
                break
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
                        pass1_added += 1
                        if pass1_added >= 40:
                            pass1_done = True
                            break
    # 第二遍：not_congruent（限量）
    not_added = 0
    pass2_done = False
    for modulus in moduli:
        if pass2_done or state.expired():
            break
        tuples = tuples_for(modulus)
        if tuples is None or not tuples:
            continue
        for expr in expr_polys:
            if pass2_done or state.expired():
                break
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
                            if not_added >= 25:
                                pass2_done = True
                                break
    # 第三遍：素数存在/排除/非同整除（本遍单独计数，不被前两遍配额饿死）
    pass3_added = 0
    for prime in (2, 3, 5, 7, 11, 13):
        if state.expired():
            return added
        for enum_modulus in (prime, prime * prime):
            if enum_modulus > 27 or enum_modulus ** len(variables) > 200000:
                continue
            ptuples = tuples_for(enum_modulus)
            if ptuples is None or not ptuples:
                continue
            subsets = [tuple([mono(v)]) for v in variables]
            subsets += [tuple(mono(v) for v in pair)
                        for pair in combinations(variables, 2)]
            subsets.append(tuple(mono(v) for v in variables))
            for expr in expr_polys:
                subsets.append((expr,))
            for subset in subsets:
                if state.expired():
                    return added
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
                        pass3_added += 1
                if ok_not_both and len(subset) == 2:
                    claimed = {'kind': 'not_both_divides', 'prime': prime,
                               'exprs': [encode_poly(e) for e in subset]}
                    aux = {'prime': prime, 'enum_modulus': enum_modulus,
                           'exprs': claimed['exprs'], 'variables': variables}
                    if state.add('mod_enum_not_both', eq_indices, aux, claimed):
                        added += 1
                        pass3_added += 1
                if pass3_added >= 25:
                    return added
            for expr in expr_polys:
                if state.expired():
                    return added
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
                        pass3_added += 1
                        if pass3_added >= 25:
                            return added
    return added



def _apply_valuations(state):
    added = 0
    # 预解码快照：对偶循环每对重复解码是主要开销
    decoded = [(i, fact['prime'], decode_poly(fact['expr']), fact['bound'], fact['expr'])
               for i, fact in state.find('valuation_eq')]
    phase_added = 0
    _vcheck = 0
    for (i, pi_, dei, bi, _ei), (j, pj_, dej, bj, _ej) in combinations(decoded, 2):
        if phase_added >= 25:
            break
        _vcheck += 1
        if _vcheck % 32 == 0 and state.expired():
            return added
        if pi_ != pj_:
            continue
        if set(dei) <= {''} and set(dej) <= {''}:
            continue
        if max((len(t) for t in dei), default=0) >= 2 \
                and max((len(t) for t in dej), default=0) >= 2:
            continue
        expr = mul_unchecked(dei, dej)
        if max((len(t) for t in expr), default=0) > 6:
            continue
        if any(abs(c) > 10000 for c in expr.values()):
            continue
        claimed = {'kind': 'valuation_eq', 'prime': pi_,
                   'expr': encode_poly(expr), 'bound': bi + bj}
        if state.add('valuation_product', [i, j], {}, claimed):
            added += 1
            phase_added += 1
    for i, prime_, base, bound_, expr_str in decoded:
        if state.expired():
            return added
        if set(base) <= {''}:
            continue
        if max((len(t) for t in base), default=0) > 4:
            continue
        for k in (2, 3):
            expr = power(base, k)
            if max((len(t) for t in base), default=0) > 3 \
                    or max((len(t) for t in expr), default=0) > 6:
                continue
            if any(abs(c) > 10000 for c in expr.values()):
                continue
            claimed = {'kind': 'valuation_eq', 'prime': prime_,
                       'expr': encode_poly(expr), 'bound': bound_ * k}
            if state.add('valuation_pow', [i], {'power': k}, claimed):
                added += 1
        claimed_ge = {'kind': 'valuation_ge', 'prime': prime_,
                      'expr': expr_str, 'bound': bound_}
        if state.add('valuation_ge_of_eq', [i], {}, claimed_ge):
            added += 1
        claimed_nz = {'kind': 'nonzero', 'poly': expr_str}
        if state.add('nonzero_of_valuation_eq', [i], {}, claimed_nz):
            added += 1
    eq_decoded = [(k, decode_poly(feq['poly'])) for k, feq in state.find('eq')]
    phase_added = 0
    _vcheck = 0
    for (i, pi_, dei, bi, _ei), (j, pj_, dej, bj, _ej) in combinations(decoded, 2):
        if phase_added >= 25:
            break
        _vcheck += 1
        if _vcheck % 32 == 0 and state.expired():
            return added
        if pi_ != pj_:
            continue
        if set(dei) <= {''} and set(dej) <= {''}:
            continue
        if max((len(t) for t in dei), default=0) > 3 \
                and max((len(t) for t in dej), default=0) > 3:
            continue
        for k, eq_poly in eq_decoded:
            c_poly = add(add(eq_poly, dei, 1), dej, 1)
            if max((len(t) for t in c_poly), default=0) > 6:
                continue
            if bi != bj:
                claimed = {'kind': 'valuation_eq', 'prime': pi_,
                           'expr': encode_poly(c_poly),
                           'bound': min(bi, bj)}
                if state.add('valuation_sum_eq', [i, j, k], {}, claimed):
                    added += 1
                    phase_added += 1
            else:
                claimed = {'kind': 'valuation_ge', 'prime': pi_,
                           'expr': encode_poly(c_poly), 'bound': bi}
                if state.add('valuation_ge_sum', [i, j, k], {}, claimed):
                    added += 1
                    phase_added += 1
    return added
def _apply_perfect_powers(state):
    added = 0
    for fi_idx, factored in state.find('eq_factored'):
        if added >= 10 or state.expired():
            return added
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
                # 偶次幂提取须因子非负前提（ge_of_domain 派生事实）
                if int(power_fact['power']) % 2 == 0:
                    ge_match = next((i for i, f in state.find('ge')
                                     if f['poly'] == factored['factors'][index]), None)
                    if ge_match is None:
                        ge_fact = {'kind': 'ge',
                                   'poly': factored['factors'][index]}
                        if state.add('ge_of_domain', [],
                                     {'poly': factored['factors'][index]}, ge_fact):
                            ge_match = next(
                                (i for i, f in state.find('ge')
                                 if f['poly'] == factored['factors'][index]), None)
                    if ge_match is None:
                        continue
                    premise_idx.append(ge_match)
                if state.add('perfect_power_extract', premise_idx,
                             {'factor_index': index}, claimed):
                    added += 1
    for i, fact in state.find('perfect_power'):
        if added >= 10:
            return added
        if added >= 10:
            break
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
        if added >= 20 or state.expired():
            return added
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
        if added >= 20:
            return added
        if fact['residue'] == 0:
            claimed = {'kind': 'divides',
                       'divisor': encode_poly({'': Fraction(fact['modulus'])}),
                       'expr': fact['expr']}
            if state.add('divides_of_congruent', [i], {}, claimed):
                added += 1
    div_facts = state.find('divides')
    for (i, fi), (j, fj) in combinations(div_facts, 2):
        if added >= 20:
            return added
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
        if added >= 20:
            return added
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
        if added >= 8:
            return added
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
                state.add('valuation_ge_of_eq', [i], {'bound': target['bound']}, claimed,
                          force=True)
                return
    if target['kind'] == 'congruent':
        for i, fact in state.find('congruent'):
            if fact['expr'] == target['expr'] \
                    and fact['modulus'] % target['modulus'] == 0 \
                    and fact['residue'] % target['modulus'] == target['residue']:
                state.add('congruent_reduce', [i], {'modulus': target['modulus']},
                          target, force=True)
                return
    if target['kind'] == 'divides':
        for i, fact in state.find('divides'):
            if fact['expr'] != target['expr']:
                continue
            big = decode_poly(fact['divisor'])
            small = decode_poly(target['divisor'])
            if set(big) <= {''} and set(small) <= {''} \
                    and int(big.get('', Fraction(0))) % int(small.get('', Fraction(1))) == 0:
                state.add('divides_weaken', [i], {'divisor': target['divisor']}, target,
                          force=True)
                return



_STRUCTURAL_KINDS = {'eq', 'eq_factored', 'gcd_dvd', 'perfect_power', 'alloc_power',
                     'valuation_eq', 'valuation_ge', 'coprime', 'gcd_eq', 'false',
                     'cong_poly', 'gcd_eq_pair'}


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
    # 桥接事实可能只涉及问题变量的子集（如 ge(x^2) 在目标 ge(y) 中经手）：
    # 相关域放宽为全部问题变量，仍排除新引入变量的无关事实。
    allowed = state.target_vars | getattr(state, '_problem_vars', set())
    return bool(_vars_in_fact(fact) & allowed)


def _fresh_name(used):
    for ch in 'tuvwxyzabcdefghijklmnopqrs':
        if ch not in used:
            return ch
    return None


def _apply_ge_domain(state):
    added = 0
    for poly_str in _collect_polys(state):
        if added >= 12:
            break
        poly = decode_poly(poly_str)
        if not poly or not _coeff_ok(poly, state.domains):
            continue
        claimed = {'kind': 'ge', 'poly': poly_str}
        if state.add('ge_of_domain', [], {'poly': poly_str}, claimed):
            added += 1
    return added




def _apply_ge_square(state):
    added = 0
    roots = []
    seen = set()
    for poly_str in _collect_polys(state):
        poly = decode_poly(poly_str)
        if not poly or len(poly) > 3 or max((len(t) for t in poly), default=0) > 3:
            continue
        marker = _canon(encode_poly(poly))
        if marker not in seen:
            seen.add(marker)
            roots.append(poly)
    variables = sorted({v for t in [decode_poly(s) for s in _collect_polys(state)]
                        for term in t for v in set(term)})
    for v in variables:
        roots.append(mono(v))
    for root in roots:
        if added >= 12:
            break
        expr = power(root, 2)
        if max((len(t) for t in expr), default=0) > 6:
            continue
        claimed = {'kind': 'ge', 'poly': encode_poly(expr)}
        if state.add('ge_of_square', [], {'root': encode_poly(root)}, claimed):
            added += 1
    return added


def _apply_ge_of_ge_eq(state):
    added = 0
    collected = {_canon(p) for p in _collect_polys(state)}
    collected.update(_canon(encode_poly(p)) for p in state.focus)
    for gi, ge_fact in state.find('ge'):
        if added >= 20:
            return added
        p_poly = decode_poly(ge_fact['poly'])
        for ei, eq_fact in state.find('eq'):
            if added >= 20:
                return added
            e_poly = decode_poly(eq_fact['poly'])
            for sign in (1, -1):
                q_poly = add(p_poly, e_poly, sign)
                if not q_poly or _canon(encode_poly(q_poly)) not in collected:
                    continue
                claimed = {'kind': 'ge', 'poly': encode_poly(q_poly)}
                if state.add('ge_of_ge_eq', [gi, ei], {'sign': sign}, claimed):
                    added += 1
    return added

def _missing_allocation_bound(state):
    """只在目标因式所在的分解还缺常数 gcd 界时，调度欧几里得扩展。"""
    pairs = {_pair_key(a, b)
             for _, fact in state.find('eq_factored')
             if state.target['expr'] in fact['factors']
             for a, b in combinations(fact['factors'], 2)}
    if not pairs:
        return False
    for _, fact in state.find('gcd_dvd'):
        bound = decode_poly(fact['bound'])
        if set(bound) == {''} and bound[''].denominator == 1:
            pairs.discard(_pair_key(fact['a'], fact['b']))
    return bool(pairs)


def _apply_power_allocate(state):
    added = 0
    for fi, factored in state.find('eq_factored'):
        if state.expired():
            return added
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
                            if set(bound_poly) == {''} and bound_poly[''].denominator == 1:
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
                        if vf['prime'] == prime and vf['expr'] in factors \
                                and vf['modulus'] > 0 and vf['modulus'] % k == 0:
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
                # 加入相关赋值前提（valuation_mod 必须一并传入，否则核验器
                # 无法看到把它唯一化所依据的剩余类）
                for vi, vf in (state.find('valuation_mod') + state.find('valuation_eq')
                               + state.find('valuation_ge')):
                    if vf['kind'] == 'valuation_mod' and (vf['modulus'] <= 0 or vf['modulus'] % k):
                        continue
                    if vf['prime'] in bad_primes and vf['expr'] in factors \
                            and vi not in premises:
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
        if added >= 8:
            return added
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
        if added >= 15 or state.expired():
            return added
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


def _apply_residue_obstruction(state):
    """二次型非剩余障碍桥接：仅 C 模式且目标为 false 时调用 qshift 搜索。

    gamma 由当前可翻译事实按原顺序构成（下标即所引前提），搜索成功后
    经 ntcheck.derive 独立重放才加入 false 事实。同一 gamma 不重复
    搜索，实际搜索至多两次且每次不超 0.5 秒；门控见 qshift_bridge。
    """
    if state.mode != 'C' or not getattr(state, '_qshift_target_false', False):
        return 0
    if getattr(state, '_qshift_attempts', 0) >= 2 or state.expired():
        return 0
    from . import qshift_bridge as bridge
    from .qformula import FalseF, free_vars as _free_vars
    gamma, indices = bridge.gamma_from_nt_facts(state.facts)
    sig = indices
    if sig == getattr(state, '_qshift_sig', None) or not gamma:
        return 0
    state._qshift_sig = sig
    if len(gamma) > 32:
        return 0
    variables = sorted({v for f in gamma for v in _free_vars(f)})
    domain = bridge.nt_domain(state.domains, variables)
    if domain is None or not bridge.applicable(gamma, FalseF(), domain):
        return 0
    state._qshift_attempts = getattr(state, '_qshift_attempts', 0) + 1
    deadline = time.monotonic() + 0.5
    if state.deadline is not None:
        deadline = min(deadline, state.deadline)
    if time.monotonic() >= deadline:
        return 0
    node = bridge.propose(gamma, FalseF(), domain, deadline=deadline)
    if node is None:
        return 0
    import copy as _copy
    return 1 if state.add('residue_obstruction', list(indices),
                          {'node': _copy.deepcopy(node)}, {'kind': 'false'}) else 0


def _poly_power_root(poly, k):
    if len(poly) != 1:
        return None
    (term, coeff), = poly.items()
    if any(term.count(v) % k for v in set(term)):
        return None
    if coeff.denominator != 1 or coeff < 0:
        return None
    # 整数精确判定：二分求 k 次根（线性扫描在大系数上不可接受）
    n = int(coeff)
    lo, hi = 0, 1 << (n.bit_length() // k + 2)
    root_coeff = None
    while lo <= hi:
        mid = (lo + hi) // 2
        p = mid ** k
        if p == n:
            root_coeff = mid
            break
        if p < n:
            lo = mid + 1
        else:
            hi = mid - 1
    if root_coeff is None:
        return None
    root_term = ''.join(sorted(ch * (term.count(ch) // k) for ch in set(term)))
    return {root_term: Fraction(root_coeff)} if root_term else {'': Fraction(root_coeff)}


def _apply_dvd_of_pow(state):
    added = 0
    for idx, fact in state.find('divides'):
        if added >= 15:
            return added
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
        if added >= 8:
            return added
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
    vmods = state.find('valuation_mod')
    for (i, fi), (j, fj) in combinations(vmods, 2):
        if fi['prime'] == fj['prime'] and fi['expr'] == fj['expr'] \
                and fi['modulus'] == fj['modulus'] \
                and fi['residue'] % fi['modulus'] != fj['residue'] % fj['modulus']:
            if state.add('contradiction_valuation_mod', [i, j], {}, {'kind': 'false'}):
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



def _rename_vars(fact, mapping):
    out = {}
    for key, value in fact.items():
        if key in ('poly', 'expr', 'a', 'b', 'c', 'd', 'bound', 'divisor', 'value', 'modpoly') \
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
        if added >= 12:
            break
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
        if added >= 20:
            return added
        for modulus in (2, 3):
            claimed = {'kind': 'valuation_mod', 'prime': fact['prime'],
                       'expr': fact['expr'], 'modulus': modulus,
                       'residue': fact['bound'] % modulus}
            if state.add('valuation_mod_of_eq', [idx], {'modulus': modulus}, claimed):
                added += 1
    return added


def _apply_perfect_power_of_pow(state):
    added = 0
    expr_strs = _collect_polys(state) + [encode_poly(p) for p in state.focus]
    for expr_str in expr_strs:
        poly = decode_poly(expr_str)
        if not _vars_of(poly):
            continue
        for k in (2, 3):
            root = _poly_power_root(poly, k)
            if root is None:
                continue
            claimed = {'kind': 'perfect_power', 'expr': expr_str, 'power': k}
            if state.add('perfect_power_of_pow', [],
                         {'expr': expr_str, 'power': k, 'root': encode_poly(root)}, claimed):
                added += 1
                if added >= 10:
                    return added
    return added


def _state_primes(state):
    from .ntcheck import _prime_factors
    primes = set()
    for fact in state.facts:
        if fact['kind'] in ('valuation_eq', 'valuation_ge', 'valuation_mod'):
            primes.add(int(fact['prime']))
        for key in ('divisor', 'bound', 'value', 'constant'):
            value = fact.get(key)
            if isinstance(value, dict) and set(value) <= {''}:
                try:
                    primes.update(_prime_factors(int(decode_poly(value)[''])))
                except Exception:
                    pass
    return sorted(p for p in primes if p > 1)


def _apply_valuation_bridges(state):
    added = 0
    from .ntcheck import _is_prime, _prime_factors, _vp_int
    cap = 24
    # 常数赋值
    for prime in _state_primes(state):
        if added >= cap:
            return added
        if not _is_prime(prime):
            continue
        for value in (prime, -prime, prime * prime, -(prime * prime)):
            claimed = {'kind': 'valuation_eq', 'prime': prime,
                       'expr': encode_poly({'': Fraction(value)}),
                       'bound': _vp_int(value, prime)}
            if state.add('valuation_eq_of_constant', [],
                         {'prime': prime, 'value': value}, claimed):
                added += 1
    # 互素 + 和被整除 -> 某一式不被整除
    for ci, cop in state.find('coprime'):
        if added >= cap:
            return added
        a_poly, b_poly = decode_poly(cop['a']), decode_poly(cop['b'])
        for di, div in state.find('divides'):
            divisor = decode_poly(div['divisor'])
            if set(divisor) != {''}:
                continue
            d = int(divisor[''])
            if d <= 1 or decode_poly(div['expr']) != add(a_poly, b_poly):
                continue
            for which, target in ((0, cop['a']), (1, cop['b'])):
                claimed = {'kind': 'not_divides',
                           'divisor': encode_poly({'': Fraction(d)}), 'expr': target}
                if state.add('not_divides_of_coprime_add', [ci, di],
                             {'prime': d, 'which': which}, claimed):
                    added += 1
    # 不整除 + 非零 -> 赋值 0
    nonzero_by_poly = {_canon(f['poly']): i for i, f in state.find('nonzero')}
    for ni, nd in state.find('not_divides'):
        if added >= cap:
            return added
        divisor = decode_poly(nd['divisor'])
        if set(divisor) != {''}:
            continue
        d = int(divisor[''])
        if not _is_prime(d) or _canon(nd['expr']) not in nonzero_by_poly:
            continue
        expr_poly = decode_poly(nd['expr'])
        if len(expr_poly) > 3 or max((len(t) for t in expr_poly), default=0) > 3:
            continue
        claimed = {'kind': 'valuation_eq', 'prime': d, 'expr': nd['expr'], 'bound': 0}
        if state.add('valuation_eq_zero_of_not_divides',
                     [ni, nonzero_by_poly[_canon(nd['expr'])]], {}, claimed):
            added += 1
    # 赋值下界 + 下一幂不整除 -> 赋值等式
    nd_by = {}
    for ni, nd in state.find('not_divides'):
        nd_by.setdefault((_canon(nd['expr']), _canon(nd['divisor'])), ni)
    for gi, ge in state.find('valuation_ge'):
        if added >= cap:
            return added
        prime = int(ge['prime'])
        key = (_canon(ge['expr']),
               _canon(encode_poly({'': Fraction(prime ** (int(ge['bound']) + 1))})))
        if key not in nd_by:
            continue
        claimed = {'kind': 'valuation_eq', 'prime': prime, 'expr': ge['expr'],
                   'bound': int(ge['bound'])}
        if state.add('valuation_eq_of_ge_not_dvd', [gi, nd_by[key]], {}, claimed):
            added += 1
    # 取负（仅小式，避免为每个大式生成镜像事实）
    for vi, vf in state.find('valuation_eq'):
        if added >= cap:
            return added
        base_poly = decode_poly(vf['expr'])
        if len(base_poly) > 5 or max((len(t) for t in base_poly), default=0) > 4:
            continue
        neg = {t: -c for t, c in base_poly.items()}
        claimed = {'kind': 'valuation_eq', 'prime': vf['prime'],
                   'expr': encode_poly(neg), 'bound': vf['bound']}
        if state.add('valuation_neg', [vi], {}, claimed):
            added += 1
    # 同余残数非零 -> 不整除
    for _i, fact in state.find('congruent'):
        if added >= cap:
            return added
        modulus = int(fact['modulus'])
        for d in range(2, modulus + 1):
            if modulus % d == 0 and int(fact['residue']) % d != 0:
                claimed = {'kind': 'not_divides',
                           'divisor': encode_poly({'': Fraction(d)}), 'expr': fact['expr']}
                if state.add('not_divides_of_congruent', [_i], {'prime': d}, claimed):
                    added += 1
    return added


def _apply_valuation_ge_bridges(state):
    added = 0
    cap = 16
    ge_facts = state.find('valuation_ge')
    collected = {_canon(p) for p in _collect_polys(state)}
    collected.update(_canon(encode_poly(p)) for p in state.focus)
    factor_keys = {_canon(f) for _i, factored in state.find('eq_factored')
                   for f in factored['factors']}
    # 先做恒等和式（收束规则），再做幂/乘积的展开规则，避免配额被展开填满
    for gi, ge in ge_facts:
        if added >= cap:
            return added
        for ei, ef in state.find('valuation_eq'):
            if ef['prime'] != ge['prime'] or int(ge['bound']) <= int(ef['bound']):
                continue
            total = add(decode_poly(ge['expr']), decode_poly(ef['expr']))
            if _canon(encode_poly(total)) not in collected or not total:
                continue
            if max((len(t) for t in total), default=0) > 8:
                continue
            claimed = {'kind': 'valuation_eq', 'prime': ge['prime'],
                       'expr': encode_poly(total), 'bound': ef['bound']}
            if state.add('valuation_eq_of_ge_and_eq_sum', [gi, ei],
                         {'expr': encode_poly(total)}, claimed):
                added += 1
    for gi, ge in ge_facts:
        if added >= cap:
            return added
        base = decode_poly(ge['expr'])
        if max((len(t) for t in base), default=0) > 3:
            continue
        for k in (2, 3):
            expr = power(base, k)
            if max((len(t) for t in expr), default=0) > 6:
                continue
            if any(abs(c) > 10000 for c in expr.values()):
                continue
            if _canon(encode_poly(expr)) not in collected \
                    and _canon(ge['expr']) not in factor_keys \
                    and len(base) != 1:
                continue
            claimed = {'kind': 'valuation_ge', 'prime': ge['prime'],
                       'expr': encode_poly(expr), 'bound': int(ge['bound']) * k}
            if state.add('valuation_ge_pow', [gi], {'power': k}, claimed):
                added += 1
    for (i, fi), (j, fj) in combinations(ge_facts, 2):
        if added >= cap:
            return added
        if fi['prime'] != fj['prime']:
            continue
        expr = mul_unchecked(decode_poly(fi['expr']), decode_poly(fj['expr']))
        if max((len(t) for t in expr), default=0) > 6:
            continue
        if _canon(encode_poly(expr)) not in collected:
            continue
        claimed = {'kind': 'valuation_ge', 'prime': fi['prime'],
                   'expr': encode_poly(expr),
                   'bound': int(fi['bound']) + int(fj['bound'])}
        if state.add('valuation_ge_product', [i, j], {}, claimed):
            added += 1
    return added


def _apply_divides_congruent_bridges(state):
    added = 0
    cap = 20
    collected = {_canon(p) for p in _collect_polys(state)}
    collected.update(_canon(encode_poly(p)) for p in state.focus)

    def _small(expr):
        return expr and len(expr) <= 4 \
            and max((len(t) for t in expr), default=0) <= 4

    div_facts = state.find('divides')
    for (i, fi), (j, fj) in combinations(div_facts, 2):
        if added >= cap:
            return added
        if fi['divisor'] != fj['divisor']:
            continue
        expr = add(decode_poly(fi['expr']), decode_poly(fj['expr']), -1)
        if not _small(expr):
            continue
        claimed = {'kind': 'divides', 'divisor': fi['divisor'], 'expr': encode_poly(expr)}
        if state.add('divides_sub', [i, j], {}, claimed):
            added += 1
    const_divisors = sorted({decode_poly(f['divisor'])[''] for _i, f in div_facts
                             if set(decode_poly(f['divisor'])) == {''}})
    for expr_str in _collect_polys(state):
        if added >= cap:
            return added
        poly = decode_poly(expr_str)
        if not _small(poly) or any(c.denominator != 1 for c in poly.values()):
            continue
        for d in const_divisors:
            if d == 0 or any(int(c) % int(d) for c in poly.values()):
                continue
            quotient = {t: c / d for t, c in poly.items()}
            claimed = {'kind': 'divides', 'divisor': encode_poly({'': d}),
                       'expr': expr_str}
            if state.add('divides_of_multiple', [],
                         {'divisor': encode_poly({'': d}), 'expr': expr_str,
                          'factor': encode_poly(quotient)}, claimed):
                added += 1
    factor_polys = []
    factored_keys = set()
    for _i, factored in state.find('eq_factored'):
        factor_polys.extend(decode_poly(f) for f in factored['factors'])
        factored_keys.update(_canon(f) for f in factored['factors'])
    variables = sorted({v for _i, f in div_facts for v in _vars_in_fact(f)})
    factor_polys.extend(mono(v) for v in variables)
    for di, div in div_facts:
        if added >= cap:
            return added
        base = decode_poly(div['expr'])
        for factor in factor_polys:
            expr = mul_unchecked(base, factor)
            if not _small(expr):
                continue
            if _canon(encode_poly(expr)) not in collected \
                    and _canon(encode_poly(factor)) not in factored_keys:
                continue
            claimed = {'kind': 'divides', 'divisor': div['divisor'],
                       'expr': encode_poly(expr)}
            if state.add('divides_mul', [di], {'factor': encode_poly(factor)}, claimed):
                added += 1
                if added >= cap:
                    return added
    cong_facts = state.find('congruent')
    by_modulus = {}
    for idx, fact in cong_facts:
        by_modulus.setdefault(fact['modulus'], []).append((idx, fact))
    for modulus, group in by_modulus.items():
        for (i, fi), (j, fj) in combinations(group, 2):
            if added >= cap:
                return added
            prod_expr = mul_unchecked(decode_poly(fi['expr']), decode_poly(fj['expr']))
            if _small(prod_expr) and _canon(encode_poly(prod_expr)) in collected:
                claimed = {'kind': 'congruent', 'expr': encode_poly(prod_expr),
                           'modulus': modulus,
                           'residue': (fi['residue'] * fj['residue']) % modulus}
                if state.add('congruent_mul', [i, j], {}, claimed):
                    added += 1
            if added >= cap:
                return added
            diff_expr = add(decode_poly(fi['expr']), decode_poly(fj['expr']), -1)
            if _small(diff_expr) and _canon(encode_poly(diff_expr)) in collected:
                claimed = {'kind': 'congruent', 'expr': encode_poly(diff_expr),
                           'modulus': modulus,
                           'residue': (fi['residue'] - fj['residue']) % modulus}
                if state.add('congruent_sub', [i, j], {}, claimed):
                    added += 1
    return added


def _apply_valuation_mod_bridges(state):
    added = 0
    cap = 16
    nonzero_by_poly = {_canon(f['poly']): i for i, f in state.find('nonzero')}
    # 同轮内刚由恒等和式等规则得到的赋值等式，其非零事实可能尚未由
    # _apply_valuations 补齐；在此当场补齐（仅限分解因子，限额内生效）。
    factor_canons = {_canon(f) for _i, fd in state.find('eq_factored')
                     for f in fd['factors']}
    for vi, vf in state.find('valuation_eq'):
        if _canon(vf['expr']) not in factor_canons:
            continue
        if _canon(vf['expr']) in nonzero_by_poly:
            continue
        claimed_nz = {'kind': 'nonzero', 'poly': vf['expr']}
        if state.add('nonzero_of_valuation_eq', [vi], {}, claimed_nz):
            nonzero_by_poly[_canon(vf['expr'])] = len(state.facts) - 1
            added += 1
            if added >= cap:
                return added
    mod_facts = state.find('valuation_mod')
    for fi_idx, factored in state.find('eq_factored'):
        if added >= cap:
            return added
        for pi, power_fact in state.find('perfect_power'):
            if power_fact['expr'] != factored['expr']:
                continue
            k = int(power_fact['power'])
            factors = factored['factors']
            if any(_canon(f) not in nonzero_by_poly for f in factors):
                continue
            for prime in _state_primes(state):
                for index in range(len(factors)):
                    premises = [fi_idx, pi, nonzero_by_poly[_canon(factors[index])]]
                    usable = True
                    for other in factors:
                        if other == factors[index] and factors.count(other) == 1:
                            continue
                        match = next((vi for vi, vf in mod_facts + state.find('valuation_eq')
                                      if vf['prime'] == prime
                                      and vf['expr'] == other
                                      and (vf['kind'] == 'valuation_eq'
                                           or (vf['kind'] == 'valuation_mod'
                                               and vf['modulus'] == k))), None)
                        nz = nonzero_by_poly.get(_canon(other))
                        if match is None or nz is None:
                            usable = False
                            break
                        premises.extend([match, nz])
                    if not usable:
                        continue
                    # 重复因子情形下承重前提可能重复，核验器按类型查找，可接受；
                    # 目标因子本身的 nonzero 已在 premises 中。
                    claimed = {'kind': 'valuation_mod', 'prime': prime,
                               'expr': factors[index], 'modulus': k, 'residue': 0}
                    derived = ntcheck.derive('valuation_mod_of_factored_power',
                                             [state.facts[x] for x in premises],
                                             {'prime': prime, 'factor_index': index,
                                              'modulus': k}, state.domains)
                    if derived is None:
                        continue
                    claimed = derived
                    if state.add('valuation_mod_of_factored_power', premises,
                                 {'prime': prime, 'factor_index': index, 'modulus': k},
                                 claimed):
                        added += 1
                        if added >= cap:
                            return added
    for (i, fi), (j, fj) in combinations(mod_facts, 2):
        if added >= cap:
            return added
        if fi['prime'] != fj['prime'] or fi['modulus'] != fj['modulus']:
            continue
        if _canon(fi['expr']) not in nonzero_by_poly \
                or _canon(fj['expr']) not in nonzero_by_poly:
            continue
        expr = mul_unchecked(decode_poly(fi['expr']), decode_poly(fj['expr']))
        if max((len(t) for t in expr), default=0) > 8:
            continue
        claimed = {'kind': 'valuation_mod', 'prime': fi['prime'],
                   'expr': encode_poly(expr), 'modulus': fi['modulus'],
                   'residue': (fi['residue'] + fj['residue']) % fi['modulus']}
        if state.add('valuation_mod_of_product',
                     [i, j, nonzero_by_poly[_canon(fi['expr'])],
                      nonzero_by_poly[_canon(fj['expr'])]], {}, claimed):
            added += 1
    return added


def _apply_coprime_bridges(state):
    added = 0
    for gi, gf in state.find('gcd_eq'):
        value = decode_poly(gf['value'])
        if set(value) == {''} and value[''] == 1:
            claimed = {'kind': 'coprime', 'a': gf['a'], 'b': gf['b']}
            if state.add('coprime_of_gcd_eq_one', [gi], {}, claimed):
                added += 1
    for ci, cop in state.find('coprime'):
        claimed = {'kind': 'gcd_dvd', 'a': cop['a'], 'b': cop['b'],
                   'bound': encode_poly({'': Fraction(1)})}
        if state.add('gcd_dvd_of_coprime', [ci], {}, claimed):
            added += 1
    minimal_polys = {tuple(sorted(decode_poly(f['poly']).items()))
                     for _i, f in state.find('minimal_solution')}
    if minimal_polys:
        for ei, ef in state.find('eq'):
            poly = decode_poly(ef['poly'])
            if tuple(sorted(poly.items())) not in minimal_polys or not poly:
                continue
            degrees = {len(t) for t in poly}
            if len(degrees) != 1:
                continue
            e = degrees.pop()
            variables = sorted(_vars_of(poly))
            mi = next((i for i, f in state.find('minimal_solution')
                       if decode_poly(f['poly']) == poly), None)
            if mi is None:
                continue
            for a_var in variables:
                for b_var in variables:
                    if a_var == b_var:
                        continue
                    for c_var in variables:
                        if c_var in (a_var, b_var):
                            continue
                        claimed = {'kind': 'coprime',
                                   'a': encode_poly({a_var: Fraction(1)}),
                                   'b': encode_poly({b_var: Fraction(1)})}
                        premise_idx = [ei, mi]
                        _mf = state.facts[mi]
                        _ok = True
                        for _cf in _mf.get('constraints') or []:
                            _target = _canon(_normalize_fact(_cf))
                            _j = next((ii for ii, _f in enumerate(state.facts)
                                       if _canon(_f) == _target), None)
                            if _j is None:
                                _ok = False
                                break
                            premise_idx.append(_j)
                        if _ok and state.add('coprime_of_minimal_solution', premise_idx,
                                             {'a': a_var, 'b': b_var, 'c': c_var, 'exponent': e},
                                             claimed):
                            added += 1
    return added


def bidirectional_rules(kind):
    """双向搜索所用的前向规则，按原调度次序生成。"""
    return _euclid_applicators(kind) + [
        _apply_factorization, _apply_gcd_bounds, _apply_gcd_reduce,
        _apply_gcd_reduce_prime, _apply_ge_domain, _apply_nonzero_posint,
        _apply_mod_enum, _apply_valuation_bridges, _apply_valuation_ge_bridges,
        _apply_valuations, _apply_dvd_of_pow, _apply_valuation_mod, _apply_valuation_mod_bridges,
        _apply_valuation_ge_of_dvd, _apply_perfect_powers,
        _apply_power_allocate, _apply_extract_alloc, _apply_coprime_and_gcd_eq,
        _apply_divides_congruent, _apply_substitutions, _apply_quotient_substitute,
        _apply_perfect_power_of_pow, _apply_divides_congruent_bridges,
        _apply_ge_square, _apply_ge_of_ge_eq, _apply_coprime_bridges,
        _apply_contradictions,
    ]


def prove_fact(target, givens, domains, time_budget=20.0, max_facts=800, mode='A'):
    started = time.monotonic()
    deadline = started + time_budget
    givens = [_normalize_fact(g) for g in givens]
    target = _normalize_fact(target)
    state = _State(givens, domains, max_facts)
    state.deadline = deadline
    for _key in ('expr', 'a', 'b', 'poly'):
        if isinstance(target.get(_key), dict):
            state.focus.append(decode_poly(target[_key]))
    target_key = _canon(target)
    state.mode = mode
    state.target = target
    state._qshift_target_false = target.get('kind') == 'false'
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
        _apply_perfect_power_of_pow, _apply_valuation_bridges,
        _apply_valuation_ge_bridges, _apply_divides_congruent_bridges,
        _apply_valuation_mod_bridges, _apply_coprime_bridges,
        _apply_ge_square, _apply_ge_of_ge_eq, _apply_residue_obstruction,
    ]
    # mode='A' 是第八阶段历史对照（仅 phase8 规则）；mode='F' 与 B/C/D
    # 共享全部当前规则，仅关闭相关性过滤/效用调度/跳过，即纯前向策略本身。
    # 桥接 applicator 插入相位 8 赋值传播之前：其前提（常数/零赋值）须先于
    # 乘积链就绪，否则轮次被乘积链的中间事实耗尽。
    if mode == 'A':
        applicators = phase8_applicators
    else:
        _bridge_mid = [_apply_valuation_bridges, _apply_valuation_ge_bridges]
        _bridge_rest = [fn for fn in new_applicators if fn not in _bridge_mid]
        applicators = (_euclid_applicators(target.get('kind'))
                       + phase8_applicators[:4] + _bridge_mid
                       + phase8_applicators[4:] + _bridge_rest)
    if mode == 'C' and target.get('kind') == 'false' \
            and _apply_residue_obstruction in applicators:
        # 首轮先以初始事实构成的 gamma 试一次障碍搜索，避免其他规则
        # 饱和出大量事实后 gamma 超限；失败后至多再试一次（见 applicator）。
        applicators.remove(_apply_residue_obstruction)
        applicators.insert(0, _apply_residue_obstruction)
    utility = {fn.__name__: 0 for fn in applicators}
    if mode == 'C':
        boost = {
            'perfect_power': ('_apply_power_allocate', '_apply_extract_alloc',
                              '_apply_perfect_powers', '_apply_valuation_mod_bridges'),
            'alloc_power': ('_apply_poly_euclid', '_apply_coprime_euclid', '_apply_gcd_elim',
                            '_apply_power_allocate', '_apply_extract_alloc',
                            '_apply_valuation_mod_bridges', '_apply_valuation_bridges',
                            '_apply_valuation_ge_bridges'),
            'divides': ('_apply_mod_enum', '_apply_divides_congruent',
                        '_apply_valuation_ge_of_dvd', '_apply_cong_poly'),
            'valuation_eq': ('_apply_valuations', '_apply_gcd_reduce_prime',
                             '_apply_valuation_bridges', '_apply_valuation_ge_bridges'),
            'valuation_ge': ('_apply_valuations', '_apply_valuation_ge_of_dvd',
                             '_apply_valuation_ge_bridges'),
            'valuation_mod': ('_apply_valuation_mod_bridges', '_apply_valuations',
                              '_apply_valuation_bridges', '_apply_valuation_ge_bridges'),
            'gcd_dvd': ('_apply_gcd_bounds', '_apply_gcd_reduce', '_apply_coprime_bridges',
                        '_apply_poly_euclid', '_apply_gcd_elim', '_apply_coprime_euclid'),
            'gcd_eq': ('_apply_coprime_and_gcd_eq', '_apply_divides_congruent_bridges',
                       '_apply_poly_euclid', '_apply_gcd_elim'),
            'gcd_eq_pair': ('_apply_poly_euclid', '_apply_gcd_elim', '_apply_coprime_euclid'),
            'cong_poly': ('_apply_poly_euclid', '_apply_cong_poly'),
            'coprime': ('_apply_coprime_and_gcd_eq', '_apply_gcd_bounds',
                        '_apply_coprime_bridges', '_apply_valuation_bridges',
                        '_apply_coprime_euclid', '_apply_poly_euclid', '_apply_gcd_elim'),
            'false': ('_apply_residue_obstruction', '_apply_contradictions',
                      '_apply_mod_enum'),
            'congruent': ('_apply_mod_enum', '_apply_divides_congruent'),
        }.get(target.get('kind'), ())
        for name in boost:
            utility[name] = 1000
    last_useful = {fn.__name__: 0 for fn in applicators}
    default_order = {fn.__name__: i for i, fn in enumerate(applicators)}
    rounds = 0
    stats_errors = 0
    error_kinds = {}
    while time.monotonic() < deadline and len(state.facts) < max_facts:
        rounds += 1
        added = 0
        if mode in ('A', 'F'):
            order = list(applicators)
        else:
            # 每轮都按效用排序（目标相关 applicator 优先），
            # %3==0 的轮次仅取消跳过逻辑，不取消优先级。
            order = sorted(applicators,
                           key=lambda fn: (-utility[fn.__name__], default_order[fn.__name__]))
        for applicator in order:
            # alloc_power 直接消费因式对的常数界。无关的同余闭包会耗尽事实预算。
            if (mode == 'C' and target.get('kind') == 'alloc_power'
                    and applicator in (_apply_poly_euclid, _apply_coprime_euclid, _apply_gcd_elim)
                    and not _missing_allocation_bound(state)):
                continue
            if mode in ('B', 'C') and rounds % 3 != 0 \
                    and rounds - last_useful[applicator.__name__] > 2:
                continue
            before = len(state.facts)
            try:
                added += applicator(state)
            except Exception as exc:
                stats_errors += 1
                error_kinds[applicator.__name__] = {
                    'count': error_kinds.get(applicator.__name__, {}).get('count', 0) + 1,
                    'exception': type(exc).__name__}
            relevant = sum(1 for f in state.facts[before:] if _fact_relevant(f, state))
            utility[applicator.__name__] += relevant
            if relevant:
                last_useful[applicator.__name__] = rounds
            if target_key in state.keys:
                break
            if len(state.facts) >= max_facts or time.monotonic() > deadline:
                break
        _weaken_to_target(state, target)
        if target_key in state.keys:
            break
        if added == 0 and (mode in ('A', 'F') or rounds % 3 == 0):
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
    _elapsed = time.monotonic() - started
    stats = {'facts': len(state.facts), 'rounds': rounds, 'kinds': kinds,
             'elapsed_s': round(_elapsed, 3), 'applicator_errors': stats_errors,
             'applicator_error_kinds': error_kinds,
             'timed_out': bool(_elapsed > time_budget),
             'budget_s': round(float(time_budget), 3),
             'overrun_s': round(max(0.0, _elapsed - float(time_budget)), 3)}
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
        ntcheck.verify(cert, expected_domains=dict(domains))
    except Exception as error:
        return {'status': 'unknown', 'certificate': None,
                'stats': {**stats, 'reason': f'内部核验未通过：{error}'},
                'derived_facts': state.facts}
    return {'status': 'proved', 'certificate': cert, 'stats': stats}
