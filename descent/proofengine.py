"""通用恒等式与非负性证明发现引擎（第五阶段）。

搜索只用通用策略：展开恒等式、等式消元、系数非负、Pólya 乘子、
带权平方和（Gram 参数化）、AM-GM 中点电路、乘积分解、
大小顺序分类与整数符号/零值/模分类讨论。产物是 proofcheck
可独立重放的证明树；找不到统一记 UNKNOWN，不以采样代替证明。
"""
import random
import string
import time
from fractions import Fraction
from itertools import combinations, product

from .proofcheck import domain_after_bound, encode_poly, verify
from .statement import (add, evaluate, mono, mul_unchecked, nonzero_monomial_var,
                        parse_problem, power, replace, scale)


def _vars_of(poly):
    return sorted({ch for term in poly for ch in term})


def _exp_of(term, variables):
    return tuple(term.count(v) for v in variables)


def _mono_of(exp, variables):
    return ''.join(v * e for v, e in zip(variables, exp) if e)


def _monomials(variables, max_degree):
    if not variables:
        return [()]
    out = []

    def extend(pos, remaining, current):
        if pos == len(variables) - 1:
            for e in range(remaining + 1):
                out.append(tuple(current + [e]))
            return
        for e in range(remaining + 1):
            extend(pos + 1, remaining - e, current + [e])

    extend(0, max_degree, [])
    return out


def _rref_solve(rows, rhs, ncols):
    """返回 (特解, 零空间基)；无解返回 None。自由变量置 0 得特解。"""
    aug = [list(rows[i]) + [rhs[i]] for i in range(len(rows))]
    pivots = []
    r = 0
    for col in range(ncols):
        pivot = next((i for i in range(r, len(aug)) if aug[i][col]), None)
        if pivot is None:
            continue
        aug[r], aug[pivot] = aug[pivot], aug[r]
        scale_factor = aug[r][col]
        aug[r] = [v / scale_factor for v in aug[r]]
        for i in range(len(aug)):
            if i != r and aug[i][col]:
                factor = aug[i][col]
                aug[i] = [a - factor * b for a, b in zip(aug[i], aug[r])]
        pivots.append(col)
        r += 1
        if r == len(aug):
            break
    for row in aug:
        if all(v == 0 for v in row[:ncols]) and row[ncols] != 0:
            return None
    particular = [Fraction(0)] * ncols
    for row, col in zip(aug, pivots):
        particular[col] = row[ncols]
    pivot_set = set(pivots)
    basis = []
    for free in range(ncols):
        if free in pivot_set:
            continue
        vector = [Fraction(0)] * ncols
        vector[free] = Fraction(1)
        for row, col in zip(aug, pivots):
            vector[col] = -row[free]
        basis.append(vector)
    return particular, basis


def _solve_unique(rows, rhs):
    if not rows:
        return None
    solved = _rref_solve(rows, rhs, len(rows[0]))
    if solved is None:
        return None
    particular, basis = solved
    return particular if not basis else None


def _coeff_ok(poly, domains):
    for term, coeff in poly.items():
        if coeff < 0:
            return False
        for v in set(term):
            if domains.get(v) not in ('nn', 'nnint', 'pos', 'posint'):
                return False
    return True


def _homogeneous_degree(poly):
    degrees = {len(term) for term in poly}
    return degrees.pop() if len(degrees) == 1 else None


class _Engine:
    def __init__(self, deadline):
        self.deadline = deadline
        self.stats = {'leaf_tries': 0, 'sos_tries': 0, 'case_nodes': 0, 'order_branches': 0}

    def _time_left(self):
        return time.monotonic() < self.deadline

    def _multipliers(self, poly, domains):
        yield None, poly
        nn_vars = [v for v in sorted(domains) if domains[v] in ('nn', 'nnint', 'pos', 'posint')]
        if not nn_vars:
            return
        degree = _homogeneous_degree(poly)
        total = {}
        for v in nn_vars:
            total = add(total, mono(v))
        if degree:
            power_poly = total
            for k in range(1, 4):
                if k > 1:
                    power_poly = mul_unchecked(power_poly, total)
                yield {'kind': 'sum_power', 'vars': nn_vars, 'power': k}, \
                    mul_unchecked(poly, power_poly)
        base = add(total, {'': Fraction(1)})
        power_poly = base
        for k in range(1, 4):
            if k > 1:
                power_poly = mul_unchecked(power_poly, base)
            yield {'kind': 'one_plus_sum_power', 'vars': nn_vars, 'power': k}, \
                mul_unchecked(poly, power_poly)

    def _try_coeff(self, poly, domains):
        for spec, effective in self._multipliers(poly, domains):
            if _coeff_ok(effective, domains):
                return {'rule': 'coeff', 'multiplier': spec}
        return None

    def _ldl_squares(self, gram, basis, variables):
        n = len(basis)
        active = list(range(n))
        work = {(i, j): gram[i][j] for i in range(n) for j in range(n)}
        squares = []
        while active:
            pivot = max(active, key=lambda i: work[i, i])
            if work[(pivot, pivot)] <= 0:
                if any(work[(j, k)] for j in active for k in active):
                    return None
                break
            d = work[(pivot, pivot)]
            vec = {j: work[(j, pivot)] / d for j in active}
            body = {}
            for j, coeff in vec.items():
                if coeff:
                    body[_mono_of(basis[j], variables)] = coeff
            squares.append({'poly': encode_poly(body), 'weight': str(d)})
            for j in active:
                for k in active:
                    work[(j, k)] -= d * vec[j] * vec[k]
            active.remove(pivot)
        return squares

    def _try_sos(self, poly, domains):
        self.stats['sos_tries'] += 1
        variables = _vars_of(poly)
        if not variables or not self._time_left():
            return None
        nn_vars = [v for v in variables if domains.get(v) in ('nn', 'nnint', 'pos', 'posint')]
        variants = [(None, poly)]
        if nn_vars:
            total = {}
            for v in nn_vars:
                total = add(total, mono(v))
            if _homogeneous_degree(poly):
                variants.append(({'kind': 'sum_power', 'vars': nn_vars, 'power': 1},
                                 mul_unchecked(poly, total)))
                variants.append(({'kind': 'sum_power', 'vars': nn_vars, 'power': 2},
                                 mul_unchecked(poly, mul_unchecked(total, total))))
            base = add(total, {'': Fraction(1)})
            variants.append(({'kind': 'one_plus_sum_power', 'vars': nn_vars, 'power': 1},
                             mul_unchecked(poly, base)))
        for spec, target in variants:
            if not self._time_left() or len(target) > 400:
                continue
            max_deg = max(len(t) for t in target)
            basis = _monomials(variables, max_deg // 2)
            if len(basis) > 12:
                continue
            pairs = [(i, j) for i in range(len(basis)) for j in range(i, len(basis))]
            pair_products = {}
            for idx, (i, j) in enumerate(pairs):
                mono_str = _mono_of(tuple(a + b for a, b in zip(basis[i], basis[j])), variables)
                pair_products.setdefault(mono_str, []).append((idx, 1 if i == j else 2))
            rows, rhs = [], []
            for mono_str in sorted(pair_products):
                row = [Fraction(0)] * len(pairs)
                for idx, mult in pair_products[mono_str]:
                    row[idx] = Fraction(mult)
                rows.append(row)
                rhs.append(target.get(mono_str, Fraction(0)))
            solved = _rref_solve(rows, rhs, len(pairs))
            if solved is None:
                continue
            particular, null_basis = solved

            def gram_from(params):
                values = list(particular)
                for coeff, vector in zip(params, null_basis):
                    if coeff:
                        values = [a + coeff * b for a, b in zip(values, vector)]
                gram = [[Fraction(0)] * len(basis) for _ in basis]
                for value, (i, j) in zip(values, pairs):
                    gram[i][j] = gram[j][i] = value
                return gram

            if not null_basis:
                candidates = [()]
            elif len(null_basis) <= 3:
                candidates = list(product([Fraction(-2), Fraction(-1), Fraction(-1, 2),
                                           Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2)],
                                          repeat=len(null_basis)))
            else:
                rng = random.Random(2024)
                candidates = [tuple(Fraction(0) for _ in null_basis)]
                for _ in range(80):
                    candidates.append(tuple(rng.choice([Fraction(-1), Fraction(-1, 2),
                                                        Fraction(0), Fraction(1, 2), Fraction(1)])
                                            for _ in null_basis))
            for params in candidates:
                if not self._time_left():
                    return None
                squares = self._ldl_squares(gram_from(params), basis, variables)
                if squares is None:
                    continue
                total = {}
                for square in squares:
                    weight = Fraction(square['weight'])
                    body = {k: Fraction(v) for k, v in square['poly'].items()}
                    total = add(total, mul_unchecked(body, body), weight)
                if _coeff_ok(add(target, total, -1), domains):
                    return {'rule': 'sos', 'squares': squares, 'multiplier': spec}
        return None


    def _try_square_greedy(self, poly, domains):
        variables = _vars_of(poly)
        if not variables or not self._time_left():
            return None
        max_deg = max(len(t) for t in poly)
        basis_monos = [_mono_of(e, variables) for e in _monomials(variables, max_deg // 2)]
        if len(basis_monos) > 14:
            return None
        residual = dict(poly)
        squares = []

        def is_bad(mono_str):
            if residual.get(mono_str, Fraction(0)) < 0:
                return True
            return any(domains.get(v) not in ('nn', 'nnint', 'pos', 'posint')
                       for v in set(mono_str))

        for _round in range(30):
            if _coeff_ok(residual, domains):
                return {'rule': 'sos', 'squares': squares, 'multiplier': None} if squares else None
            if not self._time_left():
                return None
            best = None
            for i in range(len(basis_monos)):
                for j in range(i + 1, len(basis_monos)):
                    for ratio in (Fraction(1), Fraction(-1), Fraction(1, 2),
                                  Fraction(-1, 2), Fraction(2), Fraction(-2)):
                        body = {basis_monos[i]: Fraction(1), basis_monos[j]: ratio}
                        expansion = mul_unchecked(body, body)
                        weight = None
                        feasible = True
                        for mono_str, coeff in expansion.items():
                            if coeff > 0:
                                available = residual.get(mono_str, Fraction(0))
                                if available <= 0:
                                    feasible = False
                                    break
                                limit = available / coeff
                                weight = limit if weight is None else min(weight, limit)
                        if not feasible or not weight:
                            continue
                        gain = Fraction(0)
                        for mono_str, coeff in expansion.items():
                            current = residual.get(mono_str, Fraction(0))
                            if current < 0 and coeff < 0:
                                gain += min(-current, weight * (-coeff))
                            elif current >= 0 and coeff > 0 and is_bad(mono_str):
                                gain += min(current, weight * coeff)
                        if best is None or gain > best[0]:
                            best = (gain, weight, body, expansion)
            if best is None or best[0] <= 0:
                return None
            _gain, weight, body, expansion = best
            residual = add(residual, expansion, -weight)
            squares.append({'poly': encode_poly(body), 'weight': str(weight)})
        return None

    def _try_circuit(self, poly, domains):
        variables = sorted(domains)
        if not variables:
            return None
        for spec, effective in self._multipliers(poly, domains):
            if not self._time_left():
                return None
            node = self._circuit_on(effective, variables, domains)
            # 每次返回都查：已越时立即停，不再推进生成器构造下一乘子。
            if not self._time_left():
                return None
            if node is not None:
                node['multiplier'] = spec
                return node
        return None

    def _circuit_on(self, poly, variables, domains):
        residual = dict(poly)
        circuits = []
        signed = [i for i, v in enumerate(variables)
                  if domains.get(v) not in ('nn', 'nnint', 'pos', 'posint')]
        tick = 0
        for _round in range(200):
            if not self._time_left():
                return None
            negatives = [(t, c) for t, c in residual.items() if c < 0]
            if not negatives:
                if _coeff_ok(residual, domains):
                    if not self._time_left():
                        return None
                    return {'rule': 'circuit', 'circuits': circuits, 'multiplier': None}
                return None
            progress = False
            for term, coeff in negatives:
                if not self._time_left():
                    return None
                exp = _exp_of(term, variables)
                best = None
                # 枚举 alpha<=exp, beta<=exp-alpha, mu=exp-alpha-beta
                ranges = [range(e + 1) for e in exp]
                for alpha in product(*ranges):
                    rest = tuple(e - a for e, a in zip(exp, alpha))
                    # a、b 的公共因子可平方后并入 m，保持 m*(a-b)^2
                    # 和 m 的符号不变。每个变量只需出现在 a、b 之一。
                    ranges_b = [range(1 if a else e + 1) for a, e in zip(alpha, rest)]
                    for beta in product(*ranges_b):
                        tick += 1
                        if tick % 64 == 0 and not self._time_left():
                            return None
                        mu = tuple(r - b for r, b in zip(rest, beta))
                        # 电路因子 m 须逐变量非负（偶次或域非负），与核验器同口径
                        if signed and any(mu[i] % 2 for i in signed):
                            continue
                        a2 = _mono_of(tuple(2 * a + m for a, m in zip(alpha, mu)), variables)
                        b2 = _mono_of(tuple(2 * b + m for b, m in zip(beta, mu)), variables)
                        if a2 == b2:
                            continue
                        avail_a = residual.get(a2, Fraction(0))
                        avail_b = residual.get(b2, Fraction(0))
                        if avail_a <= 0 or avail_b <= 0:
                            continue
                        amount = min(avail_a, avail_b, -coeff / 2)
                        if best is None or amount > best[0]:
                            best = (amount, alpha, beta, mu)
                if best is None:
                    return None
                if not self._time_left():
                    return None
                amount, alpha, beta, mu = best
                a_mono = _mono_of(alpha, variables)
                b_mono = _mono_of(beta, variables)
                m_mono = _mono_of(mu, variables)
                a_poly, b_poly, m_poly = mono(a_mono) if a_mono else {'': Fraction(1)}, \
                    mono(b_mono) if b_mono else {'': Fraction(1)}, \
                    mono(m_mono) if m_mono else {'': Fraction(1)}
                diff = add(mul_unchecked(a_poly, a_poly), mul_unchecked(b_poly, b_poly))
                diff = add(diff, mul_unchecked(a_poly, b_poly), -2)
                residual = add(residual, mul_unchecked(diff, m_poly), -amount)
                circuits.append({'a': a_mono, 'b': b_mono, 'm': m_mono,
                                 'amount': str(amount)})
                progress = True
            if not progress:
                return None
        return None

    def _linear_factors(self, variables):
        forms = []
        seen = set()
        sizes = (1, 2, 3) if len(variables) <= 3 else (1, 2)
        for size in sizes:
            for support in combinations(variables, size):
                coeff_ranges = [range(-2, 3)] * size if size <= 2 else [range(-1, 2)] * size
                for coeffs in product(*coeff_ranges):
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
                    for var, c in zip(support, coeffs):
                        if c:
                            poly[var] = Fraction(c)
                    forms.append(poly)
        return forms

    def _try_product(self, poly, domains):
        variables = _vars_of(poly)
        degree = max(len(t) for t in poly)
        if degree < 2 or not variables:
            return None
        basis = _monomials(variables, degree - 1)
        basis_monos = [_mono_of(e, variables) for e in basis]
        for factor in self._linear_factors(variables):
            if not self._time_left():
                return None
            # 待定系数：factor * Q = poly
            rows_map = {}
            all_monos = set(poly)
            for f_mono, f_coeff in factor.items():
                for b_mono in basis_monos:
                    prod = _mono_of(tuple(a + b for a, b in zip(
                        _exp_of(f_mono, variables), _exp_of(b_mono, variables))), variables)
                    all_monos.add(prod)
            all_monos = sorted(all_monos)
            rows = []
            rhs = []
            for target_mono in all_monos:
                row = [Fraction(0)] * len(basis)
                for j, b_mono in enumerate(basis_monos):
                    for f_mono, f_coeff in factor.items():
                        prod = _mono_of(tuple(a + b for a, b in zip(
                            _exp_of(f_mono, variables), _exp_of(b_mono, variables))), variables)
                        if prod == target_mono:
                            row[j] += f_coeff
                rows.append(row)
                rhs.append(poly.get(target_mono, Fraction(0)))
            coeffs = _solve_unique(rows, rhs)
            if coeffs is None:
                continue
            quotient = {b: c for b, c in zip(basis_monos, coeffs) if c}
            if mul_unchecked(factor, quotient) != poly:
                continue
            factor_cert = self._try_leaf(factor, domains, allow_product=False)
            if factor_cert is None:
                continue
            quotient_cert = self._try_leaf(quotient, domains, allow_product=False)
            if quotient_cert is None:
                continue
            return {'rule': 'product', 'factor': encode_poly(factor),
                    'quotient': encode_poly(quotient),
                    'factor_cert': factor_cert, 'child': quotient_cert}
        return None

    def _try_leaf(self, poly, domains, allow_product=True, allow_shift=True):
        self.stats['leaf_tries'] += 1
        if not self._time_left():
            return None
        node = self._try_coeff(poly, domains)
        if node is not None:
            return node
        if allow_shift:
            posint_vars = [v for v in sorted(domains)
                           if domains[v] == 'posint' and v in _vars_of(poly)]
            if posint_vars:
                var = posint_vars[0]
                new_var = self._fresh_var(set(domains) | set(_vars_of(poly)))
                shifted = replace(poly, var, add(mono(new_var), {'': Fraction(1)}))
                new_domains = {k: v for k, v in domains.items() if k != var}
                new_domains[new_var] = 'nnint'
                child = self._try_leaf(shifted, new_domains, allow_product, True)
                if child is not None:
                    return {'rule': 'shift', 'var': var, 'new_var': new_var,
                            'child': child}
        node = self._try_sos(poly, domains)
        if node is not None:
            return node
        node = self._try_square_greedy(poly, domains)
        if node is not None:
            return node
        node = self._try_circuit(poly, domains)
        if node is not None:
            return node
        if allow_product:
            return self._try_product(poly, domains)
        return None

    def _fresh_var(self, used):
        for ch in string.ascii_lowercase + string.ascii_uppercase:
            if ch not in used:
                return ch
        raise ValueError('新鲜变量不足')

    def _solve_ge(self, poly, domains, givens, depth_case, allow_order=True):
        node = self._try_leaf(poly, domains)
        if node is not None:
            return node
        # 等式消元
        for given in givens:
            for term, coeff in given.items():
                if len(term) == 1 and coeff in (Fraction(1), Fraction(-1)):
                    var = term
                    if var not in domains:
                        continue
                    rest = {k: v for k, v in given.items() if k != var}
                    expr = scale(rest, -coeff)  # coeff=±1 时解为 -coeff*rest
                    if var in _vars_of(expr):
                        continue
                    new_domains = {k: v for k, v in domains.items() if k != var}
                    child = self._solve_ge(replace(poly, var, expr), new_domains,
                                           [replace(g, var, expr) for g in givens],
                                           depth_case, allow_order)
                    if child is not None:
                        return {'rule': 'eliminate', 'var': var,
                                'expr': encode_poly(expr), 'child': child}
                    break
        # 大小顺序分类（仅顶层尝试，案例子节点不再重复展开）
        if allow_order:
            node = self._try_order_cases(poly, domains, givens)
            if node is not None:
                return node
        # 符号/零值/模分类讨论
        if depth_case > 0:
            return self._try_case_split(poly, domains, givens, depth_case)
        return None

    def _try_order_cases(self, poly, domains, givens):
        variables = [v for v in _vars_of(poly) if v in domains]
        if len(variables) < 2 or len(variables) > 5:
            return None
        branches = {}
        used = set(domains)
        from itertools import permutations
        for perm in permutations(variables):
            if not self._time_left():
                return None
            self.stats['order_branches'] += 1
            fresh_used = set(used)
            gaps = []
            for _i in range(len(perm) - 1):
                gap = self._fresh_var(fresh_used)
                fresh_used.add(gap)
                gaps.append(gap)
            env = {}
            for i, var in enumerate(perm):
                if i == len(perm) - 1:
                    env[var] = mono(var)
                else:
                    expr = mono(perm[-1])
                    for gap in gaps[i:]:
                        expr = add(expr, mono(gap))
                    env[var] = expr
            substituted = poly
            for var in perm:
                substituted = replace(substituted, var, env[var])
            new_domains = {k: v for k, v in domains.items() if k not in variables}
            new_domains[perm[-1]] = domains[perm[-1]]
            gap_kind = 'nnint' if domains[perm[-1]] in ('int', 'nnint', 'posint') else 'nn'
            for gap in gaps:
                new_domains[gap] = gap_kind
            child = self._try_leaf(substituted, new_domains)
            if child is None:
                return None
            branches[''.join(perm)] = {'gaps': gaps, 'child': child}
        return {'rule': 'order_cases', 'vars': variables, 'branches': branches}

    def _try_case_split(self, poly, domains, givens, depth):
        present = _vars_of(poly)
        def priority(var):
            neg_degrees = [len(t) for t, c in poly.items() if c < 0 and var in t]
            kind = domains.get(var)
            return (0 if kind == 'int' else 1,
                    -(max(neg_degrees) if neg_degrees else 0),
                    -len(neg_degrees), var)
        for var in sorted(present, key=priority):
            kind = domains.get(var)
            splits = []
            if kind in ('int', 'nnint', 'posint'):
                splits.append(('zero_int', [
                    ('zero', None, {}),
                    ('shift_pos', 'nnint', None),
                    ('neg', 'nnint', None)]))
                splits.append(('sign_int', [
                    ('pos', 'nnint', None),
                    ('neg', 'nnint', None)]))
                splits.append(('mod_int', [
                    ('mod', 'int', 0), ('mod', 'int', 1)]))
            elif kind in ('real', 'nn', 'pos'):
                splits.append(('sign_real', [
                    ('pos', 'nn', None), ('neg_real', 'nn', None)]))
            for split_name, case_specs in splits:
                if not self._time_left():
                    return None
                self.stats['case_nodes'] += 1
                cases = []
                feasible = True
                for spec in case_specs:
                    pattern = spec[0]
                    new_kind = spec[1] if len(spec) > 1 else None
                    residue = spec[2] if len(spec) > 2 else 0
                    used = set(domains) | set(_vars_of(poly))
                    new_var = None if pattern == 'zero' else self._fresh_var(used)
                    if pattern == 'pos':
                        subst = mono(new_var)
                    elif pattern == 'neg':
                        subst = add(scale(mono(new_var), -1), {'': Fraction(-1)})
                    elif pattern == 'neg_real':
                        subst = scale(mono(new_var), -1)
                    elif pattern == 'zero':
                        subst = {}
                    elif pattern == 'shift_pos':
                        subst = add(mono(new_var), {'': Fraction(1)})
                    elif pattern == 'mod':
                        subst = add(scale(mono(new_var), 2), {'': Fraction(residue)})
                    else:
                        feasible = False
                        break
                    case_domains = {k: v for k, v in domains.items() if k != var}
                    if new_var:
                        case_domains[new_var] = new_kind
                    child = self._solve_ge(replace(poly, var, subst), case_domains,
                                           [replace(g, var, subst) for g in givens],
                                           depth - 1, allow_order=False)
                    if child is None:
                        feasible = False
                        break
                    case_record = {'pattern': pattern, 'new_var': new_var,
                                   'subst': encode_poly(subst),
                                   'domains': {} if new_var is None else {new_var: new_kind},
                                   'child': child}
                    if pattern == 'mod':
                        case_record['residue'] = residue
                        case_record['modulus'] = 2
                    cases.append(case_record)
                if feasible:
                    return {'rule': 'case_split', 'split': split_name,
                            'var': var, 'cases': cases}
        return None


def _find_counterexample(problem):
    domains = problem.domain
    if domains == 'real':
        values = [Fraction(v) for v in (-3, -2, -1, 0, 1, 2, 3)] + [Fraction(1, 2), Fraction(-1, 2)]
    elif domains == 'integer':
        values = [Fraction(v) for v in range(-5, 6)]
    elif domains == 'natural':
        values = [Fraction(v) for v in range(0, 7)]
    else:
        values = [Fraction(v) for v in range(1, 7)]
    names = list(problem.names)
    if problem.sums:
        return None
    combos = 1
    for _ in names:
        combos *= len(values)
    if combos <= 20000:
        candidates = product(values, repeat=len(names))
    else:
        rng = random.Random(7)
        candidates = [tuple(rng.choice(values) for _ in names) for _ in range(20000)]
    for combo in candidates:
        env = dict(zip(names, combo))
        if problem.defined(env) \
                and all(s.fact.holds(env) for s in problem.given) \
                and not problem.goal.fact.holds(env):
            return {k: str(v) for k, v in env.items()}
    return None


def _initial_domains(problem):
    initial = {'real': 'real', 'integer': 'int', 'natural': 'nnint',
               'positive': 'posint'}[problem.domain]
    domains = {name: initial for name in problem.names}
    # 与核验器共用同一域交集语义（domain_after_bound）：
    # 负下界不提升域，多条约束逐条取交集而非覆盖。
    for statement in problem.given:
        fact = statement.fact
        var_terms = [(t, c) for t, c in fact.p.items() if len(t) == 1]
        const = fact.p.get('', Fraction(0))
        if len(var_terms) == 1 and var_terms[0][1] == 1 and \
                set(fact.p) <= {var_terms[0][0], ''} and fact.op in ('>=', '>'):
            term = var_terms[0][0]
            domains[term] = domain_after_bound(domains[term], fact.op, -const)
    # 原始定义域/显式非零前提中的单变量单项非零条件 v^k!=0 在非负域上
    # 把域收紧为正域（x/x>0 在自然数域：x!=0 且 x>=0 故 x>=1）。
    assumed_nonzero = [s.fact.p for s in problem.given if s.fact.op == '!=']
    for statement in (*problem.given, problem.goal):
        if statement is not None:
            assumed_nonzero.extend(statement.nonzero)
    for poly in assumed_nonzero:
        var = nonzero_monomial_var(poly)
        if var in domains:
            if domains[var] == 'nnint':
                domains[var] = 'posint'
            elif domains[var] == 'nn':
                domains[var] = 'pos'
    return domains


def prove_proposition(goal, given='', domain='real', time_budget=20.0):
    started = time.monotonic()
    engine = _Engine(started + time_budget)
    try:
        problem = parse_problem(goal, given, domain)
    except Exception as error:
        return {'status': 'unknown', 'certificate': None,
                'stats': {'reason': str(error), 'elapsed_s': round(time.monotonic() - started, 3)}}
    if problem.sums:
        return {'status': 'unknown', 'certificate': None,
                'stats': {'reason': '本引擎不支持求和命题',
                          'elapsed_s': round(time.monotonic() - started, 3)}}
    counter = _find_counterexample(problem)
    if counter is not None:
        cert = {'goal': problem.goal.source, 'given': problem.header()['given'],
                'domain': problem.domain,
                'proof': {'rule': 'counterexample', 'values': counter}}
        verify(goal, cert, given, domain)
        return {'status': 'disproved', 'certificate': cert,
                'stats': {'elapsed_s': round(time.monotonic() - started, 3), **engine.stats}}
    domains = _initial_domains(problem)
    givens = [s.fact.p for s in problem.given if s.fact.op == '=']
    poly = problem.goal.fact.p
    op = problem.goal.fact.op
    node = None
    if op == '|':
        node = _try_residue_divide(engine, problem, poly, domains)
    elif op == '=':
        node = _solve_eq(engine, poly, domains, givens, depth_case=2)
    elif op == '>=':
        node = engine._solve_ge(poly, domains, givens, depth_case=3)
    if node is None:
        return {'status': 'unknown', 'certificate': None,
                'stats': {'elapsed_s': round(time.monotonic() - started, 3), **engine.stats}}
    cert = {'goal': problem.goal.source, 'given': problem.header()['given'],
            'domain': problem.domain, 'proof': node}
    try:
        verify(goal, cert, given, domain)
    except Exception as error:
        return {'status': 'unknown', 'certificate': None,
                'stats': {'reason': f'内部核验未通过：{error}',
                          'elapsed_s': round(time.monotonic() - started, 3), **engine.stats}}
    import json as _json
    return {'status': 'proved', 'certificate': cert,
            'stats': {'elapsed_s': round(time.monotonic() - started, 3),
                      'cert_bytes': len(_json.dumps(cert).encode()),
                      **engine.stats}}


def _solve_eq(engine, poly, domains, givens, depth_case):
    if not poly:
        return {'rule': 'identity'}
    if givens:
        monomials_all = sorted(set(poly) | set().union(*[set(g) for g in givens]))
        rows = [[g.get(m, Fraction(0)) for g in givens] for m in monomials_all]
        rhs = [poly.get(m, Fraction(0)) for m in monomials_all]
        solved = _rref_solve(rows, rhs, len(givens))
        if solved is not None:
            coeffs, _basis = solved
            return {'rule': 'given_combination',
                    'coeffs': [str(c) for c in coeffs]}
    for given in givens:
        for term, coeff in given.items():
            if len(term) == 1 and coeff in (Fraction(1), Fraction(-1)):
                var = term
                if var not in domains:
                    continue
                rest = {k: v for k, v in given.items() if k != var}
                expr = scale(rest, -coeff)
                if var in _vars_of(expr):
                    continue
                child = _solve_eq(engine, replace(poly, var, expr),
                                  {k: v for k, v in domains.items() if k != var},
                                  [replace(g, var, expr) for g in givens], depth_case)
                if child is not None:
                    return {'rule': 'eliminate', 'var': var,
                            'expr': encode_poly(expr), 'child': child}
                break
    return None


def _try_residue_divide(engine, problem, poly, domains):
    modulus = problem.goal.fact.modulus
    for var in sorted(_vars_of(poly)):
        if domains.get(var) not in ('int', 'nnint', 'posint'):
            continue
        cases = []
        feasible = True
        for residue in range(modulus):
            new_var = engine._fresh_var(set(domains) | set(_vars_of(poly)))
            subst = add(scale(mono(new_var), modulus), {'': Fraction(residue)})
            substituted = replace(poly, var, subst)
            if any(c.denominator != 1 or int(c) % modulus != 0
                   for c in substituted.values()):
                feasible = False
                break
            cases.append({'residue': residue, 'new_var': new_var,
                          'subst': encode_poly(subst), 'child': {'rule': 'identity'}})
        if feasible:
            return {'rule': 'residue_divide', 'modulus': modulus, 'var': var,
                    'residues': list(range(modulus)), 'cases': cases}
    return None
