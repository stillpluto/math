"""通用数学猜想发现引擎（精确有理数版）。

输入只是样本表（输入点 → 精确有理输出），输出按复杂度排序的候选
表达式及其证据。支持多项式、有理函数（分母常数项可为零，齐次
线性方程拟合）、常系数线性递推、分段模型（分组内可嵌套多项式/
有理/递推）、隐式代数关系 F(x,...)=0 与通用派生特征。
本引擎不预设任何目标公式，不读取外部文件；有限样本下通过保留集
验证只记 CONJECTURED，永不输出 PROVED。
"""
import hashlib
from collections import Counter
from fractions import Fraction


def _coeff_bits(value):
    value = Fraction(value)
    return value.numerator.bit_length() + value.denominator.bit_length()


def _score(n_params, degree, coeffs, penalty=0):
    return (100 * n_params + 10 * degree + penalty
            + sum(_coeff_bits(c) for c in coeffs))


def _rref(rows, ncols):
    aug = [list(row) + [Fraction(0)] for row in rows]
    pivots = []
    r = 0
    for col in range(ncols):
        pivot = next((i for i in range(r, len(aug)) if aug[i][col]), None)
        if pivot is None:
            continue
        aug[r], aug[pivot] = aug[pivot], aug[r]
        scale = aug[r][col]
        aug[r] = [v / scale for v in aug[r]]
        for i in range(len(aug)):
            if i != r and aug[i][col]:
                factor = aug[i][col]
                aug[i] = [a - factor * b for a, b in zip(aug[i], aug[r])]
        pivots.append(col)
        r += 1
        if r == len(aug):
            break
    return aug, pivots


def solve_linear(rows, rhs):
    """唯一解的精确高斯消元；无解或不唯一返回 None。"""
    if not rows:
        return None
    n = len(rows[0])
    aug = [list(rows[i]) + [rhs[i]] for i in range(len(rows))]
    pivots = []
    r = 0
    for col in range(n):
        pivot = next((i for i in range(r, len(aug)) if aug[i][col]), None)
        if pivot is None:
            continue
        aug[r], aug[pivot] = aug[pivot], aug[r]
        scale = aug[r][col]
        aug[r] = [v / scale for v in aug[r]]
        for i in range(len(aug)):
            if i != r and aug[i][col]:
                factor = aug[i][col]
                aug[i] = [a - factor * b for a, b in zip(aug[i], aug[r])]
        pivots.append(col)
        r += 1
        if r == len(aug):
            break
    for row in aug:
        if all(v == 0 for v in row[:n]) and row[n] != 0:
            return None
    if len(pivots) != n:
        return None
    solution = [Fraction(0)] * n
    pivot_rows = [row for row in aug if any(row[:n])]
    for row, col in zip(pivot_rows, pivots):
        solution[col] = row[n]
    return solution


def nullspace(rows, ncols):
    """Ax=0 的基础解系（精确有理数）。"""
    aug, pivots = _rref(rows, ncols)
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
    # 检查一致性不是零空间问题；全部零行自动满足
    return basis


def _primitive(coeffs):
    coeffs = [Fraction(c) for c in coeffs]
    from math import gcd
    lcm = 1
    for c in coeffs:
        lcm = lcm * c.denominator // gcd(lcm, c.denominator)
    ints = [int(c * lcm) for c in coeffs]
    g = 0
    for v in ints:
        g = gcd(g, abs(v))
    if g > 1:
        ints = [v // g for v in ints]
    for v in ints:
        if v:
            if v < 0:
                ints = [-x for x in ints]
            break
    return [Fraction(v) for v in ints]


def monomials(dim, max_degree):
    out = []

    def extend(pos, remaining, current):
        if pos == dim - 1:
            for e in range(remaining + 1):
                out.append(tuple(current + [e]))
            return
        for e in range(remaining + 1):
            extend(pos + 1, remaining - e, current + [e])

    extend(0, max_degree, [])
    return sorted(out, key=lambda e: (sum(e), e))


def _eval_monomials(monos, x):
    values = []
    for exp in monos:
        value = Fraction(1)
        for xi, e in zip(x, exp):
            if e:
                value *= xi ** e
        values.append(value)
    return values


def _eval_poly(coeffs, monos, x):
    return sum(c * v for c, v in zip(coeffs, _eval_monomials(monos, x)))


def _fit_poly(train, monos):
    rows = [_eval_monomials(monos, x) for x, _y in train]
    return solve_linear(rows, [y for _x, y in train])


def _poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def _poly_mod(a, b):
    a = _poly_trim(a)
    b = _poly_trim(b)
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError
    while len(a) >= len(b) and any(a):
        coeff = a[-1] / b[-1]
        shift = len(a) - len(b)
        for i in range(len(b)):
            a[shift + i] -= coeff * b[i]
        a = _poly_trim(a)
    return a


def _poly_gcd(a, b):
    a, b = _poly_trim(a), _poly_trim(b)
    while any(b):
        a, b = b, _poly_mod(a, b)
    if any(a):
        a = [c / a[-1] for c in a]
    return a


def _poly_div_exact(a, b):
    a = _poly_trim(a)
    b = _poly_trim(b)
    quotient = [Fraction(0)] * max(1, len(a) - len(b) + 1)
    while len(a) >= len(b) and any(a):
        coeff = a[-1] / b[-1]
        shift = len(a) - len(b)
        quotient[shift] = coeff
        for i in range(len(b)):
            a[shift + i] -= coeff * b[i]
        a = _poly_trim(a)
    return quotient


def _fit_rational(train, dim, deg_p, deg_q):
    """齐次方程 P(x)-yQ(x)=0 的一维解空间；不支持多维解族。"""
    p_monos = monomials(dim, deg_p)
    q_monos = monomials(dim, deg_q)
    rows = []
    for x, y in train:
        rows.append(_eval_monomials(p_monos, x)
                    + [-y * v for v in _eval_monomials(q_monos, x)])
    basis = nullspace(rows, len(p_monos) + len(q_monos))
    if len(basis) != 1:
        return None
    coeffs = _primitive(basis[0])
    if dim == 1:
        p_coeffs = coeffs[:len(p_monos)]
        q_coeffs = coeffs[len(p_monos):]
        p_full = _poly_trim(p_coeffs)
        q_full = _poly_trim(q_coeffs)
        common = _poly_gcd(p_full, q_full)
        if len(common) > 1:
            p_coeffs = _poly_div_exact(p_full, common)
            q_coeffs = _poly_div_exact(q_full, common)
            p_coeffs = (p_coeffs + [Fraction(0)] * len(p_monos))[:len(p_monos)]
            q_coeffs = (q_coeffs + [Fraction(0)] * len(q_monos))[:len(q_monos)]
            coeffs = _primitive(list(p_coeffs) + list(q_coeffs))
    q_coeffs = coeffs[len(p_monos):]
    if any(_eval_poly(q_coeffs, q_monos, x) == 0 for x, _y in train):
        return None
    return p_monos, q_monos, coeffs


def _group_key(spec, x):
    kind = spec[0]
    if kind == 'combo':
        a = _group_key(spec[1], x)
        b = _group_key(spec[2], x)
        return None if a is None or b is None else (a, b)
    if kind == 'mod':
        _k, i, mod = spec
        return int(x[i]) % mod if x[i].denominator == 1 else None
    if kind == 'modpair':
        _k, i, j, mod = spec
        if x[i].denominator != 1 or x[j].denominator != 1:
            return None
        return (int(x[i]) % mod, int(x[j]) % mod)
    if kind == 'sign':
        _k, i, mode = spec
        if mode == 'pos':
            return 1 if x[i] >= 0 else -1
        return (x[i] > 0) - (x[i] < 0)
    if kind == 'signpair':
        _k, i, j, mode = spec
        diff = x[i] - x[j]
        if mode == 'pos':
            return 1 if diff >= 0 else -1
        return (diff > 0) - (diff < 0)
    if kind == 'eq':
        _k, i, value = spec
        return 1 if x[i] == value else 0
    raise ValueError(kind)


def _group_specs(dim, train):
    specs = []
    for i in range(dim):
        for mod in (2, 3, 4, 5):
            specs.append(('mod', i, mod))
        specs.append(('sign', i, 'sep'))
        specs.append(('sign', i, 'pos'))
        counts = Counter(x[i] for x, _y in train if x[i].denominator == 1)
        for value, count in sorted(counts.items()):
            if count >= 3:
                specs.append(('eq', i, int(value)))
    for i in range(dim):
        for j in range(i + 1, dim):
            for mod in (2, 3):
                specs.append(('modpair', i, j, mod))
            specs.append(('signpair', i, j, 'sep'))
            specs.append(('signpair', i, j, 'pos'))
    # 组合分组：一个坐标的等值分组 × 另一个坐标的 mod2（样本足够时）
    for i in range(dim):
        counts = Counter(x[i] for x, _y in train if x[i].denominator == 1)
        for value, count in sorted(counts.items()):
            if count < 6:
                continue
            for j in range(dim):
                if j != i:
                    specs.append(('combo', ('eq', i, int(value)), ('mod', j, 2)))
    # 组合规格排在最后；截断到前 64 个，优先单坐标与成对分组
    return specs[:64]


def _fit_single_model(items, spec):
    """spec: ('poly', coords, monos) 或 ('rational', coords, deg_p, deg_q)。"""
    kind, coords = spec[0], spec[1]
    dim = len(coords)
    projected = [(tuple(x[i] for i in coords), y) for x, y in items]
    if kind == 'poly':
        monos = spec[2]
        coeffs = _fit_poly(projected, monos)
        if coeffs is None:
            return None
        return {'kind': 'poly', 'coords': coords, 'monos': monos, 'coeffs': coeffs,
                'n_params': len(coeffs),
                'score': _score(len(coeffs), max((sum(e) for e in monos), default=0), coeffs)}
    fitted = _fit_rational(projected, dim, spec[2], spec[3])
    if fitted is None:
        return None
    p_monos, q_monos, coeffs = fitted
    return {'kind': 'rational', 'coords': coords, 'p_monos': p_monos, 'q_monos': q_monos,
            'coeffs': coeffs, 'n_params': len(coeffs) - 1,
            'score': _score(len(coeffs) - 1, spec[2] + spec[3], coeffs)}


def _subset_specs(dim, level='full'):
    from itertools import combinations
    specs = []
    sizes = range(1, dim + 1)
    for size in sizes:
        if level == 'feature' and size < dim:
            continue
        deg_limit = 6 if size == 1 else 4 if size == 2 else 3 if size == 3 else 2
        if level == 'feature':
            deg_limit = min(deg_limit, 2)
        for coords in combinations(range(dim), size):
            for degree in range(deg_limit + 1):
                monos = monomials(size, degree)
                if len(monos) <= 40:
                    specs.append(('poly', coords, monos))
            rat_p = range(4) if size == 1 else range(3) if size == 2 else range(2)
            rat_q = range(1, 4) if size == 1 else range(1, 3) if size == 2 else range(1, 3)
            if level == 'feature':
                rat_p, rat_q = range(3), range(1, 3)
            for deg_p in rat_p:
                for deg_q in rat_q:
                    total = len(monomials(size, deg_p)) + len(monomials(size, deg_q)) - 1
                    if total <= 40:
                        specs.append(('rational', coords, deg_p, deg_q))
    return specs


_GROUP_FIT_CACHE = {}


def _fit_group_model(items, dim):
    from itertools import combinations
    cache_key = (tuple(items), dim)
    if cache_key in _GROUP_FIT_CACHE:
        return _GROUP_FIT_CACHE[cache_key]
    options = []
    subsets = [(i,) for i in range(dim)] + [tuple(range(dim))]
    seen_subsets = set()
    for coords in subsets:
        if coords in seen_subsets:
            continue
        seen_subsets.add(coords)
        size = len(coords)
        for degree in range(4 if size == 1 else 3):
            monos = monomials(size, degree)
            options.append((len(monos), 0, ('poly', coords, monos)))
        rat_p = range(3) if size == 1 else range(2)
        rat_q = range(1, 3)
        for deg_p in rat_p:
            for deg_q in rat_q:
                n = len(monomials(size, deg_p)) + len(monomials(size, deg_q)) - 1
                options.append((n, 1, ('rational', coords, deg_p, deg_q)))
    options.sort(key=lambda item: (item[0], item[1], str(item[2][1])))
    result = None
    for n_params, _kind_order, spec in options:
        if len(items) <= n_params:
            continue
        candidate = _fit_single_model(items, spec)
        if candidate is None:
            continue
        if any(eval_candidate(candidate, x) != y for x, y in items):
            continue
        result = candidate
        break
    _GROUP_FIT_CACHE[cache_key] = result
    return result


def _build_piecewise(spec, train):
    dim = len(train[0][0])
    by_key = {}
    for x, y in train:
        key = _group_key(spec, x)
        if key is None:
            return None
        by_key.setdefault(key, []).append((x, y))
    if len(by_key) < 2:
        return None
    groups = {}
    for key, items in by_key.items():
        sub = _fit_group_model(items, dim)
        if sub is None:
            return None
        groups[key] = sub
    n_params = sum(sub['n_params'] for sub in groups.values())
    coeffs_all = [c for sub in groups.values() for c in sub['coeffs']]
    score = sum(sub['score'] for sub in groups.values()) + 50 * len(groups)
    return {'kind': 'piecewise', 'group_spec': spec, 'groups': groups,
            'n_params': n_params, 'score': score, 'coeffs_all': coeffs_all}


def _build(spec, train):
    if spec[0] in ('poly', 'rational'):
        return _fit_single_model(train, spec)
    return _build_piecewise(spec[1], train)


def _specs(dim, train, level='full'):
    specs = _subset_specs(dim, level)
    if level == 'full':
        for group_spec in _group_specs(dim, train):
            specs.append(('piecewise', group_spec))
    return specs


def eval_candidate(candidate, x):
    if candidate['kind'] == 'featured':
        extra = []
        for _name, func, _cost in candidate['features']:
            value = func(tuple(x))
            if value is None:
                return None
            extra.append(value)
        return eval_candidate(candidate['base'], tuple(x) + tuple(extra))
    kind = candidate['kind']
    if kind in ('poly', 'rational') and 'coords' in candidate:
        x = tuple(x[i] for i in candidate['coords'])
    if kind == 'poly':
        return _eval_poly(candidate['coeffs'], candidate['monos'], x)
    if kind == 'rational':
        p_monos, q_monos = candidate['p_monos'], candidate['q_monos']
        coeffs = candidate['coeffs']
        denom = _eval_poly(coeffs[len(p_monos):], q_monos, x)
        if denom == 0:
            return None
        return _eval_poly(coeffs[:len(p_monos)], p_monos, x) / denom
    if kind == 'piecewise':
        key = _group_key(candidate['group_spec'], x)
        sub = candidate['groups'].get(key)
        if sub is None:
            return None
        return eval_candidate(sub, x)
    if kind == 'implicit':
        return eval_implicit(candidate, x)
    raise ValueError('recurrence 候选需要序列上下文，请用 predict_sequence')


def predict_sequence(candidate, history, n):
    if candidate['kind'] == 'piecewise_recurrence':
        period = candidate['period']
        model = candidate['group_models'].get(n % period)
        if model is None:
            return None
        order = model['order']
        coeffs = model['coeffs']
        value = sum(c * history[n - period * (i + 1)]
                    for i, c in enumerate(coeffs[:order]))
        value += _eval_poly(coeffs[order:], model['monos'], (Fraction(n),))
        return value
    if candidate['kind'] != 'recurrence':
        return eval_candidate(candidate, (Fraction(n),))
    order = candidate['order']
    value = sum(c * history[n - 1 - i] for i, c in enumerate(candidate['coeffs'][:order]))
    value += _eval_poly(candidate['coeffs'][order:], candidate['monos'], (Fraction(n),))
    return value


def _validate(candidate, samples):
    for x, y in samples:
        if eval_candidate(candidate, x) != y:
            return (x, y)
    return None


def split_samples(samples):
    """按样本内容哈希精确三分（顺序无关），避免周期数据整组落入一侧。"""
    ordered = sorted(samples, key=lambda s: hashlib.sha256(repr(s).encode()).digest())
    valid = ordered[2::3]
    train = [s for i, s in enumerate(ordered) if i % 3 != 2]
    return train, valid


def _canonical_key(candidate):
    if candidate['kind'] == 'featured':
        return ('featured', tuple(name for name, _f, _c in candidate['features']),
                _canonical_key(candidate['base']))
    if candidate['kind'] == 'poly':
        return ('poly', candidate.get('coords'),
                tuple((m, c) for m, c in zip(candidate['monos'], candidate['coeffs']) if c))
    if candidate['kind'] == 'rational':
        p_monos, q_monos = candidate['p_monos'], candidate['q_monos']
        coeffs = candidate['coeffs']
        p_part = tuple((m, c) for m, c in zip(p_monos, coeffs[:len(p_monos)]) if c)
        q_part = tuple((m, c) for m, c in zip(q_monos, coeffs[len(p_monos):]) if c)
        return ('rational', candidate.get('coords'), p_part, q_part)
    if candidate['kind'] == 'piecewise':
        return ('piecewise', candidate['group_spec'], tuple(
            (str(k), _canonical_key(sub))
            for k, sub in sorted(candidate['groups'].items(), key=lambda kv: str(kv[0]))))
    if candidate['kind'] == 'implicit':
        return ('implicit', tuple((m, c) for m, c in zip(candidate['monos'], candidate['coeffs']) if c))
    if candidate['kind'] == 'piecewise_recurrence':
        return ('piecewise_recurrence', candidate['period'],
                tuple((r, m['order'], tuple(m['coeffs']), tuple(m['monos']))
                      for r, m in sorted(candidate['group_models'].items())))
    return ('recurrence', candidate['order'], tuple(candidate['coeffs'][:candidate['order']]),
            tuple((m, c) for m, c in zip(candidate['monos'],
                                         candidate['coeffs'][candidate['order']:]) if c))


def _dedupe(candidates):
    seen = set()
    out = []
    for candidate in candidates:
        key = _canonical_key(candidate)
        if key not in seen:
            seen.add(key)
            out.append(candidate)
    return out


def _run_specs(train, valid, dim, level='full'):
    survivors, refuted = [], []
    for spec in _specs(dim, train, level):
        if spec[0] == 'poly' and len(spec[2]) + 2 > len(train):
            continue
        if spec[0] == 'rational':
            n_params = (len(monomials(len(spec[1]), spec[2]))
                        + len(monomials(len(spec[1]), spec[3])) - 1)
            if n_params + 2 > len(train):
                continue
        candidate = _build(spec, train)
        if candidate is None:
            continue
        if len(train) < candidate['n_params'] + 2:
            continue
        if _validate(candidate, train) is not None:
            continue
        bad = _validate(candidate, valid)
        candidate = dict(candidate)
        candidate['evidence'] = {'train': len(train), 'valid': len(valid)}
        if bad is None:
            candidate['status'] = 'CONJECTURED'
            survivors.append(candidate)
        else:
            refuted.append({'spec': str(spec[:2]), 'status': 'REFUTED',
                            'counterexample': ([str(v) for v in bad[0]], str(bad[1]))})
    return survivors, refuted


def _feature_defs(dim):
    feats = []
    for i in range(dim):
        feats.append((f'sq{i}', lambda x, i=i: x[i] ** 2, 1))
        feats.append((f'abs{i}', lambda x, i=i: abs(x[i]), 1))
        feats.append((f'inv{i}', lambda x, i=i: (Fraction(1) / x[i]) if x[i] else None, 2))
    for i in range(dim):
        for j in range(i + 1, dim):
            feats.append((f'prod{i}{j}', lambda x, i=i, j=j: x[i] * x[j], 1))
            feats.append((f'sum{i}{j}', lambda x, i=i, j=j: x[i] + x[j], 1))
            feats.append((f'diff{i}{j}', lambda x, i=i, j=j: x[i] - x[j], 1))
            feats.append((f'sqdiff{i}{j}', lambda x, i=i, j=j: x[i] ** 2 - x[j] ** 2, 2))
            feats.append((f'ratio{i}{j}', lambda x, i=i, j=j: (x[i] / x[j]) if x[j] else None, 2))
            feats.append((f'ratio{j}{i}', lambda x, i=i, j=j: (x[j] / x[i]) if x[i] else None, 2))
    return feats


def _augment(samples, feature_defs):
    out = []
    for x, y in samples:
        extra = []
        for _name, func, _cost in feature_defs:
            value = func(x)
            if value is None:
                return None
            extra.append(value)
        out.append((tuple(x) + tuple(extra), y))
    return out


def discover(samples, min_extra=2, use_features=False):
    samples = [(tuple(Fraction(v) for v in x), Fraction(y)) for x, y in samples]
    if not samples:
        return {'candidates': [], 'refuted': [], 'stats': {'samples': 0}}
    train, valid = split_samples(samples)
    dim = len(samples[0][0])
    survivors, refuted = _run_specs(train, valid, dim)
    if use_features:
        feats = _feature_defs(dim)
        variants = [[f] for f in feats]
        # 两特征组合只取低成本前半部分，控制搜索量
        cheap = feats[:]
        for a in range(len(cheap)):
            for b in range(a + 1, len(cheap)):
                if cheap[a][2] + cheap[b][2] <= 2:
                    variants.append([cheap[a], cheap[b]])
        for variant in variants:
            aug_train = _augment(train, variant)
            aug_valid = _augment(valid, variant)
            if aug_train is None or aug_valid is None:
                continue
            sub_survivors, sub_refuted = _run_specs(aug_train, aug_valid, dim + len(variant),
                                                    level='feature')
            for sub in sub_survivors:
                cand = dict(sub)
                cand['kind'] = 'featured'
                cand['features'] = variant
                cand['base'] = sub
                cand['score'] = sub['score'] + 20 * sum(c for _n, _f, c in variant)
                survivors.append(cand)
            refuted.extend(sub_refuted)
    survivors.sort(key=lambda c: (c['score'], c['kind']))
    survivors = _dedupe(survivors)
    for cand in survivors:
        cand['evidence'] = {**cand.get('evidence', {}),
                            'discovery_samples': len(samples)}
    return {'candidates': survivors, 'refuted': refuted,
            'stats': {'samples': len(samples), 'train': len(train), 'valid': len(valid),
                      'survivors': len(survivors)}}


def challenge(candidate, oracle, points):
    for x in points:
        xf = tuple(Fraction(v) for v in x)
        expected = oracle(xf)
        if expected is None:
            continue
        expected = Fraction(expected)
        got = eval_candidate(candidate, xf)
        if got != expected:
            return False, {'point': [str(v) for v in xf], 'expected': str(expected),
                           'got': None if got is None else str(got)}
    return True, None


def challenge_sequence(candidate, values):
    values = [Fraction(v) for v in values]
    if candidate['kind'] not in ('recurrence', 'piecewise_recurrence'):
        return False, {'reason': '非递推候选'}
    if candidate['kind'] == 'piecewise_recurrence':
        start = max(candidate['period'] * m['order']
                    for m in candidate['group_models'].values())
    else:
        start = candidate['order'] * candidate.get('step', 1)
    for n in range(start, len(values)):
        got = predict_sequence(candidate, values[:n], n)
        if got != values[n]:
            return False, {'n': n, 'expected': str(values[n]),
                           'got': None if got is None else str(got)}
    return True, None


def discover_sequence(values, min_extra=2):
    values = [Fraction(v) for v in values]
    cut = max(1, (7 * len(values)) // 10)
    survivors, refuted = [], []

    def consider(candidate, rows_count, valid_indices, step=1):
        if rows_count < candidate['n_params'] + min_extra:
            return
        bad = None
        for n in valid_indices:
            if predict_sequence(candidate, values[:n], n) != values[n]:
                bad = n
                break
        candidate = dict(candidate)
        candidate['evidence'] = {'train_equations': rows_count,
                                 'valid': len(valid_indices)}
        if bad is None:
            candidate['status'] = 'CONJECTURED'
            survivors.append(candidate)
        else:
            refuted.append({'spec': describe(candidate)[:60], 'status': 'REFUTED',
                            'counterexample_n': bad})

    for order in range(1, 5):
        for forcing_degree in range(3):
            monos = monomials(1, forcing_degree)
            rows, rhs = [], []
            for n in range(order, cut):
                rows.append([values[n - 1 - i] for i in range(order)]
                            + _eval_monomials(monos, (Fraction(n),)))
                rhs.append(values[n])
            coeffs = solve_linear(rows, rhs)
            if coeffs is None:
                continue
            cand = {'kind': 'recurrence', 'order': order, 'monos': monos,
                    'coeffs': coeffs, 'n_params': len(coeffs),
                    'score': _score(len(coeffs), forcing_degree, coeffs)}
            consider(cand, len(rows), range(cut, len(values)))

    for period in (2, 3):
        group_models = {}
        rows_total = 0
        feasible = True
        for residue in range(period):
            chosen = None
            for order in (1, 2, 3):
                for forcing_degree in range(2):
                    monos = monomials(1, forcing_degree)
                    rows, rhs = [], []
                    for n in range(cut):
                        if n % period != residue or n < period * order:
                            continue
                        rows.append([values[n - period * (i + 1)] for i in range(order)]
                                    + _eval_monomials(monos, (Fraction(n),)))
                        rhs.append(values[n])
                    coeffs = solve_linear(rows, rhs)
                    if coeffs is None or len(rows) <= len(coeffs):
                        continue
                    candidate_sub = {'order': order, 'monos': monos, 'coeffs': coeffs}
                    key = (len(coeffs), order, forcing_degree)
                    if chosen is None or key < chosen[0]:
                        chosen = (key, candidate_sub, len(rows))
                    break
                if chosen is not None:
                    break
            if chosen is None:
                feasible = False
                break
            group_models[residue] = chosen[1]
            rows_total += chosen[2]
        if not feasible:
            continue
        n_params = sum(len(m['coeffs']) for m in group_models.values())
        flat = [c for m in group_models.values() for c in m['coeffs']]
        cand = {'kind': 'piecewise_recurrence', 'period': period, 'step': period,
                'group_models': group_models, 'n_params': n_params,
                'score': _score(n_params, 0, flat) + 50 * period}
        consider(cand, rows_total, range(cut, len(values)), step=period)

    survivors.sort(key=lambda c: c['score'])
    survivors = _dedupe(survivors)
    return {'candidates': survivors, 'refuted': refuted,
            'stats': {'samples': len(values), 'train_equations_up_to': cut}}


def eval_implicit(candidate, point):
    point = tuple(Fraction(v) for v in point)
    return _eval_poly(candidate['coeffs'], candidate['monos'], point)


def predict_from_implicit(candidate, x):
    """关系对最后一个变量的次数为 1 时解出它。"""
    dim = len(x)
    by_power = {}
    for coeff, exp in zip(candidate['coeffs'], candidate['monos']):
        if not coeff:
            continue
        power = exp[-1]
        rest = Fraction(1)
        for xi, e in zip(x, exp[:-1]):
            if e:
                rest *= xi ** e
        by_power[power] = by_power.get(power, Fraction(0)) + coeff * rest
    if set(by_power) - {0, 1} or 1 not in by_power or by_power[1] == 0:
        return None
    return -by_power.get(0, Fraction(0)) / by_power[1]


def discover_implicit(points, max_degree=3):
    points = [tuple(Fraction(v) for v in p) for p in points]
    if not points:
        return {'candidates': [], 'refuted': []}
    dim = len(points[0])
    paired = [(p, Fraction(1)) for p in points]
    train, valid = split_samples(paired)
    train_points = [p for p, _ in train]
    valid_points = [p for p, _ in valid]
    survivors = []
    for degree in range(1, max_degree + 1):
        monos = monomials(dim, degree)
        rows = [_eval_monomials(monos, p) for p in train_points]
        basis = nullspace(rows, len(monos))
        if len(basis) != 1:
            continue
        coeffs = _primitive(basis[0])
        if len(train_points) <= sum(1 for c in coeffs if c):
            continue
        candidate = {'kind': 'implicit', 'monos': monos, 'coeffs': coeffs,
                     'n_params': max(1, sum(1 for c in coeffs if c) - 1),
                     'score': _score(sum(1 for c in coeffs if c) - 1, degree, coeffs),
                     'status': 'CONJECTURED',
                     'evidence': {'train': len(train_points), 'valid': len(valid_points)}}
        if all(eval_implicit(candidate, p) == 0 for p in valid_points):
            survivors.append(candidate)
    survivors.sort(key=lambda c: c['score'])
    return {'candidates': _dedupe(survivors), 'refuted': []}


def challenge_implicit(candidate, oracle_points):
    for point in oracle_points:
        if eval_implicit(candidate, point) != 0:
            return False, {'point': [str(Fraction(v)) for v in point]}
    return True, None


def describe(candidate):
    if candidate['kind'] == 'featured':
        return (f"featured[{','.join(n for n, _f, _c in candidate['features'])}] "
                f"({describe(candidate['base'])})")
    if candidate['kind'] == 'poly':
        terms = [f'{c}*x^{e}' for c, e in zip(candidate['coeffs'], candidate['monos']) if c]
        return 'poly: ' + (' + '.join(terms) or '0')
    if candidate['kind'] == 'rational':
        return (f"rational: coeffs={candidate['coeffs']} "
                f"p_monos={len(candidate['p_monos'])} q_monos={len(candidate['q_monos'])}")
    if candidate['kind'] == 'piecewise':
        return f"piecewise by {candidate['group_spec']}: groups={sorted(candidate['groups'], key=str)}"
    if candidate['kind'] == 'implicit':
        terms = [f'{c}*x^{e}' for c, e in zip(candidate['coeffs'], candidate['monos']) if c]
        return 'implicit: ' + ' + '.join(terms) + ' = 0'
    if candidate['kind'] == 'piecewise_recurrence':
        return (f"piecewise_recurrence period={candidate['period']} "
                f"models={candidate['group_models']}")
    return (f"recurrence order={candidate['order']} coeffs={candidate['coeffs']} "
            f"forcing_monos={candidate['monos']}")
