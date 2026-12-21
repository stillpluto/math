"""通用数学猜想发现引擎（精确有理数）。

输入只是样本表（输入点 → 精确有理输出），输出按复杂度排序的候选
表达式及其拟合/验证证据。引擎不预设任何目标公式，不读取外部文件，
不访问生成数据的代码。有限样本拟合且通过保留集验证的候选标记为
CONJECTURED；被保留集或挑战点推翻的标记记为 REFUTED；本引擎
永不输出 PROVED。
"""
from fractions import Fraction
from itertools import combinations, product


def _coeff_bits(value):
    value = Fraction(value)
    return value.numerator.bit_length() + value.denominator.bit_length()


def _score(params, degree, coeffs, penalty=0):
    return (100 * len(params) + 10 * degree + penalty
            + sum(_coeff_bits(c) for c in coeffs))


def solve_linear(rows, rhs):
    """唯一解的精确高斯消元；无解或解不唯一时返回 None。"""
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
    for row, col in zip([row for row in aug if any(row[:n])], pivots):
        solution[col] = row[n]
    return solution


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
            value *= xi ** e
        values.append(value)
    return values


def _eval_poly(coeffs, monos, x):
    return sum(c * v for c, v in zip(coeffs, _eval_monomials(monos, x)))


def _fit_poly(train, monos):
    rows = [_eval_monomials(monos, x) for x, _y in train]
    return solve_linear(rows, [y for _x, y in train])


def _fit_rational(train, dim, deg_p, deg_q):
    p_monos = monomials(dim, deg_p)
    q_monos = [m for m in monomials(dim, deg_q) if any(m)]
    rows = []
    rhs = []
    for x, y in train:
        rows.append(_eval_monomials(p_monos, x)
                    + [-y * v for v in _eval_monomials(q_monos, x)])
        rhs.append(y)
    solution = solve_linear(rows, rhs)
    if solution is None:
        return None
    return p_monos, q_monos, solution


def _group_key(kind, x):
    """分组键只由输入点本身决定。"""
    first = x[0]
    if kind == 'sign':
        return (first > 0) - (first < 0)
    if kind == 'signeq':
        return 1 if first >= 0 else -1
    if first.denominator != 1:
        return None
    if kind.startswith('mod'):
        return int(first) % int(kind[3:])
    return None


_GROUP_KINDS = ('mod2', 'mod3', 'mod4', 'mod5', 'sign', 'signeq')


def eval_candidate(candidate, x):
    kind = candidate['kind']
    if kind == 'poly':
        return _eval_poly(candidate['coeffs'], candidate['monos'], x)
    if kind == 'rational':
        p_monos, q_monos, coeffs = candidate['p_monos'], candidate['q_monos'], candidate['coeffs']
        denom = 1 + _eval_poly(coeffs[len(p_monos):], q_monos, x)
        if denom == 0:
            return None
        return _eval_poly(coeffs[:len(p_monos)], p_monos, x) / denom
    if kind == 'piecewise':
        key = _group_key(candidate['group'], x)
        sub = candidate['groups'].get(key)
        if sub is None:
            return None
        return _eval_poly(sub['coeffs'], sub['monos'], x)
    raise ValueError('recurrence 候选需要序列上下文，请用 predict_sequence')


def predict_sequence(candidate, history, n):
    """history 为 n 之前的真值；返回对 y_n 的一次预测。"""
    if candidate['kind'] != 'recurrence':
        return eval_candidate(candidate, (Fraction(n),))
    order = candidate['order']
    value = sum(c * history[n - 1 - i] for i, c in enumerate(candidate['coeffs'][:order]))
    forcing = candidate['coeffs'][order:]
    value += _eval_poly(forcing, candidate['monos'], (Fraction(n),))
    return value


def _validate(candidate, samples):
    """返回首个反例样本；全部通过返回 None。"""
    for x, y in samples:
        if eval_candidate(candidate, x) != y:
            return (x, y)
    return None


def _specs(dim):
    specs = []
    max_deg = 6 if dim == 1 else 4 if dim == 2 else 3
    for degree in range(max_deg + 1):
        monos = monomials(dim, degree)
        if len(monos) <= 40:
            specs.append(('poly', degree, monos))
    for deg_p in range(4):
        for deg_q in range(1, 5):
            p_monos = monomials(dim, deg_p)
            q_monos = monomials(dim, deg_q)
            if len(p_monos) + len(q_monos) - 1 <= 40:
                specs.append(('rational', deg_p, deg_q, p_monos, q_monos))
    for group in _GROUP_KINDS:
        for degree in range(4):
            specs.append(('piecewise', group, degree))
    return specs


def _build(spec, train):
    dim = len(train[0][0])
    if spec[0] == 'poly':
        coeffs = _fit_poly(train, spec[2])
        if coeffs is None:
            return None
        return {'kind': 'poly', 'monos': spec[2], 'coeffs': coeffs,
                'params': list(range(len(coeffs))),
                'score': _score(coeffs, spec[1], coeffs)}
    if spec[0] == 'rational':
        fitted = _fit_rational(train, dim, spec[1], spec[2])
        if fitted is None:
            return None
        p_monos, q_monos, coeffs = fitted
        return {'kind': 'rational', 'p_monos': p_monos, 'q_monos': q_monos,
                'coeffs': coeffs, 'params': list(range(len(coeffs))),
                'score': _score(coeffs, spec[1] + spec[2], coeffs)}
    _kind, group, degree = spec
    groups = {}
    monos = monomials(dim, degree)
    by_key = {}
    for x, y in train:
        key = _group_key(group, x)
        if key is None:
            return None
        by_key.setdefault(key, []).append((x, y))
    if len(by_key) < 2:
        return None
    coeffs_all = []
    for key, items in sorted(by_key.items()):
        if len(items) <= len(monos):
            return None
        coeffs = _fit_poly(items, monos)
        if coeffs is None:
            return None
        groups[key] = {'monos': monos, 'coeffs': coeffs}
        coeffs_all.extend(coeffs)
    penalty = 50 * len(groups)
    return {'kind': 'piecewise', 'group': group, 'groups': groups,
            'params': list(range(len(coeffs_all))),
            'score': _score(coeffs_all, degree * len(groups), coeffs_all, penalty)}


def _canonical_key(candidate):
    if candidate['kind'] == 'poly':
        return ('poly', tuple((m, c) for m, c in zip(candidate['monos'], candidate['coeffs']) if c))
    if candidate['kind'] == 'rational':
        p_monos, q_monos = candidate['p_monos'], candidate['q_monos']
        coeffs = candidate['coeffs']
        p_part = tuple((m, c) for m, c in zip(p_monos, coeffs[:len(p_monos)]) if c)
        q_part = (((0,) * len(q_monos[0]), Fraction(1)),) + tuple(
            (m, c) for m, c in zip(q_monos, coeffs[len(p_monos):]) if c)
        return ('rational', p_part, q_part)
    if candidate['kind'] == 'piecewise':
        return ('piecewise', candidate['group'], tuple(
            (k, tuple(sub['monos']), tuple(sub['coeffs']))
            for k, sub in sorted(candidate['groups'].items(), key=lambda kv: str(kv[0]))))
    return ('recurrence', candidate['order'],
            tuple(candidate['coeffs'][:candidate['order']]),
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


def split_samples(samples):
    """按样本内容哈希划分（顺序无关），避免周期数据整组落入同一侧。"""
    import hashlib
    ordered = sorted(samples, key=lambda s: hashlib.sha256(repr(s).encode()).digest())
    valid = ordered[2::3]
    train = [s for i, s in enumerate(ordered) if i % 3 != 2]
    return train, valid


def discover(samples, min_extra=2):
    """对函数样本发现候选：发现集拟合 + 保留集验证，返回排序后的候选与被否记录。"""
    samples = [((tuple(Fraction(v) for v in x)), Fraction(y)) for x, y in samples]
    if not samples:
        return {'candidates': [], 'refuted': [], 'stats': {'samples': 0}}
    train, valid = split_samples(samples)
    dim = len(samples[0][0])
    survivors, refuted = [], []
    tried = accepted = 0
    for spec in _specs(dim):
        candidate = _build(spec, train)
        if candidate is None:
            continue
        tried += 1
        if len(train) < len(candidate['params']) + min_extra:
            refuted.append({'spec': str(spec[:3]), 'reason': '样本不足以过拟合检验',
                            'status': 'REFUTED'})
            continue
        bad_train = _validate(candidate, train)
        if bad_train is not None:
            continue
        bad = _validate(candidate, valid)
        candidate = dict(candidate)
        candidate['evidence'] = {'train': len(train), 'valid': len(valid),
                                 'discovery_samples': len(samples)}
        if bad is None:
            candidate['status'] = 'CONJECTURED'
            survivors.append(candidate)
            accepted += 1
        else:
            refuted.append({'spec': str(spec[:3]), 'status': 'REFUTED',
                            'counterexample': ([str(v) for v in bad[0]], str(bad[1]))})
    survivors.sort(key=lambda c: (c['score'], c['kind'], str(c.get('group', ''))))
    survivors = _dedupe(survivors)
    return {'candidates': survivors, 'refuted': refuted,
            'stats': {'samples': len(samples), 'train': len(train), 'valid': len(valid),
                      'specs_tried': tried, 'survivors': accepted}}


def challenge(candidate, oracle, points):
    """oracle(x) 返回精确值或 None（无定义则跳过）。返回是否通过与反例。"""
    for x in points:
        xf = tuple(Fraction(v) for v in x)
        expected = oracle(xf)
        if expected is None:
            continue
        expected = Fraction(expected)
        got = eval_candidate(candidate, xf)
        if got != expected:
            return False, {'point': [str(Fraction(v)) for v in x],
                           'expected': str(expected), 'got': None if got is None else str(got)}
    return True, None


def challenge_sequence(candidate, values):
    """从初始段滚动预测整列，与真值逐项比较。"""
    values = [Fraction(v) for v in values]
    history = list(values[:candidate['order']]) if candidate['kind'] == 'recurrence' else []
    if candidate['kind'] != 'recurrence':
        return False, {'reason': '非递推候选'}
    for n in range(candidate['order'], len(values)):
        got = predict_sequence(candidate, values[:n], n)
        if got != values[n]:
            return False, {'n': n, 'expected': str(values[n]), 'got': str(got)}
    return True, None


def discover_sequence(values, min_extra=2):
    """对整数序列发现常系数线性递推（可带多项式强迫项）。"""
    values = [Fraction(v) for v in values]
    cut = max(1, (7 * len(values)) // 10)
    train_idx = list(range(0, cut))
    valid_idx = list(range(cut, len(values)))
    survivors, refuted = [], []
    for order in range(1, 5):
        for forcing_degree in range(3):
            monos = monomials(1, forcing_degree)
            rows, rhs = [], []
            for n in train_idx:
                if n < order:
                    continue
                rows.append([values[n - 1 - i] for i in range(order)]
                            + _eval_monomials(monos, (Fraction(n),)))
                rhs.append(values[n])
            coeffs = solve_linear(rows, rhs)
            if coeffs is None:
                continue
            candidate = {'kind': 'recurrence', 'order': order, 'monos': monos,
                         'coeffs': coeffs, 'params': list(range(len(coeffs))),
                         'score': _score(coeffs, forcing_degree, coeffs)}
            if len(rows) < len(coeffs) + min_extra:
                refuted.append({'spec': f'recurrence order={order} forcing={forcing_degree}',
                                'status': 'REFUTED', 'reason': '样本不足以过拟合检验'})
                continue
            bad = None
            for n in valid_idx:
                if predict_sequence(candidate, values[:n], n) != values[n]:
                    bad = n
                    break
            candidate = dict(candidate)
            candidate['evidence'] = {'train_equations': len(rows), 'valid': len(valid_idx)}
            if bad is None:
                candidate['status'] = 'CONJECTURED'
                survivors.append(candidate)
            else:
                refuted.append({'spec': f'recurrence order={order} forcing={forcing_degree}',
                                'status': 'REFUTED', 'counterexample_n': bad})
    survivors.sort(key=lambda c: c['score'])
    survivors = _dedupe(survivors)
    return {'candidates': survivors, 'refuted': refuted,
            'stats': {'samples': len(values), 'train_equations_up_to': cut}}


def describe(candidate):
    """把候选变成可读字符串与可序列化摘要（不含 callable）。"""
    if candidate['kind'] == 'poly':
        terms = []
        for coeff, exp in zip(candidate['coeffs'], candidate['monos']):
            if coeff:
                terms.append(f'{coeff}*x^{exp}')
        return 'poly: ' + (' + '.join(terms) or '0')
    if candidate['kind'] == 'rational':
        return (f"rational: P(deg{max(sum(e) for e in candidate['p_monos'])}) / "
                f"Q(deg{max(sum(e) for e in candidate['q_monos'])}) coeffs="
                f"{candidate['coeffs']}")
    if candidate['kind'] == 'piecewise':
        return f"piecewise by {candidate['group']}: {sorted(candidate['groups'])}"
    return (f"recurrence order={candidate['order']} coeffs={candidate['coeffs']} "
            f"forcing_monos={candidate['monos']}")
