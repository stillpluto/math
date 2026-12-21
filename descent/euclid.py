"""范数欧几里得性质分类搜索（第二阶段）。

对第一阶段发现的每个含整数单位元的结合环（二次型 + 乘法律）：
先用线性方程求共轭候选并由核验器复核；再计算覆盖半径
M(Q)=sup_x min_z Q(x-z) 的精确值（Voronoi 分区）；M<1 时优先用
均匀网格自适应细分生成覆盖证书，M≥1 时用最深洞点生成否定证书
（洞点处对所有格点 Q≥1，由 κ 界截断证明）。状态只由通过
discocheck.verify_euclidean_certificate 的证书支持：搜索器给出的
结论若核验不过，降级为 UNKNOWN 并记录原因。
"""
import argparse
import json
import time
from fractions import Fraction
from itertools import combinations, product

from . import discocheck as dc


def _frac_json(value):
    value = Fraction(value)
    return [value.numerator, value.denominator]


def _solve(matrix, rhs):
    """Fraction 高斯消元解方阵；奇异返回 None。"""
    n = len(rhs)
    rows = [list(matrix[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if rows[r][col]), None)
        if pivot is None:
            return None
        rows[col], rows[pivot] = rows[pivot], rows[col]
        for r in range(n):
            if r != col and rows[r][col]:
                factor = rows[r][col] / rows[col][col]
                rows[r] = [a - factor * b for a, b in zip(rows[r], rows[col])]
    return tuple(rows[i][n] / rows[i][i] for i in range(n))


def _conjugation_candidates(form, law, unit):
    """由基元素条件 e_i·J(e_i)=Q(e_i)·unit 的线性方程组导出候选。"""
    a, b, c = form
    equations = []
    basis_data = [((1, 0), a, ((1, 0, 0, 0), (0, 0, 1, 0))),
                  ((0, 1), c, ((0, 1, 0, 0), (0, 0, 0, 1)))]
    for e, qe, (j0, j1) in basis_data:
        for row_idx, law_row in enumerate((law[0:4], law[4:8])):
            total = [Fraction(0)] * 4
            for coeff, base, comp in ((law_row[0], e[0], j0), (law_row[1], e[0], j1),
                                      (law_row[2], e[1], j0), (law_row[3], e[1], j1)):
                if coeff and base:
                    total = [t + coeff * base * u for t, u in zip(total, comp)]
            equations.append((total, Fraction(qe * unit[row_idx])))
    candidates = set()
    for chosen in combinations(range(len(equations)), 4):
        solved = _solve([equations[i][0] for i in chosen],
                        [equations[i][1] for i in chosen])
        if solved is not None:
            candidates.add(solved)
    return sorted(candidates, key=lambda m: sum(abs(v) for v in m))


def find_conjugation(form, law, unit, bound=3):
    for candidate in _conjugation_candidates(form, law, unit):
        if dc.verify_conjugation(form, law, candidate, unit):
            return candidate
    for candidate in product(range(-bound, bound + 1), repeat=4):
        if dc.verify_conjugation(form, law, candidate, unit):
            return tuple(Fraction(v) for v in candidate)
    return None


def _covering_search(form, grids=(1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128)):
    best = None
    for grid in grids:
        upper = dc.upper_bound(form, grid)
        if best is None or upper < best[1]:
            best = (grid, upper)
        if upper < 1:
            return {'grid': grid, 'upper': _frac_json(upper)}, upper
    return {'grid': best[0], 'upper': _frac_json(best[1])}, best[1]


def classify(form, law, unit, form_cache):
    form_key = tuple(form)
    if form_key not in form_cache:
        exact, point = dc.voronoi_upper_bound(form_key)
        covering, _grid_upper = (None, None)
        if exact < 1:
            covering, _grid_upper = _covering_search(form_key)
        form_cache[form_key] = {'exact': exact, 'point': point, 'covering': covering}
    info = form_cache[form_key]
    exact, point = info['exact'], info['point']
    matrix = find_conjugation(form_key, tuple(law), tuple(unit))
    if matrix is None:
        status, reason = 'UNKNOWN', '未找到共轭'
    elif exact >= 1:
        status = 'DISPROVED' if dc.verify_lower_bound(form_key, point, 1) else 'UNKNOWN'
        reason = '' if status == 'DISPROVED' else '否定证书未通过复核'
    else:
        status, reason = 'PROVED', ''
    conjugation_json = None
    if matrix is not None:
        conjugation_json = [_frac_json(v) for v in matrix]
    cert = {
        'form': list(form_key),
        'law': list(law),
        'unit': list(unit),
        'conjugation': conjugation_json,
        'status': status,
        'reason': reason,
        'M': {
            'lower_point': [_frac_json(point[0]), _frac_json(point[1])],
            'lower': _frac_json(exact),
            'upper': _frac_json(exact),
            'upper_method': 'voronoi',
            'exact': True,
        },
        'covering': info['covering'],
    }
    if not dc.verify_euclidean_certificate(cert):
        cert['status'] = 'UNKNOWN'
        cert['reason'] = '证书未通过独立核验'
    return cert


def classify_rings(structures):
    """structures 为第一阶段 analysed 列表，只处理结合且有整数单位元者。"""
    rings = [s for s in structures if s['associative'] and s['unit_integral']]
    cache = {}
    certificates = []
    for item in rings:
        unit = tuple(item['unit'])
        certificates.append(classify(tuple(item['form']), tuple(item['law']), unit, cache))
    summary = {}
    for cert in certificates:
        disc = cert['form'][1] ** 2 - 4 * cert['form'][0] * cert['form'][2]
        entry = summary.setdefault(str(disc), {'PROVED': 0, 'DISPROVED': 0, 'UNKNOWN': 0})
        entry[cert['status']] += 1
        # 同一判别式可能有不同二次型/M 值，按二次型分别记录在 forms 中
        forms = entry.setdefault('forms', {})
        fkey = str(cert['form'])
        fentry = forms.setdefault(fkey, {'PROVED': 0, 'DISPROVED': 0, 'UNKNOWN': 0,
                                         'M': cert['M']['lower']})
        fentry[cert['status']] += 1
    return {'certificates': certificates,
            'summary_by_discriminant': summary,
            'forms_M': {str(k): _frac_json(v['exact']) for k, v in cache.items()},
            'counts': {s: sum(1 for c in certificates if c['status'] == s)
                       for s in ('PROVED', 'DISPROVED', 'UNKNOWN')}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='范数欧几里得分类（第二阶段）')
    parser.add_argument('--input', default='results/discovery-phase1-expanded.json')
    parser.add_argument('--out', default='results/euclid-classification.json')
    args = parser.parse_args()
    with open(args.input, encoding='utf-8') as fh:
        data = json.load(fh)
    started = time.monotonic()
    result = classify_rings(data['structures'])
    result['elapsed_s'] = round(time.monotonic() - started, 3)
    print(json.dumps({'counts': result['counts'], 'elapsed_s': result['elapsed_s'],
                      'forms_M': result['forms_M']}, ensure_ascii=False, indent=1, default=str))
    with open(args.out, 'w', encoding='utf-8') as fh:
        json.dump(result, fh, ensure_ascii=False, indent=1)
