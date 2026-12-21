"""代数结构元搜索：从二元二次型与双线性乘法律中发现范数可乘结构。

搜索分两步：先用基元素处的范数等式剪枝（必要条件），再对入选者用
discocheck 的多项式恒等式精确验证（充分条件）。等价关系为整数行列式
±1 的坐标变换；每对候选结构之间的搬运矩阵由二次型的等价条件生成。
本模块不预置任何具体结构的名字、系数或特殊分支。
"""
import argparse
import json
import resource
import sys
import time
from fractions import Fraction
from itertools import product

from . import discocheck as dc


def _peak_mb():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss / 1e6 if sys.platform == 'darwin' else rss / 1024


def _frac_json(f):
    f = Fraction(f)
    return [f.numerator, f.denominator] if f.denominator != 1 else f.numerator


def forms(config):
    out = []
    for a in range(config['a'][0], config['a'][1] + 1):
        for c in range(config['c'][0], config['c'][1] + 1):
            for b in range(config['b'][0], config['b'][1] + 1):
                if dc.positive_definite((a, b, c)):
                    out.append((a, b, c))
    return out


def _vectors(form, target, lo, hi):
    a, b, c = form
    return [(x, y) for x in range(lo, hi + 1) for y in range(lo, hi + 1)
            if a * x * x + b * x * y + c * y * y == target]


def _unit_candidates(law):
    """由 unit*e1=e1、unit*e2=e2 的四个线性方程两两求解得候选单位元。"""
    alpha, beta, gamma, delta, alpha2, beta2, gamma2, delta2 = law
    equations = [(alpha, gamma, 1), (alpha2, gamma2, 0),
                 (beta, delta, 0), (beta2, delta2, 1)]
    candidates = set()
    for i in range(len(equations)):
        for j in range(i + 1, len(equations)):
            (p1, q1, r1), (p2, q2, r2) = equations[i], equations[j]
            det = p1 * q2 - p2 * q1
            if det == 0:
                continue
            candidates.add((Fraction(r1 * q2 - r2 * q1, det),
                            Fraction(p1 * r2 - p2 * r1, det)))
    return sorted(candidates, key=lambda e: (e[0].denominator * e[1].denominator,
                                             abs(e[0]), abs(e[1])))


def _find_unit(law):
    for unit in _unit_candidates(law):
        if dc.verify_unit(law, unit):
            integral = unit[0].denominator == unit[1].denominator == 1
            return unit, integral
    return None, False


def _find_conjugation(form, law, unit, lo, hi):
    for coeffs in product(range(lo, hi + 1), repeat=4):
        if dc.verify_conjugation(form, law, coeffs, unit):
            return coeffs
    return None


def analyse(form, law, config):
    checks = dc.verify_structure(form, law)
    unit, integral = _find_unit(law)
    conjugation = None
    if unit is not None:
        conjugation = _find_conjugation(form, law, unit,
                                         config['conj'][0], config['conj'][1])
    return {
        'form': list(form),
        'law': list(law),
        'positive_definite': checks['positive_definite'],
        'norm_multiplicative': checks['norm_multiplicative'],
        'commutative': checks['commutative'],
        'associative': checks['associative'],
        'unit': None if unit is None else [_frac_json(unit[0]), _frac_json(unit[1])],
        'unit_integral': integral,
        'conjugation': None if conjugation is None else list(conjugation),
        'no_zero_divisors': dc.no_zero_divisors(form, law),
        'discriminant': form[1] ** 2 - 4 * form[0] * form[2],
    }


def find_structures(config, stats):
    lo, hi = config['coeff']
    found = []
    for form in forms(config):
        stats['forms_tested'] += 1
        a, _b, c = form
        lists = [_vectors(form, a * a, lo, hi), _vectors(form, a * c, lo, hi),
                 _vectors(form, a * c, lo, hi), _vectors(form, c * c, lo, hi)]
        combos = 1
        for lst in lists:
            combos *= len(lst)
        stats['basis_combos_tested'] += combos
        if combos == 0:
            stats['forms_pruned_by_basis'] += 1
            continue
        for v11, v12, v21, v22 in product(*lists):
            law = (v11[0], v12[0], v21[0], v22[0], v11[1], v12[1], v21[1], v22[1])
            stats['identity_checks'] += 1
            if dc.norm_multiplicative(form, law):
                found.append((form, law))
    return found


def _transporter_candidates(source, target, lo, hi):
    """生成把 source 的二次型搬到 target 的矩阵候选（列为原基像）。"""
    (a2, b2, c2), _ = target
    (a1, b1, c1), _ = source
    cols1 = _vectors(source[0], a2, lo, hi)
    cols2 = _vectors(source[0], c2, lo, hi)
    for v in cols1:
        for w in cols2:
            if (2 * a1 * v[0] * w[0] + b1 * (v[0] * w[1] + v[1] * w[0])
                    + 2 * c1 * v[1] * w[1]) != b2:
                continue
            if abs(v[0] * w[1] - v[1] * w[0]) != 1:
                continue
            yield ((v[0], w[0]), (v[1], w[1]))


def equivalence_classes(structures, analysed, config, stats):
    """按判别式与整数单位元范数分组，再用整数坐标变换的搬运验证并类。"""
    lo, hi = config['transport']
    groups = {}
    for i, item in enumerate(analysed):
        unit_norm = None
        if item['unit_integral']:
            u = item['unit']
            a, b, c = item['form']
            unit_norm = a * u[0] ** 2 + b * u[0] * u[1] + c * u[1] ** 2
        groups.setdefault((item['discriminant'], unit_norm), []).append(i)
    parent = list(range(len(structures)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for members in groups.values():
        for ii in range(len(members)):
            for jj in range(ii + 1, len(members)):
                i, j = members[ii], members[jj]
                if find(i) == find(j):
                    continue
                for transport in _transporter_candidates(structures[i], structures[j], lo, hi):
                    stats['equivalence_checks'] += 1
                    if dc.verify_equivalence(structures[i], structures[j], transport):
                        parent[find(j)] = find(i)
                        break
    classes = {}
    for i in range(len(structures)):
        classes.setdefault(find(i), []).append(i)
    return sorted(classes.values(),
                  key=lambda members: (structures[members[0]][0], structures[members[0]][1]))


def run_discovery(config=None):
    config = config or {'a': [1, 5], 'c': [1, 5], 'b': [-5, 5],
                        'coeff': [-2, 2], 'conj': [-2, 2], 'transport': [-4, 4]}
    started = time.monotonic()
    stats = {'forms_tested': 0, 'forms_pruned_by_basis': 0,
             'basis_combos_tested': 0, 'identity_checks': 0, 'equivalence_checks': 0}
    found = find_structures(config, stats)
    analysed = [analyse(form, law, config) for form, law in found]
    classes = equivalence_classes(found, analysed, config, stats)
    stats['elapsed_s'] = round(time.monotonic() - started, 3)
    stats['peak_mb'] = round(_peak_mb(), 1)
    stats['structures_found'] = len(found)
    return {'config': config, 'stats': stats,
            'structures': analysed,
            'equivalence_classes': classes,
            'representatives': [members[0] for members in classes]}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='代数结构元搜索（第一阶段）')
    parser.add_argument('--a', nargs=2, type=int, default=[1, 5])
    parser.add_argument('--c', nargs=2, type=int, default=[1, 5])
    parser.add_argument('--b', nargs=2, type=int, default=[-5, 5])
    parser.add_argument('--coeff', nargs=2, type=int, default=[-2, 2])
    parser.add_argument('--conj', nargs=2, type=int, default=[-2, 2])
    parser.add_argument('--transport', nargs=2, type=int, default=[-4, 4])
    parser.add_argument('--out')
    args = parser.parse_args()
    result = run_discovery({'a': args.a, 'c': args.c, 'b': args.b,
                            'coeff': args.coeff, 'conj': args.conj,
                            'transport': args.transport})
    summary = {'stats': result['stats'],
               'classes': [{'representative': result['structures'][members[0]],
                            'size': len(members),
                            'members': [result['structures'][i] for i in members]}
                           for members in result['equivalence_classes']]}
    print(json.dumps(summary, ensure_ascii=False, indent=1))
    if args.out:
        with open(args.out, 'w', encoding='utf-8') as fh:
            json.dump(result, fh, ensure_ascii=False, indent=1)
