"""猜想引擎验收基准：数据生成器与发现引擎严格隔离。

本文件只负责生成带精确 oracle 的数据集并调用 descent.conjecture；
引擎模块不导入本文件，也不读取任何公式或外部真值。
真实数据部分只读取第二阶段输出 results/euclid-classification.json
中的二次型与 M 值（不读取第三阶段文件）。
"""
import argparse
import json
import resource
import sys
import time
from fractions import Fraction

from descent.conjecture import challenge, challenge_sequence, describe, discover, discover_sequence

F = Fraction


def _fn(name, category, oracle, xs):
    samples = []
    for x in xs:
        y = oracle(tuple(F(v) for v in x))
        if y is not None:
            samples.append((tuple(F(v) for v in x), F(y)))
    return {'name': name, 'category': category, 'kind': 'function',
            'samples': samples, 'oracle': oracle}


def _seq(name, values, extended):
    return {'name': name, 'category': 'recurrence', 'kind': 'sequence',
            'samples': list(values), 'oracle_values': list(extended)}


def _fib(n):
    a, b = 1, 1
    out = [a, b]
    while len(out) < n:
        out.append(out[-1] + out[-2])
    return out[:n]


def _recurrence(seeds, step, n):
    out = list(seeds)
    while len(out) < n:
        out.append(step(out))
    return out[:n]


def datasets():
    one = [(x,) for x in range(-4, 16)]
    one_long = one + [(x,) for x in range(16, 20)]
    grid2 = [(x, y) for x in range(-2, 4) for y in range(-1, 4)]
    grid2_pos = [(x, y) for x in range(0, 4) for y in range(0, 4)]
    grid3 = [(x, y, z) for x in (-2, -1, 0, 1) for y in (-2, -1, 0, 1) for z in (-2, -1, 0, 1)]
    data = [
        _fn('poly_linear', 'polynomial', lambda x: 2 * x[0] + 3, one_long),
        _fn('poly_quad', 'polynomial', lambda x: x[0] ** 2 - 2 * x[0] + 5, one_long),
        _fn('poly_cubic', 'polynomial', lambda x: 3 * x[0] ** 3 + x[0] - 2, one_long),
        _fn('poly_neg_quad', 'polynomial', lambda x: -x[0] ** 2 + 4 * x[0] - 1, one_long),
        _fn('poly_quartic_sparse', 'polynomial', lambda x: x[0] ** 4 + 2 * x[0] ** 2 + 1, one_long),
        _fn('poly_constant', 'polynomial', lambda x: F(7), one_long),
        _fn('poly_factored_cubic', 'polynomial',
            lambda x: (x[0] - 1) * (x[0] - 2) * (x[0] - 3), one_long),
        _fn('poly_rational_coeffs', 'polynomial',
            lambda x: F(1, 2) * x[0] ** 2 - 3 * x[0] + F(5, 2), one_long),
        _fn('poly_x4_plus1', 'polynomial', lambda x: x[0] ** 4 + 1, one_long),
        _fn('bipoly_quad', 'polynomial', lambda x: x[0] ** 2 + x[0] * x[1] + 2 * x[1] ** 2, grid2),
        _fn('bipoly_cross', 'polynomial', lambda x: 2 * x[0] * x[1] - x[1] ** 2 + x[0], grid2),
        _fn('bipoly_cubic', 'polynomial', lambda x: x[0] ** 3 - x[1] ** 3 + 2 * x[0] * x[1], grid2),
        _fn('tripoly', 'polynomial', lambda x: x[0] + 2 * x[1] - 3 * x[2] + x[0] * x[2], grid3),
        _fn('rat_linear', 'rational',
            lambda x: (x[0] + 1) / (x[0] + 2) if x[0] != -2 else None,
            [(x,) for x in range(-5, 15)]),
        _fn('rat_quad', 'rational',
            lambda x: (x[0] ** 2 - 1) / (x[0] + 3) if x[0] != -3 else None,
            [(x,) for x in range(-6, 15)]),
        _fn('rat_inverse', 'rational', lambda x: 1 / (x[0] ** 2 + 1), one_long),
        _fn('rat_mixed', 'rational', lambda x: (2 * x[0] + 1) / (x[0] ** 2 + 2), one_long),
        _fn('rat_quad2', 'rational', lambda x: (x[0] ** 2 + 3 * x[0]) / (x[0] ** 2 - x[0] + 2), one_long),
        _fn('birat_sum', 'rational', lambda x: (x[0] + x[1]) / (x[0] + 2 * x[1] + 3), grid2_pos),
        _fn('birat_mixed', 'rational', lambda x: (x[0] ** 2 + x[1]) / (x[1] ** 2 + 1), grid2),
        _seq('seq_fibonacci', _fib(24), _fib(40)),
        _seq('seq_geometric', [2 * 3 ** i for i in range(18)], [2 * 3 ** i for i in range(30)]),
        _seq('seq_pell_like', _recurrence([1, 2], lambda v: 2 * v[-1] + v[-2], 24),
             _recurrence([1, 2], lambda v: 2 * v[-1] + v[-2], 40)),
        _seq('seq_nonhomogeneous', _recurrence([3], lambda v: 2 * v[-1] + 1, 22),
             _recurrence([3], lambda v: 2 * v[-1] + 1, 34)),
        _seq('seq_forced_by_n',
             _recurrence([1, 2], lambda v: v[-1] + 2 * v[-2] + (len(v)), 24),
             _recurrence([1, 2], lambda v: v[-1] + 2 * v[-2] + (len(v)), 40)),
        _seq('seq_tribonacci', _recurrence([1, 1, 2], lambda v: v[-1] + v[-2] + v[-3], 26),
             _recurrence([1, 1, 2], lambda v: v[-1] + v[-2] + v[-3], 42)),
        _fn('piece_parity', 'piecewise',
            lambda x: x[0] if x[0].denominator == 1 and int(x[0]) % 2 == 0 else x[0] ** 2,
            [(x,) for x in range(-6, 18)]),
        _fn('piece_mod3', 'piecewise',
            lambda x: (2 * x[0] + 1) if int(x[0]) % 3 == 0 else (x[0] - 3 if int(x[0]) % 3 == 1 else x[0] ** 2),
            [(x,) for x in range(-3, 21)]),
        _fn('piece_sign', 'piecewise',
            lambda x: (-2 * x[0] + 1) if x[0] < 0 else x[0] ** 2 + 3 * x[0],
            [(x,) for x in range(-8, 16)]),
        _fn('piece_mod4', 'piecewise',
            lambda x: F(5) if int(x[0]) % 4 in (0, 1) else 2 * x[0] - 1,
            [(x,) for x in range(0, 24)]),
        _fn('piece_bivariate_sign', 'piecewise',
            lambda x: x[0] + x[1] if x[0] >= 0 else x[0] - x[1], grid2),
        _fn('piece_mod5_residue', 'piecewise', lambda x: F(int(x[0]) % 5),
            [(x,) for x in range(0, 30)]),
        _fn('noise_pure', 'noise', lambda x: F((int(x[0]) * 37 + 11) % 13 - 6),
            [(x,) for x in range(0, 30)]),
        _fn('noise_on_linear', 'noise',
            lambda x: 2 * x[0] + 1 + ((int(x[0]) * 29) % 5 - 2),
            [(x,) for x in range(0, 30)]),
        _fn('noise_outliers', 'noise',
            lambda x: x[0] ** 2 + (5 if int(x[0]) % 7 == 3 else 0),
            [(x,) for x in range(0, 28)]),
    ]
    return data


def get_dataset(name):
    return next(d for d in datasets() if d['name'] == name)


def challenge_points_for(dataset):
    if dataset['kind'] == 'sequence':
        return None
    dim = len(dataset['samples'][0][0])
    if dim == 1:
        seen = {x[0] for x, _y in dataset['samples']}
        return [(x,) for x in range(20, 34) if F(x) not in seen]
    if dim == 2:
        return [(x, y) for x in range(4, 8) for y in range(4, 7)]
    return [(x, y, z) for x in (2, 3) for y in (2,) for z in (2,)]


def _run_one(dataset, samples=None):
    started = time.monotonic()
    if dataset['kind'] == 'sequence':
        values = dataset['samples'] if samples is None else samples
        found = discover_sequence(values)
        oracle_values = dataset['oracle_values']
        results = []
        for candidate in found['candidates'][:5]:
            ok, bad = challenge_sequence(candidate, oracle_values)
            results.append({'candidate': describe(candidate), 'score': candidate['score'],
                            'status': candidate['status'], 'challenge_ok': ok,
                            'counterexample': bad})
        first_ok = next((i for i, r in enumerate(results) if r['challenge_ok']), None)
        return {'name': dataset['name'], 'category': dataset['category'],
                'survivors': len(found['candidates']), 'top': results[:1],
                'top1_ok': bool(results and results[0]['challenge_ok']),
                'top5_ok': first_ok is not None,
                'false_conjectures': sum(1 for r in results if not r['challenge_ok']),
                'elapsed_s': round(time.monotonic() - started, 3),
                'stats': found['stats']}
    samples = dataset['samples'] if samples is None else samples
    found = discover(samples)
    points = challenge_points_for(dataset)
    results = []
    for candidate in found['candidates'][:5]:
        ok, bad = challenge(candidate, dataset['oracle'], points)
        results.append({'candidate': describe(candidate), 'score': candidate['score'],
                        'status': candidate['status'], 'challenge_ok': ok,
                        'counterexample': bad})
    first_ok = next((i for i, r in enumerate(results) if r['challenge_ok']), None)
    return {'name': dataset['name'], 'category': dataset['category'],
            'survivors': len(found['candidates']), 'top': results[:1],
            'top1_ok': bool(results and results[0]['challenge_ok']),
            'top5_ok': first_ok is not None,
            'false_conjectures': sum(1 for r in results if not r['challenge_ok']),
            'elapsed_s': round(time.monotonic() - started, 3),
            'stats': found['stats']}


def min_samples(dataset):
    total = len(dataset['samples'])
    for k in range(4, total + 1):
        prefix = dataset['samples'][:k]
        outcome = _run_one(dataset, prefix)
        if outcome['top1_ok']:
            return k
    return None


def real_datasets():
    with open('results/euclid-classification.json', encoding='utf-8') as fh:
        classification = json.load(fh)
    forms_m = {}
    for key, value in classification['forms_M'].items():
        form = tuple(int(v) for v in key.strip('()').split(','))
        forms_m[form] = F(value[0], value[1])
    by_disc = {}
    for (a, b, c), m in sorted(forms_m.items()):
        by_disc.setdefault(b * b - 4 * a * c, m)
    disc_samples = [((F(-d),), m) for d, m in sorted(by_disc.items())]
    form_samples = [((F(a), F(b), F(c)), m) for (a, b, c), m in sorted(forms_m.items())]
    form_disc_samples = [((F(a), F(b), F(c), F(-(b * b - 4 * a * c))), m)
                         for (a, b, c), m in sorted(forms_m.items())]
    return [
        {'name': 'real_disc_only', 'category': 'phase2-real', 'kind': 'function',
         'samples': disc_samples,
         'oracle': lambda x: by_disc.get(-int(x[0]))},
        {'name': 'real_form_coeffs', 'category': 'phase2-real', 'kind': 'function',
         'samples': form_samples,
         'oracle': lambda x: forms_m.get(tuple(int(v) for v in x))},
        {'name': 'real_form_plus_disc', 'category': 'phase2-real', 'kind': 'function',
         'samples': form_disc_samples,
         'oracle': lambda x: forms_m.get(tuple(int(v) for v in x[:3]))},
    ]


def run_benchmark(with_min_samples=True):
    started = time.monotonic()
    rows = []
    for dataset in datasets():
        row = _run_one(dataset)
        row['min_samples'] = min_samples(dataset) if with_min_samples else None
        rows.append(row)
        print(f"{row['name']}: top1={row['top1_ok']} top5={row['top5_ok']} "
              f"survivors={row['survivors']} false={row['false_conjectures']} "
              f"min_samples={row['min_samples']}", flush=True)
    real_rows = []
    for dataset in real_datasets():
        all_points = [x for x, _y in dataset['samples']]
        found = discover(dataset['samples'])
        checks = []
        for candidate in found['candidates'][:5]:
            ok, bad = challenge(candidate, dataset['oracle'], all_points)
            checks.append({'candidate': describe(candidate), 'score': candidate['score'],
                           'status': candidate['status'], 'all_points_ok': ok,
                           'counterexample': bad})
        real_rows.append({'name': dataset['name'], 'survivors': len(found['candidates']),
                          'top': checks[:1], 'any_ok': any(c['all_points_ok'] for c in checks),
                          'stats': found['stats']})
        print(f"{dataset['name']}: survivors={len(found['candidates'])} "
              f"any_ok={real_rows[-1]['any_ok']}", flush=True)
    non_noise = [r for r in rows if r['category'] != 'noise']
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_mb = peak / 1e6 if sys.platform == 'darwin' else peak / 1024
    return {
        'datasets': rows,
        'real_phase2': real_rows,
        'summary': {
            'total_synthetic': len(rows),
            'non_noise': len(non_noise),
            'top1_correct': sum(r['top1_ok'] for r in non_noise),
            'top5_correct': sum(r['top5_ok'] for r in non_noise),
            'noise_false_conjectures': sum(r['false_conjectures'] for r in rows
                                            if r['category'] == 'noise'),
            'false_conjectures_total': sum(r['false_conjectures'] for r in rows),
            'elapsed_s': round(time.monotonic() - started, 3),
            'peak_mb': round(peak_mb, 1),
        },
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='猜想发现引擎验收基准')
    parser.add_argument('--out', default='results/conjecture-benchmark.json')
    parser.add_argument('--no-min-samples', action='store_true')
    args = parser.parse_args()
    result = run_benchmark(with_min_samples=not args.no_min_samples)
    print(json.dumps(result['summary'], ensure_ascii=False, indent=1))
    with open(args.out, 'w', encoding='utf-8') as fh:
        json.dump(result, fh, ensure_ascii=False, indent=1, default=str)
