"""素数初始倍数碰撞局部引理基准（不进入求解器）。

对一组对角权重（不同维度、换序、加权与反例）运行
``qcollision_search.discover``；凡返回证书都再用
``qcollision_check.verify`` 独立重放（含 JSON 往返）。有限素数检查用
本脚本内独立的分半枚举在 ``Q<p^2`` 界内找见证，只作例子 sanity：
它可确认某个小素数处确无见证（界内枚举完备），但有限命中不构成证明。

用法（仓库根目录）：
  python3 -B -m benchmarks.form_collision --out results/four/collision.json
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from math import isqrt
from pathlib import Path

from descent.qcollision_check import verify
from descent.qcollision_search import discover

CASES = [
    ('four_unit', [1, 1, 1, 1]),
    ('three_unit', [1, 1, 1]),
    ('six_unit', [1, 1, 1, 1, 1, 1]),
    ('reordered_heavy', [6, 1, 1, 1]),
    ('weighted_pair', [1, 2, 3, 4]),
    ('uniform_two', [2, 2, 2, 2]),
    ('heavy_rest', [1, 1, 6, 6]),
    ('pair_threshold_three', [1, 2, 6]),
    ('pair_sum_too_large_a', [3, 3, 3, 2]),
    ('pair_sum_too_large_b', [2, 3, 4, 5]),
    ('single_square', [1]),
    ('two_unit', [1, 1]),
    ('one_two', [1, 2]),
    ('uniform_three', [3, 3, 3, 3]),
    ('no_template_sample', [5, 6, 2]),
]


def _primes_upto(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def _enumerate_half(weights_sub, limit_sq):
    out = []

    def rec(pos, partial, current):
        if pos == len(weights_sub):
            out.append((partial, tuple(current)))
            return
        top = isqrt((limit_sq - 1 - partial) // weights_sub[pos])
        for value in range(top + 1):
            current.append(value)
            rec(pos + 1, partial + weights_sub[pos] * value * value, current)
            current.pop()

    rec(0, 0, [])
    return out


def finite_exists(weights, prime):
    """界内完备的有限枚举：是否存在 0<Q(w)<p^2 且 p|Q(w) 的见证。"""
    limit_sq = prime * prime
    split = len(weights) // 2
    best = {}
    for q, tup in _enumerate_half(weights[:split], limit_sq):
        for key in ((q % prime, bool(any(tup))),):
            old = best.get(key)
            if old is None or q < old[0]:
                best[key] = (q, tup)
    for q_right, _tup_right in _enumerate_half(weights[split:], limit_sq):
        for nonzero in (False, True):
            hit = best.get(((-q_right) % prime, nonzero))
            if hit is None:
                continue
            if 0 < hit[0] + q_right < limit_sq:
                return True
    return False


def run_case(label, weights, prime_limit, time_limit):
    stats = {}
    started = time.monotonic()
    cert = discover(weights, stats=stats, time_limit=time_limit)
    elapsed = time.monotonic() - started
    entry = {
        'label': label,
        'weights': list(weights),
        'outcome': 'found' if cert is not None else 'none',
        'reason': stats.get('reason'),
        'stats': {
            'candidates_tried': stats.get('candidates_tried'),
            'small_tuples_examined': stats.get('small_tuples_examined'),
            'elapsed_s': round(elapsed, 6),
        },
        'cert': cert,
        'verified': None,
        'finite_check': None,
    }
    if cert is not None:
        ok = verify(weights, cert) is True
        ok = ok and verify(
            weights, json.loads(json.dumps(cert))) is True
        entry['verified'] = bool(ok)
        if not ok:
            raise ValueError('证书独立核验失败：%s' % label)
        entry['family'] = cert['family']
        entry['threshold'] = cert['threshold']
        missing = [p for p in _primes_upto(prime_limit)
                   if not finite_exists(weights, p)]
        entry['finite_check'] = {
            'primes_upto': prime_limit,
            'all_exist': not missing,
            'first_missing': missing[0] if missing else None,
            'note': 'finite sanity only; proof is the verified certificate',
        }
        if missing:
            raise ValueError('有限枚举与已核验全称证书矛盾：%s p=%d'
                             % (label, missing[0]))
    elif str(stats.get('reason', '')).startswith('no_witness_prime:'):
        prime = int(str(stats['reason']).split(':')[1])
        exists = finite_exists(weights, prime)
        entry['finite_check'] = {
            'claimed_missing_prime': prime,
            'exists_in_bound': exists,
            'note': 'bound-complete finite enumeration at this prime only',
        }
        if exists:
            raise ValueError('小素数无见证主张被独立枚举推翻：%s p=%d'
                             % (label, prime))
    return entry


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, help='输出 JSON 路径')
    parser.add_argument('--prime-limit', type=int, default=29,
                        help='有限 sanity 检查的素数上界（默认 29）')
    parser.add_argument('--time-limit', type=float, default=30.0,
                        help='每例搜索时限秒（默认 30）')
    args = parser.parse_args(argv)
    cases = []
    for label, weights in CASES:
        entry = run_case(label, weights, args.prime_limit, args.time_limit)
        cases.append(entry)
        print('%s weights=%s outcome=%s reason=%s %s' % (
            label, weights, entry['outcome'], entry['reason'],
            ('family=%s threshold=%s' % (entry.get('family'),
                                         entry.get('threshold')))
            if entry['outcome'] == 'found' else ''), flush=True)
    by_reason = {}
    for entry in cases:
        by_reason[entry['reason']] = by_reason.get(entry['reason'], 0) + 1
    evidence = {
        'schema': 'form-collision/1',
        'local_statement': ('for every prime p exists integer vector w and '
                            '1<=k<p with Q(w)=k*p, '
                            'Q(w)=sum weights[i]*w[i]^2'),
        'scope': ('initial-multiple existence only; independent of any '
                  'descent step and not a proof of any original problem'),
        'method': {
            'families': ['pair only (two varying coordinates, C0>0, '
                         'two-set pigeonhole)'],
            'rejected_route': ('sumset via iterated Cauchy-Davenport size '
                               'bounds was not adopted: it is not in the '
                               'project whitelist of trusted rules; forged '
                               'sumset certificates are rejected'),
            'finite_check': ('independent bounded meet-in-the-middle '
                             'enumeration for primes up to %d (sanity only)'
                             % args.prime_limit),
            'verification': 'every returned certificate rechecked with '
                            'qcollision_check.verify after a JSON round trip',
        },
        'summary': {
            'total': len(cases),
            'found': sum(1 for c in cases if c['outcome'] == 'found'),
            'none': sum(1 for c in cases if c['outcome'] != 'found'),
            'by_reason': by_reason,
        },
        'cases': cases,
    }
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(evidence, ensure_ascii=False,
                                   sort_keys=True, indent=2) + '\n',
                        encoding='utf-8')
    print('written %s (found=%d none=%d)' % (
        out_path, evidence['summary']['found'],
        evidence['summary']['none']), flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
