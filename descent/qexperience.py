"""从证明轨迹和未解目标提取参数。经验文件只影响搜索，不能提供证明。"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import time

from . import qcheck, qformula as q, qnonneg, qnonneg_search
from .gdcheck import CONSTRUCTIVE_RULES

_LIMIT = 32
_VERSION = 1


def _bounded(row, size):
    return (isinstance(row, (list, tuple)) and len(row) in size
            and all(type(x) is int and abs(x) <= 4096 for x in row))


@dataclass(frozen=True)
class Experience:
    """一元式按常数到最高次记录，平方仅保存两个系数的相对大小。"""
    integer: tuple = ()
    natural: tuple = ()
    squares: tuple = ()

    def __post_init__(self):
        for group in (self.integer, self.natural, self.squares):
            if (type(group) is not tuple or len(group) > _LIMIT
                    or any(type(x) is not tuple for x in group)):
                raise ValueError('经验条目过多或格式错误')
        for row in self.integer + self.natural:
            if not _bounded(row, range(3, 10)) or row[-1] <= 0:
                raise ValueError('经验中的系数表无效')
        for row in self.squares:
            if not _bounded(row, (2,)) or min(row) < 1:
                raise ValueError('经验中的平方比例无效')

    def export(self):
        return dict(version=_VERSION, integer=self.integer, natural=self.natural,
                    squares=self.squares)

    @classmethod
    def load(cls, path):
        with Path(path).open('rb') as fp:
            raw = fp.read(65537)
        if len(raw) > 65536:
            raise ValueError('经验文件过大')
        obj = json.loads(raw)
        fields = ('integer', 'natural', 'squares')
        if (not isinstance(obj, dict) or set(obj) != {'version', *fields}
                or type(obj['version']) is not int or obj['version'] != _VERSION
                or any(type(obj[k]) is not list or any(type(v) is not list for v in obj[k])
                       for k in fields)):
            raise ValueError('经验文件结构或版本错误')
        return cls(*(tuple(map(tuple, obj[k])) for k in fields))


def _observations(tree):
    """只读成功轨迹里的平方比例和一元式，不带变量名、原题或证明树。"""
    if isinstance(tree, list):
        for node in tree:
            yield from _observations(node)
    elif isinstance(tree, dict):
        if tree.get('rule') in qnonneg.RULES.values():
            yield 'law', tuple(tree['cert']['coeffs'])
        for square in tree.get('squares', ()):
            if isinstance(square, dict) and isinstance(square.get('poly'), dict):
                base = q.poly_from_json(square['poly'])
                if len(base) == 2:
                    a, b = sorted(map(abs, base.values()))
                    r = a/b
                    if r.denominator <= 32:
                        yield 'ratio', (r.numerator, r.denominator)
        for v in tree.values():
            yield from _observations(v)


def _projections(p):
    """将同向幂项压到一个变量。保留比例，同时尝试去掉混合式中的外层权重。"""
    for (m, a), (n, b) in combinations(p.items(), 2):
        if not m or not n or a*b >= 0:
            continue
        if a < 0:
            m, n, a, b = n, m, b, a
        # 只比较同一单项式的不同幂，避免把无关变量视为同一个量。
        hi, lo = len(m), len(n)
        if hi <= lo or any(m.count(x)*lo != n.count(x)*hi for x in set(m+n)):
            continue
        g = gcd(hi, lo)
        ratio = -b/a
        for factor in range(1, g+1):
            if g % factor or hi//factor > qnonneg.MAX_DEGREE:
                continue
            for r in {ratio, Fraction(1)}:
                if max(r.numerator, r.denominator) > 64:
                    continue
                coeffs = [0]*(hi//factor + 1)
                coeffs[-1], coeffs[lo//factor] = r.denominator, -r.numerator
                yield tuple(coeffs)


def _repair(row, domain):
    """按离散反例补常数。有限点只用于猜下界，必须另有完整半轴证据。"""
    points = range(-12 if domain == 'integer' else 0, 13)
    offset = -min(qnonneg.evaluate(row, x) for x in points)
    if abs(offset) > 4096:
        return None
    fixed = (row[0]+offset, *row[1:])
    if not _bounded(fixed, range(3, 10)):
        return None
    cert = qnonneg_search.discover(list(fixed), domain, deadline=float('inf'), max_shift=12)
    if cert is None:
        return None
    qnonneg.check(cert, list(fixed), domain)
    return fixed


class Trainer:
    """每题结束后才能吸收这一题。计数与搜索使用的不可变快照分开。"""

    def __init__(self):
        self.freq = {key: Counter() for key in ('integer', 'natural', 'squares')}
        self.seen = Counter()
        self.cache = {}

    def observe(self, record):
        if (not isinstance(record, dict) or not isinstance(record.get('goal'), str)
                or record.get('domain') not in ('integer', 'natural', 'real', 'positive')):
            raise ValueError('每行须含公式 goal 和有效的 domain')
        text = record['goal']
        given = record.get('given', '')
        if isinstance(given, list) and all(isinstance(x, str) for x in given):
            given = '\n'.join(given)
        domain = record['domain']
        if not isinstance(given, str):
            raise ValueError('前提须为字符串或字符串列表')
        cert = record.get('certificate', record if 'proof' in record else None)
        source = 'goal'
        if cert is not None:
            if (not isinstance(cert, dict) or not isinstance(cert.get('proof'), dict)
                    or cert['proof'].get('kind') not in ('proved', 'counterexample')):
                raise ValueError('训练证书须为完整的自然演绎证明或反例')
            qcheck.verify(text, cert, given, domain, descent_rules=CONSTRUCTIVE_RULES, qrep=False)
            source = 'proof' if cert['proof']['kind'] == 'proved' else 'counterexample'
        encoded, premises, _ = q.compile_context(text, given)
        goal = q.parse_formula(encoded)
        q.check_domain(domain, goal, *q.parse_given(premises))
        while isinstance(goal, (q.ForAll, q.Imp)):
            goal = goal.body if isinstance(goal, q.ForAll) else goal.right
        if not isinstance(goal, q.Atom) or goal.op not in ('>', '>=') or len(goal.poly) > 64:
            return
        self.seen[source] += 1
        proposals = set()
        if source == 'counterexample':
            # 只借用一元式的形状。被推翻的结论不投票，抬高常数后必须全域重证。
            coeffs = qnonneg.coefficients(goal, q.free_vars(goal))
            if domain not in qnonneg.RULES or not coeffs or coeffs[-1] <= 0:
                return
            proposals.add(tuple(coeffs))
        if source == 'proof':
            for kind, row in _observations(cert['proof']['tree']):
                if kind == 'law':
                    proposals.add(row)
                else:
                    proposals.add(('ratio', *row))
        if domain in qnonneg.RULES and source != 'counterexample':
            proposals.update(_projections(goal.p))
        cache = self.cache
        votes = set()
        for row in proposals:
            if row[0] == 'ratio':
                votes.add(('squares', row[1:]))
            elif domain in qnonneg.RULES and _bounded(row, range(3, 10)):
                key = (domain, row)
                if key not in cache:
                    cache[key] = _repair(row, domain)
                fixed = cache[key]
                if fixed and (source != 'counterexample' or fixed[0] > row[0]):
                    votes.add((domain, fixed))
        for kind, row in votes:
            self.freq[kind][row] += 1

    def profile(self):
        def select(counts):
            return tuple(sorted(counts, key=lambda v: (-counts[v], len(v), sum(map(abs, v)), v))[:_LIMIT])

        return Experience(**{k: select(counts) for k, counts in self.freq.items()})

    def summary(self):
        cache, model = self.cache, self.profile()
        return dict(sources=dict(self.seen), shapes=len(cache),
                    invalid=sum(v is None for v in cache.values()),
                    repaired=sum(v is not None and v[0] != k[1][0] for k, v in cache.items()),
                    counts={k: len(getattr(model, k)) for k in self.freq})


def fit(records):
    trainer = Trainer()
    for record in records:
        trainer.observe(record)
    return trainer.profile(), trainer.summary()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('records', type=Path, help='每行一个原题，可附目标匹配的证明证书')
    cli.add_argument('--out', required=True, type=Path, help='新建经验文件')
    args = cli.parse_args()
    started = time.monotonic()
    with args.records.open(encoding='utf-8') as fp:
        model, summary = fit(json.loads(line) for line in fp if line.strip())
    with args.out.open('x', encoding='utf-8') as fp:
        json.dump(model.export(), fp, indent=2)
        fp.write('\n')
    print(json.dumps(dict(summary, seconds=time.monotonic()-started), ensure_ascii=False))


if __name__ == '__main__':
    import sys
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit(f'错误：{exc}')
