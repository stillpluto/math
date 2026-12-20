"""精确的有理数系数匹配，返回可直接检查的线性组合。"""
from __future__ import annotations

from fractions import Fraction


class _Limit(Exception):
    pass


def _checked(value):
    if max(value.numerator.bit_length(), value.denominator.bit_length()) > 4096:
        raise _Limit
    return value


def _subtract(row, other, factor):
    """稀疏向量相减，每次消去零系数。"""
    for key, value in other.items():
        value = row.get(key, 0) - factor * value
        if value:
            row[key] = _checked(value)
        else:
            row.pop(key, None)


class _Tableau:
    """每行表示 x_basis = rhs - sum(row[j] * x_j)，所有变量非负。"""

    def __init__(self, target, vectors):
        monomials = dict.fromkeys(target)
        for vector in vectors:
            monomials.update(dict.fromkeys(vector))
        positions = {key: i for i, key in enumerate(monomials)}
        self.rhs = [target.get(key, Fraction(0)) for key in monomials]
        self.rows = [{} for _ in monomials]
        self.count = len(vectors)
        self.basis = list(range(self.count, self.count + len(self.rows)))
        for j, vector in enumerate(vectors):
            for key, value in vector.items():
                i = positions[key]
                self.rows[i][j] = -value if self.rhs[i] < 0 else value
        self.rhs = [abs(value) for value in self.rhs]
        self.pivots = 1000
        self.work = 2_000_000

    def reduced_costs(self, costs):
        result = {j: value for j, value in costs.items() if j not in self.basis}
        for basic, row in zip(self.basis, self.rows):
            if basic in costs:
                _subtract(result, row, costs[basic])
        return result

    def pivot(self, i, entering, reduced=None):
        source = self.rows[i]
        divisor = source.pop(entering)
        row = {j: _checked(value / divisor) for j, value in source.items()}
        leaving = self.basis[i]
        # 人工变量离开后不再允许进入，原始可行解不受影响。
        if leaving < self.count:
            row[leaving] = _checked(Fraction(1) / divisor)
        rhs = _checked(self.rhs[i] / divisor)
        self.rows[i] = row
        self.rhs[i] = rhs
        self.basis[i] = entering
        self.pivots -= 1
        self.work -= len(row) + 1
        for k, other in enumerate(self.rows):
            if i == k:
                continue
            factor = other.pop(entering, 0)
            if factor:
                self.work -= len(row) + 1
                self.rhs[k] = _checked(self.rhs[k] - factor * rhs)
                _subtract(other, row, factor)
        if reduced is not None:
            factor = reduced.pop(entering, 0)
            if factor:
                self.work -= len(row)
                _subtract(reduced, row, factor)
        if self.pivots < 0 or self.work < 0:
            raise _Limit

    def leaving(self, entering):
        # Bland 换基规则，退化时按基变量的固定顺序打破平局。
        candidates = ((rhs / row[entering], basic, i)
                      for i, (rhs, basic, row) in enumerate(zip(self.rhs, self.basis, self.rows))
                      if row.get(entering, 0) > 0)
        best = min(candidates, default=None)
        return best[2] if best is not None else None

    def feasible(self):
        """第一阶段最大化人工变量之和的相反数，直到全部为零。"""
        costs = {basic: Fraction(-1) for basic in self.basis}
        reduced = self.reduced_costs(costs)
        while any(j >= self.count and rhs for j, rhs in zip(self.basis, self.rhs)):
            entering = min((j for j, cost in reduced.items() if cost > 0), default=None)
            if entering is None:
                return False
            leaving = self.leaving(entering)
            if leaving is None:
                return False
            self.pivot(leaving, entering, reduced)
        return True

    def remove_artificial(self):
        """将仍为基变量的零值人工变量换出，删除线性相关行。"""
        for i in reversed(range(len(self.rows))):
            if self.basis[i] >= self.count:
                if self.rows[i]:
                    self.pivot(i, min(self.rows[i]))
                else:
                    self.rows.pop(i)
                    self.rhs.pop(i)
                    self.basis.pop(i)

    def solution(self, entering=None):
        # 无界方向选一步即可获得有限的严格正系数。
        result = {j: rhs - row.get(entering, 0)
                  for j, rhs, row in zip(self.basis, self.rhs, self.rows)}
        if entering is not None:
            result[entering] = Fraction(1)
        return {j: value for j, value in result.items() if value}

    def strict_solution(self, strict_columns):
        if any(j in strict_columns and rhs > 0 for j, rhs in zip(self.basis, self.rhs)):
            return self.solution()
        self.remove_artificial()
        costs = {j: Fraction(1) for j in strict_columns}
        reduced = self.reduced_costs(costs)
        while True:
            if any(j in costs and rhs > 0 for j, rhs in zip(self.basis, self.rhs)):
                return self.solution()
            entering = min((j for j, cost in reduced.items() if cost > 0), default=None)
            if entering is None:
                return None
            leaving = self.leaving(entering)
            if leaving is None:
                return self.solution(entering)
            self.pivot(leaving, entering, reduced)


def solve(target, columns, *, strict=False, reverse=False) -> dict[int, Fraction] | None:
    """找目标的精确线性组合，等式可取负权重，严格证明至少用一个严格列。"""
    target = {k: Fraction(v) for k, v in target.items() if v}
    columns = [({k: Fraction(v) for k, v in vector.items() if v}, op)
               for vector, op in columns]
    if not target and not strict:
        return {}
    order = range(len(columns) - 1, -1, -1) if reverse else range(len(columns))
    if strict and not any(op == '>' for _, op in columns):
        return None

    # 单列匹配优先，减少证明长度与换基开销。
    for i in order:
        vector, op = columns[i]
        if strict and op != '>':
            continue
        if not target and not vector:
            return {i: Fraction(1)}
        if len(vector) != len(target) or vector.keys() != target.keys():
            continue
        key = next(iter(target))
        weight = target[key] / vector[key]
        if (op == '=' or weight > 0) and all(weight * v == target[k] for k, v in vector.items()):
            return {i: weight}

    vectors = []
    sources = []
    strict_columns = set()
    for i in order:
        vector, op = columns[i]
        if op == '>':
            strict_columns.add(len(vectors))
        vectors.append(vector)
        sources.append((i, 1))
        if op == '=':
            # 每个自由变量表示成两个非负变量之差。
            vectors.append({k: -value for k, value in vector.items()})
            sources.append((i, -1))

    tableau = _Tableau(target, vectors)
    try:
        if not tableau.feasible():
            return None
        weights = tableau.strict_solution(strict_columns) if strict else tableau.solution()
        if weights is None:
            return None
    except _Limit:
        return None

    result = {}
    for j, weight in weights.items():
        index, sign = sources[j]
        result[index] = result.get(index, 0) + sign * weight
    result = {i: weight for i, weight in result.items() if weight}

    # 最后直接按原始系数检查证据，不依赖单纯形的中间状态。
    remaining = target.copy()
    try:
        for i, weight in result.items():
            vector, op = columns[i]
            if op != '=' and weight < 0:
                return None
            _subtract(remaining, vector, weight)
    except _Limit:
        return None
    if remaining or (strict and not any(columns[i][1] == '>' and w > 0 for i, w in result.items())):
        return None
    return result
