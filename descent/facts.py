"""分支内的事实及其依据。直接推论只在已有的变量上做有限闭包。"""
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product

from .algebra import Equation, var
from .forms import Multiple, PrimeTo, Representation, Value

RULES = frozenset('EQ DIV POW GCD COP MOD CASE SQ PY ORD MIN FACTOR NORM POWER CONJ NTRES'.split())


class InvalidProof(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidProof(message)


@dataclass(frozen=True)
class Coprime:
    a: str
    b: str

    def __post_init__(self):
        a, b = sorted((self.a, self.b))
        object.__setattr__(self, 'a', a)
        object.__setattr__(self, 'b', b)

    def __str__(self):
        return f'gcd({self.a}, {self.b}) = 1'


@dataclass(frozen=True)
class Common:
    a: str
    b: str
    d: str

    def __str__(self):
        return f'gcd({self.a}, {self.b}) = {self.d} > 1'


@dataclass(frozen=True)
class Parity:
    name: str
    bit: int

    def __str__(self):
        return self.name + (' 为奇数' if self.bit else ' 为偶数')


@dataclass(frozen=True)
class Conflict:
    reason: str

    def __str__(self):
        return self.reason


@dataclass(frozen=True)
class Record:
    fact: Equation | Coprime | Common | Parity | Conflict | Multiple | PrimeTo | Representation | Value
    rule: str
    refs: tuple[int, ...]


class State:
    """Equation 只用正整数，Value 的坐标允许有符号。编号始于 1，分支只继承祖先记录。"""
    def __init__(self, goal, rules, reserved=()):
        self.goal = goal
        self.rules = rules
        self.names = set(goal.names) | set(reserved)
        self.records = []
        self.index = {}
        self.parities = {}
        self.cop_checked = {}
        self.used = set()
        self.start = 0
        self._nt_snapshot = None
        self.add(goal, 'MIN')

    def child(self):
        other = State.__new__(State)
        other.goal, other.rules = self.goal, self.rules
        other.names = self.names.copy()
        other.records = self.records.copy()
        other.index = self.index.copy()
        other.parities = self.parities.copy()
        other.cop_checked = self.cop_checked.copy()
        other.used = self.used.copy()
        other.start = len(self.records)
        other._nt_snapshot = getattr(self, '_nt_snapshot', None)
        return other

    def needs(self, *names):
        missing = [name for name in names if name not in self.rules]
        require(not missing, '规则未启用：' + ', '.join(missing))

    def add(self, fact, rule, *refs):
        if rule not in self.rules:
            self.needs(rule)
        if fact not in self.index:
            self.records.append(Record(fact, rule, tuple(refs)))
            self.index[fact] = len(self.records)
            if isinstance(fact, Parity):
                self.parities[fact.name] = fact.bit
        return self.index[fact]

    def at(self, i, cls=Equation):
        require(type(i) is int and 1 <= i <= len(self.records), f'无效的前提编号 {i}')
        fact = self.records[i - 1].fact
        require(isinstance(fact, cls), f'前提 {i} 的类型不符')
        return fact

    def ref(self, fact):
        require(fact in self.index, f'缺少前提 {fact}')
        return self.index[fact]

    def facts(self, cls):
        return ((i, rec.fact) for i, rec in enumerate(self.records, 1) if isinstance(rec.fact, cls))

    def parity(self, name):
        return self.parities.get(name)

    def trace(self):
        return [{'id': i, 'fact': str(rec.fact), 'by': rec.rule, 'from': list(rec.refs)}
                for i, rec in enumerate(self.records[self.start:], self.start + 1)]

    def symmetric(self, a, b):
        """交换变量必须保持目标、下降量和全部已知条件。"""
        rename = {a: b, b: a}
        env = {a: var(b), b: var(a)}
        if self.goal.replace(env) != self.goal:
            return False
        for fact in self.index:
            if isinstance(fact, Equation):
                other = fact.replace(env)
            elif isinstance(fact, Coprime):
                other = Coprime(rename.get(fact.a, fact.a), rename.get(fact.b, fact.b))
            elif isinstance(fact, Parity):
                other = Parity(rename.get(fact.name, fact.name), fact.bit)
            elif isinstance(fact, Common):
                if fact.d in rename:
                    return False
                x, y = sorted((rename.get(fact.a, fact.a), rename.get(fact.b, fact.b)))
                other = Common(x, y, fact.d)
            else:
                return False
            if other not in self.index:
                return False
        return True


@lru_cache(maxsize=4096)
def parity_patterns(eq):
    """按模 4 枚举每种奇偶组合的左右两侧取值。"""
    names = sorted(eq.names)
    patterns = {}
    for residues in product(range(4), repeat=len(names)):
        env = dict(zip(names, residues))
        parity = tuple(r % 2 for r in residues)
        left = sum(t.residue(env, 4) for t in eq.lhs) % 4
        patterns.setdefault(parity, set()).add((left, eq.rhs.residue(env, 4)))
    return patterns


@lru_cache(maxsize=4096)
def _mod_inferences(eq, bits):
    # 缓存只包含与公式和奇偶条件相关的结论，分支内的前提编号不能跨状态复用。
    known = {j: bit for j, bit in enumerate(bits) if bit is not None}
    possible = {pat: pairs for pat, pairs in parity_patterns(eq).items()
                if all(pat[j] == b for j, b in known.items())}
    patterns = [pat for pat, pairs in possible.items() if any(a == b for a, b in pairs)]
    if not patterns:
        left = {a for pairs in possible.values() for a, _ in pairs}
        right = {b for pairs in possible.values() for _, b in pairs}
        reason = '模 4 无相容的剩余类'
        if left.isdisjoint(right):
            lhs = ' 或 '.join(map(str, sorted(left)))
            rhs = ' 或 '.join(map(str, sorted(right)))
            reason = f'模 4 后左边只可能为 {lhs}，右边只可能为 {rhs}'
        return (Conflict(reason),)
    return tuple(Parity(x, patterns[0][j]) for j, x in enumerate(sorted(eq.names))
                 if j not in known and len({pat[j] for pat in patterns}) == 1)


def _congruences(state, i, eq):
    if len(eq.names) > 4:
        return
    names = sorted(eq.names)
    bits = tuple(map(state.parity, names))
    inferred = _mod_inferences(eq, bits)
    if inferred:
        refs = [state.ref(Parity(x, b)) for x, b in zip(names, bits) if b is not None]
        for fact in inferred:
            state.add(fact, 'MOD', i, *refs)


def _coprimality(state, i, eq):
    # 三项的互素关系一旦补齐便不必重算。乘积只需传播上次检查后新增的互素事实。
    cursor = state.cop_checked.get(i, 0)
    if cursor == -1 or cursor == len(state.records):
        return
    if eq.powers:
        # 和式的任意两底数有公共素因子时，该素数也整除第三底数。
        pairs = [Coprime(x, y) for x, y in combinations((t.atom[0] for t in eq.terms), 2)]
        for pair in pairs:
            if pair in state.index:
                for other in pairs:
                    state.add(other, 'COP', i, state.ref(pair))
                state.cop_checked[i] = -1
                return
    if eq.definition and 'DIV' in state.rules:
        multiple, factors = eq.definition
        state.cop_checked[i] = len(state.records)
        for ref, rec in enumerate(state.records[cursor:], cursor+1):
            cp = rec.fact
            if isinstance(cp, Coprime) and multiple in (cp.a, cp.b):
                other = cp.b if multiple == cp.a else cp.a
                for factor in factors.names:
                    state.add(Coprime(other, factor), 'COP', ref, i)


def _nt_step(state):
    """NT 同余回流：仅当 NTRES 与 MOD 都启用时运行（禁用项检查）。

    clash 经 qcheck 独立核验后记为 Conflict；promotion 中能译为
    Parity 的记为新事实。refs 为 gamma 对应的全部记录编号，与旧
    MOD 推理同形。未启用 NTRES 的旧证书在回放时不产生这些记录，
    编号与事实序列不变；启用时搜索与回放共用 saturate，确定性
    复现同序列。不传 deadline，保证记录级确定性。
    """
    if 'NTRES' not in state.rules or 'MOD' not in state.rules:
        return
    from . import branches
    if not branches.nt_applicable(state):
        return
    snapshot = tuple(rec.fact for rec in state.records)
    if getattr(state, '_nt_snapshot', None) == snapshot:
        return
    gamma, refs = branches.state_gamma(state)
    # 有界局部分析（累计枚举 <=512、按 gamma 缓存），不走完整 analyze；
    # 结果是 gamma 的确定性函数，搜索与回放同源复现。
    clash, promotions = branches.local_analysis(gamma, 'positive')
    if clash is not None:
        if not any(isinstance(rec.fact, Conflict) for rec in state.records):
            state.add(Conflict('NT 同余枚举无相容剩余类'), 'NTRES', *refs)
    else:
        for goal, _node in promotions:
            fact = branches.parity_from_atom(goal)
            if fact is not None and fact not in state.index:
                state.add(fact, 'NTRES', *refs)
    state._nt_snapshot = tuple(rec.fact for rec in state.records)


def saturate(state):
    while True:
        before = len(state.records)
        for i, eq in list(state.facts(Equation)):
            if 'COP' in state.rules:
                _coprimality(state, i, eq)
            if 'MOD' in state.rules:
                _congruences(state, i, eq)
        for i, cp in state.facts(Coprime):
            if state.parity(cp.a) == state.parity(cp.b) == 0:
                state.add(Conflict('互素的两个数不能同为偶数'), 'COP', i,
                          state.ref(Parity(cp.a, 0)), state.ref(Parity(cp.b, 0)))
        for i, common in state.facts(Common):
            pair = Coprime(common.a, common.b)
            if pair in state.index:
                state.add(Conflict('最大公因数同时等于 1 和大于 1'), 'GCD', i, state.ref(pair))
        _nt_step(state)
        if len(state.records) == before or any(state.facts(Conflict)):
            return state
