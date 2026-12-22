"""通用无限递降搜索（实验组）。

不导入旧专用搜索器 descent/search.py，也不使用整数对机关
(descent/binary.py 的 NORM/ORIENT/DISTRIBUTE/COMPOSE/ABS) 与 CONJ/POWER。
默认使用 gdcheck.GENERIC_RULES 白名单里的通用数学：最小反例、
gcd 分支与缩放、奇偶/模推理、互素传播、勾股参数化、互素乘积开方、
代入与平方常数约分。候选命题只由一条通用变换生成：若原方程右端是
t^k 且 e|k，则原方程的解给出以 t^(k/e) 为右端底数的弱化方程
(指数为 e)，先证弱化方程无解。默认以右端底数递降，扩展模式对每种度量分别搜索整棵树。

构造模式改用 CONSTRUCTIVE_RULES，禁用 PY 和 SQ，重放根见证的算术子证明。
动作由当前事实的形状生成（不看原题身份）：同次幂对生成 gcd 分支，
已知公因数生成缩放，全偶次幂生成奇偶分支，奇偶齐备时生成勾股
参数化，乘积等于平方时生成约分/开方，定义式生成代入。
"""
import resource
import sys
import time
from collections import Counter, defaultdict, deque
from math import isqrt

from . import DEFAULT_DEPTH
from .algebra import Equation, fresh, parse, var
from .facts import Common, Conflict, Coprime, InvalidProof, State, saturate
from .gdcheck import CONSTRUCTIVE_RULES, GENERIC_RULES, check_roots, verify
from .rules import BRANCH, apply, order_edges


class _Budget(Exception):
    pass


def candidates(original):
    """通用弱化：右端指数 k 的每个因子 e≥2 都给出一个候选方程。"""
    old, k = original.rhs.atom
    name, = fresh(original.names)
    for e in range(2, k + 1):
        if k % e == 0:
            yield Equation(original.lhs, var(name, e)), {name: str(var(old, k // e))}


def proposals(state):
    """按事实形状生成候选动作；同一动作在同一分支只用一次。"""
    equations = list(state.facts(Equation))
    definitions = [(i, *eq.definition) for i, eq in equations if eq.definition]
    common = {(f.a, f.b): i for i, f in state.facts(Common)}
    for i, eq in equations:
        if eq.powers:
            (x, j), (y, k), (_z, e) = eq.powers
            pair = eq.gcd_pair
            if pair and (j == k or eq.scale_weights):
                if pair in common:
                    if eq.scale_weights:
                        yield ('SCALE', i, common[pair])
                elif Coprime(*pair) not in state.index:
                    yield ('GCD', i)
            if all(n % 2 == 0 for _, n in eq.powers):
                if state.parity(x) is None or state.parity(y) is None:
                    yield ('PARITY', i)
                elif 'ROOTS' in state.rules:
                    yield ('ROOTS', i)
                elif 'PY' in state.rules:
                    yield ('PY', i)
        if len(eq.lhs) == 1 and eq.rhs.atom and eq.rhs.atom[1] == 2:
            product = eq.lhs[0]
            if product.coeff > 1 and isqrt(product.coeff) ** 2 == product.coeff:
                yield ('CANCEL', i)
            elif product.coeff == 1 and len(product.names) >= 2:
                if 'ROOTS' in state.rules:
                    yield ('ROOTS', i)
                elif 'SQ' in state.rules:
                    yield ('SQ', i)
            for _ref, name, value in definitions:
                if name in product.names and (value.coeff > 1 or len(value.names) > 1):
                    yield ('SUB', i, _ref)
        if len(eq.lhs) == 2:
            for _ref, name, value in definitions:
                if name in eq.names and value.atom and value.atom[1] > 1:
                    yield ('SUB', i, _ref)


def _strict_path(state, start, end):
    graph = defaultdict(list)
    for edge in order_edges(state):
        graph[edge[0]].append(edge)
    queue = deque([(start, False, [])])
    seen = set()
    while queue:
        x, strict, path = queue.popleft()
        if x == end and strict:
            return path
        if (x, strict) not in seen:
            seen.add((x, strict))
            for edge in graph[x]:
                queue.append((edge[2], strict or edge[1] == '<', path + [list(edge)]))
    return None


def _measures(target, mode):
    rhs = target.rhs.atom[0]
    yield (rhs,)
    if mode == 'all':
        for name in sorted(target.names):
            if name != rhs:
                yield (name,)
        yield tuple(sorted(target.names))


def _closure(state, measure):
    for i, _fact in state.facts(Conflict):
        return ['FALSE', i]
    if 'ORD' not in state.rules:
        return None
    for i, eq in state.facts(Equation):
        if eq == state.goal or not eq.matches(state.goal):
            continue
        witnesses = eq.witnesses(state.goal)
        if witnesses is None:
            continue
        paths = {}
        for name in measure:
            path = _strict_path(state, str(witnesses[name]), name)
            if not path:
                break
            paths[name] = path
        else:
            if len(measure) == 1:
                name, = measure
                action = ['MIN', i, paths[name]]
                if name != state.goal.rhs.atom[0]:
                    action.append({'kind': 'var', 'var': name})
                return action
            return ['MIN', i, paths, {'kind': 'sum', 'vars': list(measure)}]
    return None


def _priority(state, action):
    # 确定性动作优先于分支动作；代入中优先让乘积系数变成平方数（可走约分）。
    square = False
    if action[0] == 'SUB':
        eq = state.at(action[1])
        name, value = state.at(action[2]).definition
        if len(eq.lhs) == 1:
            c = eq.lhs[0].replace({name: value}).coeff
            square = c > 1 and isqrt(c) ** 2 == c
    return action[0] in BRANCH, not square, action


class _Search:
    def __init__(self, rules, max_states, deadline):
        self.rules = rules
        self.max_states = max_states
        self.deadline = deadline
        self.counts = Counter(visited=0, tried=0, backtracks=0, blocked=0,
                                cache=0, cutoffs=0, budget=0)
        self.rule_hits = Counter()
        self.blockers = Counter()
        self.failed = {}
        self.witnesses = {}

    def _roots(self, state, index):
        from .power_witness import discover
        # 迭代加深时重复访问相同前缀。证据含局部编号和新变量，不能跨作用域套用。
        key = (index, tuple(state.index), frozenset(state.names))
        if key not in self.witnesses:
            self.witnesses[key] = discover(state, index)
        return self.witnesses[key]

    def _check_budget(self):
        self.counts['visited'] += 1
        if self.counts['visited'] > self.max_states:
            self.counts['budget'] += 1
            raise _Budget('状态预算用尽')
        if self.counts['visited'] % 64 == 0 and time.monotonic() > self.deadline:
            self.counts['budget'] += 1
            raise _Budget('时间预算用尽')

    def visit(self, state, remaining, measure):
        self._check_budget()
        closing = _closure(state, measure)
        if closing:
            return {'facts': state.trace(), 'action': closing, 'branches': {}}
        if not remaining:
            self.counts['cutoffs'] += 1
            return None
        # NT 同余闭合不单独剪枝：GENERIC_RULES 含 NTRES 时 saturate 已把
        # 经核验的 clash 记为 Conflict 并由此走 FALSE 闭合（见 _closure），
        # 回放按证书 declared rules 重建；未声明 NTRES 的旧证书不变。
        key = (frozenset(state.index),
               frozenset(act for act in state.used if act[0] in ('PY', 'SQ', 'ROOTS', 'CANCEL', 'SCALE')))
        if self.failed.get(key, -1) >= remaining:
            self.counts['cache'] += 1
            return None
        choices = set(proposals(state)) - state.used
        for action in sorted(choices, key=lambda a: _priority(state, a)):
            try:
                if action[0] == 'ROOTS':
                    evidence = self._roots(state, action[1])
                    if evidence is None:
                        raise InvalidProof('未找到正整数根的构造')
                    children = check_roots(state, action[1], evidence)
                    action = (*action, evidence)
                else:
                    children = apply(state, action)
            except InvalidProof as error:
                self.counts['blocked'] += 1
                self.blockers[f'{action[0]}：{error}'] += 1
                continue
            self.counts['tried'] += 1
            self.rule_hits[action[0]] += 1
            proofs = {}
            for branch, child in children.items():
                if isinstance(child, str):
                    x, y = (t.atom[0] for t in state.at(action[1]).lhs)
                    if (x in measure) != (y in measure):
                        break
                    proofs[branch] = {'mirror': child}
                    continue
                proof = self.visit(child, remaining - 1, measure)
                if proof is None:
                    break
                proofs[branch] = proof
            else:
                return {'facts': state.trace(), 'action': list(action), 'branches': proofs}
            self.counts['backtracks'] += 1
        self.failed[key] = remaining
        return None


def _peak_mb():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss / 1e6 if sys.platform == 'darwin' else rss / 1024


def _search_parsed(original, source, *, max_depth=DEFAULT_DEPTH, max_states=200_000,
                   time_limit=120.0, rules=GENERIC_RULES, measure_mode='rhs'):
    started = time.monotonic()
    rules = frozenset(rules)
    if not (rules <= GENERIC_RULES or rules <= CONSTRUCTIVE_RULES):
        raise ValueError('实验组只允许通用白名单内的规则')
    if max_depth < 0 or max_states < 0 or time_limit <= 0:
        raise ValueError('搜索预算必须非负')
    options = list(candidates(original))
    result = {'status': 'unknown', 'candidates': [str(eq) for eq, _ in options],
              'attempts': [], 'certificate': None, 'depth': None,
              'stats': {}, 'blockers': Counter()}
    engine = _Search(rules, max_states, started + time_limit)
    if 'MIN' not in rules:
        result['blockers']['缺少最小解规则，无法进行无穷递降'] += 1
        result['stats'] = {'elapsed_s': round(time.monotonic() - started, 3),
                           'peak_mb': round(_peak_mb(), 1), 'rule_hits': {}}
        return result
    trials = [(eq, mapping, m) for eq, mapping in options
              for m in _measures(eq, measure_mode)]
    exhausted = set()
    try:
        for limit in range(max_depth + 1):
            for target, mapping, measure in trials:
                if (target, measure) in exhausted:
                    continue
                engine.failed = {}
                before = dict(engine.counts)
                state = saturate(State(target, rules, original.names))
                tree = engine.visit(state, limit, measure)
                used = {k: engine.counts[k] - before[k] for k in
                        ('visited', 'tried', 'backtracks', 'blocked', 'cache', 'cutoffs', 'budget')}
                result['attempts'].append(dict(limit=limit, target=str(target), measure=list(measure), **used))
                if tree:
                    certificate = {'goal': str(original), 'candidate': str(target),
                                   'map': mapping, 'rules': sorted(rules), 'tree': tree}
                    depth = verify(source, certificate, rules)
                    result.update(status='proved', depth=depth, certificate=certificate)
                    result['blockers'].update(engine.blockers)
                    result['stats'] = {'elapsed_s': round(time.monotonic() - started, 3),
                                       'peak_mb': round(_peak_mb(), 1),
                                       'rule_hits': dict(engine.rule_hits),
                                       'visited_total': engine.counts['visited']}
                    return result
                if engine.counts['cutoffs'] == before['cutoffs']:
                    exhausted.add((target, measure))
            if len(exhausted) == len(trials):
                result['exhausted'] = True
                break
    except _Budget as error:
        result['status'] = 'budget'
        result['blockers'][str(error)] += 1
    result['blockers'].update(engine.blockers)
    result['stats'] = {'elapsed_s': round(time.monotonic() - started, 3),
                       'peak_mb': round(_peak_mb(), 1),
                       'rule_hits': dict(engine.rule_hits),
                       'visited_total': engine.counts['visited']}
    return result


def search(source, **options):
    """从字符串解析方程后搜索（兼容入口）。"""
    return _search_parsed(parse(source), source, **options)


def search_equation(original, **options):
    """直接对结构化 Equation 对象搜索（不经字符串识别）。"""
    return _search_parsed(original, str(original), **options)


if __name__ == '__main__':
    import argparse
    import json as _json

    parser = argparse.ArgumentParser(description='通用无限递降搜索（实验组）')
    parser.add_argument('equation')
    parser.add_argument('--depth', type=int, default=DEFAULT_DEPTH)
    parser.add_argument('--states', type=int, default=200_000)
    parser.add_argument('--seconds', type=float, default=120.0)
    parser.add_argument('--proof')
    parser.add_argument('--constructive', action='store_true',
                        help='禁用 PY、SQ，搜索并核验正整数根的构造')
    parser.add_argument('--verify', metavar='FILE', help='只重放指定证书')
    args = parser.parse_args()
    selected = CONSTRUCTIVE_RULES if args.constructive else GENERIC_RULES
    if args.verify:
        with open(args.verify, encoding='utf-8') as fh:
            depth = verify(args.equation, _json.load(fh), selected)
        print(f'核验通过，最大递降深度 {depth}。')
        sys.exit(0)
    found = search(args.equation, rules=selected, max_depth=args.depth,
                   max_states=args.states, time_limit=args.seconds)
    print(_json.dumps({k: found[k] for k in ('status', 'depth', 'stats', 'attempts')},
                      ensure_ascii=False, indent=1, default=str))
    if found['certificate'] and args.proof:
        with open(args.proof, 'w', encoding='utf-8') as fh:
            _json.dump(found['certificate'], fh, ensure_ascii=False, indent=1)
