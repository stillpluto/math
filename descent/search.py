"""正整数方程上的迭代加深搜索。规则前提由内核检查，目标由原方程生成。"""
from collections import Counter, defaultdict, deque
from math import isqrt

from . import DEFAULT_DEPTH
from .algebra import Equation, fresh, parse, var
from .check import verify
from .facts import RULES, Common, Conflict, Coprime, InvalidProof, State, saturate
from .distribution import derived_primes, form_from_equation, known_divisibility
from .forms import Multiple, PrimeTo, Representation, Value, factor, signatures
from .normring import is_prime, is_pure_power, prime_factors, spec_for_form, statement_from_equation
from .rules import BRANCH, apply, order_edges


def _norm_away_present(state, stmt):
    if stmt.coeffs == (1, 0, 3):
        return PrimeTo(stmt.root, 6) in state.index or \
            (PrimeTo(stmt.root, 2) in state.index and PrimeTo(stmt.root, 3) in state.index)
    if stmt.prime == 1:
        return PrimeTo(stmt.root, 2 * stmt.spec.d) in state.index or \
            all(PrimeTo(stmt.root, q) in state.index for q in prime_factors(2 * stmt.spec.d))
    return stmt.prime <= stmt.spec.disc_abs and is_prime(stmt.prime) \
        and is_pure_power(stmt.spec.disc_abs, stmt.prime) \
        and PrimeTo(stmt.root, stmt.prime) in state.index


def candidates(original, generalize=True):
    old, k = original.rhs.atom
    name, = fresh(original.names)
    for e in range(2, k + 1):
        if k % e == 0 and (generalize or e == k):
            yield Equation(original.lhs, var(name, e)), {name: str(var(old, k // e))}


def proposals(state):
    """从现有的式子产生动作。相同输入只能使用一次引入新变量的规则。"""
    equations = list(state.facts(Equation))
    definitions = [(i, *eq.definition) for i, eq in equations if eq.definition]
    common = {(f.a, f.b): i for i, f in state.facts(Common)}
    for i, eq in equations:
        if eq.powers:
            (x, j), (y, k), (_, e) = eq.powers
            pair = eq.gcd_pair
            if pair and (j == k or eq.scale_weights):
                if pair in common:
                    if eq.scale_weights:
                        yield ('SCALE', i, common[pair])
                elif Coprime(*pair) not in state.index:
                    yield ('GCD', i)
            if (j == k == e and 1 < k <= 13 and k % 2 and Coprime(x, y) in state.index
                    and not any(a[:2] == ('ORIENT', i) for a in state.used)):
                for p in (2, 3, 5, 7, 11, 13):
                    patterns = signatures(k, p)
                    if patterns and all(sum(pattern) == 1 for pattern in patterns):
                        yield ('ORIENT', i, p)
            if all(n % 2 == 0 for _, n in eq.powers):
                if state.parity(x) is None or state.parity(y) is None:
                    yield ('PARITY', i)
                else:
                    yield ('PY', i)
            # 初始等式先读成 Value，才可能进入整除分支与因子分配。
            candidate = form_from_equation(eq)
            if candidate is not None and candidate.exponent >= 2 \
                    and candidate not in state.index and factor(candidate.form)[1] \
                    and candidate.form.degree >= 2:
                yield ('VALUE', i)
        if len(eq.lhs) == 1 and eq.rhs.atom and eq.rhs.atom[1] > 2:
            if len(eq.lhs[0].names) >= 2 and eq.lhs[0].coeff == 1:
                yield ('POWER', i)
        if len(eq.lhs) == 1 and eq.rhs.atom and eq.rhs.atom[1] == 2:
            product = eq.lhs[0]
            if product.coeff > 1 and isqrt(product.coeff)**2 == product.coeff:
                yield ('CANCEL', i)
            elif product.coeff == 1 and len(product.names) >= 2:
                yield ('SQ', i)
            for ref, x, value in definitions:
                if x in product.names and (value.coeff > 1 or len(value.names) > 1):
                    yield ('SUB', i, ref)
        if len(eq.lhs) == 2:
            for ref, x, value in definitions:
                if x in eq.names and value.atom and value.atom[1] > 1:
                    yield ('SUB', i, ref)
            for ref, other in equations:
                combined = eq.conjugate_product(other)
                # 混合乘积不能直接参与勾股参数化。先在原等式上做代入，
                # 直到相乘能生成新的幂和式，或能给出目标所需的正整数解。
                if (combined and combined not in state.index
                        and (combined.powers or combined.matches(state.goal))):
                    yield ('CONJ', i, ref)
        # 普通正定型等式（非 Value 事实）也可直接进入 NORM 提取（s=1 或分歧 s）。
        stmt = statement_from_equation(eq)
        if stmt and stmt.spec and type(stmt.prime) is int and stmt.prime >= 1 \
                and stmt.exponent >= 2 and Coprime(*stmt.axes) in state.index \
                and _norm_away_present(state, stmt):
            yield ('NORM', i)
    for i, value in state.facts(Value):
        if value.exponent < 2:
            continue
        _, lines, rest = factor(value.form)
        if lines and value.form.degree >= 2:
            for ref, multiple in state.facts(Multiple):
                if multiple.name == value.root:
                    yield ('DISTRIBUTE', i, ref)
            for ref, prime_to in state.facts(PrimeTo):
                if prime_to.name == value.root:
                    yield ('DISTRIBUTE', i, ref)
            known, _ = known_divisibility(state, value.root)
            for p in derived_primes(value.form, value.scale, value.exponent):
                if p not in known:
                    yield ('PDIVIDE', i, p)
        if len(lines) >= 2 and not rest.degree:
            yield ('ABS', i)
        if value.form.degree == 2 and type(value.scale) is int and value.scale >= 1 \
                and len(value.axes) == 2 and all(isinstance(x, str) and x for x in value.axes) \
                and value.axes[0] != value.axes[1] and isinstance(value.root, str) and value.root \
                and spec_for_form(value.form):
            yield ('NORM', i)
        for ref, rep in state.facts(Representation):
            if value.axes == rep.source and value.form.degree == 1:
                yield ('COMPOSE', i, ref)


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


def _closure(state):
    for i, _ in state.facts(Conflict):
        return ['FALSE', i]
    if 'ORD' in state.rules:
        for i, eq in state.facts(Equation):
            if eq != state.goal and eq.matches(state.goal):
                path = _strict_path(state, eq.rhs.atom[0], state.goal.rhs.atom[0])
                if path:
                    return ['MIN', i, path]
    return None


def _priority(state, action):
    # 优先不分支的动作，同为代入时优先得到常数平方。其余按名称和前提编号排序。
    square = False
    if action[0] == 'SUB':
        eq = state.at(action[1])
        name, value = state.at(action[2]).definition
        if len(eq.lhs) == 1:
            c = eq.lhs[0].replace({name: value}).coeff
            square = c > 1 and isqrt(c)**2 == c
    # VALUE 与整除分支排在已有动作之后，避免改变旧证明路径的选择顺序。
    return action[0] in BRANCH or action[0] == 'VALUE', not square, action


class _Trace:
    """跟踪实际访问的状态，成功子树的编号随回溯撤销。"""
    def __init__(self, emit):
        self.emit = emit
        self.last_id = 0
        self.kept = []

    def event(self, kind, **fields):
        self.emit({'type': kind, **fields})

    def visit(self, state, parent, op, branch, depth, closing):
        self.last_id += 1
        self.event('visit', id=self.last_id, parent=parent, op=op, branch=branch,
                   depth=depth, facts=state.trace(), closure=closing[0] if closing else None)
        return self.last_id


def _visit(state, remaining, counters, reverse, failed, blockers,
           trace=None, parent=None, op='ROOT', branch='root', depth=0):
    counters['visited'] += 1
    closing = _closure(state)
    visit_id = trace.visit(state, parent, op, branch, depth, closing) if trace else None
    if closing:
        if trace:
            trace.kept.append(visit_id)
        return {'facts': state.trace(), 'action': closing, 'branches': {}}
    if not remaining:
        counters['cutoffs'] += 1
        return None
    key = (frozenset(state.index), frozenset((act[0], state.at(act[1])) for act in state.used
                                           if act[0] in ('PY', 'SQ', 'CANCEL')))
    if failed.get(key, -1) >= remaining:
        counters['cache'] += 1
        return None

    # 只在成功执行后标记为已用。缺少前提的动作在后继状态重新匹配。
    choices = set(proposals(state)) - state.used
    for action in sorted(choices, key=lambda a: _priority(state, a), reverse=reverse):
        try:
            children = apply(state, action)
        except InvalidProof as error:
            blockers[f'{action[0]}：{error}'] += 1
            counters['blocked'] += 1
            if trace:
                trace.event('blocked', id=visit_id, op=action[0], reason=str(error))
            continue
        counters['tried'] += 1
        mark = len(trace.kept) if trace else 0
        proofs = {}
        for branch, child in children.items():
            if isinstance(child, str):
                proofs[branch] = {'mirror': child}
                continue
            proof = _visit(child, remaining - 1, counters, reverse, failed, blockers,
                           trace, visit_id, action[0], branch, depth + 1)
            if proof is None:
                break
            proofs[branch] = proof
        else:
            if trace:
                trace.kept.append(visit_id)
            return {'facts': state.trace(), 'action': list(action), 'branches': proofs}
        counters['backtracks'] += 1
        if trace:
            del trace.kept[mark:]
            trace.event('backtrack', id=visit_id, op=action[0])
    failed[key] = remaining
    return None


def search(source, *, max_depth=DEFAULT_DEPTH, rules=RULES, generalize=True, reverse=False,
           on_event=None):
    # NTRES 在默认 RULES 内：每分支经 facts.saturate 回流（浅层门控
    # 避免放慢常用路径）。旧证书未声明 NTRES，回放时不产生新记录。
    original = parse(source)
    if max_depth < 0 or not rules <= RULES:
        raise ValueError('深度必须非负，规则必须来自可用清单')
    options = list(candidates(original, generalize))
    result = {'status': 'unknown', 'candidates': [str(eq) for eq, _ in options],
              'attempts': [], 'certificate': None, 'blockers': Counter()}
    trace = _Trace(on_event) if on_event is not None else None
    if trace:
        trace.event('start', goal=str(original), candidates=result['candidates'])
    if 'MIN' not in rules:
        return result
    exhausted = set()
    for limit in range(max_depth + 1):
        for target, mapping in options:
            if target in exhausted:
                continue
            if trace:
                trace.kept.clear()
                trace.event('round', limit=limit, target=str(target))
            state = saturate(State(target, rules, original.names))
            counts = Counter(visited=0, tried=0, backtracks=0, blocked=0, cache=0, cutoffs=0)
            tree = _visit(state, limit, counts, reverse, {}, result['blockers'], trace)
            result['attempts'].append(dict(limit=limit, target=str(target), **counts))
            if tree:
                certificate = {'goal': str(original), 'candidate': str(target), 'map': mapping,
                               'rules': sorted(rules), 'tree': tree}
                depth = verify(source, certificate, rules=rules)
                result.update(status='proved', depth=depth, certificate=certificate)
                if trace:
                    trace.event('round_end', counts=dict(counts), kept=sorted(trace.kept))
                return result
            if trace:
                trace.event('round_end', counts=dict(counts), kept=[])
            # 如果没有未闭合节点因深度用尽而停止，再放宽上限也不会出现新动作。
            if not counts['cutoffs']:
                exhausted.add(target)
        if len(exhausted) == len(options):
            result['exhausted'] = True
            break
    return result
