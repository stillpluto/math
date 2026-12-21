"""大小分类的数学规则与重放。这里只检查证据，不枚举证明策略。"""
from collections import Counter
from itertools import permutations
from string import ascii_letters

from .facts import require
from .statement import Fact, Problem, Statement, add, mono, replace, show

RULES = frozenset({'ORDER', 'SYMMETRY', 'AUX', 'LEMMA'})


def applicable(problem):
    return type(problem) is Problem and not problem.sums and problem.goal.fact.op == '>='


def orders(variables):
    return [''.join(order) for order in permutations(variables)]


def symmetric(problem, source, target):
    # 同一变量集合的两个排列指定一个双射，集合外的变量固定。
    if sorted(source) != sorted(target) or len(set(source)) != len(source):
        return False
    mapping = str.maketrans(source, target)

    def key(f, rename=False):
        terms = ((''.join(sorted(k.translate(mapping))) if rename else k, v) for k, v in f.p.items())
        return f.op, f.modulus, tuple(sorted(terms))

    return (key(problem.goal.fact) == key(problem.goal.fact, True)
            and Counter(key(s.fact) for s in problem.given) ==
            Counter(key(s.fact, True) for s in problem.given))


def difference(a, b):
    return add(mono(a), mono(b), -1)


def assumptions(problem, order):
    facts = [s.fact for s in problem.given]
    if problem.domain in ('positive', 'natural'):
        for x in problem.names:
            facts.append(Fact(mono(x), '>' if problem.domain == 'positive' else '>='))
    return facts + [Fact(difference(a, b), '>=') for a, b in zip(order, order[1:])]


def nonnegative(facts, p):
    return any(f.p == p and f.op in ('>=', '>', '=') for f in facts)


def transform(problem, order, definitions):
    facts = assumptions(problem, order)
    residual = problem.goal.fact.p
    names = set(problem.names)
    require(isinstance(definitions, list) and len(definitions) <= len(names), '差变量数量无效')
    for definition in definitions:
        require(isinstance(definition, str) and len(definition) == 3, '差变量定义无效')
        fresh, a, b = definition
        require(fresh in ascii_letters and fresh not in names and a != b
                and {a, b} <= set(problem.names), '差变量重名或来源无效')
        require(nonnegative(facts, difference(a, b)), '差的符号没有依据')
        names.add(fresh)
        facts.append(Fact(mono(fresh), '>='))
        residual = replace(residual, a, add(mono(b), mono(fresh)))
    # 将定义逆向代回原坐标，以独立检查多次替换。
    original = residual
    for fresh, a, b in reversed(definitions):
        original = replace(original, fresh, difference(a, b))
    require(original == problem.goal.fact.p, '代回后不等于原目标')
    return facts, residual


def coefficients(p, pivot):
    if not pivot:
        return [('', p)]
    groups = {}
    for k, v in p.items():
        groups.setdefault(k.count(pivot), {})[k.replace(pivot, '')] = v
    return [(pivot*n, q) for n, q in sorted(groups.items(), reverse=True)]


def subproblem(facts, p):
    # 只保留与子目标相关的前提。放宽为实数域，避免把正整数的差也当成正整数。
    names = set(''.join(p))
    given = [Statement(str(f), f.p, {}, f.op, f) for f in facts
             if f.op != '|' and set(''.join(f.p)) <= names]
    return Problem(given, Statement(show(p)+' >= 0', p, {}, '>=', Fact(p, '>=')),
                   'real', tuple(sorted(names)), {})


def replay_cases(problem, certificate, rules, replay_steps):
    require(applicable(problem), '分类只支持普通多项式非严格不等式')
    proof = certificate['cases']
    require(set(proof) in ({'variables', 'branches'}, {'variables', 'branches', 'shared'}),
            '分类记录字段不符')
    shared = proof.get('shared', [])
    require(isinstance(shared, list)
            and all(isinstance(s, list) and 0 < len(s) <= 1024 for s in shared),
            '共享子证明无效')
    variables, branches = proof['variables'], proof['branches']
    require(isinstance(variables, str) and len(variables) <= 9 and len(variables) != 1
            and len(set(variables)) == len(variables) and set(variables) <= set(problem.names),
            '分类变量无效')
    require(isinstance(branches, dict) and set(branches) == set(orders(variables)), '大小分类未完整覆盖')
    depth, report = 0, []
    if variables:
        require('ORDER' in rules and certificate['method'] == 'ORDER', '未启用大小分类')
        report.append(f'对 {", ".join(variables)} 按从大到小分类。共 {len(branches)} 种排列，允许相等，因此覆盖所有取值。')
    else:
        expected = 'AUX' if branches['']['definitions'] else 'LEMMA'
        require(certificate['method'] == expected, '辅助推理方法不符')
    for order, branch in branches.items():
        title = ' >= '.join(order)
        if 'reuse' in branch:
            source = branch['reuse']
            require(set(branch) == {'reuse'} and 'SYMMETRY' in rules and source in branches
                    and 'reuse' not in branches[source] and symmetric(problem, source, order),
                    '复用需要保持全部条件与目标的置换，且必须引用实证分支')
            renamed = '，'.join(f'{x}→{y}' for x, y in zip(source, order) if x != y)
            report.append(f'当 ${title}$ 时，将已证分支中的变量同时替换（{renamed}）。'
                          '全部前提与目标保持不变，因此这一分支的结论也成立。')
            continue
        require(set(branch) == {'definitions', 'pivot', 'proofs'}, '分支字段不符')
        definitions, pivot, proofs = branch['definitions'], branch['pivot'], branch['proofs']
        cost = int(bool(order))
        if order:
            report.append(f'## 当 ${title}$ 时')
        facts, p = transform(problem, order, definitions)
        if definitions:
            require('AUX' in rules, '未启用差变量')
            cost += 1
            report.append('令 ' + '，'.join(f'${z} = {a} - {b} >= 0$' for z,a,b in definitions)
                          + f'。代入后，原式左边减右边为 ${show(p)}$。')
        require(isinstance(pivot, str) and len(pivot) <= 1, '分组变量无效')
        groups = coefficients(p, pivot)
        if pivot:
            require({'LEMMA','PRODUCT','COMBINE'} <= rules and nonnegative(facts, mono(pivot))
                    and len(groups) >= 2, '缺少分组变量的非负依据或所需规则')
            cost += 1
            report.append(f'按 ${pivot}$ 的幂整理，只需分别证明各系数非负。')
        require(isinstance(proofs, list) and len(proofs) == len(groups), '缺少系数证明')
        for (factor, q), item in zip(groups, proofs):
            if isinstance(item, dict):
                require(set(item) == {'share'} and type(item.get('share')) is int
                        and 0 <= item['share'] < len(shared), '共享子证明引用无效')
                steps = shared[item['share']]
            else:
                steps = item
            sub = subproblem(facts, q)
            d, lines = replay_steps(sub, steps, rules)
            depth = max(depth, cost+d)
            if pivot:
                term = f'${show(mono(factor))}$ 的系数' if factor else '常数项'
                report.append(f'对{term}，证明 ${sub.goal.source}$。')
            report.extend(line.detail for line in lines if line.depth)
        if pivot:
            expansion = ' + '.join((show(mono(k))+'*' if k else '') + '('+show(q)+')' for k,q in groups)
            report.append(f'把非负系数与对应的非负幂相乘并相加，得到 ${expansion} >= 0$。')
    return depth, report
