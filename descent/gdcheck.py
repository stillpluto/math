"""通用递降证书的独立核验入口。

只认白名单里的通用规则：最小解、整除与同次幂整除、最大公因数分支、
互素传播、模推理、奇偶分支、勾股参数化、互素乘积开方、公因子缩放、
代入与平方常数约分。这里不导入任何搜索代码；逐步重放记录，并对
勾股参数化与下降链做独立的语义检查。构造模式逐项重放根的子证明。
"""
from collections import Counter

from .algebra import Equation, Term, parse, var
from .facts import Conflict, Coprime, InvalidProof, Parity, State, require, saturate
from .rules import apply, order_edges

GENERIC_RULES = frozenset('EQ DIV POW GCD COP MOD CASE SQ PY ORD MIN NTRES'.split())
# 显式选择构造模式。只增加携带子证明的见证步骤，同时移除两条预置规则。
CONSTRUCTIVE_RULES = (GENERIC_RULES - {'PY', 'SQ'}) | {'ROOTS'}
GENERIC_OPS = frozenset({'GCD', 'PARITY', 'SCALE', 'PY', 'SUB', 'CANCEL', 'SQ'})


def _polynomial(terms):
    p = Counter()
    for term in terms:
        p[term.factors] += term.coeff
    return p


def _check_pythagorean(parent, i, child):
    """独立核对勾股参数化的构造：U=(C+A)/2、V=(C-A)/2 互素且 UV=(B/2)^2。"""
    eq = parent.at(i)
    a, b, c = (var(name, e // 2) for name, e in eq.powers)
    if parent.parity(b.atom[0]) == 1:
        a, b = b, a
    parent.ref(Coprime(a.atom[0], c.atom[0]))
    for term, bit in ((a, 1), (b, 0), (c, 1)):
        parent.ref(Parity(term.atom[0], bit))
    require(eq.polynomial() == Equation((a**2, b**2), c**2).polynomial(),
            '勾股参数的前提形式不符')
    twice_u, twice_v = (c, a), (c, Term(a.factors, -a.coeff))
    two = Term((), 2)
    require(_polynomial(twice_u + twice_v) == _polynomial([two * c])
            and _polynomial(twice_v + (two * a,)) == _polynomial(twice_u),
            '半和差的互素依据不成立')
    expanded = _polynomial(x * y for x in twice_u for y in twice_v)
    expanded.subtract(_polynomial([b**2]))
    require(expanded == Counter({k: -v for k, v in eq.polynomial().items()}),
            '半和差的乘积不是所需平方')
    rows = [r.fact for r in child.records[child.start:] if r.rule == 'PY']
    require(len(rows) == 4, '勾股参数化记录不完整')
    difference, even, hypotenuse, coprime = rows
    m = difference.rhs.atom[0]
    n = next(x for x in even.lhs[0].names if x != m)
    require({m, n} == child.names - parent.names and coprime == Coprime(m, n)
            and difference == Equation((a, var(n, 2)), var(m, 2))
            and even == Equation((two * var(m) * var(n),), b)
            and hypotenuse == Equation((var(m, 2), var(n, 2)), c),
            '勾股参数化结论不符')


def _check_chain(state, witnesses, measure_var, chain):
    edges = set(order_edges(state))
    current = str(witnesses[measure_var])
    strict = False
    for edge in chain:
        require(tuple(edge) in edges and edge[0] == current, f'大小关系无依据或不连续：{edge}')
        strict |= edge[1] == '<'
        current = edge[2]
    require(current == measure_var, '下降链终点不符')
    return strict


def _check_minimum(state, i, chain, measure=None):
    """新解必须是同一方程的正整数解，且下降量沿大小链严格变小。

    measure 缺省为目标右端底数（旧格式）；也可指定任一变量，
    或变量和（逐分量路径且至少一步严格）。"""
    state.needs('MIN', 'ORD')
    eq = state.at(i)
    witnesses = eq.witnesses(state.goal)
    require(witnesses and state.goal.replace(witnesses).polynomial() == eq.polynomial(),
            '新解代回后与当前最小解的方程不同')
    if measure is None:
        measure = {'kind': 'var', 'var': state.goal.rhs.atom[0]}
    if measure.get('kind') == 'var':
        require(_check_chain(state, witnesses, measure['var'], chain),
                '未证明下降量严格变小')
        return frozenset([measure['var']])
    elif measure.get('kind') == 'sum':
        names = measure['vars']
        require(isinstance(names, list) and len(set(names)) == len(names),
                '和度量变量格式错误或重复')
        require(set(chain) == set(measure['vars']), '和度量路径变量不完整')
        # 必须逐条核查每条分量链（any 短路会跳过后续链的检查）
        results = [_check_chain(state, witnesses, var, chain[var])
                   for var in measure['vars']]
        require(any(results), '和度量未证明严格变小')
        return frozenset(names)
    else:
        require(False, '未知度量类型')


def check_roots(state, index, evidence):
    from .power_check import realize
    state.needs('ROOTS')
    require(('ROOTS', index) not in state.used, '同一方程重复引入根')
    child = realize(state, index, evidence)
    child.used.add(('ROOTS', index))
    return {'next': saturate(child)}


def _replay(state, node, path):
    require(isinstance(node, dict) and set(node) == {'facts', 'action', 'branches'},
            f'{path} 证明节点不完整')
    require(node['facts'] == state.trace(), f'{path} 事实或前提编号与推导不符')
    action, branches = node['action'], node['branches']
    require(isinstance(action, list) and action and isinstance(branches, dict),
            f'{path} 动作格式错误')
    op, *args = action
    if op in ('MIN', 'FALSE'):
        require(not branches, f'{path} 结束节点不能带分支')
        if op == 'MIN':
            require(len(args) in (2, 3), '最小性证明缺少方程或不等链')
            return 0, _check_minimum(state, *args)
        else:
            require(len(args) == 1, '矛盾依据数量错误')
            state.at(args[0], Conflict)
        return 0, None
    require(op in GENERIC_OPS or op == 'ROOTS', f'{path} 不在通用白名单内：{op}')
    try:
        if op == 'ROOTS':
            require(len(args) == 2, '缺少根见证的前提或子证明')
            children = check_roots(state, *args)
        else:
            children = apply(state, action)
    except InvalidProof as error:
        raise InvalidProof(f'{path} {op}：{error}') from error
    require(set(branches) == set(children), f'{path} {op} 分支未全部覆盖')
    if op == 'PY':
        _check_pythagorean(state, args[0], children['next'])
    depths = []
    measure = None
    for label, child in children.items():
        proof = branches[label]
        if isinstance(child, str):
            require(proof == {'mirror': child}, '对称分支指向不符')
        else:
            depth, used = _replay(child, proof, f'{path}/{op}[{label}]')
            depths.append(depth)
            # 矛盾叶不需要最小性。其余叶共享根处的同一最小解。
            if used is not None:
                require(measure is None or measure == used, '同一最小解的下降度量不一致')
                measure = used
    require(depths, '分支没有实际证明')
    if measure and any(isinstance(c, str) for c in children.values()):
        require(op == 'PARITY', '未知对称分支')
        x, y = (t.atom[0] for t in state.at(args[0]).lhs)
        require((x in measure) == (y in measure), '对称交换改变下降度量')
    return 1 + max(depths), measure


def verify(source, certificate, rules=GENERIC_RULES):
    """按原题与通用白名单核验递降证书，返回核实过的最大分支深度。"""
    try:
        rules = frozenset(rules)
        require(rules <= GENERIC_RULES or rules <= CONSTRUCTIVE_RULES,
                '规则集合超出白名单或混用了预置与构造模式')
        original = parse(source)
        require(set(certificate) == {'goal', 'candidate', 'map', 'rules', 'tree'},
                '证明文件字段不完整')
        require(str(original) == certificate['goal'], '证明与指定原题不一致')
        declared = certificate['rules']
        require(isinstance(declared, list) and set(declared) <= rules,
                '证明使用了白名单以外的规则')
        target = parse(certificate['candidate'])
        name, e = target.rhs.atom
        old, k = original.rhs.atom
        require(name not in original.names and target.lhs == original.lhs and k % e == 0,
                '候选方程不能由原题映射得到')
        replacement = var(old, k // e)
        require(certificate['map'] == {name: str(replacement)}
                and target.replace({name: replacement}).polynomial() == original.polynomial(),
                '原题到候选方程的映射错误')
        # 只假设候选方程有最小解；原题的解如何推出候选解由上面的映射核对。
        state = saturate(State(target, frozenset(declared), original.names))
        depth, _ = _replay(state, certificate['tree'], '根')
        return depth
    except InvalidProof:
        raise
    except (ValueError, TypeError, IndexError, KeyError, AttributeError) as error:
        raise InvalidProof(f'证明记录格式错误：{error}') from error
