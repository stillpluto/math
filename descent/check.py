"""证明记录的独立入口。只用推理内核，不调用搜索器或信任它报告的结论。"""
from collections import Counter
from itertools import product

from .algebra import Equation, Term, parse, var
from .facts import RULES, Conflict, Coprime, InvalidProof, Parity, State, require, saturate
from .forms import ONE, X, Y, PrimeTo, Representation, Value, multiply
from .rules import apply, order_edges


def _polynomial(terms):
    p = Counter()
    for term in terms:
        p[term.factors] += term.coeff
    return p


def _check_parameters(parent, i, child):
    """独立检查勾股引理的逆向构造。只验证参数代回原式成立不足以证明存在性。"""
    eq = parent.at(i)
    a, b, c = (var(name, e//2) for name, e in eq.powers)
    if parent.parity(b.atom[0]) == 1:
        a, b = b, a
    parent.ref(Coprime(a.atom[0], c.atom[0]))
    for t, parity in ((a, 1), (b, 0), (c, 1)):
        parent.ref(Parity(t.atom[0], parity))
    require(eq.polynomial() == Equation((a**2, b**2), c**2).polynomial(),
            '无法证明斜边严格大于直角边')

    # c²=a²+b² 且 b>0，故 c>a。两数同奇，以下分别为 2U、2V，U,V 是正整数。
    twice_u, twice_v = (c, a), (c, Term(a.factors, -a.coeff))
    two = Term((), 2)
    # 验证 U+V=c、U-V=a。U,V 的公因子必整除 a,c，故两者互素。
    require(_polynomial(twice_u + twice_v) == _polynomial([two*c])
            and _polynomial(twice_v + (two*a,)) == _polynomial(twice_u),
            '半和差的互素依据不成立')
    # 检查 4UV-b² 正是输入等式的相反数，故 UV=(b/2)²。
    expanded = _polynomial(x*y for x in twice_u for y in twice_v)
    expanded.subtract(_polynomial([b**2]))
    require(expanded == Counter({k: -v for k, v in eq.polynomial().items()}),
            '半和差的乘积不是所需平方')
    # SQ 给出互素正根 m,n。检验搜索器给出的三个关系正是这两个根的和、差、积。
    rows = [r.fact for r in child.records[child.start:] if r.rule == 'PY']
    require(len(rows) == 4, '勾股参数化记录不完整')
    difference, even, hypotenuse, coprime = rows
    m, n = difference.rhs.atom[0], next(x for x in even.lhs[0].names if x != difference.rhs.atom[0])
    require({m, n} == child.names - parent.names and coprime == Coprime(m, n)
            and difference == Equation((a, var(n, 2)), var(m, 2))
            and even == Equation((two*var(m)*var(n),), b)
            and hypotenuse == Equation((var(m, 2), var(n, 2)), c), '勾股参数化结论不符')


def _check_conjugate(parent, difference_id, sum_id, child):
    """独立按原等式的多项式线性组合复核消项，不调用配对匹配器。"""
    first, second = parent.at(difference_id), parent.at(sum_id)
    result = child.at(child.start + 1)
    # 若两式的残差为 P=S+V-U、Q=U+V-T，新等式的残差应为 TP+(V-U)Q。
    u, t = first.rhs, second.rhs
    summands = list(second.lhs)
    require(len(summands) == 2 and u in summands, '缺少用于消项的公共项')
    summands.remove(u)
    v, = summands

    def multiple(eq, term):
        return _polynomial(term * Term(powers, c) for powers, c in eq.polynomial().items())

    expected = multiple(first, t)
    expected.update(multiple(second, v))
    expected.subtract(multiple(second, u))
    require(expected == Counter(result.polynomial()), '平方差消项不保持等式')


def _check_minimum(state, i, chain):
    state.needs('MIN', 'ORD')
    eq = state.at(i)
    witnesses = eq.witnesses(state.goal)
    require(witnesses and state.goal.replace(witnesses).polynomial() == eq.polynomial(),
            '新解代回后与当前最小解的方程不同')
    end = state.goal.rhs.atom[0]
    current = str(witnesses[end])
    edges = set(order_edges(state))
    strict = False
    for edge in chain:
        require(tuple(edge) in edges and edge[0] == current, f'大小关系无依据或不连续：{edge}')
        strict |= edge[1] == '<'
        current = edge[2]
    require(current == end and strict, '未证明下降量严格变小')


def _check_norm(parent, i, children):
    """不用生成器的单位列表。由配方 4N=(2a+tb)²+(4−t²)b² 穷举范数为 p 的系数。"""
    value = parent.at(i, Value)
    p, k = value.scale, value.exponent
    t = value.form.coeffs[1]
    parent.ref(Coprime(*value.axes))
    parent.ref(PrimeTo(value.root, p))
    require(abs(t) <= 1 and (4-t*t) % p == 0, '未排除判别式的素因子')
    # p≥2 时 N≥(a²+b²)/2 推出两坐标绝对值都不超过 p。
    expected = {(a, b) for a, b in product(range(-p, p+1), repeat=2)
                if (2*a+t*b)**2 + (4-t*t)*b*b == 4*p
                and (k % 2 == 0 or (a, b) > (0, 0))}
    require(set(children) == {f'({a},{b})' for a, b in expected}, '整数对系数分支不完整')
    for a, b in expected:
        child = children[f'({a},{b})']
        rep = child.at(child.start+1, Representation)
        r, s = rep.divisor
        require(r*r + t*r*s + s*s == p, '除数的范数不符')
        # (x,y)= (r,s)(u,v) 的逆线性变换，行列式为 p。
        for x, y in product(range(p), repeat=2):
            if (x*x + t*x*y + y*y) % p == 0:
                require(((r+t*s)*x+s*y) % p == (r*y-s*x) % p == 0, '整数对未必整除')
        # 从系数对开始逐次乘以 (X,Y)，与先乘幂再乘单位的生成方式交叉核对。
        image = a*ONE, b*ONE
        for _ in range(k):
            image = multiply(t, image, (X, Y))
        require(rep.images == image and set(rep.axes) == child.names - parent.names
                and rep.source == value.axes, '整数对参数坐标不符')
        child.ref(Coprime(*rep.axes))
        child.ref(Value(rep.axes, value.form, 1, value.root, 1))


def _replay(state, node, path):
    require(isinstance(node, dict) and set(node) == {'facts', 'action', 'branches'},
            f'{path} 证明节点不完整')
    require(node['facts'] == state.trace(), f'{path} 事实或前提编号与推导不符')
    action, branches = node['action'], node['branches']
    require(isinstance(action, list) and action and isinstance(branches, dict), f'{path} 动作格式错误')
    op, *args = action
    if op in ('MIN', 'FALSE'):
        require(not branches, f'{path} 结束节点不能带分支')
        if op == 'MIN':
            require(len(args) == 2, '最小性证明缺少方程或不等链')
            _check_minimum(state, *args)
        else:
            require(len(args) == 1, '矛盾依据数量错误')
            state.at(args[0], Conflict)
        return 0
    try:
        children = apply(state, action)
    except InvalidProof as error:
        raise InvalidProof(f'{path} {op}：{error}') from error
    require(set(branches) == set(children), f'{path} {op} 分支未全部覆盖')
    if op == 'PY':
        _check_parameters(state, args[0], children['next'])
    if op == 'NORM':
        _check_norm(state, args[0], children)
    if op == 'CONJ':
        _check_conjugate(state, *args, children['next'])
    depths = []
    for label, child in children.items():
        proof = branches[label]
        if isinstance(child, str):
            require(proof == {'mirror': child}, '对称分支指向不符')
        else:
            depths.append(_replay(child, proof, f'{path}/{op}[{label}]'))
    require(depths, '分支没有实际证明')
    return 1 + max(depths)


def verify(source, certificate, *, rules=RULES):
    """调用者给出预期原题和允许使用的规则。返回核实过的最大分支深度。"""
    try:
        original = parse(source)
        require(set(certificate) == {'goal', 'candidate', 'map', 'rules', 'tree'}, '证明文件字段不完整')
        require(str(original) == certificate['goal'], '证明与指定原题不一致')
        declared = certificate['rules']
        require(isinstance(declared, list) and set(declared) <= RULES, '证明使用了未知规则')
        target = parse(certificate['candidate'])
        name, e = target.rhs.atom
        old, k = original.rhs.atom
        require(name not in original.names and target.lhs == original.lhs and k % e == 0,
                '候选方程不能由原题映射得到')
        replacement = var(old, k // e)
        require(certificate['map'] == {name: str(replacement)}
                and target.replace({name: replacement}).polynomial() == original.polynomial(),
                '原题到候选方程的映射错误')
        # 这里只假设候选方程有最小解。不得把这个映射当作最小解的前提。
        state = saturate(State(target, rules.intersection(declared), original.names))
        return _replay(state, certificate['tree'], '根')
    except InvalidProof:
        raise
    except (ValueError, TypeError, IndexError, KeyError, AttributeError) as error:
        raise InvalidProof(f'证明记录格式错误：{error}') from error
