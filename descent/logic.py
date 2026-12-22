"""通用证明的小步核验。只重算证据指定的操作，不调用搜索器或系数求解器。"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import gcd, lcm
from string import ascii_letters

from . import cases, check, geometry, library
from .facts import InvalidProof, RULES, require
from .statement import (DOMAINS, ONE, SUM_NAMES, Fact, add, checked, evaluate, mono,
                        mul, mul_unchecked, power, replace, same_source, scale, show)

METHODS = (frozenset('IDENTITY COMBINE SQUARE PRODUCT RESIDUE NTRES INDUCTION DESCENT WITNESS '
                     'FACTORIZE SCALE_DOWN REUSE COEFF OVERLAY'.split()) | geometry.RULES | cases.RULES)
ALL_RULES = RULES | METHODS
MAX_RESIDUES = 32768


@dataclass
class Line:
    fact: Fact
    detail: str
    depth: int
    step: dict

    def record(self, ref, problem):
        return {'id': ref, 'fact': problem.display(str(self.fact)),
                'by': self.step['op'], 'from': self.step.get('refs', []),
                'detail': problem.display(self.detail)}


def premises(problem):
    lines = [Line(s.fact, f'已知 ${s.source}$。', 0, {'op': 'GIVEN'}) for s in problem.given]
    for x in problem.names:
        if isinstance(problem, geometry.Triangle):
            lines.append(Line(Fact(mono(x), '>'), '三角形的各边长度均为正。', 0, {'op': 'DOMAIN'}))
        if problem.domain in ('natural', 'positive'):
            positive = problem.domain == 'positive'
            detail = f'${x}$ 是{DOMAINS[problem.domain]}。'
            lines.append(Line(Fact(mono(x), '>' if positive else '>='), detail, 0, {'op': 'DOMAIN'}))
            if positive:
                lines.append(Line(Fact(add(mono(x), ONE, -1), '>='), detail, 0, {'op': 'DOMAIN'}))
    return lines


def implies(f, goal):
    if f == goal:
        return True
    if '|' in (f.op, goal.op):
        return False
    if f.p != goal.p and not ((f.op == '=' or goal.op == '!=') and f.p == scale(goal.p, -1)):
        return False
    return (goal.op == '>=' and f.op in ('=', '>') or goal.op == '!=' and f.op in ('>', '!=')
            or f.op == goal.op == '=')


def _number(text):
    require(isinstance(text, str) and len(text) <= 640, '应为有理数')
    value = Fraction(text)
    require(str(value) == text, '有理数应为既约分数')
    return value


def unpack(data):
    require(isinstance(data, dict) and len(data) <= 256, '多项式格式不合法')
    p = {}
    for k, value in data.items():
        require(isinstance(k, str) and len(k) <= 100 and k == ''.join(sorted(k))
                and set(k) <= set(ascii_letters + SUM_NAMES), '单项式格式不合法')
        v = _number(value)
        require(v, '多项式含零项')
        p[k] = v
    return checked(p)


def _combine(sources, step):
    if step.get('mode') == 'both':
        require(len(sources) == 2 and all(f.op == '>=' for f in sources)
                and sources[0].p == scale(sources[1].p, -1), '相反的两个非严格不等式才可合成等式')
        return Fact(sources[0].p, '='), '两个方向的不等式都成立，两边相等。'
    weights = step['weights']
    require(isinstance(weights, list) and len(weights) == len(sources), '系数与前提数量不一致')
    offset = _number(step['offset'])
    require(offset >= 0, '不能加入负的常数项')
    p, op = scale(ONE, offset), '>' if offset else '='
    pieces = [str(offset)] if offset else []
    for f, raw in zip(sources, weights):
        w = _number(raw)
        require(w and (f.op == '=' or f.op in ('>', '>=') and w > 0), '不等式只允许取正权重')
        if f.op == '>' or f.op == '>=' and op == '=':
            op = f.op
        p = add(p, f.p, w)
        sign = (' - ' if w < 0 else ' + ') if pieces else ('-' if w < 0 else '')
        pieces.append(sign + (f'{abs(w)}*' if abs(w) != 1 else '') + f'({show(f.p)})')
    require(pieces, '组合需要非零项')
    formula = ''.join(pieces)
    return Fact(p, op), f'把各式移到一边，再按系数相加，得到 ${show(p)} = {formula} {op} 0$。'


def ordered_sides(statement):
    if statement.sign in ('<', '<='):
        return statement.right, statement.left
    return statement.left, statement.right


def _compare_squares(statement, sources):
    goal = statement.fact
    if goal.op == '=' and len(sources) == 3:
        a, b = statement.left, statement.right
        require(implies(sources[0], Fact(a, '>=')) and implies(sources[1], Fact(b, '>=')),
                '由平方相等推出相等，需要两边都非负')
        require(implies(sources[2], Fact(add(mul(a, a), mul(b, b), -1), '=')), '两边的平方未证相等')
        return goal, f'${show(a)}$ 与 ${show(b)}$ 都非负，且平方相等，所以 ${statement.source}$。'
    if goal.op == '=':
        target = Fact(scale(mul(goal.p, goal.p), -1), '>=')
        require(len(sources) == 1 and implies(sources[0], target), '尚未证明差的平方不大于零')
        return goal, f'已得 $({show(goal.p)})^2 <= 0$。实数平方非负，故 ${goal}$。'
    a, b = ordered_sides(statement)
    require(goal.op in ('>=', '>') and len(sources) == 2 and implies(sources[0], Fact(a, '>=')),
            '从平方比较还原大小关系，需要先证明较大的一边非负')
    require(implies(sources[1], Fact(add(mul(a, a), mul(b, b), -1), goal.op)), '缺少平方的大小关系')
    return goal, (f'因为 ${show(a)} >= 0$ 且 $({show(a)})^2 {goal.op} ({show(b)})^2$，'
                  f'所以 ${show(a)} {goal.op} |{show(b)}| >= {show(b)}$。')


def _induct(problem, step):
    symbol = step['sum']
    require(symbol in problem.sums, '求和项不属于命题')
    series = problem.sums[symbol]
    k, lower, n = series.index, series.lower, series.upper
    f = unpack(step['primitive'])
    require(set(''.join(f)) <= set(problem.names) | {k}, '求和多项式出现额外变量')
    require(not replace(f, k, scale(ONE, lower - 1)), '求和基点不成立')
    prior = replace(f, k, add(mono(k), ONE, -1))
    require(add(f, prior, -1) == series.body, '前后两项的差不等于被加数')
    closed = replace(f, k, mono(n))
    detail = (f'取 $F({k}) = {show(f)}$，有 $F({lower - 1}) = 0$。'
              f'展开验证 $F({k}) - F({k}-1) = {show(series.body)}$。'
              f'固定其他参数，从 ${k} = {lower}$ 起逐项相加，前后项相消。'
              f'由归纳法，${series} = {show(closed)}$。')
    return Fact(add(mono(symbol), closed, -1), '='), detail


def _integer_coefficients(p):
    d = lcm(*(v.denominator for v in p.values()))
    return {k: int(v * d) for k, v in p.items()}


def square_bound(base):
    """整点上，清掉分母后的多项式落在常数项决定的同一个剩余类中。"""
    if set(''.join(base)) & set(SUM_NAMES):
        return None
    d = lcm(*(v.denominator for v in base.values()))
    a = {k: int(v * d) for k, v in base.items()}
    m = gcd(*(v for k, v in a.items() if k))
    if m:
        r = a.get('', 0) % m
        if r:
            return d, m, r, min(r, m-r)
    return None


def modular_facts(problem):
    return [i for i, s in enumerate(problem.given, 1)
            if s.fact.op in ('=', '|') and not set(''.join(s.fact.p)) & set(SUM_NAMES)]


def _residues(problem, sources, modulus):
    goal = problem.goal.fact
    require(problem.domain != 'real' and goal.op in ('|', '!='), '同余法需要整数整除或不等结论')
    require(type(modulus) is int and 1 <= modulus <= MAX_RESIDUES, '模数超出限制')
    require(goal.op == '!=' or modulus % goal.modulus == 0, '模数不足以判定目标整除关系')
    require(all(f.op in ('=', '|') for f in sources), '同余前提需要等式或整除关系')
    names = sorted(set(''.join(k for f in [*sources, goal] for k in f.p)))
    require(set(names) <= set(problem.names), '同余法暂不支持求和项')
    total = modulus ** len(names)
    require(total <= MAX_RESIDUES, f'模 {modulus} 的剩余类过多')
    tests = [(_integer_coefficients(f.p), gcd(modulus, f.modulus)) for f in sources]
    test = _integer_coefficients(goal.p)
    kept = 0
    samples = []
    for values in product(range(modulus), repeat=len(names)):
        env = dict(zip(names, values))
        if any(evaluate(p, env) % m for p, m in tests):
            continue
        v = int(evaluate(test, env))
        if (v % goal.modulus != 0 if goal.op == '|' else v % modulus == 0):
            raise InvalidProof(f'模 {modulus} 仍存在无法排除的剩余类 {values}')
        kept += 1
        if len(names) == 1 and modulus <= 16:
            samples.append(f'{values[0]}→{v % modulus}')
    detail = (f'整数多项式的余数只取决于变量的余数。对 {", ".join(names) or "常数"} 取模 {modulus}，'
              f'枚举全部 {total} 种剩余类。')
    if tests:
        detail += f'用等式、整除前提的必要同余条件筛选，保留 {kept} 种。'
    if samples:
        detail += '变量余数与目标多项式余数的对应为 ' + '，'.join(samples) + '。'
    if not kept:
        detail += '已知条件在该模数下矛盾，不存在满足条件的整数取值。'
    elif goal.op == '|':
        detail += f'所有保留情形下，目标多项式的余数都是 {goal.modulus} 的倍数。'
    else:
        detail += '两边作差并清除分母，所有保留情形的余数都非零，两边不可能相等。'
    return goal, detail


def derive(problem, lines, step, rules):
    """从已核验的前提重建一条事实。编号从 1 开始，且只能向前引用。"""
    op, refs = step['op'], step['refs']
    require(op in METHODS and op in rules, f'规则 {op} 未启用')
    require(isinstance(refs, list) and len(refs) <= max(2, len(lines))
            and all(type(i) is int and 1 <= i <= len(lines) for i in refs), '引用了无效的前提')
    sources = [lines[i-1].fact for i in refs]
    goal = problem.goal.fact
    depth = 1 + max((lines[i-1].depth for i in refs), default=0)
    if op == 'REUSE':
        fact, detail = library.derive(problem, step, sources, rules, replay)
    elif op == 'FACTORIZE':
        from . import factorproof
        require({'PRODUCT', 'SQUARE'} <= rules, '分解证据需要乘积与平方规则')
        fact, detail = factorproof.derive(problem, step, sources)
    elif op == 'SCALE_DOWN':
        from . import scaling
        require({'RESIDUE', 'DESCENT'} <= rules and not refs, '缩小解需要同余与递降规则')
        fact, detail = scaling.derive(problem, step)
    elif op in geometry.RULES:
        fact, detail = geometry.derive(problem, step, [lines[i-1] for i in refs])
    elif op == 'COEFF':
        require(goal.op == '>=' and goal.p and all(v > 0 for v in goal.p.values()),
                '系数论证需要系数全为正的非负目标')
        covered = set()
        for f in sources:
            if f.op in ('>=', '>') and len(f.p) == 1:
                covered.update(c for c, v in f.p.items() if v == 1)
        require(set(''.join(goal.p)) <= covered, '每个变量都需要非负依据')
        fact = goal
        detail = f'各项系数均为正且每个变量均非负，故 ${fact}$ 成立。'
    elif op == 'OVERLAY':
        require(goal.op == '>=' and goal.p, '电路覆盖需要非负目标')
        covered = set()
        for f in sources:
            if f.op in ('>=', '>') and len(f.p) == 1:
                covered.update(c for c, v in f.p.items() if v == 1)
        require(set(''.join(goal.p)) <= covered, '每个变量都需要非负依据')
        k = step.get('polya', 0)
        require(type(k) is int and 0 <= k <= 3, 'Pólya 乘子次数无效')
        variables = sorted(set(''.join(goal.p)) - {''})
        linear = {c: Fraction(1) for c in variables} or ONE
        target = mul_unchecked(power(linear, k), goal.p) if k else goal.p
        circuits = step.get('circuits')
        require(isinstance(circuits, list) and len(circuits) <= 4096, '电路列表无效')
        total = {}
        for circ in circuits:
            require(isinstance(circ, dict) and set(circ) == {'a', 'b', 'm', 'amount'},
                    '电路字段无效')
            monos = []
            for key in ('a', 'b', 'm'):
                s = circ[key]
                require(isinstance(s, str) and s == ''.join(sorted(s)) and len(s) <= 100
                        and set(s) <= set(problem.names) | set(problem.sums), '电路单项式无效')
                monos.append(mono(s))
            amount = _number(circ['amount'])
            require(amount > 0, '电路量须为正')
            base = add(monos[0], monos[1], -1)
            total = add(total, mul(mul(base, base), monos[2]), amount)
        require(all(v >= 0 for v in add(target, total, -1).values()),
                '电路覆盖后仍有负系数')
        fact = goal
        detail = (f'乘以 ({show(linear)})^{k} 后用 {len(circuits)} 个 AM-GM 中点电路 '
                  f'覆盖全部负系数，故 ${fact}$ 成立。')
    elif op == 'IDENTITY':
        if sources:
            require(len(sources) == 1 and implies(sources[0], goal), '给定关系不能推出目标')
            detail = f'将前提 ${sources[0]}$ 移项整理即可得到原结论。'
        else:
            require(not set(goal.p) - {''} and goal.holds({}), '化简后不是恒真常量')
            detail = f'展开两边，合并同类项，原式化为 ${goal}$，成立。'
        fact = goal
    elif op == 'SQUARE' and step.get('mode') == 'compare':
        fact, detail = _compare_squares(problem.goal, sources)
    elif op == 'SQUARE':
        base = unpack(step['base'])
        require(set(''.join(base)) <= set(problem.names) | set(problem.sums), '平方项出现额外变量')
        if sources:
            require(len(sources) == 1 and sources[0].op in ('!=', '>')
                    and sources[0].p == base, '严格正平方缺少非零依据')
        sign = '>' if sources else '>='
        fact = Fact(mul(base, base), sign)
        detail = ('底数非零，所以平方严格为正' if sources else '实数的平方非负')
        detail += f'，故 ${show(fact.p)} = ({show(base)})^2 {sign} 0$。'
        if step.get('discrete'):
            bound = square_bound(base)
            require(problem.domain != 'real' and 'RESIDUE' in rules and bound and not sources,
                    '用同余加强平方下界需要整数变量和非零剩余类')
            d, m, r, distance = bound
            low = Fraction(distance, d) ** 2
            fact = Fact(add(fact.p, ONE, -low), '>=')
            detail = (f'${d}*({show(base)})$ 是整数，除以 {m} 的余数为 {r}，'
                      f'故其绝对值至少为 {distance}。平方再整理，得到 ${fact}$。')
    elif op == 'PRODUCT':
        if step.get('mode') == 'divide':
            # 最小独立钩子（仅乘积序）：节点须由 qorder 在全部已知条件构成的
            # gamma 下独立重放通过；除数符号/严格性由该核验器按证据判定，
            # 本步只接受它已证的目标原子，不读搜索器的任何结论。
            require(set(step) == {'op', 'mode', 'refs', 'node'}, '乘积序步骤字段不合法')
            require('COMBINE' in rules, '乘积序证据由前提组合给出，需要组合规则')
            require(not problem.sums and not isinstance(problem, geometry.Triangle),
                    '乘积序除法不适用于求和或几何命题')
            require(refs == list(range(1, len(problem.given) + 1)),
                    '乘积序除法须按序引用全部已知条件')
            require(goal.op in ('>', '>=') and goal.modulus == 0 and goal.p,
                    '乘积序除法只证明单个严格或非严格原子目标')
            try:
                from .qformula import atom as _qatom
                from .qorder import verify as _qorder_verify
                gamma_q = tuple(_qatom(s.fact.p, s.fact.op, s.fact.modulus)
                                for s in problem.given)
                _qorder_verify(step['node'], gamma_q, problem.domain,
                               _qatom(goal.p, goal.op, goal.modulus))
            except InvalidProof:
                raise
            except Exception as error:
                raise InvalidProof(f'乘积序证据无法核验：{error}') from error
            fact = goal
            detail = (f'由等式前提的乘积恒等式与严格为正的除数作商，'
                      f'得到 ${show(fact.p)} {fact.op} 0$。')
        elif len(sources) == 1:
            a = sources[0]
            require(a.op == '=', '未知符号的因子只能乘等式')
            factor = unpack(step['factor'])
            require(set(''.join(factor)) <= set(problem.names) | set(problem.sums), '因子出现额外变量')
            fact = Fact(mul(a.p, factor), '=')
            detail = f'由 ${a}$，两边同乘 ${show(factor)}$，得到 ${fact}$。'
        else:
            require(len(sources) == 2 and all(f.op in ('>=', '>') for f in sources),
                    '两个因子都须已知非负')
            a, b = sources
            sign = '>' if a.op == b.op == '>' else '>='
            fact = Fact(mul(a.p, b.p), sign)
            detail = f'由 ${a}$ 和 ${b}$，相乘得 $({show(a.p)})*({show(b.p)}) {sign} 0$。'
    elif op == 'COMBINE' and step.get('mode') == 'integer':
        require(problem.domain != 'real' and len(sources) == 1 and sources[0].op == '>'
                and not set(''.join(sources[0].p)) & set(SUM_NAMES), '整数下界需要整值的正数')
        p = _integer_coefficients(sources[0].p)
        fact = Fact(add(p, ONE, -1), '>=')
        detail = f'由 ${sources[0]}$，清除分母得到正整数 ${show(p)}$，因此 ${show(p)} >= 1$。'
    elif op == 'COMBINE':
        fact, detail = _combine(sources, step)
    elif op == 'INDUCTION':
        require(not refs, '归纳基点应独立验证')
        fact, detail = _induct(problem, step)
    elif op == 'RESIDUE':
        fact, detail = _residues(problem, sources, step['modulus'])
    elif op == 'NTRES' and step.get('mode') == 'qshift':
        fact, detail = _qshift_derive(problem, refs, step)
    elif op == 'NTRES':
        fact, detail = _nt_clash_derive(problem, sources, step)
    else:
        raise InvalidProof('不能作为单步推理的规则')
    return Line(fact, detail, depth, step)


def _qshift_derive(problem, refs, step):
    """NTRES/qshift 步：全部已知条件构成 gamma，目标须为 != 原子。

    独立重放只从原命题的已知条件重建 gamma与作用域，再调用
    qshift.verify 核验 residue_obstruction 节点，不运行搜索。
    数学依据与适用条件见 qshift_bridge 模块文档；NTRES 未启用时
    derive 入口的规则检查已拒绝本步，禁用规则不能绕过。
    """
    require(set(step) == {'op', 'mode', 'refs', 'node'}, '二次型障碍步骤字段不合法')
    require(refs == list(range(1, len(problem.given) + 1)),
            '二次型障碍须按序引用全部已知条件')
    require(not problem.sums and not isinstance(problem, geometry.Triangle),
            '二次型障碍不适用于求和或几何命题')
    goal = problem.goal.fact
    require(problem.domain in ('integer', 'natural', 'positive')
            and goal.op == '!=' and goal.modulus == 0,
            '二次型障碍只证明整数类域的 != 目标')
    try:
        from . import qshift_bridge as bridge
        from .qformula import atom as _qatom
        gamma = bridge.gamma_from_statement_facts([s.fact for s in problem.given])
        require(gamma is not None, '已知条件无法重建二次型障碍作用域')
        bridge.verify(step['node'], gamma, problem.domain,
                      _qatom(goal.p, goal.op, goal.modulus))
    except InvalidProof:
        raise
    except Exception as error:
        raise InvalidProof(f'二次型障碍证据无法核验：{error}') from error
    return goal, (f'在整数赋值下，假设 ${show(goal.p)} = 0$ 与已知条件由'
                  f'二次型非剩余障碍（模 4 或模 8 素因子）矛盾，故 ${goal}$ 成立。')


def _nt_clash_derive(problem, sources, step):
    """NTRES 步：所引前提在指定模数下无相容剩余类则矛盾，任意目标成立。

    独立重放：按 step['modulus'] 从所引事实重算合法剩余类并核验
    residue_clash 节点（qcheck），不信搜索端报告。只在整数类域。
    """
    require(problem.domain != 'real', 'NT 同余矛盾需要整数类域')
    require(sources and all(f.op in ('=', '|') for f in sources),
            'NT 矛盾前提需要等式或整除事实')
    require(not set(''.join(k for f in sources for k in f.p)) & set(SUM_NAMES),
            'NT 矛盾暂不支持求和项')
    from . import branches
    modulus = step.get('modulus')
    require(type(modulus) is int and 2 <= modulus <= branches.ntresidue.MAX_ENUM_MODULUS,
            'NT 矛盾模数无效')
    gamma = branches.gamma_from_facts(sources)
    require(branches.clash_node_at(gamma, problem.domain, modulus) is not None,
            f'模 {modulus} 下前提存在相容剩余类，不能推出矛盾')
    goal = problem.goal.fact
    return goal, (f'整数多项式余数只取决于变量余数。模 {modulus} 全枚举下，'
                  f'所引前提无相容剩余类，矛盾，故 ${goal}$ 成立。')


def nt_clash(problem):
    """搜索端探测：等式/整除前提在有界枚举下矛盾时返回模数，否则 None。

    只决定 prover 是否生成 NTRES 步；步本身由回放独立重验。
    """
    if problem.domain == 'real' or problem.sums:
        return None
    refs = modular_facts(problem)
    if not refs:
        return None
    from . import branches
    gamma = branches.gamma_from_facts([problem.given[i - 1].fact for i in refs])
    clash, _promotions = branches.local_analysis(gamma, problem.domain)
    return clash['enum_modulus'] if clash else None


def nt_guidance(problem):
    """已核验的 NT 同余推广（Atom 序列），只作 RESIDUE 搜索引导。

    数学依据同 branches 模块：合法剩余类上余数唯一则整除成立。
    本函数不产生证明步骤；prover 只据此优先生成既有 RESIDUE 步，
    最终仍由 _residues 在回放时独立全枚举。域为实数、目标非整除/
    不等、或无等式/整除前提时直接返回，避免放慢常用路径。
    """
    goal = problem.goal.fact
    if problem.domain == 'real' or problem.sums or goal.op not in ('|', '!='):
        return []
    given_facts = [s.fact for s in problem.given]
    if not any(f.op in ('=', '|') for f in given_facts):
        return []
    from . import branches
    gamma = branches.gamma_from_facts([line.fact for line in premises(problem)])

    def _matches(atom):
        # 只核验与目标相关的推广（省去无关推广的独立重枚举）。
        rest = {k: v for k, v in atom.p.items() if k}
        rest_goal = {k: v for k, v in goal.p.items() if k}
        if rest != rest_goal:
            return False
        shift = atom.p.get('', Fraction(0)) - goal.p.get('', Fraction(0))
        if shift.denominator != 1:
            return False
        if goal.op == '|':
            return atom.modulus % goal.modulus == 0 and int(shift) % goal.modulus == 0
        return int(shift) % atom.modulus != 0

    _clash, promotions = branches.analyze_gamma(
        gamma, problem.domain, accept=_matches, max_assignments=8192)
    return [goal_atom for goal_atom, _node in promotions]


def descent_source(problem):
    """识别旧内核可处理的多项式，不依赖原式的书写次序或某组指数。"""
    f = problem.goal.fact
    if problem.domain == 'real' or f.op != '!=' or len(f.p) != 3:
        return None
    names = {k[0] for k in f.p if len(k) >= 2 and len(set(k)) == 1 and k[0] in ascii_letters}
    if len(names) != 3:
        return None
    known = [line.fact for line in premises(problem)]
    if not all(Fact(mono(x), '>') in known or Fact(add(mono(x), ONE, -1), '>=') in known for x in names):
        return None
    for sign in (1, -1):
        left = [k for k, c in f.p.items() if c == sign]
        right = [k for k, c in f.p.items() if c == -sign]
        if len(left) == 2 and len(right) == 1:
            return '+'.join(show(mono(k)) for k in sorted(left)) + '=' + show(mono(right[0]))
    return None


def environment(problem, values):
    env = values.copy()
    for symbol, series in problem.sums.items():
        limit = int(values[series.upper])
        require(0 <= limit <= 100, '反例的求和上限超出核验范围')
        env[symbol] = sum((evaluate(series.body, {**values, series.index: i})
                           for i in range(series.lower, limit + 1)), Fraction(0))
    return env


def _check_witness(problem, witness):
    require(isinstance(witness, dict) and set(witness) == set(problem.names), '反例的变量不完整')
    env = {x: _number(raw) for x, raw in witness.items()}
    for value in env.values():
        require(problem.domain == 'real' or value.denominator == 1, '反例不在整数域内')
        require(problem.domain != 'natural' or value >= 0, '反例含负数')
        require(problem.domain != 'positive' or value > 0, '反例须全部为正')
    env = environment(problem, env)
    require(problem.defined(env), '反例不在原式定义域内')
    require(all(s.fact.holds(env) for s in problem.given), '反例不满足全部已知条件')
    require(not problem.goal.fact.holds(env), '该取值没有推翻结论')


def _replay_steps(problem, steps, rules):
    require(isinstance(steps, list) and 0 < len(steps) <= 1024, '证明步骤数量不合法')
    lines = premises(problem)
    for step in steps:
        lines.append(derive(problem, lines, step, rules))
    require(implies(lines[-1].fact, problem.goal.fact), '最后一步未推出待证结论')
    return max(line.depth for line in lines), lines


def replay(problem, certificate, rules=ALL_RULES):
    """返回核验所得的深度和推导记录。反例与递降证明有各自的核验入口。"""
    try:
        header = problem.header()
        require(isinstance(certificate, dict) and certificate['schema'] == header['schema']
                and certificate['domain'] == problem.domain and problem.goal.matches(certificate['goal'])
                and isinstance(certificate['given'], list) and len(certificate['given']) == len(header['given'])
                and all(same_source(s, text) for s, text in zip(header['given'], certificate['given'])),
                '证明与指定的变量范围、已知条件或待证结论不一致')
        method = certificate['method']
        require(method in METHODS and method in rules, f'规则 {method} 未启用')
        key = {'WITNESS': 'counterexample', 'DESCENT': 'descent'}.get(method, 'steps')
        if method in cases.RULES:
            key = 'cases'
        require(set(certificate) == set(header) | {'method', key}, '证明字段不符')
        if key == 'cases':
            return cases.replay_cases(problem, certificate, rules, _replay_steps)
        if method == 'WITNESS':
            require(not isinstance(problem, geometry.Triangle), '边长的任意取值不能充当几何反例')
            _check_witness(problem, certificate[key])
            return 1, []
        if method == 'DESCENT':
            source = descent_source(problem)
            require(source is not None, '缺少正整数幂和方程的递降前提')
            return check.verify(source, certificate[key], rules=rules & RULES), []
        steps = certificate[key]
        result = _replay_steps(problem, steps, rules)
        require(method == steps[-1]['op'], '最终规则与证明不一致')
        return result
    except InvalidProof:
        raise
    except (ValueError, ArithmeticError, TypeError, KeyError, AttributeError, IndexError) as error:
        raise InvalidProof(f'证据无法核验，{error}') from error


def verify(goal, certificate, *, given='', domain='real', rules=ALL_RULES):
    return replay(geometry.parse_math(goal, given, domain), certificate, rules)[0]
