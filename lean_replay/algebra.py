"""重放普通代数证书。由原题生成类型，证书只提供分解、乘数或递降参数。"""
from fractions import Fraction
from math import lcm
from string import ascii_letters

from .emit import Rejected, Unsupported, _check_name, _raw_poly
from .formula import Comparison, Formula
from .tactics import IMPORTS, close, indent, residue_cases


def scaling(form, relation, variables, proof):
    """齐次等式的解能同时除以 p，便得到第一坐标更小的正整数解。"""
    if (form.domain != 'positive' or not isinstance(relation, Comparison)
            or relation.op != '!=' or not variables):
        raise Unsupported('缩放递降需要正整数非等式')
    p, modulus = proof['prime'], proof['modulus']
    if type(p) is not int or type(modulus) is not int or p < 2 or modulus < 2:
        raise Rejected('缩放参数非法')
    xs = ['x_' + v for v in variables]
    args = ' '.join(xs)
    eq = f'{relation.left} = {relation.right}'
    factors = ' ∧ '.join(f'{p} ∣ {x}' for x in xs)
    first = xs[0]
    steps = [f'have divide : ∀ ({args} : ℤ), {eq} → {factors} := by',
             f'  intro {args} heq', *indent(residue_cases(variables, modulus)),
             f'intro {first}', f'generalize eqm : {first}.toNat = m',
             f'induction m using Nat.strongRecOn generalizing {first} with', '| ind m ih =>']
    intro = ' '.join([f'pos_{variables[0]}', *[f'x_{v} pos_{v}' for v in variables[1:]]])
    destruct = ', '.join(f'⟨k_{v}, e_{v}⟩' for v in variables)
    if len(xs) > 1:
        destruct = '⟨' + destruct + '⟩'
    vk = 'k_' + variables[0]
    smaller = ' '.join([f'k_{v} (by omega)' for v in variables[1:]])
    steps += [f'  intro {intro} heq', f'  obtain {destruct} := divide {args} heq',
              f'  apply ih {vk}.toNat (by omega) {vk} rfl (by omega) {smaller}',
              '  rw [' + ', '.join('e_' + v for v in variables) + '] at heq',
              '  linarith only [heq]']
    return steps


def mean_bound(form, group, index):
    """权重通分并用目标单项式补到二次幂。只用两项配方、乘法与乘方保序。"""
    weights = [Fraction(x) for x in group['weights']]
    m = lcm(*(w.denominator for w in weights))
    n = 1 << (m-1).bit_length()
    if n > 64:
        raise Unsupported('AM-GM 权重通分超出当前重放预算')
    target = form.poly({group['target']: Fraction(1)})
    terms = [form.poly({mono: Fraction(1)}) for mono,w in zip(group['monos'], weights)
             for _ in range(int(m*w))]
    if len(terms) != m:
        raise Rejected('AM-GM 权重不完整')
    total = '(' + ' + '.join(terms) + ')'
    proof = [f'have sumNonneg : 0 ≤ {total} := by positivity',
             'by_contra bad', 'have smaller := lt_of_not_ge bad',
             f'have hTarget : 0 ≤ {target} := by linarith']
    terms += [target] * (n-m)
    # 每次合并两个等长段。各段保存 (和, 长度^长度 * 积, 上界证明)。
    level = [(v, v, f'(le_refl {v})') for v in terms]
    width = 1
    while len(level) > 1:
        merged = []
        for j in range(0, len(level), 2):
            a, x, left = level[j]
            b, y, right = level[j+1]
            key = f'b{width}_{j}'
            product = f'(4^{width} * ({x} * {y}))'
            proof += [f'have {key} : {product} ≤ ({a}+{b})^{2*width} := by',
                      f'  have prod := mul_le_mul {left} {right} (by positivity) (by positivity)',
                      f'  have pair : 4*{a}*{b} ≤ ({a}+{b})^2 := by nlinarith [sq_nonneg ({a}-{b})]',
                      f'  have raised := pow_le_pow_left₀ (by positivity) pair {width}',
                      '  linarith only [prod, raised]']
            merged.append((f'({a}+{b})', product, key))
        level = merged
        width *= 2
    padded, _, bound = level[0]
    proof += [f'have lt : {padded} < {n} * {target} := by linarith',
              f'have strict := pow_lt_pow_left₀ lt (by positivity) (show {n} ≠ 0 by decide)',
              f'linarith only [strict, {bound}]']
    return [f'have mean{index} : {total} ≥ {m} * {target} := by', *indent(proof)]


def algebra_steps(form, proof, eqs, depth=0):
    rule = proof['rule']
    if rule == 'lemma':
        name = f'aux{depth}'
        op = {'=': '=', '>=': '≥'}[proof['lemma_op']]
        expr = form.poly(_raw_poly(proof['lemma_poly'], ascii_letters, '引理'))
        steps = [f'have {name} : {expr} {op} 0 := by',
                 *indent(algebra_steps(form, proof['lemma_proof'], eqs, depth+1))]
        return steps + algebra_steps(form, proof['child'], eqs + [name] if op == '=' else eqs, depth+1)
    if rule == 'eq_multiply':
        factor = form.poly(_raw_poly(proof['factor'], ascii_letters, '等式乘数'))
        h = eqs[proof['given_index']]
        return [f'have mult := congrArg (fun z => {factor} * z) {h}', 'linarith only [mult]']
    if rule == 'product':
        steps = []
        for key, child in [('factor', 'factor_cert'), ('quotient', 'child')]:
            term = form.poly(_raw_poly(proof[key], ascii_letters, '因式'))
            steps += [f'have {key}{depth} : 0 ≤ {term} := by',
                      *indent(algebra_steps(form, proof[child], eqs, depth+1))]
        return [*steps, f'linarith [mul_nonneg factor{depth} quotient{depth}]']
    if rule == 'wamgm':
        steps = []
        for i, group in enumerate(proof['groups']):
            steps += mean_bound(form, group, i)
        rem = form.poly(_raw_poly(proof['remainder_poly'], ascii_letters, '余项'))
        return [*steps, f'have rem : 0 ≤ {rem} := by positivity', close()]
    if rule == 'circuit':
        hints = []
        for c in proof['circuits']:
            def factor(key):
                return form.poly(_raw_poly({c[key]: '1'}, ascii_letters, '电路单项式'))
            a, b, m = (factor(key) for key in ('a', 'b', 'm'))
            hints.append(f'mul_nonneg (sq_nonneg ({a} - {b})) (show 0 ≤ {m} by positivity)')
        return [close(hints)]
    if rule == 'sos':
        hints = [f"sq_nonneg {form.poly(_raw_poly(s['poly'], ascii_letters, '平方项'))}"
                 for s in proof['squares']]
        return [close(hints)]
    if rule in ('identity', 'coeff', 'lemma_combo', 'given_combination',
                'nt_kernel_ge', 'nt_kernel', 'eliminate'):
        return [close()]
    raise Unsupported(f'尚无 {rule} 的代数重放')


def emit_algebra(goal, certificate, name, *, domain, given):
    from descent.proofcheck import verify
    _check_name(name)
    proof = certificate['proof']
    from descent.gdcheck import CONSTRUCTIVE_RULES
    verify(goal, certificate, given, domain, descent_rules=CONSTRUCTIVE_RULES)
    prelude = IMPORTS
    form = Formula(domain)
    raw, free = form.parse(goal)
    if not isinstance(raw, Comparison):
        raise Unsupported('普通代数结论应为单个比较式')
    conditions, eqs = [], []
    for i, text in enumerate(given):
        f, vs = form.parse(text)
        if not isinstance(f, Comparison):
            raise Unsupported('普通代数条件应为单个比较式')
        free.update(vs)
        conditions.append(form.render(f))
        if f.op in ('=', '=='):
            eqs.append(f'h{i}')
    variables = sorted(free)
    target = ' → '.join([*conditions, form.render(raw)])
    for v in reversed(variables):
        target = form.bind(v, target)
    if proof['rule'] == 'scaling_descent' and not conditions:
        steps = scaling(form, raw, variables, proof)
    elif proof['rule'] == 'counterexample':
        values = proof['values']
        if set(values) != free:
            raise Rejected('反例变量不完整')
        target = f'¬ ({target})'
        args = []
        for v in variables:
            args.append(form.poly({'': Fraction(values[v])}))
            if form.order:
                args.append('(by norm_num)')
        args.extend(['(by norm_num)'] * len(conditions))
        steps = ['intro original', 'have bad := ' + ' '.join(['original', *args]), 'norm_num at bad']
    else:
        steps = ['intro x_' + v + (f' domain_{v}' if form.order else '') for v in variables]
        steps.extend(f'intro h{i}' for i in range(len(conditions)))
        if proof['rule'] == 'descent':
            from .constructive import replay as descend, LEMMAS
            prelude += LEMMAS
            steps += ['intro equality', *descend(proof['cert'], 'equality')]
        elif proof['rule'] in ('case_split','order_cases','sos','coeff','circuit','shift'):
            from descent.statement import parse_problem
            from .nonnegative import replay
            problem = parse_problem(goal, given, domain)
            if problem.goal.fact.op != '>=':
                raise Unsupported('分类证书只支持非负目标')
            steps += replay(form, proof, problem.goal.fact.p)
        else:
            steps += algebra_steps(form, proof, eqs)
    if proof['rule'] == 'order_cases':
        # 每一支都展开相同次数的多项式，按分支数分配 elaborator 预算。
        prelude += f"\nset_option maxHeartbeats {200000 * len(proof['branches'])} in"
    return '\n'.join([prelude, f'theorem {name} : {target} := by', *indent(steps),
                      f'#check {name}', f'#print axioms {name}', ''])
