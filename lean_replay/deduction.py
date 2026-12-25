"""自然演绎树的 Lean 重放。每个 cut、分支和见证生成独立证明义务。"""
from fractions import Fraction
from pathlib import Path

from descent import qcheck, qformula as q
from .emit import Unsupported, _check_name, _rat
from .formula import Formula
from .tactics import IMPORTS, branch, close, indent, nonnegative, residue_cases


def finite_steps(node, form):
    """有限计数碰撞：同一映射 F 在 [0,U] 上模 K 的像落在 K 个剩余类。

    Lean 先以 FiniteCount 引理得到同一对不同原像 (fc_a, fc_b)（双上界、
    不同性与同余均绑这同一对），再逐叶核对原题 body；大小义务 K>0、
    K<=U 由上下文前提经 omega 在 Lean 内重证。
    """
    a, b = node['vars']
    steps = []
    for v in node['universals']:
        steps.append(f'intro x_{v}' + (f' domain_{v}' if form.order else ''))
    for i in range(node['imp_count']):
        steps.append(f'intro fc_h{i}')
    U = form.term(node['high'])
    K = form.term(node['modulus'])
    F = form.term(node['mapping'])
    D = form.term(node['dividend'])

    def at(term, src, repl):
        return term.replace(f'x_{src}', repl)

    Fa = at(F, a, '(fc_a : ℤ)')
    Fb = at(F, a, '(fc_b : ℤ)')
    Fw = at(F, a, '(w : ℤ)')
    Da = at(at(D, a, '(fc_a : ℤ)'), b, '(fc_b : ℤ)')
    steps += [
        f'have fcKpos : (0 : ℤ) < {K} := by first | omega | positivity | nlinarith',
        f'have fcKcast : (({K}).toNat : ℤ) = {K} := '
        f'Int.toNat_of_nonneg (le_of_lt fcKpos)',
        f'have fcUcast : (({U}).toNat : ℤ) = {U} := by '
        f'first | omega | exact Int.toNat_of_nonneg (by positivity)',
        f'have fcKle : {K} ≤ {U} := by first | omega | linarith',
        f'obtain ⟨fc_a, fc_b, fc_ha, fc_hb, fc_ne, fc_dvd⟩ := '
        f'finiteCount_interval_collision ({U}).toNat ({K}).toNat '
        f'(fun w : ℕ => {Fw}) (by omega) (by omega)',
        f'have fc_a_le : (fc_a : ℤ) ≤ {U} := by omega',
        f'have fc_b_le : (fc_b : ℤ) ≤ {U} := by omega',
        f'have fc_collF : {K} ∣ ({Fb} - {Fa}) := by',
        '  rw [← fcKcast]',
        '  simpa using fc_dvd',
        f'have fc_collD : {K} ∣ {Da} := by',
        f'  have fc_eq : {Da} = ({Fb} - {Fa}) := by ring',
        '  rw [fc_eq]',
        '  exact fc_collF',
        f'refine ⟨(fc_a : ℤ), by omega, (fc_b : ℤ), by omega, {_shape_term(node["body_shape"])}⟩',
        'all_goals first | omega | exact_mod_cast fc_ne '
        '| (convert fc_collD using 1 <;> ring)',
    ]
    return steps


def _shape_term(shape):
    """按原题 And 树（左结合）递归拼装匿名构造项，叶为证明空位。"""
    if type(shape) is int:
        return '?_'
    return f'⟨{_shape_term(shape[0])}, {_shape_term(shape[1])}⟩'


class Deduction:
    def __init__(self, domain):
        self.form = Formula(domain)
        self.descent = False
        self.square_divisor = False
        self.finite_count = False

    def intro(self, var):
        return f'intro x_{var}' + (f' domain_{var}' if self.form.order else '')

    def euclid(self, node, count, variables):
        u, v = (self.form.term(node[k]) for k in ('u', 'v'))
        s, t, a, b = (node['fresh'][k] for k in ('s', 't', 'h', 'k'))
        d = node['g'].get('fresh')
        gcd = f'(Int.gcd {u} {v} : ℤ)'
        steps = []
        if d:
            g = f'x_{d}'
            steps.append(f'let {g} := {gcd}')
            variables = (*variables, d)
        else:
            g = self.form.term(node['g']['poly'])
        steps += [f'have h{count} : {gcd} = {g} := by first | rfl | (ring_nf at *; assumption)',
                  f'obtain ⟨x_{s}, x_{t}, bezout⟩ := euclidRows {u} {v}',
                  f'have h{count+1} : {g} = {u} * x_{s} + {v} * x_{t} := h{count}.symm.trans bezout',
                  f'obtain ⟨x_{a}, h{count+2}⟩ := gcdLeft h{count}',
                  f'obtain ⟨x_{b}, h{count+3}⟩ := gcdRight h{count}']
        return steps + self.derive(node['then'], count+4, (*variables, s, t, a, b))

    def square_obstruction(self, node, count):
        """偏移或乘积恒等式给出整除，Lean 从原式重证模类、正性和互素性。"""
        self.square_divisor = True
        a, b, u, v = (self.form.term(node[key]) for key in
                      ('factor_a', 'factor_b', 'square_u', 'square_v'))
        steps = [f'intro h{count}'] if node['assumed_goal'] else []
        source = f"h{node['source']}"
        squares = [f"sq_nonneg {self.form.square_base(t['poly'])}"
                   for t in node['positive'].get('terms', [])]
        mod = node['mod4']
        # 直接整除前提常已确定因子的模类，避免展开无关变量的笛卡尔积。
        residues = ['first', '| (ring_nf; omega)', '| (',
                    *indent(residue_cases(mod.get('vars', []), int(mod.get('modulus', 4)))), '  )']
        cop = node['coprime']
        if cop['method'] == 'ref':
            ref = f"h{cop['ref']}"
            coprime = [f'ring_nf at {ref} ⊢', f'first | exact {ref} | rw [Int.gcd_comm]; exact {ref}']
        else:
            coprime = ['norm_num [Int.gcd_def]']
        return [*steps, f'apply squareDivisor {a} {u} {v}',
                *branch([close(squares)]), *branch(residues), *branch(coprime),
                f'· exact ⟨{b}, by linarith only [{source}]⟩']

    def derive(self, node, count, variables):
        rule = node['rule']
        hyp = f'h{count}'

        def sub(key='proof', added=0, var=None):
            scope = variables if var is None else (*variables, var)
            return self.derive(node[key], count + added, scope)

        def premise(key):
            child = node[key]
            if child['rule'] == 'assumption':
                return [], f"h{child['index']}"
            proposition = self.form.render(q.formula_from_json(node['formula']))
            return [f'have major : {proposition} := by', *indent(sub(key))], 'major'

        if rule == 'forall_intro':
            v = node['eigen']
            return [self.intro(v), *sub(var=v)]
        if rule == 'exists_intro':
            term = self.form.term(node['witness'])
            if self.form.order:
                domain = sub('domain_proof') if 'domain_proof' in node else [close()]
                return [f'refine ⟨{term}, ?_, ?_⟩', *branch(domain), *branch(sub())]
            return [f'refine ⟨{term}, ?_⟩', *sub()]
        if rule in ('not_intro', 'imp_intro'):
            return [f'intro {hyp}', *sub(added=1)]
        if rule == 'and_intro':
            return ['constructor', *branch(sub('left')), *branch(sub('right'))]
        if rule in ('or_intro_left', 'or_intro_right'):
            return [rule.split('_')[-1], *sub()]
        if rule == 'false_elim':
            return ['exfalso', *sub()]
        if rule == 'cut':
            f = self.form.render(q.formula_from_json(node['formula']))
            return [f'have {hyp} : {f} := by', *indent(sub()), *sub('then', 1)]
        if rule in ('or_elim', 'exists_elim'):
            steps, h = premise('premise')
            if rule == 'or_elim':
                return [*steps, f'have splitOr := {h}', f'rcases splitOr with {hyp} | {hyp}',
                        *branch(sub('left', 1)), *branch(sub('right', 1))]
            v = node['eigen']
            guard = f'domain_{v}, ' if self.form.order else ''
            return [*steps, f'obtain ⟨x_{v}, {guard}{hyp}⟩ := {h}', *sub('body', 1, v)]
        if rule in ('and_elim_left', 'and_elim_right'):
            steps, h = premise('proof')
            side = '1' if rule.endswith('left') else '2'
            branches = ['exact part', '(ring_nf at part ⊢; exact part)',
                        'elementary_arith']
            # 仅在合取目标下逐层拆分 part 并复原各叶；叶只用 exact、
            # ring_nf 或 nlinarith only [对应 part 叶]，不调用整题算术宏。
            f = q.formula_from_json(node['formula'])
            goal = f.left if rule.endswith('left') else f.right
            if isinstance(goal, q.And):
                def leaf(path):
                    return (f'(by first | exact {path} '
                            f'| (have hp := {path}; ring_nf at hp ⊢; exact hp) '
                            f'| nlinarith only [{path}])')

                def build(poly, path):
                    if isinstance(poly, q.And):
                        return (f'⟨{build(poly.left, path + ".1")}, '
                                f'{build(poly.right, path + ".2")}⟩')
                    return leaf(path)

                branches.append(f'exact {build(goal, "part")}')
            return [*steps, f'have part := {h}.{side}',
                    'first | ' + ' | '.join(branches)]
        if rule in ('imp_elim', 'not_elim'):
            steps, h = premise('major' if rule == 'imp_elim' else 'proof')
            return [*steps, f'apply {h}', *sub('minor' if rule == 'imp_elim' else 'arg')]
        if rule == 'forall_elim':
            steps, h = premise('proof')
            term = self.form.term(node['term'])
            guard = ''
            if self.form.order:
                proof = sub('domain_proof') if 'domain_proof' in node else [close()]
                steps += [f'have inDomain : 0 {self.form.order} {term} := by', *indent(proof)]
                guard = ' inDomain'
            return [*steps, f'have inst := {h} {term}{guard}', close()]
        if rule == 'assumption':
            return [f"first | exact h{node['index']} | (ring_nf at *; assumption) | elementary_arith"]
        if rule == 'order_cover':
            return ['by_contra neg', 'simp only [not_or, not_le, not_lt, not_not] at neg',
                    'rcases neg with ⟨a, b⟩', 'try rcases a with ⟨a, c⟩',
                    'try rcases b with ⟨b, d⟩',
                    'first | linarith | omega | (apply a; linarith) | (apply b; linarith)'
                    ' | (apply c; linarith) | (apply d; linarith)']
        if rule == 'kernel_descent':
            from .constructive import kernel_steps
            self.descent = True
            return kernel_steps(node, count, self.form.order)
        if rule == 'well_order':
            from .induction import well_order
            return well_order(node, self.form, count)
        if rule == 'euclid_facts':
            return self.euclid(node, count, variables)
        if rule == 'gcd_divides':
            lemma = ('gcdLeft', 'gcdRight')[node['index']]
            return [f"have div := {lemma} h{node['ref']}", 'ring_nf at *', 'assumption']
        if rule == 'prime_bound':
            return [f"have bound := h{node['ref']}.1", close()]
        if rule == 'prime_split':
            a, b = map(self.form.term, node['factors'])
            return [f"rcases h{node['ref']}.2 {a} {b} (by elementary_arith) (by elementary_arith)"
                    " (by elementary_arith) with left | right",
                    '· left; elementary_arith', '· right; elementary_arith']
        if rule == 'divides_intro':
            return [f"refine ⟨{self.form.term(node['quotient'])}, ?_⟩", *sub('equation')]
        if rule == 'divides_elim':
            steps = [f"obtain ⟨k, hk⟩ := h{node['ref']}"]
            if not self.form.order:
                return [*steps, 'refine ⟨k, ?_⟩', close()]
            return [*steps, 'by_cases hk0 : k ≥ 0',
                    '· refine ⟨k+1, by omega, 1, by omega, ?_⟩', '  ' + close(),
                    '· refine ⟨1, by omega, 1-k, by omega, ?_⟩', '  ' + close()]
        if rule == 'eq_combination':
            hints = [f"congrArg (fun z => {self.form.term(t['multiplier'])} * z) h{t['ref']}"
                     for t in node['terms']]
            return [close(hints)]
        if rule in ('residue_fact', 'residue_clash'):
            return residue_cases(node['vars'], node['enum_modulus'])
        if rule == 'atom':
            squares = node['evidence'].get('squares', [])
            hints = [f"sq_nonneg {self.form.square_base(t['poly'])}" for t in squares]
            if count:
                alternatives = ' | '.join(f'(exfalso; apply h{i}; linarith)' for i in range(count))
                return ['first | (' + close(hints) + ') | ' + alternatives]
            return [close(hints)]
        if rule in ('poly_nonneg_int', 'poly_nonneg_nat'):
            return nonnegative(variables, node['cert']['sides'])
        if rule == 'residue_obstruction' and node['kind'] in ('shift', 'product') and 'mod4' in node:
            return self.square_obstruction(node, count)
        if rule == 'residue_obstruction' and node.get('assumed_goal'):
            if node['kind'] == 'shift':
                raise Unsupported('模 8 偏移因式的非剩余论证尚未接入 Lean')
            modulus = 8 if 'mod8' in node else 4
            return ['intro equality', *residue_cases(variables, modulus)]
        if rule == 'poly_factor_order':
            from .polyfactor import poly_factor_steps
            return poly_factor_steps(self.form, node, count)
        if rule == 'product_order':
            # X·Y = Z。按证书逐层重建符号，等式组合只引用指定前提。
            from .polyfactor import sign_steps
            refs = [f"h{t['ref']}" for t in node['product_terms']]
            steps = []
            try:
                for key in ('y', 'z'):
                    if key == 'y' and set(node[key]) == {''}:
                        continue  # 常数乘子已由等式和目标中的数值确定。
                    name = f'prod{count}_{key}'
                    steps.extend(sign_steps(self.form, node[key + '_sign'], name))
                    refs.append(name)
            except Unsupported:
                # 整数域有理因子无法逐项转写时，沿用原题的独立重放。
                return [close()]
            return ['first', '| (', *indent(steps),
                    f'  nlinarith only [{", ".join(refs)}])', '| ' + close()]
        if rule in ('incompatible', 'predicate_value'):
            return [close()]
        if rule == 'finite_collision':
            self.finite_count = True
            return finite_steps(node, self.form)
        raise Unsupported(f'尚无 {rule} 的 Lean 重放')

    def refute(self, proof, params, count, implicit, raw):
        env = proof['env']
        args = []

        def assign(var):
            value = Fraction(env.get(var, '1'))
            args.append(_rat(value, self.form.typ))
            if self.form.order:
                args.append('(by norm_num)')

        for v in params:
            assign(v)
        args.extend(['(by norm_num)'] * count)
        for v in implicit:
            assign(v)
        while isinstance(raw, q.ForAll) and raw.var in env:
            assign(raw.var)
            raw = raw.body
        if 'tree' in proof:
            while isinstance(raw, q.Imp):
                args.append('(by norm_num)')
                raw = raw.right
        lines = ['intro original', 'have h0 := ' + ' '.join(['original', *args])]
        if 'tree' in proof:
            tree = proof['tree']
            if tree['rule'] != 'not_intro':
                raise Unsupported('反例树须从否定引入开始')
            return [*lines, *self.derive(tree['proof'], 1, ())]
        while isinstance(raw, q.Exists):
            v = raw.var
            guard = f'domain_{v}, ' if self.form.order else ''
            lines.append(f'obtain ⟨x_{v}, {guard}h0⟩ := h0')
            raw = raw.body
        return [*lines, 'norm_num at h0', 'all_goals ' + close()]


def emit_deduction(goal, cert, name, *, given, domain):
    _check_name(name)
    text = '\n'.join(given)
    proof = cert['proof']
    if isinstance(proof.get('tree'), dict) and proof['tree'].get('rule') in ('qrep_goal', 'qspec_goal'):
        raise Unsupported('预设表示法证书不计入正式重放')
    # 预检保证证书中的每个引用、特征变量、枚举参数和系数合法。
    # Lean 另证原始公式；不把预检结果或中间公式作为公理。
    from descent.gdcheck import CONSTRUCTIVE_RULES
    qcheck.verify(goal, cert, text, domain, qrep=False, descent_rules=CONSTRUCTIVE_RULES)
    compiler = Deduction(domain)
    target, params, count, implicit, raw, _ = compiler.form.statement(goal, text)
    prelude = IMPORTS
    if proof['kind'] == 'counterexample':
        target = f'¬ ({target})'
        steps = compiler.refute(proof, params, count, implicit, raw)
    else:
        steps = [compiler.intro(v) for v in params]
        if count:
            steps.append('intro ' + ' '.join(f'h{i}' for i in range(count)))
        tree = proof.get('tree')
        if proof['kind'] == 'roots':
            from .roots import root_steps
            from .tactics import ROOT_LEMMAS
            prelude += ROOT_LEMMAS
            _, encoded, _ = q.compile_context(goal, text)
            steps += root_steps(proof, params, q.parse_given(encoded))
        elif tree['rule'] in ('recursive_witness', 'difference_induction', 'interval_induction'):
            from .induction import witnesses
            steps += witnesses(tree, domain)
        else:
            steps += compiler.derive(tree, count, params)
    if compiler.square_divisor:
        prelude += Path(__file__).with_name('SquareDivisor.lean').read_text(encoding='utf-8')
    if compiler.finite_count:
        prelude += Path(__file__).with_name('FiniteCount.lean').read_text(encoding='utf-8')
    if compiler.descent:
        from .constructive import LEMMAS
        prelude += LEMMAS
    return '\n'.join([prelude, f'theorem {name} : {target} := by', *indent(steps),
                      f'#check {name}', f'#print axioms {name}', ''])
