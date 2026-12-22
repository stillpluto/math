"""有深度界的前向证明搜索，按事实去重，最后只提取目标依赖的推理。"""
from collections import Counter
from fractions import Fraction
from itertools import islice

from . import DEFAULT_DEPTH, cases, compress, geometry, library, search, strategies
from .case_search import CaseSearch
from .algebra import parse
from .facts import InvalidProof, RULES
from .logic import (ALL_RULES, METHODS, derive, descent_source, environment, implies,
                    modular_facts, nt_clash, nt_guidance, premises, replay)
from .report import markdown as descent_markdown, totals
from .statement import DOMAINS, SUM_NAMES, Fact, TooLarge, evaluate, mono, scale

BASE_LINES = 240
MAX_LINES = 480


def _key(f):
    return f.op, f.modulus, tuple(sorted(f.p.items()))


def _product_order_step(problem):
    """乘积序最小钩子：仅当确定性复合搜索自验通过时产出一步 PRODUCT/divide。

    搜索只产出候选节点；logic.derive 在重放时用 qorder 再次独立核验，
    且 gamma 固定为全部已知条件（引用编号与 premises 的前段一致）。
    """
    try:
        import time
        from .qformula import atom as _qatom
        from .qorder_search import propose_composite
        if problem.goal.fact.modulus or problem.goal.fact.op not in ('>', '>='):
            return None
        gamma = tuple(_qatom(s.fact.p, s.fact.op, s.fact.modulus) for s in problem.given)
        goal = _qatom(problem.goal.fact.p, problem.goal.fact.op, problem.goal.fact.modulus)
        node = propose_composite(gamma, goal, problem.domain,
                                 deadline=time.monotonic() + 0.35)
        if node is None:
            return None
        return {'op': 'PRODUCT', 'mode': 'divide',
                'refs': list(range(1, len(problem.given) + 1)), 'node': node}
    except Exception:
        return None


def _qshift_step(problem):
    """二次型障碍钩子：仅当 qshift_search 在全部已知条件构成的 gamma 下
    自验通过时产出一步 NTRES/qshift。

    门控见 qshift_bridge.applicable（整数类域、!= 目标、规模与整系数）；
    回放时 logic._qshift_derive 只重建原条件并调用 qshift.verify。
    """
    try:
        import time
        from . import qshift_bridge as bridge
        from .qformula import atom as _qatom
        goal = problem.goal.fact
        if problem.sums or isinstance(problem, geometry.Triangle):
            return None
        if goal.op != '!=' or goal.modulus:
            return None
        gamma = bridge.gamma_from_statement_facts([s.fact for s in problem.given])
        if gamma is None:
            return None
        # 模信息来源：gamma 中的整除/同余前提，或目标本身不等式在假定
        # 等式下提供的常数项。后者覆盖空前提的 P(x)!=Q(y) 情形（如
        # x^3-y^2+7：假定等式模 4 即限制剩余类）；目标差无非零常数项
        # 的齐次情形（如 x^2+y^2-z^2 的既有递降目标）直接跳过，避免
        # 干扰旧路径并白白触发有界搜索。
        from .qformula import Atom as _Atom, Predicate as _Predicate
        if not any((isinstance(g, _Atom) and g.op == '|')
                   or (isinstance(g, _Predicate) and g.name == 'divides')
                   for g in gamma) and not goal.p.get('', Fraction(0)):
            return None
        goal_q = _qatom(goal.p, goal.op, goal.modulus)
        if not bridge.applicable(gamma, goal_q, problem.domain):
            return None
        node = bridge.propose(gamma, goal_q, problem.domain,
                              deadline=time.monotonic() + 0.6)
        if node is None:
            return None
        return {'op': 'NTRES', 'mode': 'qshift',
                'refs': list(range(1, len(problem.given) + 1)), 'node': node}
    except Exception:
        return None


class _Search:
    def __init__(self, problem, rules, limit, reverse, emit, catalog):
        self.problem = problem
        self.catalog = catalog
        self.capacity = BASE_LINES
        self.checkpoint = 0
        self.rules = rules
        self.limit = limit
        self.reverse = reverse
        self.emit = emit
        self.lines = premises(problem)
        self.initial = len(self.lines)
        self.index = {_key(line.fact): i for i, line in enumerate(self.lines, 1)}
        self.nodes = [1] * self.initial
        self.counts = Counter(visited=0, tried=0, backtracks=0, blocked=0, cache=0, cutoffs=0)
        self.blockers = Counter()
        self.cert = None
        self.kept = []
        self._nt_guidance = None
        self._nt_clash_modulus = None
        self._nt_clash_done = False
        self._qshift_done = False
        self._qshift_step_cached = None
        self.goal = problem.goal.fact
        self.is_triangle = isinstance(problem, geometry.Triangle)
        self.square_goals = []
        self.equal_goals = []
        if 'SQUARE' in rules:
            try:
                self.square_goals = strategies.square_goals(problem.goal)
                self.equal_goals = strategies.equal_square_goals(problem.goal)
            except TooLarge:
                pass

    def visit(self, parent, op, depth, facts, closure=None):
        self.counts['visited'] += 1
        i = self.counts['visited']
        self.emit({'type': 'visit', 'id': i, 'parent': parent, 'op': op,
                   'branch': 'root' if parent is None else str(i),
                   'depth': depth, 'facts': facts, 'closure': closure})
        return i

    def blocked(self, op, reason, parent=1):
        self.blockers[reason] += 1
        self.counts['blocked'] += 1
        self.emit({'type': 'blocked', 'id': parent, 'op': op, 'reason': reason})

    def extract(self, ref):
        # 保存时丢弃无关分支，按原始推导顺序对剩余事实重新编号。
        need = {ref}
        for i in range(ref, self.initial, -1):
            if i in need:
                need.update(self.lines[i-1].step['refs'])
        mapping = {i: i for i in range(1, self.initial + 1)}
        steps, self.kept = [], [1]
        for i in sorted(need):
            if i <= self.initial:
                continue
            step = self.lines[i-1].step
            steps.append({**step, 'refs': [mapping[j] for j in step['refs']]})
            mapping[i] = self.initial + len(steps)
            self.kept.append(self.nodes[i-1])
        self.cert = {**self.problem.header(), 'method': steps[-1]['op'], 'steps': steps}

    def has_room(self):
        if len(self.lines) < self.capacity:
            return True
        if self.capacity >= MAX_LINES or self.checkpoint == len(self.lines):
            return False
        # 只在最近一批推导仍产生与目标有关的新事实时继续扩容。
        # 子单项式（目标单项式的因式）也算相关，否则乘积链会因中间单项式不出现在目标中被误判无用。
        start = max(self.checkpoint, len(self.lines) - 60)
        batch = self.lines[start:]
        self.checkpoint = len(self.lines)

        def relevant(line):
            return any(all(k.count(x) <= t.count(x) for x in set(k))
                       for k in line.fact.p for t in self.goal.p)

        useful = sum(relevant(line) for line in batch)
        if useful * 10 < len(batch):
            return False
        self.capacity = min(MAX_LINES, self.capacity + max(30, 2 * useful))
        self.counts['expansions'] += 1
        return True

    def try_step(self, step):
        self.counts['tried'] += 1
        try:
            line = derive(self.problem, self.lines, step, self.rules)
        except (InvalidProof, TooLarge) as error:
            self.blocked(step['op'], str(error))
            return None
        if line.depth > self.limit:
            self.counts['cutoffs'] += 1
            return None
        closes = implies(line.fact, self.goal)
        key = _key(line.fact)
        if key in self.index and not closes:
            self.counts['cache'] += 1
            return self.index[key]
        if not closes and not self.has_room():
            return None
        refs = step['refs']
        parent = self.nodes[max(refs, key=lambda i: self.lines[i-1].depth)-1] if refs else 1
        ref = len(self.lines) + 1
        self.lines.append(line)
        self.index[key] = ref
        self.nodes.append(self.visit(parent, step['op'], line.depth, [line.record(ref, self.problem)],
                                     'GOAL' if closes else None))
        if closes:
            self.extract(ref)
        return ref

    def combine(self, pool, depth):
        p, op = self.goal.p, self.goal.op
        if op == '|' or not p and op in ('=', '>='):
            return
        targets = [(p, op)] if op != '!=' else [(p, '>'), (scale(p, -1), '>')]
        for target, sign in targets:
            step = strategies.combination(pool, target, sign, self.reverse)
            if step:
                self.try_step(step)
                if self.cert:
                    return
        if op == '=' and p and any(a.fact.op == '>=' for a in pool):
            # 相等也可通过两个方向的非严格不等式得到。
            refs = []
            for poly in (p, scale(p, -1)):
                ref = self.index.get(_key(Fact(poly, '>=')))
                if not ref:
                    step = strategies.combination(pool, poly, '>=', self.reverse)
                    if not step:
                        break
                    ref = self.try_step(step)
                if self.cert:
                    return
                if not ref or self.lines[ref-1].fact.op != '>=':
                    break
                refs.append(ref)
            if len(refs) == 2:
                self.try_step({'op': 'COMBINE', 'mode': 'both', 'refs': refs})
                if self.cert:
                    return
        self.counts['tried'] += 1
        self.blocked('COMBINE', f'深度 {depth} 的已有关系尚不能组合出目标')

    def compare_squares(self, pool, targets):
        refs = []
        for target in targets:
            ref = next((i for i, line in enumerate(self.lines, 1) if implies(line.fact, target)), None)
            if not ref and 'COMBINE' in self.rules:
                step = strategies.combination(pool, target.p, target.op, self.reverse)
                if step:
                    ref = self.try_step(step)
            if self.cert or not ref:
                return
            refs.append(ref)
        if refs:
            self.try_step({'op': 'SQUARE', 'mode': 'compare', 'refs': refs})

    def options(self, op, pool, depth):
        if op == 'REUSE':
            if self.goal.op == '>=' and not self.is_triangle and not self.problem.sums:
                yield from library.proposals(self.problem, pool, self.rules, self.catalog())
        elif op == 'FACTORIZE':
            if {'SQUARE', 'PRODUCT'} <= self.rules and self.goal.op == '>=' and not self.is_triangle:
                from . import factorproof
                yield from factorproof.proposals(self.problem, pool)
        elif op == 'SCALE_DOWN':
            if {'RESIDUE', 'DESCENT'} <= self.rules and self.goal.op == '!=' and not self.is_triangle:
                from . import scaling
                yield from scaling.proposals(self.problem, pool)
        elif op in geometry.RULES:
            yield from geometry.proposals(self.problem, pool, depth, op)
        elif op == 'COEFF':
            if self.goal.op == '>=' and self.goal.p and all(v > 0 for v in self.goal.p.values()):
                refs = []
                for c in sorted(set(''.join(self.goal.p))):
                    ref = next((i for i, line in enumerate(pool, 1)
                                if line.fact.p == mono(c) and line.fact.op in ('>=', '>')), None)
                    if not ref:
                        break
                    refs.append(ref)
                else:
                    yield {'op': 'COEFF', 'refs': refs}
        elif op == 'IDENTITY':
            for i, line in enumerate(pool, 1):
                if implies(line.fact, self.goal):
                    yield {'op': op, 'refs': [i]}
            yield {'op': op, 'refs': []}
        elif op == 'SQUARE':
            yield from strategies.squares(self.problem, pool, self.rules, self.square_goals)
        elif op == 'PRODUCT':
            if (depth == 1 and 'COMBINE' in self.rules and self.goal.op in ('>', '>=')
                    and not self.is_triangle and not self.problem.sums):
                step = _product_order_step(self.problem)
                if step is not None:
                    yield step
            yield from strategies.products(self.problem, pool, depth)
        elif op == 'INDUCTION':
            for symbol, series in self.problem.sums.items():
                f = strategies.primitive(series)
                yield {'op': op, 'sum': symbol, 'primitive': strategies.pack(f), 'refs': []}
        elif op == 'RESIDUE':
            yield from self.nt_residue_options()
            yield from strategies.residues(self.problem, self.reverse)
        elif op == 'NTRES':
            yield from self.nt_clash_options()

    def nt_clash_options(self):
        """前提在有界枚举下矛盾时生成 NTRES 步，任意目标皆可由此步证成。

        探测用有界局部分析（缓存一次）；步由 logic 回放独立重验。
        禁 NTRES 时 explore 不进入本选项。
        """
        # 二次型障碍步只探测一次（有界搜索有缓存）；失败不影响同余矛盾步。
        if not self._qshift_done:
            self._qshift_done = True
            self._qshift_step_cached = _qshift_step(self.problem)
        if self._qshift_step_cached is not None:
            import copy as _copy
            yield _copy.deepcopy(self._qshift_step_cached)
        if not self._nt_clash_done:
            self._nt_clash_done = True
            self._nt_clash_modulus = nt_clash(self.problem)
        if self._nt_clash_modulus is not None:
            yield {'op': 'NTRES', 'refs': modular_facts(self.problem),
                   'modulus': self._nt_clash_modulus}

    def nt_residue_options(self):
        """NT 已核验推广与目标整除原子一致时优先尝试该模数的 RESIDUE 步。

        只影响搜索次序；步本身是既有 RESIDUE，由 logic._residues
        独立重枚举。禁用 RESIDUE 时 explore 不进入本选项。结果按
        问题缓存一次（gamma 静态），不重复枚举。
        """
        if 'NTRES' not in self.rules:
            return
        if self._nt_guidance is None:
            self._nt_guidance = nt_guidance(self.problem)
        goal = self.goal
        refs = modular_facts(self.problem)
        for atom in self._nt_guidance:
            if goal.op == '|' and atom.op == '|' and atom.modulus % goal.modulus == 0:
                # atom 模数是目标模数的倍数且仅差可被目标模整除的常数时蕴含目标；
                # 步用 atom 模数枚举（logic._residues 要求模数是目标模数的倍数）。
                rest_atom = {k: v for k, v in atom.p.items() if k}
                rest_goal = {k: v for k, v in goal.p.items() if k}
                shift = atom.p.get('', Fraction(0)) - goal.p.get('', Fraction(0))
                if rest_atom == rest_goal and shift.denominator == 1 \
                        and int(shift) % goal.modulus == 0:
                    yield {'op': 'RESIDUE', 'refs': refs, 'modulus': atom.modulus}
            elif goal.op == '!=' and atom.op == '|':
                # 推广多项式与目标差仅差常数，且该常数差模 atom.modulus 非零时，
                # _residues 会在全部保留剩余类上排除相等。
                shift = atom.p.get('', Fraction(0)) - goal.p.get('', Fraction(0))
                rest_atom = {k: v for k, v in atom.p.items() if k}
                rest_goal = {k: v for k, v in goal.p.items() if k}
                if rest_atom == rest_goal and shift.denominator == 1 \
                        and int(shift) % atom.modulus:
                    yield {'op': 'RESIDUE', 'refs': refs, 'modulus': atom.modulus}

    def explore(self):
        self.emit({'type': 'round', 'target': self.problem.goal.source, 'limit': self.limit})
        root = [line.record(i, self.problem) for i, line in enumerate(self.lines, 1)]
        if self.is_triangle:
            root.insert(0, {'id': 0, 'by': 'GIVEN', 'from': [],
                            'fact': '，'.join(self.problem.header()['given']),
                            'detail': f'待证 ${self.problem.goal.source}$。'})
        if not root:
            root.append({'id': 0, 'by': 'DOMAIN', 'from': [],
                         'fact': f'变量取{DOMAINS[self.problem.domain]}',
                         'detail': f'待证 ${self.problem.goal.source}$。'})
        self.visit(None, 'ROOT', 0, root)
        if not self.limit:
            self.counts['cutoffs'] += 1
            self.blocked('ROOT', '深度为 0，尚未应用推理规则')
            return
        if not self.rules & METHODS:
            self.blocked('ROOT', '通用推理规则未启用')
            return
        for code, name, applies in (
                ('INDUCTION', '有限和归纳', self.problem.sums),
                ('RESIDUE', '整除同余', self.goal.op == '|'),
                ('NTRES', '同余矛盾', self.problem.domain != 'real' and modular_facts(self.problem)),
                ('SQUARE', '平方非负', self.goal.op in ('>', '>=', '!=') and
                 any(len(k) >= 2 for k in self.goal.p)),
                ('COMBINE', '关系组合', self.problem.given or self.is_triangle),
                ('ALTITUDE', '作高', self.is_triangle),
                ('SIMILAR', '相似三角形', self.is_triangle),
                ('DESCENT', '无穷递降', descent_source(self.problem))):
            if applies and code not in self.rules:
                self.blocked(code, f'{name}规则未启用')
        for depth in range(1, self.limit + 1):
            pool = self.lines.copy()
            methods = ['COMBINE', 'PRODUCT']
            if depth == 1:
                methods = ['IDENTITY', 'COEFF', 'COMBINE', 'INDUCTION', 'RESIDUE', 'NTRES',
                           'SCALE_DOWN', 'FACTORIZE', 'REUSE', 'SQUARE', 'PRODUCT']
            if self.is_triangle:
                methods += ['ALTITUDE', 'SIMILAR']
            for op in reversed(methods) if self.reverse else methods:
                if op not in self.rules:
                    continue
                try:
                    if op == 'COMBINE':
                        self.combine(pool, depth)
                    else:
                        options = self.options(op, pool, depth)
                        if self.reverse and op != 'RESIDUE':
                            options = reversed(list(islice(options, MAX_LINES * 2)))
                        for step in options:
                            if not self.has_room():
                                break
                            self.try_step(step)
                            if self.cert:
                                return
                except TooLarge as error:
                    self.blocked(op, str(error))
                if self.cert:
                    return
            if 'COMBINE' in self.rules and self.problem.domain != 'real':
                for i, line in enumerate(pool, 1):
                    if (line.depth == depth - 1 and line.fact.op == '>'
                            and not set(''.join(line.fact.p)) & set(SUM_NAMES)):
                        self.try_step({'op': 'COMBINE', 'mode': 'integer', 'refs': [i]})
                        if self.cert:
                            return
            for targets in (self.square_goals, self.equal_goals):
                self.compare_squares(pool, targets)
                if self.cert:
                    return
            if len(self.lines) == len(pool):
                break
            if not self.has_room():
                if depth < self.limit and 'COMBINE' in self.rules:
                    self.combine(self.lines.copy(), depth + 1)
                if not self.cert:
                    self.blocked('ROOT', f'已达到 {self.capacity} 条候选事实的上限')
                break
            if depth == self.limit:
                self.counts['cutoffs'] += 1
        if self.is_triangle and not self.cert:
            if not self.problem.right:
                self.blocked('ALTITUDE', '目前只能确定已知直角时垂足在边内，若有直角请标明顶点')
            return
        if 'WITNESS' in self.rules and not self.cert:
            self.counts['tried'] += 1
            witness, count = strategies.witness(self.problem)
            if witness is not None:
                self.cert = {**self.problem.header(), 'method': 'WITNESS', 'counterexample': witness}
                text = ', '.join(f'{x} = {v}' for x, v in witness.items()) or '常量命题不成立'
                row = {'id': len(self.lines) + 1, 'by': 'WITNESS', 'fact': text,
                       'from': list(range(1, len(self.problem.given) + 1)),
                       'detail': f'第 {count} 组取值满足全部已知条件，且不满足待证结论。'}
                self.kept = [1, self.visit(1, 'WITNESS', 1, [row], 'COUNTER')]
            else:
                self.blocked('WITNESS', f'检查了 {count} 组取值，未找到反例，有限取样不能证明命题')


def _report(problem, result, lines):
    cert = result['certificate']
    counter = cert['method'] == 'WITNESS'
    title = '反例' if counter else '证明'
    text = [f'# {title} ${problem.goal.source}$', '']
    if not isinstance(problem, geometry.Triangle):
        text.extend([f'变量范围为{DOMAINS[problem.domain]}。', ''])
    if cert['given']:
        text.extend(['已知 ' + '，'.join(f'${s}$' for s in cert['given']) + '。', ''])
    if counter:
        env = environment(problem, {x: Fraction(v) for x, v in cert['counterexample'].items()})
        if problem.names:
            text.extend(['取 ' + '，'.join(f'${x} = {env[x]}$' for x in problem.names) + '。', ''])
        for s in [*problem.given, problem.goal]:
            a, b = evaluate(s.left, env), evaluate(s.right, env)
            status = '成立' if s.fact.holds(env) else '不成立'
            text.extend([f'代入 ${s.source}$，得到 ${a} {s.sign} {b}$，{status}。', ''])
        text.extend(['该取值已通过核验，原命题不成立。', ''])
    elif 'cases' in cert:
        for paragraph in lines:
            text.extend([paragraph, ''])
        text.extend([f'因此 ${problem.goal.source}$ 成立。', ''])
    elif cert['method'] == 'DESCENT':
        proof = descent_markdown(result['descent']).partition('## 搜索记录')[0]
        text += ['若假设两边相等，就得到下列正整数方程。证明它无解即可。', '',
                 proof.replace('# ', '## ', 1), f'因此 ${problem.goal.source}$ 成立。', '']
    else:
        body = [line for line in lines if line.depth]
        for i, line in enumerate(body, 1):
            text.extend([f'第 {i} 步　' + problem.display(line.detail), ''])
        text.extend([f'因此 ${problem.goal.source}$ 成立。', ''])
    stats = totals(result)
    text.extend(['## 搜索记录', '', f'逐步核验通过。最长分支 {result["depth"]} 步，'
                 f'共访问 {stats["visited"]} 个状态，尝试 {stats["tried"]} 次推理。', ''])
    return '\n'.join(text)


def prove_problem(problem, *, max_depth=DEFAULT_DEPTH, rules=ALL_RULES, generalize=True,
                  reverse=False, on_event=None, library_dir=library.DEFAULT_LIBRARY):
    if type(max_depth) is not int or not 0 <= max_depth <= 30 or not rules <= ALL_RULES:
        raise ValueError('深度应在 0 至 30 之间，规则必须来自可用清单')
    emit = on_event if on_event is not None else lambda event: None
    source = descent_source(problem) if 'DESCENT' in rules else None
    targets = [problem.goal.source]
    if source:
        targets.extend(str(eq) for eq, _ in search.candidates(parse(source), generalize))
    emit({'type': 'start', 'goal': problem.goal.source, 'candidates': targets})
    # 每次运行只载入一次目录快照，子目标共享，验证器永远不依赖目录。
    records = None

    def catalog():
        nonlocal records
        if records is None:
            records = tuple(library.catalog(library_dir))
        return records

    run = _Search(problem, rules, max_depth, reverse, emit, catalog)
    run.explore()
    if not run.cert and max_depth > 1 and rules & cases.RULES:
        CaseSearch(run).search()
    cert = run.cert
    result = {'status': 'unknown', 'depth': None, 'certificate': None, 'markdown': None,
              'counterexample': None, 'blockers': run.blockers, 'candidates': targets,
              'attempts': [dict(target=problem.goal.source, limit=max_depth, **run.counts)],
              'exhausted': not run.counts['cutoffs']}
    emit({'type': 'round_end', 'counts': dict(run.counts), 'kept': run.kept})
    if source and not cert and max_depth:
        offset = run.counts['visited']

        def forward(event):
            if event['type'] == 'start':
                return
            event = event.copy()
            for key in ('id', 'parent'):
                if event.get(key) is not None:
                    event[key] += offset
            if 'kept' in event:
                event['kept'] = [i + offset for i in event['kept']]
            emit(event)

        old = search.search(source, max_depth=max_depth, rules=rules & RULES,
                            generalize=generalize, reverse=reverse, on_event=forward)
        result['attempts'].extend(old['attempts'])
        result['blockers'].update(old['blockers'])
        result['exhausted'] = result['exhausted'] and old.get('exhausted', False)
        if old['certificate']:
            cert = {**problem.header(), 'method': 'DESCENT', 'descent': old['certificate']}
            result['descent'] = old
        elif 'MIN' not in rules:
            run.blockers['最小解规则未启用，无法进行无穷递降'] += 1
    if cert:
        if 'cases' in cert:
            cert = compress.compress_certificate(cert, problem)
        depth, lines = replay(problem, cert, rules)
        if depth > max_depth:
            raise InvalidProof('推导超出指定深度')
        result.update(status='disproved' if cert['method'] == 'WITNESS' else 'proved',
                      depth=depth, certificate=cert, counterexample=cert.get('counterexample'))
        result['markdown'] = _report(problem, result, lines)
        if isinstance(problem, geometry.Triangle) and problem.right:
            result['diagram'] = problem.diagram(cert['steps'])
    return result


def prove(goal, *, given='', domain='real', **options):
    return prove_problem(geometry.parse_math(goal, given, domain), **options)
