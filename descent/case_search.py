"""在直接推理受阻时搜索大小假设、差变量和系数子目标。"""
from itertools import combinations, islice
from string import ascii_lowercase

from . import cases, strategies
from .statement import TooLarge, mono, show


def _plans(problem, order, rules):
    # 从已经确立的大小关系挑选消元方向。按负项数和子目标宽度排列候选。
    known = cases.assumptions(problem, order)
    names = order or ''.join(problem.names)
    edges = list(zip(order, order[1:])) if order else [
        (x, y) for x in names for y in names if x != y and
        cases.nonnegative(known, cases.difference(x, y))]
    fresh = [x for x in 'xyz'+ascii_lowercase[:-3] if x not in problem.names]
    shifts = [()]
    if 'AUX' in rules:
        for n in range(min(4, len(edges)), 0, -1):
            shifts.extend(islice(combinations(edges, n), 12))
    plans = []
    for shift in shifts:
        definitions = [z+x+y for z,(x,y) in zip(fresh, shift)]
        try:
            facts, p = cases.transform(problem, order, definitions)
        except TooLarge:
            continue
        if p == problem.goal.fact.p and definitions:
            continue
        pivots = [''] if definitions or order else []
        if {'LEMMA','PRODUCT','COMBINE'} <= rules:
            pivots += [x for x in sorted(set(''.join(p))) if cases.nonnegative(facts, mono(x))]
        for pivot in pivots:
            groups = cases.coefficients(p, pivot)
            if pivot and len(groups) < 2:
                continue
            score = (sum(v < 0 for v in p.values()), max(len(q) for _,q in groups),
                     len(groups), len(shift))
            plans.append((score, definitions, pivot, facts, groups))
    return sorted(plans, key=lambda item: item[0])


class CaseSearch:
    def __init__(self, run):
        self.run = run
        self.remaining = 64
        self.bonus = 128
        self.last_fact = len(run.lines)

    def node(self, parent, op, depth, text, closure=None):
        self.run.counts['tried'] += 1
        self.last_fact += 1
        row = {'id': self.last_fact, 'by': op, 'fact': text, 'from': []}
        return self.run.visit(parent, op, depth, [row], closure)

    def leaf(self, problem, parent, cost, sources):
        # 同一轮内接入通用代数搜索的真实访问事件，子问题的前提编号相互隔离。
        run = self.run
        if 'WITNESS' in run.rules:
            counter, _ = strategies.witness(problem, limit=32)
            if counter is not None:
                assignment = ', '.join(f'{x}={v}' for x,v in counter.items())
                reason = f'辅助条件下 {assignment} 不满足 {problem.goal.source}，仅放弃该方案'
                run.counts['pruned'] += 1
                run.blocked('WITNESS', reason, parent)
                return None
        self.remaining -= 1
        ids = {1: parent}
        refs = {i: next(ref for fact, ref in sources if s.fact == fact)
                for i, s in enumerate(problem.given, 1)}

        def forward(event):
            kind = event['type']
            if kind in ('round', 'round_end'):
                return
            if kind == 'visit':
                if event['id'] == 1:
                    return
                facts = []
                for row in event['facts']:
                    self.last_fact += 1
                    refs[row['id']] = self.last_fact
                    facts.append({**row, 'id': self.last_fact,
                                  'from': list(dict.fromkeys(refs[j] for j in row['from']))})
                ids[event['id']] = run.visit(ids[event['parent']], event['op'], cost+event['depth'],
                                             facts, 'SUBGOAL' if event['closure'] else None)
            else:
                run.emit({**event, 'id': ids[event['id']]})

        child = type(run)(problem, run.rules - cases.RULES - {'WITNESS'}, run.limit-cost, run.reverse, forward, run.catalog)
        child.explore()
        run.counts.update({k:v for k,v in child.counts.items() if k != 'visited'})
        if child.cert:
            # 仅让成功闭合的子目标赚回预算，总调用次数仍有上界。
            if self.bonus:
                self.remaining += 1
                self.bonus -= 1
            return child.cert['steps'], [ids[i] for i in child.kept if i != 1]
        return None

    def branch(self, order):
        run = self.run
        base = self.node(1, 'ORDER', 1, ' >= '.join(order)) if order else 1
        conditions = [(line.fact, i) for i, line in enumerate(run.lines[:run.initial], 1)]
        if order:
            conditions.extend((f, self.last_fact) for f in cases.assumptions(run.problem, order)
                              if not any(f == fact for fact, _ in conditions))
        for _, definitions, pivot, facts, groups in _plans(run.problem, order, run.rules):
            cost = bool(order) + bool(definitions) + bool(pivot)
            if cost >= run.limit:
                run.counts['cutoffs'] += 1
                continue
            if not self.remaining:
                break
            parent, path = base, [base] if order else []
            if definitions:
                desc = '，'.join(f'{z} = {a} - {b} >= 0' for z,a,b in definitions)
                parent = self.node(parent, 'AUX', int(bool(order))+1, desc)
                path.append(parent)
            sources = conditions.copy()
            if definitions:
                sources.extend((f, self.last_fact) for f in facts[-len(definitions):])
            proofs = []
            for factor, q in groups:
                if not self.remaining:
                    break
                leaf = cases.subproblem(facts, q)
                node = parent
                if pivot:
                    node = self.node(parent, 'LEMMA', cost,
                                     f'证明 {show(mono(factor))} 的系数非负，{leaf.goal.source}')
                    path.append(node)
                result = self.leaf(leaf, node, cost, sources)
                if result is None:
                    break
                steps, kept = result
                proofs.append(steps)
                path.extend(kept)
            else:
                return {'definitions': definitions, 'pivot': pivot, 'proofs': proofs}, path
            run.counts['backtracks'] += 1
            run.emit({'type':'backtrack', 'id':parent, 'op':'LEMMA' if pivot else 'COMBINE'})
        return None

    def search(self):
        run, problem = self.run, self.run.problem
        variables = sorted(set(''.join(run.goal.p)))
        if not cases.applicable(problem) or not variables or max(map(len, run.goal.p)) > 10:
            return
        choices = []
        if 'ORDER' in run.rules:
            for size in range(min(5,len(variables)), 1, -1):
                choices.extend(''.join(t) for t in combinations(variables, size))
        if run.rules & {'AUX','LEMMA'}:
            choices.append('')
        for subset in choices:
            branches, kept = {}, [1]
            orders = cases.orders(subset)
            for order in reversed(orders) if run.reverse else orders:
                if 'SYMMETRY' in run.rules:
                    source = next((s for s,b in branches.items() if 'reuse' not in b
                                   and cases.symmetric(problem, s, order)), None)
                    if source is not None:
                        branches[order] = {'reuse': source}
                        kept.append(self.node(1, 'SYMMETRY', 1, ' >= '.join(order)+'，复用 '+ ' >= '.join(source)))
                        continue
                proof = self.branch(order)
                if not proof:
                    break
                branches[order], path = proof
                kept.extend(path)
            else:
                method = 'ORDER' if subset else ('AUX' if branches['']['definitions'] else 'LEMMA')
                run.cert = {**problem.header(), 'method': method,
                            'cases': {'variables': subset, 'branches': branches}}
                run.kept = kept
                return
            if not self.remaining:
                run.blocked('ROOT', '已用尽自适应辅助问题搜索预算')
                return
