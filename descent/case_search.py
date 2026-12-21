"""在直接推理受阻时搜索大小假设、差变量和系数子目标。"""
import hashlib
import json
import os
from fractions import Fraction
from itertools import combinations, islice, product
from string import ascii_lowercase

from . import cases, strategies
from .statement import TooLarge, _fastpoly, add, mono, mul_unchecked, power, show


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
            negatives = sum(v < 0 for v in p.values())
            # 大排序锥中残差系数全非负时，整残差一步（COEFF）优于拆组逐个叶子。
            score = (negatives, 0 if not pivot and negatives == 0 and len(order) >= 6 else 1,
                     max(len(q) for _,q in groups), len(groups), len(shift))
            plans.append((score, definitions, pivot, facts, groups))
    return sorted(plans, key=lambda item: item[0])


def _cover_valid(p, circuits):
    total = {}
    for circ in circuits:
        base = add(mono(circ["a"]), mono(circ["b"]), -1)
        total = add(total, mul_unchecked(mul_unchecked(base, base), mono(circ["m"])),
                    Fraction(circ["amount"]))
    return all(v >= 0 for v in add(p, total, -1).values())


def _greedy_cover(p):
    """优先用 C 核贪心覆盖（须通过 Python 侧展开复算），失败时回退纯 Python 版。"""
    if _fastpoly is not None and all(v.denominator == 1 for v in p.values()):
        try:
            raw = _fastpoly.greedy_cover_int(p)
        except Exception:
            raw = None
        if raw is not None:
            circuits = [{"a": a, "b": b, "m": m, "amount": str(Fraction(w2, 2))}
                        for a, b, m, w2 in raw]
            try:
                if _cover_valid(p, circuits):
                    return circuits
            except Exception:
                pass
    return _greedy_cover_py(p)


def _greedy_cover_py(p):
    """用中点电路 (A-B)^2*M 覆盖全部负系数；成功时返回电路列表，否则 None。

    按候选分裂数从少到多处理负项，每步选可用量最大的分裂，保证确定性。
    """
    divisor_cache = {}

    def divisors(term):
        if term not in divisor_cache:
            vars_ = sorted(set(term))
            divisor_cache[term] = [
                ''.join(c * e for c, e in zip(vars_, combo))
                for combo in product(*[range(term.count(c) + 1) for c in vars_])]
        return divisor_cache[term]

    def splits(term):
        out = []
        for m in divisors(term):
            rem = {c: term.count(c) - m.count(c) for c in set(term)}
            rvars = sorted(rem)
            rem_str = ''.join(c * rem[c] for c in rvars)
            for a in divisors(rem_str):
                b = ''.join(c * (rem[c] - a.count(c)) for c in rvars)
                if a < b:
                    out.append((a, b, m))
        return out

    avail = {k: v for k, v in p.items() if v > 0}
    negatives = [k for k, v in p.items() if v < 0]
    splits_by_term = {term: splits(term) for term in negatives}

    def option_count(term):
        return sum(1 for a, b, m in splits_by_term[term]
                   if ''.join(sorted(a + a + m)) in avail
                   and ''.join(sorted(b + b + m)) in avail)

    negatives.sort(key=option_count)
    circuits = []
    for term in negatives:
        need = -p[term]
        term_splits = splits_by_term[term]
        while need > 0:
            best = None
            for a, b, m in term_splits:
                alpha = ''.join(sorted(a + a + m))
                gamma = ''.join(sorted(b + b + m))
                if alpha == gamma:
                    continue
                w = min(avail.get(alpha, 0), avail.get(gamma, 0), need / 2)
                if w > 0 and (best is None or w > best[3]):
                    best = (a, b, m, w, alpha, gamma)
            if best is None:
                return None
            a, b, m, w, alpha, gamma = best
            circuits.append({'a': a, 'b': b, 'm': m, 'amount': str(w)})
            for key in (alpha, gamma):
                avail[key] -= w
                if not avail[key]:
                    del avail[key]
            need -= 2 * w
    return circuits


def _symmetry_group(problem, subset):
    """由轮换、翻转与换位生成保持目标和条件不变的置换群；超过 48 元时返回 None。

    轨道分组只影响搜索调度：复用的正确性仍由 cases.symmetric 在核验时逐分支检查。
    """
    n = len(subset)
    if n < 2:
        return None

    def perm_from(pairs):
        m = {c: c for c in subset}
        m.update(pairs)
        return tuple(m[c] for c in subset)

    def compose(a, b):
        pos = {c: i for i, c in enumerate(subset)}
        return tuple(b[pos[c]] for c in a)

    candidates = [perm_from([(subset[i], subset[(i + 1) % n]) for i in range(n)]),
                  perm_from([(subset[i], subset[n - 1 - i]) for i in range(n)])]
    for i in range(n):
        for j in range(i + 1, n):
            candidates.append(perm_from([(subset[i], subset[j]), (subset[j], subset[i])]))
    gens = [c for c in candidates if cases.symmetric(problem, subset, ''.join(c))]
    group = {tuple(subset)}
    frontier = list(group)
    while frontier:
        cur = frontier.pop()
        for g in gens:
            for nxt in (compose(cur, g), compose(g, cur)):
                if nxt not in group:
                    group.add(nxt)
                    frontier.append(nxt)
                    if len(group) > 48:
                        return None
    return group


def _canon_tables(group, subset):
    return [str.maketrans(subset, ''.join(p)) for p in group]


def _canon(order, tables):
    return min(order.translate(t) for t in tables)


def _bulk_proof(problem, order, rules):
    """单个已排序锥的批量证书（不含访问节点构造），失败时返回 None。"""
    if 'COEFF' not in rules or 'AUX' not in rules:
        return None
    fresh = [c for c in 'xyz' + ascii_lowercase[:-3] if c not in problem.names]
    edges = list(zip(order, order[1:]))
    if len(fresh) < len(edges):
        return None
    definitions = [fresh[i] + a + b for i, (a, b) in enumerate(edges)]
    try:
        facts, p = cases.transform(problem, order, definitions)
    except TooLarge:
        return None
    if not p:
        return None
    sub = cases.subproblem(facts, p)
    refs = []
    for c in sorted(set(''.join(p))):
        ref = next((i for i, s in enumerate(sub.given, 1)
                    if s.fact.p == mono(c) and s.fact.op in ('>=', '>')), None)
        if not ref:
            return None
        refs.append(ref)
    linear = {c: Fraction(1) for c in sorted(set(''.join(p)) - {''})}
    for k in (0, 1, 2, 3):
        try:
            target = mul_unchecked(power(linear, k), p) if k else p
        except TooLarge:
            continue
        circuits = _greedy_cover(target)
        if circuits is None or (circuits and 'OVERLAY' not in rules):
            continue
        if k == 0 and not circuits:
            steps = [{'op': 'COEFF', 'refs': refs}]
        else:
            step = {'op': 'OVERLAY', 'refs': refs, 'circuits': circuits}
            if k:
                step['polya'] = k
            steps = [step]
        return {'definitions': definitions, 'pivot': '', 'proofs': [steps]}
    return None


_BULK_STATE = {}


def _init_bulk(problem, rules):
    _BULK_STATE['problem'] = problem
    _BULK_STATE['rules'] = rules


def _bulk_worker(order):
    try:
        return order, _bulk_proof(_BULK_STATE['problem'], order, _BULK_STATE['rules'])
    except Exception:
        return order, None


def _checkpoint_fingerprint(problem, rules):
    payload = json.dumps([problem.header(), sorted(rules)], sort_keys=True,
                         ensure_ascii=False)
    return hashlib.sha256(payload.encode('utf-8')).hexdigest()


def _load_checkpoint(path, fingerprint):
    try:
        with open(path, encoding='utf-8') as fh:
            lines = fh.read().splitlines()
    except OSError:
        return {}
    if not lines:
        return {}
    try:
        meta = json.loads(lines[0])
    except ValueError:
        return {}
    if meta.get('fingerprint') != fingerprint:
        return {}
    out = {}
    for line in lines[1:]:
        try:
            item = json.loads(line)
            out[item['order']] = item['proof']
        except (ValueError, KeyError, TypeError):
            break  # 中断写到一半的尾行直接忽略
    return out


def _bulk_precompute(problem, reps, rules):
    """多进程预计算各代表锥的批量证书；不可用时回退顺序计算，结果相同。

    环境变量 DESCENT_BULK_CHECKPOINT 指定检查点文件时，已完成锥的证书逐行
    落盘，中断后重启只计算缺失的锥（指纹不一致时整体作废）。
    环境变量 DESCENT_BULK_WORKERS 指定 worker 数（缺省为 CPU 核数减一，
    每次续跑可自由更改，已完成锥不受影响；为 1 时走顺序路径）。
    """
    checkpoint = os.environ.get('DESCENT_BULK_CHECKPOINT')
    fingerprint = _checkpoint_fingerprint(problem, rules) if checkpoint else None
    loaded = _load_checkpoint(checkpoint, fingerprint) if checkpoint else {}
    results = {o: loaded[o] for o in reps if o in loaded}
    missing = [o for o in reps if o not in results]
    if not missing:
        return results
    fh = None
    if checkpoint:
        fh = open(checkpoint, 'a' if loaded else 'w', encoding='utf-8')
        if not loaded:
            fh.write(json.dumps({'fingerprint': fingerprint}) + '\n')
            fh.flush()

    def store(order, proof):
        results[order] = proof
        if fh is not None:
            fh.write(json.dumps({'order': order, 'proof': proof},
                                ensure_ascii=False) + '\n')
            fh.flush()

    def sequential_missing():
        for order in missing:
            if order in results:
                continue
            try:
                proof = _bulk_proof(problem, order, rules)
            except Exception:
                proof = None
            store(order, proof)

    try:
        raw_workers = os.environ.get('DESCENT_BULK_WORKERS', '')
        try:
            workers = int(raw_workers)
        except ValueError:
            workers = max(1, (os.cpu_count() or 2) - 1)
        workers = max(1, min(workers, len(missing)))
        if workers == 1:
            sequential_missing()
        else:
            import multiprocessing as mp
            methods = mp.get_all_start_methods()
            ctx = mp.get_context('fork' if 'fork' in methods else 'spawn')
            with ctx.Pool(workers, initializer=_init_bulk,
                          initargs=(problem, frozenset(rules))) as pool:
                # 先以少量代表序健康检查，避免子进程无法启动时无限重试。
                for order, proof in pool.map_async(_bulk_worker, missing[:2]).get(timeout=180):
                    store(order, proof)
                for order, proof in pool.imap_unordered(
                        _bulk_worker, [o for o in missing if o not in results],
                        chunksize=16):
                    store(order, proof)
    except Exception:
        sequential_missing()
    finally:
        if fh is not None:
            fh.close()
    return results


class CaseSearch:
    def __init__(self, run):
        self.run = run
        self.remaining = 64
        self.bonus = 8192
        self.last_fact = len(run.lines)
        self._bulk_cache = None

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

    def _coefficient_branch(self, order, base):
        """大排序锥批量路径：全链间隙代换后先试系数非负，再试 Pólya 至三次与电路覆盖。"""
        run = self.run
        if self._bulk_cache is not None and order in self._bulk_cache:
            proof = self._bulk_cache[order]
        else:
            proof = _bulk_proof(run.problem, order, run.rules)
        if not proof:
            return None
        desc = '，'.join(f'{z} = {a} - {b} >= 0' for z, a, b in proof['definitions'])
        parent = self.node(base, 'AUX', 2, desc)
        return ({'definitions': proof['definitions'], 'pivot': '',
                 'proofs': proof['proofs']}, [base, parent])

    def branch(self, order):
        run = self.run
        base = self.node(1, 'ORDER', 1, ' >= '.join(order)) if order else 1
        if len(order) >= 6:
            bulk = self._coefficient_branch(order, base)
            if bulk:
                return bulk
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
            for size in range(min(9,len(variables)), 1, -1):
                choices.extend(''.join(t) for t in combinations(variables, size))
        if run.rules & {'AUX','LEMMA'}:
            choices.append('')
        for subset in choices:
            branches, kept = {}, [1]
            orders = cases.orders(subset)
            group = _symmetry_group(problem, subset) if 'SYMMETRY' in run.rules and subset else None
            tables = _canon_tables(group, subset) if group is not None else None
            canon_by_order = ({order: _canon(order, tables) for order in orders}
                              if group is not None else {})
            sequence = list(reversed(orders)) if run.reverse else orders
            self._bulk_cache = None
            if (group is not None and len(subset) >= 6
                    and 'COEFF' in run.rules and 'AUX' in run.rules):
                # 按迭代顺序取每个轨道的第一个代表序。
                seen, reps = set(), []
                for order in sequence:
                    if canon_by_order[order] not in seen:
                        seen.add(canon_by_order[order])
                        reps.append(order)
                if len(reps) >= 64:
                    self._bulk_cache = _bulk_precompute(problem, reps, run.rules)
            representatives = {}
            for order in sequence:
                canon = canon_by_order.get(order) if group is not None else None
                if 'SYMMETRY' in run.rules:
                    source = (representatives.get(canon) if group is not None else
                              next((s for s,b in branches.items() if 'reuse' not in b
                                    and cases.symmetric(problem, s, order)), None))
                    if source is not None:
                        branches[order] = {'reuse': source}
                        kept.append(self.node(1, 'SYMMETRY', 1, ' >= '.join(order)+'，复用 '+ ' >= '.join(source)))
                        continue
                proof = self.branch(order)
                if not proof:
                    break
                if group is not None:
                    representatives[canon] = order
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
