"""从可核验的旧证明中发现可代入的实数不等式。证书随新证明一起保存。"""
import json
from itertools import islice, product
from pathlib import Path

from .facts import require
from .statement import Fact, Problem, TooLarge, add, mono, parse_problem, power, show

DEFAULT_LIBRARY = Path(__file__).resolve().parent.parent / 'results'


def theorem(record):
    require(isinstance(record, dict) and record.get('schema') == 'elementary/1'
            and record.get('domain') == 'real' and record.get('method') not in ('WITNESS', 'REUSE'),
            '只能引用已证实数命题')
    source = parse_problem(record['goal'], record['given'], 'real')
    require(source.goal.fact.op == '>=' and not source.sums and 0 < len(source.names) <= 4,
            '只支持至多四个变量的多项式非严格不等式')
    return source


def catalog(directory):
    """仅列举候选，匹配后仍须独立核验。旧版递降记录和反例不进入候选。"""
    for path in sorted(Path(directory).glob('*.json')):
        try:
            if not path.is_file() or path.stat().st_size > 512_000:
                continue
            record = json.loads(path.read_text(encoding='utf-8'))
            source = theorem(record)
        except (OSError, ValueError, TypeError, KeyError, RecursionError):
            continue
        yield source, record


def instantiate(p, binding):
    # 同时替换，避免原变量名与新单项式内字母相同造成二次代换。
    out = {}
    for term, value in p.items():
        key = ''.join(sorted(''.join(binding[x] for x in term)))
        out[key] = out.get(key, 0) + value
    return {k: v for k,v in out.items() if v}


def sides(problem, split):
    goal = problem.goal
    if split:
        return ({k:v for k,v in goal.fact.p.items() if v > 0},
                {k:-v for k,v in goal.fact.p.items() if v < 0})
    return (goal.right, goal.left) if goal.sign == '<=' else (goal.left, goal.right)


def _nonnegative(p, sources, rules):
    if any(f.p == p and f.op in ('>=', '>', '=') for f in sources):
        return True
    for term, value in p.items():
        if value < 0:
            return False
        for x in set(term):
            if 'SQUARE' in rules and term.count(x) % 2 == 0:
                continue
            if not any(f.p == mono(x) and f.op in ('>=', '>', '=') for f in sources):
                return False
    return True


def _valid_conditions(source, binding, sources, rules):
    for condition in source.given:
        f = condition.fact
        expr = instantiate(f.p, binding)
        if f.op == '>=' and _nonnegative(expr, sources, rules):
            continue
        if Fact(expr, f.op, f.modulus) not in sources:
            return False
    return True


def derive(problem, step, sources, rules, replay):
    require(type(problem) is Problem and not problem.sums and problem.goal.fact.op == '>='
            and 'PRODUCT' in rules, '定理代入需要多项式比较与乘积规则')
    record, binding = step['theorem'], step['binding']
    source = theorem(record)
    require(isinstance(binding, dict) and set(binding) == set(source.names)
            and all(isinstance(k, str) and len(k) <= 100 and k == ''.join(sorted(k))
                    and set(k) <= set(problem.names) for k in binding.values()), '定理变量映射无效')
    # 仅接受不再引用库的证明，杜绝循环引用；不读取任何外部文件。
    replay(source, record, rules - {'REUSE'})
    require(_valid_conditions(source, binding, sources, rules), '定理代入后缺少前提')
    n = step['exponent']
    require(type(n) is int and 1 <= n <= 8 and type(step['split']) is bool, '幂比较参数无效')
    a, b = sides(problem, step['split'])
    require(n % 2 or _nonnegative(a, sources, rules), '偶次幂比较缺少左边非负依据')
    lhs, rhs = (instantiate(p, binding) for p in sides(source, False))
    require(add(lhs, rhs, -1) == add(power(a,n), power(b,n), -1), '代入结果与目标的幂差不同')
    conditions = '，'.join(f'${s.source}$' for s in source.given)
    assignments = '，'.join(f'${x} = {show(mono(binding[x]))}$' for x in source.names)
    prefix = '在 '+conditions+' 下，' if conditions else ''
    detail = f'重放已证定理，{prefix}${source.goal.source}$。令 {assignments}，代入后各项前提成立。'
    if n == 1:
        detail += '展开并移项即得原结论。'
    else:
        detail += f'展开整理得到 $({show(a)})^{n} >= ({show(b)})^{n}$。'
        detail += (f'{n} 次幂在实数上严格递增。' if n % 2 else
                   f'左边的底数非负，故不小于右边底数的绝对值。')
    return problem.goal.fact, detail


def proposals(problem, lines, rules, library):
    """枚举项到变量的映射及比较次数。限定候选集，不按题名或固定项式匹配。"""
    if (type(problem) is not Problem or problem.sums or problem.goal.fact.op != '>='
            or 'PRODUCT' not in rules or not problem.goal.fact.p):
        return
    terms = set(problem.goal.fact.p) | set(problem.goal.left) | set(problem.goal.right)
    if not library or not any(len(t) > 1 for t in terms):
        return
    refs = list(range(1, len(lines)+1))
    facts = [line.fact for line in lines]
    targets = {}
    max_terms = max(len(s.goal.fact.p) for s, _ in library)
    for split in (False, True):
        a, b = sides(problem, split)
        if split and (a, b) == sides(problem, False):
            continue
        for n in range(1, 9):
            if n % 2 == 0 and not _nonnegative(a, facts, rules):
                continue
            try:
                diff = add(power(a, n), power(b, n), -1)
            except TooLarge:
                break
            if diff and len(diff) <= max_terms:
                targets.setdefault(tuple(sorted(diff.items())), (n, split))
    if not targets:
        return
    # 只用输入中已有的单项式，并排除简单的变量改名及原题查表。
    # 代换单项式也可能是目标单项式的平方根或立方根（如六次式中的平方单项式）。
    pool = sorted(terms, key=lambda t: (len(t), t))[:10]
    roots = {t[::k] for t in terms for k in (2, 3)
             if all(t.count(x) % k == 0 for x in set(t))}
    pool += sorted(roots - set(pool), key=lambda t: (len(t), t))
    for source, record in library:
        if source.goal.fact == problem.goal.fact or all(len(key) > len(source.goal.fact.p) for key in targets):
            continue
        # 先检查单变量的符号前提，减少多变量匹配的组合数。
        positive = {k for k in pool if _nonnegative(mono(k), facts, rules)}
        choices = [[k for k in pool if k in positive]
                   if any(s.fact == Fact(mono(x), '>=') for s in source.given) else pool
                   for x in source.names]
        for choice in islice(product(*choices), 3000):
            if all(len(t) == 1 for t in choice) and len(set(choice)) == len(choice):
                continue
            binding = dict(zip(source.names, choice))
            diff = instantiate(source.goal.fact.p, binding)
            match = targets.get(tuple(sorted(diff.items())))
            if not match or not _valid_conditions(source, binding, facts, rules):
                continue
            n, split = match
            yield {'op':'REUSE', 'refs':refs, 'theorem':record, 'binding':binding,
                   'exponent':n, 'split':split}
            break
