"""NT 共用有限剩余类枚举接口（搜索与独立核验共用低层原语）。

数学依据（全部是整数赋值下的必要条件；枚举模数记 E）：
- 等式 P=0 给出 ``P % E == 0``；
- 常数整除 ``d | P`` 给出 ``P % d == 0``，仅当 ``d | E`` 时该条件可由
  模 E 剩余类决定，否则在该 E 上弱化忽略（仍成立但不筛）；
- 常数非整除 ``d ∤ P`` 仅当 ``d | E`` 时可按 ``P % d != 0`` 排除；
- 同余 ``P ≡ r (mod m)`` 仅当 ``m | E`` 可判定，非同余同理；
- ``gcd(A,B)=c``（常数）：素数 p|E 且 p∤c 时，p 不能同时整除 A、B
  （否则 p | gcd(A,B)=c）；c=0 时 A=B=0；c<0 不可能（数学 gcd 非负）；
- ``gcd(A,B)=t``（变量）：p|E 时 p|A 且 p|B 蕴含 p|t，且 t|A、t|B；
- 变量整除 ``D | C`` 的必要条件：对 E 的每个素数幂 q，若 q|D 则 q|C
  （整除传递）；若 C 是非零常数 c，则 D 的实际值必是 c 的某个约数，
  故 D mod E 必落在 c 的约数剩余类中。对 ``D ∤ C``（变量除数）不作
  剩余类筛除：这类否定没有可判定的剩余类必要条件（弱化）。
- 赋值下界/等式：v_p(P)>=1 给出 p|P（p|E 时可判定），v_p(P)=0 给出 p∤P。

描述符是与枚举模数无关的约束元组；``legal_assignments`` 在具体 E 上
把不可判定者弱化忽略、把可判定者编译成检查。枚举成本有硬上限；
超限或过期抛 :class:`BudgetExceeded`，调用方按“跳过”处理，绝不凭
截断的部分枚举下结论。唯一余数晋升与空集矛盾都要求枚举全集重算。

analyze(gamma, domain, *, deadline=None, max_assignments=None) -> (clash, promotions)
- gamma：qformula AST 序列或单公式；
- clash：None 或可交给 qcheck 证明 FalseF 的 'residue_clash' 节点；
- promotions：(Atom, residue_fact 节点) 元组，Atom 为 atom(poly-r,'|',d)；
- max_assignments：本次调用累计枚举量上限（None 用默认总量上限）；超出
  的枚举模数被跳过，预算内已算出的合法晋升/矛盾保留，不因超预算抹除。

上下文整数与常数被除数的分解一律有界试除（见 _FACTOR_TRIAL_LIMIT）：
未分尽的大剩余因子安全忽略/弱化，绝不无界试除。
"""
from __future__ import annotations

import time
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product as _product
from math import gcd

from .qformula import And, Atom, Not, Predicate, atom, poly_vars
from .statement import add, mono

MAX_ENUM_MODULUS = 4096
MAX_ENUM_ASSIGNMENTS = 65536
# analyze 总枚举量上限：至多四次满额枚举，防止多模数×多候选在分支上爆炸。
ANALYZE_MAX_TOTAL_ASSIGNMENTS = 4 * MAX_ENUM_ASSIGNMENTS
DEFAULT_MODULI = (2, 3, 4, 5, 7, 8, 9, 16, 25, 27)
_INTEGER_DOMAINS = frozenset(('integer', 'natural', 'positive'))
# 上下文/枚举模数分解的试除上限：超过此界的剩余因子不继续试除，
# 调用方按部分分解弱化（候选模数生成）或跳过该描述符（vardiv_const）。
_FACTOR_TRIAL_LIMIT = 10000
# vardiv_const 约数生成数量上限：超过则跳过该描述符（弱化）。
_MAX_DIVISOR_COUNT = 4096


class BudgetExceeded(Exception):
    pass


def poly_terms(poly):
    """整数系数多项式 -> ((coeff, ((var,exp),...)), ...)，否则 None。"""
    terms = []
    try:
        items = sorted(poly.items())
    except (AttributeError, TypeError):
        return None
    for key, raw in items:
        try:
            coeff = Fraction(raw)
        except (TypeError, ValueError, ZeroDivisionError):
            return None
        if coeff.denominator != 1:
            return None
        exps = tuple(sorted(Counter(key).items()))
        terms.append((int(coeff), exps))
    return tuple(terms)


def const_int(poly):
    """常数多项式（允许空多项式=0）的整数值，否则 None。"""
    try:
        items = dict(poly)
    except (TypeError, ValueError):
        return None
    if set(items) <= {''}:
        v = Fraction(items.get('', Fraction(0)))
        return int(v) if v.denominator == 1 else None
    return None


def eval_mod(terms, env, modulus):
    modulus = int(modulus)
    if modulus == 1:
        return 0
    total = 0
    for coeff, exps in terms:
        value = coeff % modulus
        for name, exp in exps:
            value = value * pow(env[name], exp, modulus) % modulus
        total = (total + value) % modulus
    return total


def _factorize_bounded(n, limit=_FACTOR_TRIAL_LIMIT):
    """有界试除分解 |n|，返回 (factors_dict, remainder)。

    remainder==1 表示上限内完全分解（剩余素数已并入 factors）；
    remainder>1 表示试除上限内未分尽的剩余因子（可能为合数），
    调用方必须按弱化处理，不得当作素数使用。
    """
    remaining = abs(int(n))
    factors = {}
    if remaining < 2:
        return (factors, remaining)
    d = 2
    while d * d <= remaining and d <= limit:
        while remaining % d == 0:
            factors[d] = factors.get(d, 0) + 1
            remaining //= d
        d += 1 if d == 2 else 2
    if remaining > 1 and d * d > remaining:
        factors[remaining] = factors.get(remaining, 0) + 1
        remaining = 1
    return (factors, remaining)


@lru_cache(maxsize=256)
def _enum_factorization(enum_modulus):
    """枚举模数的 (distinct primes, prime powers)；有界分解、结果缓存。"""
    factors, _remainder = _factorize_bounded(enum_modulus)
    primes = tuple(sorted(factors))
    powers = tuple(
        _pow_capped(p, e, abs(int(enum_modulus))) for p, e in sorted(factors.items()))
    return (primes, powers)


def _pow_capped(base, exp, cap):
    """base**exp，但中途超过 cap 即停（返回 >cap 的截断值，仅用于上限比较）。"""
    result = 1
    for _ in range(exp):
        result *= base
        if result > cap:
            return result
    return result


@lru_cache(maxsize=256)
def _divisor_residues(c, enum_modulus):
    """c 的全部约数（±）模 enum_modulus 的剩余集合 frozenset；不可有界
    分解或约数过多时返回 None（描述符弱化跳过）。"""
    c = int(c)
    E = int(enum_modulus)
    if not c or E < 1:
        return None
    factors, remainder = _factorize_bounded(abs(c))
    if remainder != 1:
        return None
    count = 1
    for e in factors.values():
        count *= e + 1
        if count > _MAX_DIVISOR_COUNT:
            return None
    divisors = [1]
    for p, e in sorted(factors.items()):
        grown = []
        power = 1
        for _ in range(e + 1):
            grown.extend(d * power for d in divisors)
            power *= p
        divisors = grown
    residues = set()
    for d in divisors:
        residues.add(d % E)
        residues.add((-d) % E)
    return frozenset(residues)


def is_prime_bounded(n):
    """有界试除判素：n>=2 且上限内完全分解为 {n:1}；大素数未分尽时
    保守返回 False（调用方按弱化跳过，如 valuation 素数防护）。"""
    if type(n) is not int or n < 2:
        return False
    factors, remainder = _factorize_bounded(n)
    return remainder == 1 and factors == {n: 1}


def prime_factors(n):
    """有界试除素因子（按重数展开）；试除上限未分尽时末项为剩余因子
    （可能合数）。小整数（上限内可分尽）结果精确。"""
    factors, remainder = _factorize_bounded(n)
    out = []
    for p in sorted(factors):
        out.extend([p] * factors[p])
    if remainder > 1:
        out.append(remainder)
    return tuple(out)


def prime_power_factors(n):
    """返回 {p: e}（p^e 恰分 n）；n=0/±1 返回 {}。试除上限未分尽时
    附剩余因子为单项（可能合数）。小整数结果精确。"""
    factors, remainder = _factorize_bounded(n)
    out = dict(factors)
    if remainder > 1:
        out[remainder] = out.get(remainder, 0) + 1
    return out


def divisors_descending(m):
    return [d for d in range(int(m), 1, -1) if m % d == 0]


def lcm_int(a, b):
    a, b = int(a), int(b)
    return a // gcd(a, b) * b if a and b else 0


def _enum_cost(enum_modulus, n_vars, max_assignments):
    total = 1
    for _ in range(n_vars):
        total *= enum_modulus
        if total > max_assignments:
            return None
    return total


def cost_ok(enum_modulus, n_vars, *, max_assignments=MAX_ENUM_ASSIGNMENTS,
            max_modulus=MAX_ENUM_MODULUS):
    if type(enum_modulus) is not int or enum_modulus < 1 or enum_modulus > max_modulus:
        return False
    return _enum_cost(enum_modulus, n_vars, max_assignments) is not None


def _descriptor_vars(desc):
    kind = desc[0]
    positions = {
        'eq': (1,), 'div': (2,), 'ndiv': (2,), 'cong': (1,), 'ncong': (1,),
        'gcd': (1, 2), 'gcdvar': (1, 2, 3), 'vardiv': (1, 2),
        'vardiv_const': (1,), 'vdiv': (1,), 'vndiv': (1,), 'never': (),
    }.get(kind, ())
    out = set()
    for pos in positions:
        for _coeff, exps in desc[pos]:
            out.update(name for name, _e in exps)
    return out


def _prepare_checks(descriptors, enum_modulus, varset=None):
    E = int(enum_modulus)
    primes, prime_powers = _enum_factorization(E)
    checks = []
    for desc in descriptors:
        if varset is not None and not _descriptor_vars(desc) <= varset:
            continue  # 变量未被本次枚举覆盖：弱化忽略（避免 KeyError）
        kind = desc[0]
        if kind == 'never':
            checks.append(('never',))
        elif kind == 'eq':
            checks.append(('eq', desc[1], E))
        elif kind == 'div' and desc[1] > 0 and E % desc[1] == 0:
            checks.append(('div', desc[2], desc[1]))
        elif kind == 'ndiv' and desc[1] > 0 and E % desc[1] == 0:
            checks.append(('ndiv', desc[2], desc[1]))
        elif kind == 'cong' and desc[2] > 0 and E % desc[2] == 0:
            checks.append(('cong', desc[1], desc[2], desc[3] % desc[2]))
        elif kind == 'ncong' and desc[2] > 0 and E % desc[2] == 0:
            checks.append(('ncong', desc[1], desc[2], desc[3] % desc[2]))
        elif kind == 'gcd':
            rel = tuple(p for p in primes if desc[3] % p != 0)
            if rel:
                checks.append(('gcd', desc[1], desc[2], rel))
        elif kind == 'gcdvar':
            if primes:
                checks.append(('gcdvar', desc[1], desc[2], desc[3], primes))
        elif kind == 'vardiv':
            if prime_powers:
                checks.append(('vardiv', desc[1], desc[2], prime_powers))
        elif kind == 'vardiv_const':
            residues = _divisor_residues(desc[2], E) if desc[2] else None
            if residues is not None:
                checks.append(('vardiv_const', desc[1], residues, E))
        elif kind == 'vdiv' and desc[2] >= 2 and E % desc[2] == 0:
            checks.append(('vdiv', desc[1], desc[2]))
        elif kind == 'vndiv' and desc[2] >= 2 and E % desc[2] == 0:
            checks.append(('vndiv', desc[1], desc[2]))
        # 其余（不可判定或未知种类）弱化忽略。
    return checks


def _check_ok(check, env):
    kind = check[0]
    if kind == 'never':
        return False
    if kind == 'eq':
        return eval_mod(check[1], env, check[2]) == 0
    if kind == 'div':
        return eval_mod(check[1], env, check[2]) == 0
    if kind == 'ndiv':
        return eval_mod(check[1], env, check[2]) != 0
    if kind == 'cong':
        return eval_mod(check[1], env, check[2]) == check[3]
    if kind == 'ncong':
        return eval_mod(check[1], env, check[2]) != check[3]
    if kind == 'gcd':
        return all(eval_mod(check[1], env, p) != 0 or eval_mod(check[2], env, p) != 0
                   for p in check[3])
    if kind == 'gcdvar':
        return all(not (eval_mod(check[1], env, p) == 0
                        and eval_mod(check[2], env, p) == 0)
                   or eval_mod(check[3], env, p) == 0 for p in check[4])
    if kind == 'vardiv':
        return all(eval_mod(check[1], env, q) != 0 or eval_mod(check[2], env, q) == 0
                   for q in check[3])
    if kind == 'vardiv_const':
        return eval_mod(check[1], env, check[3]) in check[2]
    if kind == 'vdiv':
        return eval_mod(check[1], env, check[2]) == 0
    if kind == 'vndiv':
        return eval_mod(check[1], env, check[2]) != 0
    return True


def legal_assignments(descriptors, enum_modulus, var_names, *, deadline=None,
                      max_assignments=MAX_ENUM_ASSIGNMENTS,
                      max_modulus=MAX_ENUM_MODULUS):
    """枚举满足全部可判定描述符的 (Z/E)^|vars| 赋值；超预算抛 BudgetExceeded。"""
    var_names = tuple(var_names)
    if not cost_ok(enum_modulus, len(var_names), max_assignments=max_assignments,
                   max_modulus=max_modulus):
        raise BudgetExceeded('剩余类枚举成本超上限')
    if deadline is not None and time.monotonic() > deadline:
        raise BudgetExceeded('枚举超过截止时间')
    checks = _prepare_checks(descriptors, enum_modulus, set(var_names))
    legal = []
    seen = 0
    for values in _product(range(enum_modulus), repeat=len(var_names)):
        seen += 1
        if deadline is not None and seen % 1024 == 0 and time.monotonic() > deadline:
            raise BudgetExceeded('枚举超过截止时间')
        env = dict(zip(var_names, values))
        if all(_check_ok(check, env) for check in checks):
            legal.append(env)
    return legal


def env_ok(env, descriptors, enum_modulus):
    return all(_check_ok(check, env)
               for check in _prepare_checks(descriptors, enum_modulus, set(env)))


def flatten_q(gamma):
    """展平为 [(node, negated)]：And 展开，单层否定只对 Atom/Predicate 生效。

    前提下标以此展平序列为准（qresidue 节点的 premises 即此口径）。
    """
    if isinstance(gamma, (Atom, Predicate, Not, And)):
        items = [gamma]
    elif isinstance(gamma, (tuple, list)):
        items = list(gamma)
    else:
        raise ValueError('gamma 应为公式序列或单个公式')
    flat = []

    def walk(node, neg):
        if isinstance(node, And) and not neg:
            walk(node.left, False)
            walk(node.right, False)
        elif isinstance(node, Not):
            if isinstance(node.sub, (Atom, Predicate, Not)):
                walk(node.sub, not neg)
        elif isinstance(node, (Atom, Predicate)):
            flat.append((node, neg))

    for item in items:
        walk(item, False)
    return flat


def extract_q(gamma):
    """从 qformula AST 提取描述符、约束变量、上下文整数、前提与候选多项式。"""
    items = flatten_q(gamma)
    descriptors = []
    premise_set = set()
    constraint_vars = set()
    context_ints = []
    candidates = {}
    all_vars = []

    def note_var(v):
        if v not in all_vars:
            all_vars.append(v)

    def note_candidate(poly):
        poly = {k: Fraction(v) for k, v in poly.items() if v}
        if not poly or set(poly) <= {''} or poly_terms(poly) is None:
            return
        candidates[tuple(sorted(poly.items()))] = poly
        if len(poly) > 1:
            for key in poly:
                if key:
                    candidates[(key, Fraction(1))] = {key: Fraction(1)}

    def add_desc(idx, desc):
        descriptors.append(desc)
        premise_set.add(idx)
        constraint_vars.update(_descriptor_vars(desc))

    for idx, (node, neg) in enumerate(items):
        if isinstance(node, Atom):
            if not neg or node.op == '|':
                for v in poly_vars(node.p):
                    note_var(v)
                note_candidate(node.p)
            terms = poly_terms(node.p)
            if node.op == '|' and terms is not None and node.modulus > 0:
                if neg:
                    add_desc(idx, ('ndiv', node.modulus, terms))
                else:
                    add_desc(idx, ('div', node.modulus, terms))
                context_ints.append(node.modulus)
            elif not neg and node.op == '=' and terms is not None:
                add_desc(idx, ('eq', terms))
            continue
        # Predicate
        polys = [dict(p) for p in node.polys]
        if neg and node.name != 'divides':
            continue
        for p in polys:
            for v in poly_vars(p):
                note_var(v)
            note_candidate(p)
        terms = [poly_terms(p) for p in polys]
        if node.name == 'gcd' and len(polys) == 3 and not neg:
            a_t, b_t, t_t = terms
            c_val = const_int(polys[2])
            if a_t is not None and b_t is not None:
                if c_val is not None:
                    if c_val == 0:
                        add_desc(idx, ('eq', a_t))
                        add_desc(idx, ('eq', b_t))
                    elif c_val > 0:
                        add_desc(idx, ('gcd', a_t, b_t, c_val))
                        context_ints.append(c_val)
                    else:
                        add_desc(idx, ('never',))
                elif t_t is not None:
                    add_desc(idx, ('gcdvar', a_t, b_t, t_t))
                    add_desc(idx, ('vardiv', t_t, a_t))
                    add_desc(idx, ('vardiv', t_t, b_t))
        elif node.name == 'divides' and len(polys) >= 2:
            d_t, c_t = terms[0], terms[1]
            d_const = const_int(polys[0])
            if d_const is not None:
                if neg:
                    if d_const != 0 and c_t is not None:
                        add_desc(idx, ('ndiv', abs(d_const), c_t))
                        context_ints.append(abs(d_const))
                elif d_const > 0:
                    if c_t is not None:
                        add_desc(idx, ('div', d_const, c_t))
                        context_ints.append(d_const)
                elif d_const < 0:
                    if c_t is not None:
                        add_desc(idx, ('div', -d_const, c_t))
                        context_ints.append(-d_const)
                elif c_t is not None:  # 除数 0：0|C 等价 C=0
                    add_desc(idx, ('eq', c_t))
            elif not neg and d_t is not None and c_t is not None:
                add_desc(idx, ('vardiv', d_t, c_t))
                c_const = const_int(polys[1])
                if c_const:
                    add_desc(idx, ('vardiv_const', d_t, c_const))
                    context_ints.append(abs(c_const))
    for v in all_vars:
        note_candidate(mono(v))
    return {
        'items': items,
        'descriptors': descriptors,
        'constraint_vars': constraint_vars,
        'context_ints': context_ints,
        'premises': sorted(premise_set),
        'candidates': candidates,
        'all_vars': all_vars,
    }


def candidate_moduli(context_ints, *, deadline=None):
    """默认模数 + 上下文整数本身/素因子 p 与 p²/素数幂，并与上下文整数取 lcm 闭包。

    上下文整数任意大时只做有界试除：上限内找到的素因子 p 加入 p 与
    p²（不超过枚举模数上限），未分尽的剩余因子安全忽略；deadline
    经过时停止处理后续上下文整数，返回已收集的候选集。
    """
    base = set(DEFAULT_MODULI)
    ctx = set()
    for d in context_ints:
        if deadline is not None and time.monotonic() > deadline:
            break
        if type(d) is int and d >= 2:
            ctx.add(d)
            if d <= MAX_ENUM_MODULUS:
                base.add(d)
            factors, _remainder = _factorize_bounded(d)
            for p, e in factors.items():
                if p <= MAX_ENUM_MODULUS:
                    base.add(p)
                if p * p <= MAX_ENUM_MODULUS:
                    base.add(p * p)
                pe = _pow_capped(p, e, MAX_ENUM_MODULUS)
                if pe <= MAX_ENUM_MODULUS:
                    base.add(pe)
    out = set(base)
    for d in ctx:
        for b in list(base):
            v = lcm_int(d, b)
            if 2 <= v <= MAX_ENUM_MODULUS:
                out.add(v)
    return sorted(out)


def _atom_implies(big, small):
    """big（'|' 原子）是否蕴含 small：模数倍数关系 + 常数差可被小模整除。"""
    if not (isinstance(big, Atom) and isinstance(small, Atom)
            and big.op == '|' and small.op == '|'
            and big.modulus % small.modulus == 0):
        return False
    diff = add(dict(big.p), dict(small.p), -1)
    if not set(diff) <= {''}:
        return False
    c = diff.get('', Fraction(0))
    return c.denominator == 1 and int(c) % small.modulus == 0


def analyze(gamma, domain, *, deadline=None, max_assignments=None):
    """同余剪枝+事实回流入口，见模块 docstring。

    max_assignments 控制本次调用累计枚举量：超出预算的枚举被跳过，
    预算内已算出的合法晋升/矛盾保留；坏 gamma 返回 (None, ())。
    """
    if max_assignments is None:
        budget_total = ANALYZE_MAX_TOTAL_ASSIGNMENTS
    elif type(max_assignments) is int and max_assignments >= 0:
        budget_total = max_assignments
    else:
        raise ValueError('max_assignments 必须为非负整数或 None')
    if domain not in _INTEGER_DOMAINS:
        return (None, ())
    try:
        info = extract_q(gamma)
    except (ValueError, TypeError, KeyError, AttributeError):
        return (None, ())
    descriptors = info['descriptors']
    if not descriptors:
        return (None, ())
    constraint_vars = info['constraint_vars']
    premises = info['premises']
    moduli = candidate_moduli(info['context_ints'], deadline=deadline)
    cache = {}
    total = 0

    def legal_for(enum_modulus, var_tuple):
        # 返回合法赋值列表；预算外/超限/过期返回 None 表示“跳过本次枚举”，
        # 不抛异常、不抹掉已收集结果（同一次调用内 total 只增，故可缓存跳过）。
        nonlocal total
        key = (enum_modulus, var_tuple)
        if key in cache:
            return cache[key]
        cost = _enum_cost(enum_modulus, len(var_tuple), MAX_ENUM_ASSIGNMENTS)
        if cost is None or enum_modulus > MAX_ENUM_MODULUS:
            cache[key] = None
            return None
        if deadline is not None and time.monotonic() > deadline:
            cache[key] = None
            return None
        if total + cost > budget_total:
            cache[key] = None
            return None
        total += cost
        try:
            legal = legal_assignments(descriptors, enum_modulus, var_tuple,
                                      deadline=deadline)
        except BudgetExceeded:
            legal = None
        cache[key] = legal
        return legal

    def _kept(collected_items):
        kept_items = []
        for i, (goal, node) in enumerate(collected_items):
            redundant = any(
                j != i and _atom_implies(other, goal)
                and (other.modulus > goal.modulus
                     or (other.modulus == goal.modulus and j < i))
                for j, (other, _n) in enumerate(collected_items))
            if not redundant:
                kept_items.append((goal, node))
        kept_items.sort(key=lambda item: (-item[0].modulus, repr(item[0].poly)))
        return tuple(kept_items)

    collected = []
    cvars = tuple(sorted(constraint_vars))
    for enum_modulus in moduli:
        legal = legal_for(enum_modulus, cvars)
        if legal is not None and not legal:
            clash = {'rule': 'residue_clash', 'enum_modulus': enum_modulus,
                     'vars': list(cvars), 'premises': list(premises)}
            return (clash, ())
    existing = [node for node, neg in info['items']
                if not neg and isinstance(node, Atom) and node.op == '|']
    eq_keys = {tuple(sorted(node.p.items())) for node, neg in info['items']
               if not neg and isinstance(node, Atom) and node.op == '='}
    # 晋升只用覆盖全部整除/非整除模数的枚举模数（“非空全集”口径与 verify 一致）。
    required = 1
    for desc in descriptors:
        if desc[0] in ('div', 'ndiv'):
            required = lcm_int(required, desc[1])
    promo_moduli = sorted({
        e for e in (lcm_int(required, m) for m in moduli)
        if 2 <= e <= MAX_ENUM_MODULUS})
    seen = set()
    for enum_modulus in promo_moduli:
        for poly_key, poly in info['candidates'].items():
            if poly_key in eq_keys:
                continue  # 等式多项式本身的平凡整除无回流价值
            cand_vars = tuple(sorted(constraint_vars | set(poly_vars(poly))))
            legal = legal_for(enum_modulus, cand_vars)
            if not legal:
                continue
            terms = poly_terms(poly)
            if terms is None:
                continue
            for d in divisors_descending(enum_modulus):
                residues = {eval_mod(terms, env, d) for env in legal}
                if len(residues) != 1:
                    continue
                r = next(iter(residues))
                goal_poly = add(poly, {'': Fraction(1)}, weight=-r) if r else dict(poly)
                goal = atom(goal_poly, '|', d)
                if goal in seen or any(_atom_implies(e, goal) for e in existing):
                    continue
                seen.add(goal)
                node = {'rule': 'residue_fact',
                        'poly': {k: str(Fraction(v)) for k, v in sorted(poly.items())},
                        'modulus': d, 'residue': r,
                        'enum_modulus': enum_modulus,
                        'vars': list(cand_vars), 'premises': list(premises)}
                collected.append((goal, node))
    return (None, _kept(collected))


# ---------------- NT 事实描述符（ntkernel._apply_mod_enum 复用） ----------------

def _nt_poly(data):
    if not isinstance(data, dict):
        return None
    out = {}
    try:
        for k, v in data.items():
            fv = Fraction(v)
            if fv:
                out[str(k)] = fv
    except (TypeError, ValueError, ZeroDivisionError):
        return None
    return out


def nt_descriptors(filter_facts):
    """把 NT 事实 dict 列表编译为描述符，与 ntcheck._make_filter_descriptors 同口径。

    变量除数的 divides/not_divides（含 divides(a,1)）、not_congruent、
    valuation_mod 在 NT 层一律弱化忽略（ntcheck 亦然）；q 侧的变量整除
    必要条件只在 extract_q 中使用。valuation 的 prime 必须经有界判素
    （prime=0/-2/合数/bool 一律跳过）。
    """
    descriptors = []
    for fact in filter_facts or ():
        try:
            kind = fact.get('kind')
            if kind == 'congruent':
                terms = poly_terms(_nt_poly(fact['expr']) or {})
                m = int(fact['modulus'])
                if terms is not None and m > 0:
                    descriptors.append(('cong', terms, m, int(fact['residue']) % m))
            elif kind in ('divides', 'not_divides'):
                expr = _nt_poly(fact['expr'])
                divisor = _nt_poly(fact['divisor'])
                e_terms = poly_terms(expr or {})
                d_const = const_int(divisor or {})
                if d_const is not None and d_const != 0 and e_terms is not None:
                    name = 'div' if kind == 'divides' else 'ndiv'
                    descriptors.append((name, abs(d_const), e_terms))
                # 变量除数：与 ntcheck 一致弱化忽略。
            elif kind in ('coprime', 'gcd_eq'):
                if kind == 'gcd_eq':
                    val = const_int(_nt_poly(fact['value']) or {})
                    if val != 1:
                        continue
                a_t = poly_terms(_nt_poly(fact['a']) or {})
                b_t = poly_terms(_nt_poly(fact['b']) or {})
                if a_t is not None and b_t is not None:
                    descriptors.append(('gcd', a_t, b_t, 1))
            elif kind in ('valuation_ge', 'valuation_eq'):
                prime_raw = fact['prime']
                if type(prime_raw) is bool:
                    continue
                prime = int(prime_raw)
                if not is_prime_bounded(prime):
                    continue
                terms = poly_terms(_nt_poly(fact['expr']) or {})
                if terms is None:
                    continue
                bound = int(fact['bound'])
                if kind == 'valuation_ge':
                    if bound >= 1:
                        descriptors.append(('vdiv', terms, prime))
                elif bound >= 0:
                    descriptors.append(('vndiv' if bound == 0 else 'vdiv', terms, prime))
            # valuation_mod 等其余种类在剩余类层不可判定，弱化忽略。
        except (KeyError, TypeError, ValueError, ZeroDivisionError):
            continue
    return descriptors


def nt_legal_tuples(eq_polys, variables, modulus, filter_facts=(), *, deadline=None,
                    max_assignments=200000):
    """枚举满足等式多项式与过滤事实必要条件的剩余类赋值（ntkernel 复用入口）。"""
    variables = list(variables)
    varset = set(variables)
    descriptors = []
    for poly in eq_polys or ():
        terms = poly_terms(poly)
        if terms is not None and _descriptor_vars(('eq', terms)) <= varset:
            descriptors.append(('eq', terms))
    descriptors.extend(
        d for d in nt_descriptors(filter_facts) if _descriptor_vars(d) <= varset)
    # 枚举模数上限不因 variables 为空/少而放宽：超上限一律 BudgetExceeded。
    return legal_assignments(
        descriptors, modulus, variables, deadline=deadline,
        max_assignments=max_assignments,
        max_modulus=MAX_ENUM_MODULUS)
