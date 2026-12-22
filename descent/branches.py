"""prove 与递降分支的 NT 同余适配层（剪枝 + 唯一事实回流）。

数学依据：整数类域中多项式的值模 m 只取决于变量的剩余类。对前提中
等式、常数整除、gcd 等必要同余条件做有限全枚举得到合法剩余类集合：
集合为空则前提在整数赋值下矛盾（clash）；某整系数多项式在全部合法
情形下余数模 d 唯一为 r，则 d | (poly - r)（promotion）。两条结论都
只用带余除法与剩余类全覆盖，属于初等规则。

适用条件：domain 为 integer/natural/positive；调用方须启用 MOD 或
RESIDUE/NTRES（禁用项在各入口先行检查，本层不绕过）。

本层不产生证明步骤：返回的 clash/promotion 必须先经 qcheck 独立
重放（_Verifier 按节点规则重算，如 residue_fact/residue_clash 重算
枚举）才被采用，核验不通过的节点逐项丢弃。不吞 analyze 的异常：
调用方传入合法 gamma/domain，编程错误直接暴露。

递降 saturate 不走完整 analyze：local_analysis 按模数升序、累计
枚举量上限 LOCAL_BUDGET（每局部上下文）、按 gamma 元组 lru_cache，
只收集奇偶推广与第一个空集 clash；同一合法集复用于两者，避免双
枚举。完整 analyze_gamma 只供 prover 一次性引导（max_assignments 界）。
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache

from . import ntresidue
from .qformula import Atom, FalseF, atom, free_vars, predicate
from .statement import SUM_NAMES, mono

INTEGER_DOMAINS = frozenset(('integer', 'natural', 'positive'))
LOCAL_BUDGET = 512


def _params(gamma):
    out = []
    for f in gamma:
        for v in free_vars(f):
            if v not in out:
                out.append(v)
    return tuple(out)


def _verified(node, gamma, domain, goal):
    """独立重放一个 qcheck 节点；节点不合法（值/类型/字段错误）视为未通过。"""
    try:
        from .qcheck import _Verifier
        _Verifier(domain).verify_node(node, tuple(gamma), _params(gamma), goal)
        return True
    except (ValueError, TypeError, KeyError, AttributeError):
        return False


def analyze_gamma(gamma, domain, *, deadline=None, accept=None, max_assignments=None):
    """完整 analyze 并逐项独立核验，返回 (clash, promotions)。"""
    if domain not in INTEGER_DOMAINS:
        return None, []
    gamma = tuple(gamma)
    raw_clash, raw = ntresidue.analyze(
        gamma, domain, deadline=deadline, max_assignments=max_assignments)
    if raw_clash is not None and isinstance(raw_clash, dict) \
            and _verified(raw_clash, gamma, domain, FalseF()):
        return raw_clash, []
    promotions, seen = [], set()
    for item in raw:
        goal, node = item
        if not isinstance(goal, Atom) or goal.op != '|' or goal.modulus < 2 \
                or not isinstance(node, dict) or goal in seen:
            continue
        if accept is not None and not accept(goal):
            continue
        if _verified(node, gamma, domain, goal):
            seen.add(goal)
            promotions.append((goal, node))
    return None, promotions


def _cost_capped(enum_modulus, n_vars, cap):
    total = 1
    for _ in range(n_vars):
        total *= enum_modulus
        if total > cap:
            return None
    return total


@lru_cache(maxsize=4096)
def _local_analysis_cached(gamma, domain, budget):
    info = ntresidue.extract_q(gamma)
    descriptors = info['descriptors']
    if not descriptors:
        return None, ()
    cvars = tuple(sorted(info['constraint_vars']))
    premises = list(info['premises'])
    spent, promotions, seen = 0, [], set()
    for enum_modulus in sorted(ntresidue.candidate_moduli(info['context_ints'])):
        cost = _cost_capped(enum_modulus, len(cvars), budget)
        if cost is None or spent + cost > budget:
            break
        spent += cost
        legal = ntresidue.legal_assignments(descriptors, enum_modulus, cvars)
        if not legal:
            node = {'rule': 'residue_clash', 'enum_modulus': enum_modulus,
                    'vars': list(cvars), 'premises': premises}
            if _verified(node, gamma, domain, FalseF()):
                return node, ()
            continue
        if enum_modulus % 2:
            continue
        for name in cvars:
            bits = {env[name] & 1 for env in legal}
            if len(bits) != 1:
                continue
            bit = bits.pop()
            poly = {name: Fraction(1)}
            if bit:
                poly[''] = Fraction(-1)
            goal = atom(poly, '|', 2)
            if goal in seen:
                continue
            node = {'rule': 'residue_fact', 'poly': {name: '1'}, 'modulus': 2,
                    'residue': bit, 'enum_modulus': enum_modulus,
                    'vars': list(cvars), 'premises': premises}
            if _verified(node, gamma, domain, goal):
                seen.add(goal)
                promotions.append((goal, node))
    return None, tuple(promotions)


def local_analysis(gamma, domain, *, budget=LOCAL_BUDGET):
    """递降局部上下文的有界分析：(clash, 奇偶 promotions)，按 gamma 缓存。"""
    if domain not in INTEGER_DOMAINS:
        return None, ()
    return _local_analysis_cached(tuple(gamma), domain, budget)


def clash_node_at(gamma, domain, enum_modulus):
    """在指定模数下独立核验 residue_clash 节点；合法集非空或超限返回 None。"""
    if domain not in INTEGER_DOMAINS or type(enum_modulus) is not int \
            or not 2 <= enum_modulus <= ntresidue.MAX_ENUM_MODULUS:
        return None
    gamma = tuple(gamma)
    info = ntresidue.extract_q(gamma)
    if not info['descriptors']:
        return None
    cvars = tuple(sorted(info['constraint_vars']))
    if not ntresidue.cost_ok(enum_modulus, len(cvars)):
        return None
    legal = ntresidue.legal_assignments(info['descriptors'], enum_modulus, cvars)
    if legal:
        return None
    node = {'rule': 'residue_clash', 'enum_modulus': enum_modulus,
            'vars': list(cvars), 'premises': list(info['premises'])}
    return node if _verified(node, gamma, domain, FalseF()) else None


def gamma_from_facts(facts):
    """statement.Fact 序列 -> qformula gamma；含求和符号等不可表达者跳过。"""
    gamma = []
    for fact in facts:
        if isinstance(fact, Atom):
            gamma.append(fact)
            continue
        p = getattr(fact, 'p', None)
        if not isinstance(p, dict) or set(''.join(p)) & set(SUM_NAMES):
            continue
        gamma.append(atom(p, fact.op, fact.modulus))
    return tuple(gamma)


def _equation_poly(eq):
    out = {}
    for factors, coeff in eq.polynomial().items():
        key = ''.join(name * exp for name, exp in factors)
        out[key] = Fraction(coeff)
    return out


def state_gamma(state):
    """递降 State -> (gamma, refs)，refs 与 gamma 一一对应（记录编号）。

    只翻译可无损弱化表达的事实：等式、互素/公因数、奇偶、整除与
    互素素数。Value/Representation/Conflict 跳过（弱化安全），无法
    表达的推广不在此丢弃：它们在 prover 层以 statement.Fact 回流。
    """
    from .facts import Common, Coprime, Equation, Parity
    from .forms import Multiple, PrimeTo

    gamma, refs = [], []
    for i, rec in enumerate(state.records, 1):
        fact = rec.fact
        if isinstance(fact, Equation):
            gamma.append(atom(_equation_poly(fact), '='))
        elif isinstance(fact, Coprime):
            gamma.append(predicate('gcd', mono(fact.a), mono(fact.b), {'': Fraction(1)}))
        elif isinstance(fact, Common):
            gamma.append(predicate('gcd', mono(fact.a), mono(fact.b), mono(fact.d)))
        elif isinstance(fact, Parity):
            p = {fact.name: Fraction(1)}
            if fact.bit:
                p[''] = Fraction(-1)
            gamma.append(atom(p, '|', 2))
        elif isinstance(fact, Multiple):
            gamma.append(atom(mono(fact.name), '|', fact.prime))
        elif isinstance(fact, PrimeTo):
            gamma.append(predicate('gcd', mono(fact.name), {'': Fraction(fact.prime)},
                                    {'': Fraction(1)}))
        else:
            continue
        refs.append(i)
    return tuple(gamma), tuple(refs)


def nt_applicable(state):
    """先在原生记录上估算最小枚举量，超预算的分支无需构造公式。

    递降的长变量名不能直接拼进单字符单项式，否则会把一个变量误作乘积。
    不可无损翻译时仅跳过本战术，原有递降规则仍可继续。
    """
    from .facts import Common, Coprime, Equation, Parity
    from .forms import Multiple, PrimeTo

    names = set()
    for rec in state.records:
        fact = rec.fact
        if isinstance(fact, Equation):
            names.update(fact.names)
        elif isinstance(fact, Coprime):
            names.update((fact.a, fact.b))
        elif isinstance(fact, Common):
            names.update((fact.a, fact.b, fact.d))
        elif isinstance(fact, (Parity, Multiple, PrimeTo)):
            names.add(fact.name)
        if len(names) >= LOCAL_BUDGET.bit_length():
            return False
    return all(len(n) == 1 and n.isascii() and n.isalpha() for n in names)


def parity_from_atom(goal):
    """偶数模 m | (x + c)（整数 c）-> Parity(x, (-c) mod 2)：m 的倍数
    投影到模 2 仍成立。其余推广无法用递降 State 的事实类型表达，
    返回 None（prover 层仍可经 Fact 回流）。"""
    if not isinstance(goal, Atom) or goal.op != '|' or goal.modulus % 2:
        return None
    p = goal.p
    names = {c for k in p for c in k if c != ''}
    if len(names) != 1:
        return None
    name, = names
    if p.get(name) != 1 or set(p) - {name, ''}:
        return None
    const = p.get('', Fraction(0))
    if const.denominator != 1:
        return None
    from .facts import Parity
    return Parity(name, int(-const) % 2)
