"""把正整数幂见证子证明接入显式存在命题。

只接受 ∃ 前缀加等式合取的结论、单个正系数等式前提，以及 gcd/奇偶前提；
自动发现只依赖给定方程与条件，核验只逐步重放既有核验器，不做枚举搜索。
"""
from __future__ import annotations

import re
from fractions import Fraction
from itertools import permutations

from .algebra import Equation, Term, var
from .facts import Coprime, InvalidProof, Parity, State, saturate
from .qformula import And, Atom, Exists, parse_formula, split_given

_RULES = frozenset('EQ DIV POW GCD COP MOD CASE ORD MIN'.split())
_GCD_RE = re.compile(r'^gcd\s*\(\s*([A-Za-z])\s*,\s*([A-Za-z])\s*\)\s*=\s*1$')
_MAX_GIVEN_LEN = 2048
_MAX_GIVEN_PARTS = 9


def _mono_term(mono, coeff):
    factors = []
    for ch in mono:
        if factors and factors[-1][0] == ch:
            factors[-1] = (ch, factors[-1][1] + 1)
        else:
            factors.append((ch, 1))
    return Term(tuple(factors), int(coeff))


def _atom_to_equation(node):
    """把等式原子多项式转为正系数单右项等式；翻转书写方向视为同一等式。"""
    if not isinstance(node, Atom) or node.op != '=':
        raise ValueError('这里需要等式')
    items = node.p
    if not items or any(v.denominator != 1 for v in items.values()):
        raise ValueError('等式系数必须是整数')
    negatives = [k for k, v in items.items() if v < 0]
    positives = [k for k, v in items.items() if v > 0]
    if len(negatives) == 1 and positives:
        rhs_key, sign = negatives[0], 1
    elif len(positives) == 1 and negatives:
        rhs_key, sign = positives[0], -1
    else:
        raise ValueError('等式必须能写成正系数单右项形式')
    lhs = tuple(_mono_term(k, sign * v) for k, v in sorted(items.items()) if k != rhs_key)
    if not lhs:
        raise ValueError('等式缺少左项')
    return Equation(lhs, _mono_term(rhs_key, abs(items[rhs_key])))


def _allowed_source_shape(eq):
    """只接受幂和（两项幂和等于一项幂）或单项积（单个乘积项等于一项幂）。"""
    if eq.powers is not None:
        return all(e >= 2 for _, e in eq.powers)
    if len(eq.lhs) == 1 and len(eq.rhs.factors) == 1 and eq.rhs.factors[0][1] >= 2:
        lhs = eq.lhs[0]
        return len(lhs.factors) >= 2 and all(e == 1 for _n, e in lhs.factors)
    return False


def _parse_given(given):
    """返回 (源等式, 互素对, 奇偶事实, 给定变量顺序)。多于一个方程或未知条件即拒绝。"""
    if not isinstance(given, str) or not given.strip():
        raise ValueError('需要给定方程与条件')
    if len(given) > _MAX_GIVEN_LEN:
        raise ValueError('已知条件过长')
    equations, coprimes, parities, given_vars = [], [], [], []

    def note(v):
        if v not in given_vars:
            given_vars.append(v)

    parts = split_given(given)
    if len(parts) > _MAX_GIVEN_PARTS:
        raise ValueError(f'已知条件最多 {_MAX_GIVEN_PARTS} 条')
    for part in parts:
        m = _GCD_RE.match(part)
        if m:
            a, b = m.group(1), m.group(2)
            if a == b:
                raise ValueError('gcd 的两个变量不能相同')
            coprimes.append((a, b))
            note(a)
            note(b)
            continue
        node = parse_formula(part)
        if isinstance(node, Atom) and node.op == '|':
            if node.modulus != 2:
                raise ValueError('只支持模 2 的奇偶条件')
            keys = set(node.p)
            vs = {c for k in keys for c in k}
            if len(vs) != 1 or not keys <= (vs | {''}):
                raise ValueError('奇偶条件只能含一个变量至一次')
            v = next(iter(vs))
            if node.p.get(v) != 1 or node.p.get('', Fraction(0)) not in (Fraction(0), Fraction(1), Fraction(-1)):
                raise ValueError('奇偶条件只能是 2|v、2|v-1 或 2|v+1 的形式')
            bit = 0 if node.p.get('', Fraction(0)) == 0 else 1
            if (v, 1 - bit) in parities:
                raise ValueError(f'{v} 的奇偶条件冲突')
            parities.append((v, bit))
            note(v)
            continue
        if isinstance(node, Atom) and node.op == '=':
            eq = _atom_to_equation(node)
            if not _allowed_source_shape(eq):
                raise ValueError('只支持幂和等式或单项积等式')
            equations.append(eq)
            for v in sorted(eq.names):
                note(v)
            continue
        raise ValueError(f'不支持的已知条件：{part}')
    if len(equations) != 1:
        raise ValueError('这里需要恰好一个给定等式')
    return equations[0], coprimes, parities, given_vars


def _parse_goal(goal, given_vars):
    """返回 (见证变量, 等式合取)。只接受 ∃ 前缀与等式合取，不允许其他量词混入。"""
    if not isinstance(goal, str) or not goal.strip():
        raise ValueError('结论不能为空')
    node = parse_formula(goal)
    witnesses = []
    while isinstance(node, Exists):
        if node.var in given_vars:
            raise ValueError(f'见证变量 {node.var} 与给定变量同名，会造成捕获')
        witnesses.append(node.var)
        node = node.body
    if not witnesses:
        raise ValueError('结论必须以 ∃ 开头')

    conjunct_nodes = []

    def flatten(f):
        if isinstance(f, And):
            flatten(f.left)
            flatten(f.right)
        else:
            conjunct_nodes.append(f)

    flatten(node)
    conjuncts = [_atom_to_equation(c) for c in conjunct_nodes]
    allowed = set(given_vars) | set(witnesses)
    used = set()
    for eq in conjuncts:
        if not set(eq.names) <= allowed:
            extra = sorted(set(eq.names) - allowed)
            raise ValueError(f'结论含有未给定的自由变量：{extra}')
        used |= set(eq.names)
    if not all(w in used for w in witnesses):
        raise ValueError('每个见证变量必须出现在结论等式中')
    return witnesses, conjuncts


def _build_state(source_eq, coprimes, parities, reserved):
    state = State(source_eq, _RULES, reserved=tuple(sorted(reserved)))
    for a, b in coprimes:
        state.add(Coprime(a, b), 'COP', 1)
    for v, bit in parities:
        state.add(Parity(v, bit), 'CASE', 1)
    saturate(state)
    return state


def _eq_match(a, b):
    if a == b:
        return True
    if len(a.lhs) == 1 and b.lhs == (a.rhs,) and b.rhs == a.lhs[0]:
        return True
    return len(b.lhs) == 1 and a.lhs == (b.rhs,) and a.rhs == b.lhs[0]


def _find_bijection(new_facts, roots, witnesses, conjuncts):
    """搜索侧：寻找实际的根→见证双射；找到返回该双射，找不到返回 None。

    同一新事实可被多个合取项重复使用。
    """
    if len(roots) != len(witnesses) or len(set(witnesses)) != len(witnesses):
        return None
    for perm in permutations(witnesses):
        mapping = dict(zip(roots, perm))
        if _check_bijection(new_facts, mapping, roots, witnesses, conjuncts):
            return mapping
    return None


def _check_bijection(new_facts, bijection, roots, witnesses, conjuncts):
    """核验侧：只检查已保存双射与各等式成立，不枚举、不回溯。"""
    if not isinstance(bijection, dict):
        return False
    if set(bijection) != set(roots) or set(bijection.values()) != set(witnesses):
        return False
    if len(roots) != len(witnesses):
        return False
    rename = {r: var(w) for r, w in bijection.items()}
    renamed = [f.replace(rename) for f in new_facts if isinstance(f, Equation)]
    return all(any(_eq_match(fact, c) for fact in renamed) for c in conjuncts)


def _prepare(goal, given):
    source_eq, coprimes, parities, given_vars = _parse_given(given)
    witnesses, conjuncts = _parse_goal(goal, given_vars)
    state = _build_state(source_eq, coprimes, parities, set(given_vars) | set(witnesses))
    return state, witnesses, conjuncts


def try_prove(goal, given, domain):
    """自动发现幂见证并匹配结论；任何不符返回 None。"""
    try:
        if domain != 'positive':
            return None
        state, witnesses, conjuncts = _prepare(goal, given)
        from .power_witness import discover
        evidence = discover(state, 1)
        if evidence is None:
            return None
        from .power_check import realize
        child = realize(state, 1, evidence)
        roots = [entry['root'] for entry in evidence['factors']]
        new_facts = [rec.fact for rec in child.records[len(state.records):]]
        bijection = _find_bijection(new_facts, roots, witnesses, conjuncts)
        if bijection is None:
            return None
        return {'kind': 'roots', 'source': 1, 'evidence': evidence,
                'witnesses': list(witnesses), 'roots': list(roots),
                'bijection': bijection}
    except (ValueError, TypeError, KeyError, AttributeError, IndexError,
            ArithmeticError, RecursionError):
        return None


def verify(goal, proof, given, domain):
    """独立重放：由题面绑定 State 后逐步核验证据，不枚举、不调用发现端。"""
    try:
        if domain != 'positive':
            raise ValueError('幂见证接入只接受 positive 变量范围')
        if not isinstance(proof, dict) or set(proof) != {'kind', 'source', 'evidence', 'witnesses', 'roots', 'bijection'}:
            raise ValueError('证明节点字段不合法')
        if proof['kind'] != 'roots' or type(proof['source']) is not int or proof['source'] != 1:
            raise ValueError('证明节点与题面不匹配')
        state, witnesses, conjuncts = _prepare(goal, given)
        if proof['witnesses'] != witnesses:
            raise ValueError('证明中的见证变量与结论不符')
        from .power_check import realize
        child = realize(state, 1, proof['evidence'])
        roots = [entry['root'] for entry in proof['evidence']['factors']]
        if proof['roots'] != roots:
            raise ValueError('证明中的根变量与证据不符')
        new_facts = [rec.fact for rec in child.records[len(state.records):]]
        if not _check_bijection(new_facts, proof['bijection'], roots, witnesses, conjuncts):
            raise ValueError('保存的双射与新事实逐项不匹配')
        return True
    except InvalidProof as error:
        raise ValueError(str(error)) from None
    except ValueError:
        raise
    except (TypeError, KeyError, AttributeError, IndexError,
            ArithmeticError, RecursionError) as error:
        raise ValueError(f'幂见证证据无法核验：{error}') from None
