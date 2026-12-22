"""通用同余晋升：由等式、常数整除与 gcd=1 等必要条件筛剩余类。

promote 在指定模数下枚举全部合法剩余类（成本有硬上限），多项式在
所有合法情形下余数唯一时产出 ``modulus | (poly - residue)`` 原子。
verify 只重算节点声明的枚举模数，不采样、不调用搜索端；合法集合
为空时绝不晋升。所有过滤条件都是整数赋值下的真实必要条件：
等式模 E、常数整除模其除数、gcd 条件仅排除与枚举模数共享的素数
（p | E 且 p 同时整除两式则与 gcd 值矛盾）。
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import product as _product
from math import gcd

from .qformula import And, Atom, Predicate, atom, check_domain, poly_from_json, poly_to_json, poly_vars
from .statement import add, checked, mono

MAX_ENUM_ASSIGNMENTS = 65536
MAX_ENUM_MODULUS = 4096
_INTEGER_DOMAINS = frozenset(('integer', 'natural', 'positive'))
_FIELDS = frozenset(('rule', 'poly', 'modulus', 'residue', 'enum_modulus', 'vars', 'premises'))


class _BudgetExceeded(Exception):
    pass


def _flatten(gamma):
    """And 展平、前提顺序稳定；Not 等其余复合式不参与剩余类过滤。"""
    if isinstance(gamma, (Atom, Predicate)):
        items = [gamma]
    elif isinstance(gamma, (tuple, list)):
        items = list(gamma)
    else:
        raise ValueError('gamma 应为公式序列或单个公式')

    flat = []

    def walk(node):
        if isinstance(node, And):
            walk(node.left)
            walk(node.right)
        elif isinstance(node, (Atom, Predicate)):
            flat.append(node)

    for item in items:
        walk(item)
    return flat


def _poly_terms(poly):
    """整数系数多项式 -> ((coeff, ((var, exp), ...)), ...)，否则 None。"""
    terms = []
    for key in sorted(poly):
        coeff = Fraction(poly[key])
        if coeff.denominator != 1:
            return None
        exps = tuple(sorted(Counter(key).items()))
        terms.append((int(coeff), exps))
    return tuple(terms)


def _const_value(poly):
    if set(poly) <= {''}:
        v = Fraction(poly.get('', Fraction(0)))
        if v.denominator == 1:
            return int(v)
    return None


def _eval_mod(terms, env, modulus):
    total = 0
    for coeff, exps in terms:
        value = coeff % modulus
        for name, exp in exps:
            value = value * pow(env[name], exp, modulus) % modulus
        total = (total + value) % modulus
    return total


def _prime_factors(n):
    out = []
    d = 2
    value = abs(int(n))
    while d * d <= value:
        if value % d == 0:
            out.append(d)
            while value % d == 0:
                value //= d
        d += 1 if d == 2 else 2
    if value > 1:
        out.append(value)
    return tuple(out)


def _extract(flat):
    """提取可用的剩余类约束与候选多项式；不可用条件只弱化（视为无约束）。"""
    constraints = []  # (gamma_index, kind, payload)
    candidates = {}
    all_vars = []

    def note_var(v):
        if v not in all_vars:
            all_vars.append(v)

    def note_candidate(poly):
        poly = {k: Fraction(v) for k, v in poly.items() if v}
        if not poly or set(poly) <= {''}:
            return
        if _poly_terms(poly) is None:
            return
        candidates[tuple(sorted(poly.items()))] = poly
        if len(poly) > 1:
            for key in poly:
                if key:
                    candidates[(key, Fraction(1))] = {key: Fraction(1)}

    for idx, node in enumerate(flat):
        if isinstance(node, Atom):
            poly = node.p
            for v in poly_vars(poly):
                note_var(v)
            note_candidate(poly)
            terms = _poly_terms(poly)
            if node.op == '=' and terms is not None:
                constraints.append((idx, 'eq', terms))
            elif node.op == '|' and terms is not None and node.modulus > 0:
                constraints.append((idx, 'div', (node.modulus, terms)))
        elif isinstance(node, Predicate):
            polys = []
            ok = True
            for raw in node.polys:
                if not isinstance(raw, dict):
                    ok = False
                    break
                try:
                    p = {k: Fraction(v) for k, v in raw.items() if v}
                except (TypeError, ValueError, ZeroDivisionError):
                    ok = False
                    break
                polys.append(p)
                for v in poly_vars(p):
                    note_var(v)
                note_candidate(p)
            if not ok or not polys:
                continue
            if node.name == 'gcd' and len(polys) == 3:
                a_terms = _poly_terms(polys[0])
                b_terms = _poly_terms(polys[1])
                c_poly = polys[2]
                c_val = _const_value(c_poly)
                if a_terms is not None and b_terms is not None and c_val is not None:
                    constraints.append((idx, 'gcd', (a_terms, b_terms, c_val)))
            elif node.name == 'divides' and len(polys) >= 2:
                divisor = _const_value(polys[0])
                terms = _poly_terms(polys[1])
                if divisor is not None and divisor > 0 and terms is not None:
                    constraints.append((idx, 'div', (divisor, terms)))
            # is_prime 等其余谓词不给出可判定剩余过滤，按无约束处理。
    for v in all_vars:
        note_candidate(mono(v))
    constraint_vars = set()
    for _idx, kind, payload in constraints:
        polys = []
        if kind == 'eq':
            polys = [payload]
        elif kind == 'div':
            polys = [payload[1]]
        elif kind == 'gcd':
            polys = [payload[0], payload[1]]
        for terms in polys:
            for _coeff, exps in terms:
                constraint_vars.update(name for name, _e in exps)
    constraint_moduli = [payload[0] for _i, kind, payload in constraints if kind == 'div']
    premises = sorted({idx for idx, _k, _p in constraints})
    return constraints, constraint_vars, constraint_moduli, premises, candidates


def _cost_ok(enum_modulus, n_vars):
    if enum_modulus > MAX_ENUM_MODULUS:
        return False
    total = 1
    for _ in range(n_vars):
        total *= enum_modulus
        if total > MAX_ENUM_ASSIGNMENTS:
            return False
    return True


def _legal_assignments(constraints, enum_modulus, var_names):
    """枚举 Z/enum_modulus 中满足全部必要过滤的赋值；超预算抛 _BudgetExceeded。"""
    if not _cost_ok(enum_modulus, len(var_names)):
        raise _BudgetExceeded('剩余类枚举成本超上限')
    primes = _prime_factors(enum_modulus)
    legal = []
    for values in _product(range(enum_modulus), repeat=len(var_names)):
        env = dict(zip(var_names, values))
        good = True
        for _idx, kind, payload in constraints:
            if kind == 'eq':
                if _eval_mod(payload, env, enum_modulus) != 0:
                    good = False
                    break
            elif kind == 'div':
                divisor, terms = payload
                if _eval_mod(terms, env, divisor) != 0:
                    good = False
                    break
            elif kind == 'gcd':
                a_terms, b_terms, c_val = payload
                for p in primes:
                    if c_val % p == 0:
                        continue
                    if _eval_mod(a_terms, env, p) == 0 and _eval_mod(b_terms, env, p) == 0:
                        good = False
                        break
                if not good:
                    break
        if good:
            legal.append(env)
    return legal


def _lcm(a, b):
    return a // gcd(a, b) * b if a and b else 0


def _divisors_descending(m):
    small = [d for d in range(2, m) if m % d == 0]
    return [m] + sorted(small, reverse=True)


def promote(gamma, domain, moduli=(2, 4, 8), *, target=None):
    """产出 (Atom('|'), node) 列表：多项式模数余数在合法情形下唯一。"""
    if domain not in _INTEGER_DOMAINS:
        return []
    try:
        flat = _flatten(gamma)
    except (ValueError, TypeError):
        return []
    constraints, constraint_vars, constraint_moduli, premises, candidates = _extract(flat)
    if target is not None:
        # 只搜当前整除目标所需的多项式，允许不同整数代表和多变量线性组合。
        if (not isinstance(target, Atom) or target.op != '|' or not poly_vars(target.p)
                or _poly_terms(target.p) is None or not 2 <= target.modulus <= MAX_ENUM_MODULUS):
            return []
        candidates = {target.poly: target.p}
        moduli = (target.modulus,) + tuple(m for m in moduli if m % target.modulus == 0)
    req = []
    for m in moduli:
        if type(m) is int and 2 <= m <= MAX_ENUM_MODULUS and m not in req:
            req.append(m)
    out = []
    seen_atoms = set()
    legal_cache = {}
    for m in req:
        enum_modulus = m
        for d in constraint_moduli:
            enum_modulus = _lcm(enum_modulus, d)
        if enum_modulus > MAX_ENUM_MODULUS:
            continue
        for poly in candidates.values():
            cand_vars = sorted(constraint_vars | set(poly_vars(poly)))
            key = (enum_modulus, tuple(cand_vars))
            if key not in legal_cache:
                try:
                    legal_cache[key] = _legal_assignments(constraints, enum_modulus, cand_vars)
                except _BudgetExceeded:
                    legal_cache[key] = None
            legal = legal_cache[key]
            if not legal:
                continue
            terms = _poly_terms(poly)
            residues = {_eval_mod(terms, env, m) for env in legal}
            for d in _divisors_descending(m):
                projected = {r % d for r in residues}
                if len(projected) != 1:
                    continue
                r = next(iter(projected))
                goal_poly = add(poly, {'': Fraction(1)}, weight=-r) if r else dict(poly)
                goal = atom(goal_poly, '|', d)
                if goal in seen_atoms:
                    continue
                seen_atoms.add(goal)
                node = {
                    'rule': 'residue_fact',
                    'poly': poly_to_json(poly),
                    'modulus': d,
                    'residue': r,
                    'enum_modulus': enum_modulus,
                    'vars': list(cand_vars),
                    'premises': list(premises),
                }
                if target is not None:
                    if goal == target:
                        return [(goal, node)]
                else:
                    out.append((goal, node))
    return out


def _goal_parts(goal):
    """返回 (目标多项式, 模数)；支持 Atom('|') 与 divides 谓词（常数除数）。"""
    if isinstance(goal, Atom):
        if goal.op != '|' or goal.modulus <= 0:
            raise ValueError('同余事实的目标必须是整除原子')
        return goal.p, int(goal.modulus)
    if isinstance(goal, Predicate) and goal.name == 'divides' and len(goal.polys) >= 2:
        divisor = _const_value({k: Fraction(v) for k, v in goal.polys[0].items() if v})
        if divisor is None or divisor <= 0:
            raise ValueError('divides 目标的除数必须是正整数常数')
        dividend = {k: Fraction(v) for k, v in goal.polys[1].items() if v}
        return dividend, divisor
    raise ValueError('同余事实的目标必须是整除原子')


def verify(node, gamma, domain, goal):
    """独立重算：按节点枚举模数复核唯一余数；任何不符抛 ValueError。"""
    try:
        if domain not in _INTEGER_DOMAINS:
            raise ValueError('同余事实只在整数类域中成立')
        if not isinstance(node, dict) or set(node) != _FIELDS:
            raise ValueError('同余事实节点字段不合法')
        if node.get('rule') != 'residue_fact':
            raise ValueError('同余事实规则不合法')
        flat = _flatten(gamma)
        check_domain(domain, goal, *flat)
        goal_poly, modulus = _goal_parts(goal)
        m = node['modulus']
        residue = node['residue']
        enum_modulus = node['enum_modulus']
        if type(m) is not int or m != modulus or m < 2:
            raise ValueError('同余事实模数与目标不符')
        if type(residue) is not int or not 0 <= residue < m:
            raise ValueError('同余事实余数不合法')
        if type(enum_modulus) is not int or enum_modulus < m or enum_modulus % m:
            raise ValueError('枚举模数不合法')
        poly = poly_from_json(node['poly'])
        if _poly_terms(poly) is None or not {k for k in poly if k}:
            raise ValueError('同余事实多项式不合法')
        expected_goal = add(poly, {'': Fraction(1)}, weight=-residue) if residue else dict(poly)
        if checked(dict(goal_poly)) != checked(expected_goal):
            raise ValueError('同余事实与目标不符')
        constraints, constraint_vars, constraint_moduli, premises, _c = _extract(flat)
        cand_vars = sorted(constraint_vars | set(poly_vars(poly)))
        if node['vars'] != cand_vars:
            raise ValueError('同余事实变量集与重算不符')
        if node['premises'] != premises:
            raise ValueError('同余事实前提集与重算不符')
        for d in constraint_moduli:
            if enum_modulus % d:
                raise ValueError('枚举模数未覆盖整除约束的模数')
        if enum_modulus > MAX_ENUM_MODULUS or not _cost_ok(enum_modulus, len(cand_vars)):
            raise ValueError('剩余类枚举成本超上限')
        legal = _legal_assignments(constraints, enum_modulus, cand_vars)
        if not legal:
            raise ValueError('合法剩余类为空，不晋升')
        terms = _poly_terms(poly)
        residues = {_eval_mod(terms, env, m) for env in legal}
        if residues != {residue}:
            raise ValueError('该多项式在合法剩余类下余数不唯一或与节点不符')
        return True
    except ValueError:
        raise
    except Exception as error:  # 格式/类型错误统一拒绝
        raise ValueError(f'同余事实无法核验：{error}') from None
