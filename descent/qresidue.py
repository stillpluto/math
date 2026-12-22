"""通用同余晋升：由等式、常数整除/非整除、互素与变量整除等必要条件筛剩余类。

枚举原语与约束提取统一在 ntresidue（描述符口径与数学依据见该模块）；
本模块保留 residue_fact 证书格式、promote 目标口径与独立重放 verify：
verify 只按节点声明的枚举模数重算，不采样、不调用搜索端；合法集合
为空时绝不晋升。residue_clash 节点则在合法集合为空时证明 FalseF。
"""
from __future__ import annotations

from fractions import Fraction

from . import ntresidue
from .ntresidue import (MAX_ENUM_ASSIGNMENTS, MAX_ENUM_MODULUS, BudgetExceeded,
                        analyze)
from .qformula import Atom, Predicate, atom, check_domain, poly_from_json, poly_to_json, poly_vars
from .statement import add, checked

_BudgetExceeded = BudgetExceeded
_INTEGER_DOMAINS = ntresidue._INTEGER_DOMAINS
_FIELDS = frozenset(('rule', 'poly', 'modulus', 'residue', 'enum_modulus', 'vars', 'premises'))
_CLASH_FIELDS = frozenset(('rule', 'enum_modulus', 'vars', 'premises'))


def _flatten(gamma):
    """旧口径兼容：只返回正向 Atom/Predicate 展平序列（前提紧凑口径见 ntresidue.flatten_q）。"""
    return [node for node, neg in ntresidue.flatten_q(gamma) if not neg]


def _poly_terms(poly):
    return ntresidue.poly_terms(poly)


def _const_value(poly):
    return ntresidue.const_int(poly)


def _eval_mod(terms, env, modulus):
    return ntresidue.eval_mod(terms, env, modulus)


def _prime_factors(n):
    return ntresidue.prime_factors(n)


def _cost_ok(enum_modulus, n_vars):
    return ntresidue.cost_ok(enum_modulus, n_vars)


def _extract(gamma):
    """返回 (描述符, 约束变量集, 整除/非整除模数列表, 前提下标, 候选多项式)。"""
    info = ntresidue.extract_q(gamma)
    div_moduli = [desc[1] for desc in info['descriptors'] if desc[0] in ('div', 'ndiv')]
    return (info['descriptors'], info['constraint_vars'], div_moduli,
            info['premises'], info['candidates'])


def _legal_assignments(descriptors, enum_modulus, var_names):
    return ntresidue.legal_assignments(descriptors, enum_modulus, var_names)


def _lcm(a, b):
    return ntresidue.lcm_int(a, b)


def _divisors_descending(m):
    return ntresidue.divisors_descending(m)


def promote(gamma, domain, moduli=(2, 4, 8), *, target=None):
    """产出 (Atom('|'), node) 列表：多项式模数余数在合法情形下唯一。"""
    if domain not in _INTEGER_DOMAINS:
        return []
    try:
        descriptors, constraint_vars, div_moduli, premises, candidates = _extract(gamma)
    except (ValueError, TypeError):
        return []
    if target is not None:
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
        for d in div_moduli:
            enum_modulus = _lcm(enum_modulus, d)
        if enum_modulus > MAX_ENUM_MODULUS:
            continue
        for poly in candidates.values():
            cand_vars = sorted(constraint_vars | set(poly_vars(poly)))
            key = (enum_modulus, tuple(cand_vars))
            if key not in legal_cache:
                try:
                    legal_cache[key] = _legal_assignments(descriptors, enum_modulus, cand_vars)
                except BudgetExceeded:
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


def verify_clash(node, gamma, domain):
    """独立重算：节点枚举模数下合法剩余类为空才成立；任何不符抛 ValueError。"""
    try:
        if domain not in _INTEGER_DOMAINS:
            raise ValueError('同余矛盾只在整数类域中成立')
        if not isinstance(node, dict) or set(node) != _CLASH_FIELDS:
            raise ValueError('同余矛盾节点字段不合法')
        if node.get('rule') != 'residue_clash':
            raise ValueError('同余矛盾规则不合法')
        check_domain(domain, *gamma)
        descriptors, constraint_vars, _div_moduli, premises, _c = _extract(gamma)
        enum_modulus = node['enum_modulus']
        cand_vars = sorted(constraint_vars)
        if node['vars'] != cand_vars:
            raise ValueError('同余矛盾变量集与重算不符')
        if node['premises'] != premises:
            raise ValueError('同余矛盾前提集与重算不符')
        if type(enum_modulus) is not int or enum_modulus < 2 or enum_modulus > MAX_ENUM_MODULUS:
            raise ValueError('枚举模数不合法')
        if not _cost_ok(enum_modulus, len(cand_vars)):
            raise ValueError('剩余类枚举成本超上限')
        legal = _legal_assignments(descriptors, enum_modulus, cand_vars)
        if legal:
            raise ValueError('合法剩余类非空，不能推出矛盾')
        return True
    except ValueError:
        raise
    except Exception as error:
        raise ValueError(f'同余矛盾无法核验：{error}') from None


def verify(node, gamma, domain, goal):
    """独立重算：按节点枚举模数复核唯一余数；goal 为 FalseF 时按矛盾节点复核。"""
    try:
        from .qformula import FalseF
        if isinstance(goal, FalseF):
            return verify_clash(node, gamma, domain)
        if domain not in _INTEGER_DOMAINS:
            raise ValueError('同余事实只在整数类域中成立')
        if not isinstance(node, dict) or set(node) != _FIELDS:
            raise ValueError('同余事实节点字段不合法')
        if node.get('rule') != 'residue_fact':
            raise ValueError('同余事实规则不合法')
        check_domain(domain, goal, *gamma)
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
        descriptors, constraint_vars, div_moduli, premises, _c = _extract(gamma)
        cand_vars = sorted(constraint_vars | set(poly_vars(poly)))
        if node['vars'] != cand_vars:
            raise ValueError('同余事实变量集与重算不符')
        if node['premises'] != premises:
            raise ValueError('同余事实前提集与重算不符')
        for d in div_moduli:
            if enum_modulus % d:
                raise ValueError('枚举模数未覆盖整除约束的模数')
        if enum_modulus > MAX_ENUM_MODULUS or not _cost_ok(enum_modulus, len(cand_vars)):
            raise ValueError('剩余类枚举成本超上限')
        legal = _legal_assignments(descriptors, enum_modulus, cand_vars)
        if not legal:
            raise ValueError('合法剩余类为空，不晋升')
        terms = _poly_terms(poly)
        residues = {_eval_mod(terms, env, m) for env in legal}
        if residues != {residue}:
            raise ValueError('该多项式在合法剩余类下余数不唯一或与节点不符')
        return True
    except ValueError:
        raise
    except BudgetExceeded:
        raise ValueError('剩余类枚举成本超上限') from None
    except Exception as error:  # 格式/类型错误统一拒绝
        raise ValueError(f'同余事实无法核验：{error}') from None
