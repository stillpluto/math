"""把正整数幂见证子证明接入显式存在命题。

只接受 ∃ 前缀加等式合取（可带序合取项）的结论、单个正系数等式前提，以及 gcd/奇偶前提；
自动发现只依赖给定方程与条件，核验只逐步重放既有核验器，不做枚举搜索。
同余晋升的奇偶事实经 qresidue 核验后注入状态，证据随证书保存（residue_facts）；
不带该字段的旧证书走旧状态构造，记录编号与旧版一致。
"""
from __future__ import annotations

from fractions import Fraction
from itertools import islice, permutations

from .algebra import Equation, Term, var
from .facts import Coprime, InvalidProof, Parity, State, saturate
from .qformula import And, Atom, Exists, Predicate, compile_context, formula_from_json, formula_to_json, parse_formula, poly_from_json, poly_to_json, poly_vars, split_given
from .qresidue import promote as _residue_promote, verify as _residue_verify
from .statement import add as _poly_add, mul as _poly_mul, scale as _poly_scale

_RULES = frozenset('EQ DIV POW GCD COP MOD CASE ORD MIN'.split())
_MAX_GIVEN_LEN = 2048
_MAX_GIVEN_PARTS = 9
_MAX_ORDER_EXPONENT = 12
_ORIGINAL_FIELDS = frozenset(('kind', 'source', 'evidence', 'witnesses', 'roots', 'bijection'))
_ALLOWED_FIELDS = _ORIGINAL_FIELDS | frozenset(('residue_facts', 'order'))


def _single_var(poly):
    """多项式为单变量一次项（可带常数项）时返回 (var, coeff, const)，否则 None。"""
    vs = {c for k in poly for c in k}
    if len(vs) != 1 or not set(poly) <= (vs | {''}):
        return None
    v = next(iter(vs))
    return v, poly.get(v, Fraction(0)), poly.get('', Fraction(0))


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


def _parse_given_full(given):
    """返回 (源等式, 互素对, 奇偶事实, 给定变量顺序, 同余上下文公式)。"""
    if not isinstance(given, str) or not given.strip():
        raise ValueError('需要给定方程与条件')
    if len(given) > _MAX_GIVEN_LEN:
        raise ValueError('已知条件过长')
    equations, coprimes, parities, given_vars, residue_gamma = [], [], [], [], []

    def note(v):
        if v not in given_vars:
            given_vars.append(v)

    parts = split_given(given)
    if len(parts) > _MAX_GIVEN_PARTS:
        raise ValueError(f'已知条件最多 {_MAX_GIVEN_PARTS} 条')
    for part in parts:
        node = parse_formula(part)
        if isinstance(node, Predicate) and node.name == 'gcd':
            polys = node.polys
            if len(polys) != 3:
                raise ValueError('gcd 条件必须是 gcd(x,y)=1 的形式')
            a_info, b_info = _single_var(polys[0]), _single_var(polys[1])
            if (a_info is None or b_info is None or a_info[1] != 1 or b_info[1] != 1
                    or a_info[2] != 0 or b_info[2] != 0 or polys[2] != {'': Fraction(1)}):
                raise ValueError('gcd 条件必须是 gcd(x,y)=1 的形式')
            a, b = a_info[0], b_info[0]
            if a == b:
                raise ValueError('gcd 的两个变量不能相同')
            coprimes.append((a, b))
            residue_gamma.append(node)
            note(a)
            note(b)
            continue
        if isinstance(node, Atom) and node.op == '|':
            # 一般整除条件（含模 4/8）只入同余上下文，奇偶由晋升产生，不在此人工降级。
            residue_gamma.append(node)
            for v in poly_vars(node.p):
                note(v)
            if node.modulus == 2:
                info = _single_var(node.p)
                if info is not None and info[1] == 1 and info[2] in (Fraction(0), Fraction(1), Fraction(-1)):
                    v, _coeff, const = info
                    bit = 0 if const == 0 else 1
                    if (v, 1 - bit) in parities:
                        raise ValueError(f'{v} 的奇偶条件冲突')
                    parities.append((v, bit))
            continue
        if isinstance(node, Atom) and node.op == '=':
            eq = _atom_to_equation(node)
            if not _allowed_source_shape(eq):
                raise ValueError('只支持幂和等式或单项积等式')
            equations.append(eq)
            residue_gamma.append(node)
            for v in sorted(eq.names):
                note(v)
            continue
        raise ValueError(f'不支持的已知条件：{part}')
    if len(equations) != 1:
        raise ValueError('这里需要恰好一个给定等式')
    return equations[0], coprimes, parities, given_vars, residue_gamma


def _parse_given(given):
    """返回 (源等式, 互素对, 奇偶事实, 给定变量顺序)。多于一个方程或未知条件即拒绝。"""
    source_eq, coprimes, parities, given_vars, _gamma = _parse_given_full(given)
    return source_eq, coprimes, parities, given_vars


def _order_sides(node):
    """序原子多项式拆为 (左多项式, 右多项式, 严格?)；每侧至多一项。"""
    pos = [(k, v) for k, v in sorted(node.p.items()) if v > 0]
    neg = [(k, v) for k, v in sorted(node.p.items()) if v < 0]
    if len(pos) != 1 or pos[0][1] != 1 or len(neg) > 1 or (neg and neg[0][1] != -1):
        raise ValueError('序关系两侧必须是单项式')
    left = {pos[0][0]: Fraction(1)}
    right = {neg[0][0]: Fraction(1)} if neg else {}
    return left, right, node.op == '>'


def _parse_goal(goal, given_vars):
    """返回 (见证变量, 等式合取, 序合取)。只接受 ∃ 前缀，不允许其他量词混入。"""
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
    conjuncts, orders = [], []
    allowed = set(given_vars) | set(witnesses)
    for c in conjunct_nodes:
        if isinstance(c, Atom) and c.op in ('>', '>='):
            left, right, strict = _order_sides(c)
            if not (set(poly_vars(left)) <= allowed and set(poly_vars(right)) <= allowed):
                raise ValueError('序关系含有未给定的自由变量')
            orders.append({'atom': c, 'left': left, 'right': right, 'strict': strict})
        else:
            conjuncts.append(_atom_to_equation(c))
    used = set()
    for eq in conjuncts:
        if not set(eq.names) <= allowed:
            extra = sorted(set(eq.names) - allowed)
            raise ValueError(f'结论含有未给定的自由变量：{extra}')
        used |= set(eq.names)
    if not all(w in used for w in witnesses):
        raise ValueError('每个见证变量必须出现在结论等式中')
    return witnesses, conjuncts, orders


def _build_state(source_eq, coprimes, parities, reserved, promoted=()):
    state = State(source_eq, _RULES, reserved=tuple(sorted(reserved)))
    for a, b in coprimes:
        state.add(Coprime(a, b), 'COP', 1)
    known = list(parities)
    for v, bit in parities:
        state.add(Parity(v, bit), 'CASE', 1)
    for v, bit in promoted:
        if (v, bit) in known:
            continue
        if (v, 1 - bit) in known:
            raise ValueError(f'{v} 的奇偶条件冲突')
        known.append((v, bit))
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
    for perm in islice(permutations(witnesses), 2048):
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


def _prepare(goal, given, promoted=()):
    source_eq, coprimes, parities, given_vars, residue_gamma = _parse_given_full(given)
    witnesses, conjuncts, orders = _parse_goal(goal, given_vars)
    state = _build_state(source_eq, coprimes, parities, set(given_vars) | set(witnesses), promoted)
    info = {
        'source_eq': source_eq, 'coprimes': coprimes, 'parities': parities,
        'given_vars': given_vars, 'residue_gamma': residue_gamma,
    }
    return state, witnesses, conjuncts, orders, info


def _parity_from_atom(atom_node):
    """2|v 或 2|v±1 原子 -> (v, bit)；不合形状返回 None。"""
    if not isinstance(atom_node, Atom) or atom_node.op != '|' or atom_node.modulus != 2:
        return None
    vs = {c for k in atom_node.p for c in k}
    if len(vs) != 1 or not set(atom_node.p) <= (vs | {''}):
        return None
    v = next(iter(vs))
    const = atom_node.p.get('', Fraction(0))
    if atom_node.p.get(v) != 1 or const not in (Fraction(0), Fraction(1), Fraction(-1)):
        return None
    return v, (0 if const == 0 else 1)


def _promoted_parities(residue_gamma, eq_names):
    """晋升 -> ([(var, bit)], [证书条目])；冲突抛 ValueError。"""
    parities, items, seen = [], [], {}
    for atom_node, node in _residue_promote(tuple(residue_gamma), 'positive', moduli=(2, 4, 8)):
        parsed = _parity_from_atom(atom_node)
        if parsed is None:
            continue
        v, bit = parsed
        if v not in eq_names:
            continue
        if v in seen and seen[v] != bit:
            raise ValueError(f'{v} 的晋升奇偶条件冲突')
        if v in seen:
            continue
        seen[v] = bit
        parities.append((v, bit))
        items.append({'atom': formula_to_json(atom_node), 'fact': dict(node)})
    return parities, items


# ---------------- 序关系证据（同次幂比较 + 链式闭合） ----------------

def _poly_of_equation(eq):
    out = {}
    for factors, coeff in eq.polynomial().items():
        key = ''.join(name * exp for name, exp in factors)
        out[key] = Fraction(coeff)
    return {k: v for k, v in out.items() if v}


def _poly_key(poly):
    return tuple(sorted((k, Fraction(v)) for k, v in poly.items() if v))


def _side_power(side, k):
    """side^k 的多项式；side 为单项式/常数/零时返回，否则 None。"""
    if not side:
        return {}
    if len(side) != 1:
        return None
    (key, coeff), = side.items()
    coeff = Fraction(coeff)
    if key == '':
        return {'': coeff ** k}
    if coeff != 1:
        return None
    return {''.join(sorted(key * k)): Fraction(1)}


def _diff_sign_ok(diff, strict, positive_vars):
    if any(v < 0 for v in diff.values()):
        return False
    if any(v < 0 or set(poly_vars({k: v})) - set(positive_vars) for k, v in diff.items()):
        return False
    if strict and not diff:
        return False
    return True


def _factor_sign(poly, positive_vars):
    """positive 域（各变量>=1）下乘积因子的符号：'pos'|'nonneg'|'zero'|None。

    数学依据：变量均在 positive_vars 内时，正系数单项式的和 >0（每项>=1 倍系数）；
    形如 m-1（m 为正变量单项式、系数 1）满足 m>=1 故 >=0。含域外变量或
    其他负系数一律 None，不预设符号。
    """
    if not poly:
        return 'zero'
    if any(v < 0 for v in poly.values()):
        if len(poly) == 2 and poly.get('', Fraction(0)) == -1:
            (mk, mc), = [(k, v) for k, v in poly.items() if k != '']
            if mc == 1 and set(poly_vars({mk: mc})) <= set(positive_vars):
                return 'nonneg'
        return None
    return 'pos' if set(poly_vars(poly)) <= set(positive_vars) else None


def _product_entry(left, right, strict, positive_vars):
    """product_compare 搜索：差 L-R = P*Q（P 为单项式）且两因子符号可判。

    例如 m<=m*n：差 = m*(n-1)；a<=a*b：差 = a*(b-1)。正域中 n-1>=0，
    故乘积 >=0；只有两因子都 >0 时才声称严格。不成立返回 None。
    """
    from collections import Counter as _Counter
    diff = _poly_add(left, right, weight=-1)
    if not diff:
        return None
    cand, seen = [], set()

    def push_mono(mk):
        if mk and mk not in seen:
            seen.add(mk)
            cand.append(mk)

    for mk in diff:
        push_mono(mk)
    for side_poly in (left, right):
        for mk in side_poly:
            push_mono(mk)
    for v in positive_vars:
        if len(v) == 1:
            push_mono(v)
    for pk in cand:
        pc = _Counter(pk)
        quot, ok = {}, True
        for mk, mc in diff.items():
            qc = _Counter(mk) - pc
            if sum((pc - _Counter(mk)).values()) > 0:
                ok = False
                break
            qk = ''.join(sorted(qc.elements()))
            quot[qk] = quot.get(qk, Fraction(0)) + mc
        if not ok or not quot:
            continue
        p_poly, q_poly = {pk: Fraction(1)}, {k: v for k, v in quot.items() if v}
        sp = _factor_sign(p_poly, positive_vars)
        sq = _factor_sign(q_poly, positive_vars)
        if sp is None or sq is None:
            continue
        proven_strict = sp == 'pos' and sq == 'pos'
        if strict and not proven_strict:
            continue
        return {
            'method': 'product_compare',
            'left': poly_to_json(left),
            'right': poly_to_json(right),
            'strict': bool(strict),
            'factor_left': poly_to_json(p_poly),
            'factor_right': poly_to_json(q_poly),
        }
    return None


def _representations(side, established):
    reps = [(1, dict(side), None)]
    for eq_poly in established:
        for k in range(1, _MAX_ORDER_EXPONENT + 1):
            power = _side_power(side, k)
            if not power or len(power) != 1:
                continue
            (pk, _pc), = power.items()
            if not pk or pk not in eq_poly:
                continue
            c = Fraction(eq_poly[pk])
            if not c:
                continue
            rest = dict(eq_poly)
            del rest[pk]
            expr = _poly_scale(rest, Fraction(-1, 1) / c)
            reps.append((k, expr, dict(eq_poly)))
    seen, out = set(), []
    for k, expr, eq_poly in reps:
        marker = (k, _poly_key(expr), _poly_key(eq_poly) if eq_poly else None)
        if marker not in seen:
            seen.add(marker)
            out.append((k, expr, eq_poly))
    return out


def _power_entry(left, right, strict, established, positive_vars):
    left_reps = _representations(left, established)
    right_reps = _representations(right, established)
    for k_left, expr_left, eq_left in left_reps:
        for k_right, expr_right, eq_right in right_reps:
            if k_left != k_right:
                continue
            diff = _poly_add(expr_left, expr_right, weight=-1)
            if not _diff_sign_ok(diff, strict, positive_vars):
                continue
            if not set(poly_vars(expr_left)) <= set(positive_vars):
                continue
            if not set(poly_vars(expr_right)) <= set(positive_vars):
                continue
            return {
                'method': 'power_compare',
                'left': poly_to_json(left),
                'right': poly_to_json(right),
                'exponent': k_left,
                'strict': bool(strict),
                'left_expr': poly_to_json(expr_left),
                'right_expr': poly_to_json(expr_right),
                'difference': poly_to_json(diff),
                'left_eq': poly_to_json(eq_left) if eq_left is not None else None,
                'right_eq': poly_to_json(eq_right) if eq_right is not None else None,
            }
    return None


def _step_entry(left, right, strict, established, positive_vars):
    return (_power_entry(left, right, strict, established, positive_vars)
            or _product_entry(left, right, strict, positive_vars))


def _order_entry(left, right, strict, established, positive_vars):
    direct = _step_entry(left, right, strict, established, positive_vars)
    if direct is not None:
        return direct
    combos = ((True, False), (False, True), (True, True)) if strict else ((False, False),)
    for mid_name in sorted(positive_vars):
        if len(mid_name) != 1:
            continue
        mid = {mid_name: Fraction(1)}
        if mid == left or mid == right:
            continue
        for first_strict, second_strict in combos:
            first = _step_entry(left, mid, first_strict, established, positive_vars)
            if first is None:
                continue
            second = _step_entry(mid, right, second_strict, established, positive_vars)
            if second is None:
                continue
            return {
                'method': 'chain',
                'left': poly_to_json(left),
                'right': poly_to_json(right),
                'strict': bool(strict),
                'steps': [first, second],
            }
    return None


def _check_side(expr, eq_data, side, k, established_keys):
    if eq_data is None:
        return k == 1 and dict(expr) == dict(side)
    eq_poly = poly_from_json(eq_data)
    if _poly_key(eq_poly) not in established_keys:
        return False
    power = _side_power(side, k)
    if not power or len(power) != 1:
        return False
    (pk, _pc), = power.items()
    if pk not in eq_poly:
        return False
    c = Fraction(eq_poly[pk])
    expected = _poly_scale(_poly_add(power, expr, weight=-1), c)
    return dict(eq_poly) == dict(expected)


def _check_order_entry(entry, left, right, strict, established, positive_vars):
    """重算序证据；成功返回 True，否则 False（不抛错，便于调用方统一拒绝）。"""
    try:
        established_keys = set()
        for eq_poly in established:
            established_keys.add(_poly_key(eq_poly))
            established_keys.add(_poly_key(_poly_scale(eq_poly, -1)))

        def rec(node, need_strict):
            if not isinstance(node, dict):
                return None
            method = node.get('method')
            if method == 'power_compare':
                fields = {'method', 'left', 'right', 'exponent', 'strict',
                          'left_expr', 'right_expr', 'difference', 'left_eq', 'right_eq'}
                if 'atom' in node:
                    fields = fields | {'atom'}
                if set(node) != fields:
                    return None
                node_left = poly_from_json(node['left'])
                node_right = poly_from_json(node['right'])
                # 偶次幂比较只有在两底数均非负时才能反推序；链的中间项也要检查。
                for side in (node_left, node_right):
                    if (not set(poly_vars(side)) <= set(positive_vars)
                            or any(c < 0 for c in side.values())):
                        return None
                k = node['exponent']
                if type(k) is not int or not 1 <= k <= _MAX_ORDER_EXPONENT:
                    return None
                if type(node['strict']) is not bool:
                    return None
                if need_strict and not node['strict']:
                    return None
                expr_left = poly_from_json(node['left_expr'])
                expr_right = poly_from_json(node['right_expr'])
                diff = poly_from_json(node['difference'])
                if diff != _poly_add(expr_left, expr_right, weight=-1):
                    return None
                if not _diff_sign_ok(diff, node['strict'], positive_vars):
                    return None
                if not set(poly_vars(expr_left)) <= set(positive_vars):
                    return None
                if not set(poly_vars(expr_right)) <= set(positive_vars):
                    return None
                if not _check_side(expr_left, node['left_eq'], node_left, k, established_keys):
                    return None
                if not _check_side(expr_right, node['right_eq'], node_right, k, established_keys):
                    return None
                return node_left, node_right, node['strict']
            if method == 'product_compare':
                fields = {'method', 'left', 'right', 'strict', 'factor_left', 'factor_right'}
                if 'atom' in node:
                    fields = fields | {'atom'}
                if set(node) != fields or type(node['strict']) is not bool:
                    return None
                node_left = poly_from_json(node['left'])
                node_right = poly_from_json(node['right'])
                for side in (node_left, node_right):
                    if (not set(poly_vars(side)) <= set(positive_vars)
                            or any(c < 0 for c in side.values())):
                        return None
                p_poly = poly_from_json(node['factor_left'])
                q_poly = poly_from_json(node['factor_right'])
                if _poly_mul(p_poly, q_poly) != _poly_add(node_left, node_right, weight=-1):
                    return None
                sp = _factor_sign(p_poly, positive_vars)
                sq = _factor_sign(q_poly, positive_vars)
                if sp is None or sq is None:
                    return None
                proven_strict = sp == 'pos' and sq == 'pos'
                if node['strict'] and not proven_strict:
                    return None
                if need_strict and not node['strict']:
                    return None
                return node_left, node_right, node['strict']
            if method == 'chain':
                fields = {'method', 'left', 'right', 'strict', 'steps'}
                if 'atom' in node:
                    fields = fields | {'atom'}
                if set(node) != fields or type(node['strict']) is not bool:
                    return None
                steps = node['steps']
                if not isinstance(steps, list) or not 2 <= len(steps) <= 8:
                    return None
                node_left = poly_from_json(node['left'])
                node_right = poly_from_json(node['right'])
                sides = []
                effective = False
                for step in steps:
                    got = rec(step, None)
                    if got is None:
                        return None
                    sides.append(got)
                    effective = effective or got[2]
                if sides[0][0] != node_left or sides[-1][1] != node_right:
                    return None
                if any(sides[i][1] != sides[i + 1][0] for i in range(len(sides) - 1)):
                    return None
                if (need_strict and not node['strict']) or (node['strict'] and not effective):
                    return None
                return node_left, node_right, node['strict']
            return None

        top = rec(entry, strict)
        if top is None:
            return False
        return top[0] == dict(left) and top[1] == dict(right)
    except Exception:
        return False


def _established_polys(source_eq, renamed_facts, conjuncts):
    polys = [_poly_of_equation(source_eq)]
    polys.extend(_poly_of_equation(f) for f in renamed_facts if isinstance(f, Equation))
    polys.extend(_poly_of_equation(c) for c in conjuncts)
    return polys


def _attempt(state, witnesses, conjuncts, orders, source_eq, given_vars, evidence):
    """旧状态上发现+匹配+序证据；成功返回 (proof 基字段, order 条目或 None)。"""
    if evidence is None:
        return None
    from .power_check import realize
    child = realize(state, 1, evidence)
    roots = [entry['root'] for entry in evidence['factors']]
    new_facts = [rec.fact for rec in child.records[len(state.records):]]
    bijection = _find_bijection(new_facts, roots, witnesses, conjuncts)
    if bijection is None:
        return None
    proof = {'kind': 'roots', 'source': 1, 'evidence': evidence,
             'witnesses': list(witnesses), 'roots': list(roots),
             'bijection': bijection}
    order_entries = None
    if orders:
        rename = {r: var(w) for r, w in bijection.items()}
        renamed = [f.replace(rename) for f in new_facts if isinstance(f, Equation)]
        established = _established_polys(source_eq, renamed, conjuncts)
        positive_vars = set(given_vars) | set(witnesses)
        order_entries = []
        for order in orders:
            entry = _order_entry(order['left'], order['right'], order['strict'],
                                 established, sorted(positive_vars))
            if entry is None:
                return None
            entry = dict(entry)
            entry['atom'] = formula_to_json(order['atom'])
            order_entries.append(entry)
    return proof, order_entries


def try_prove(goal, given, domain):
    """自动发现幂见证并匹配结论；任何不符返回 None。"""
    try:
        if domain != 'positive':
            return None
        goal, given, _names = compile_context(goal, given)
        state, witnesses, conjuncts, orders, info = _prepare(goal, given)
        from .power_witness import discover
        got = _attempt(state, witnesses, conjuncts, orders, info['source_eq'],
                       info['given_vars'], discover(state, 1))
        if got is not None:
            proof, order_entries = got
            if order_entries is not None:
                proof['order'] = order_entries
            return proof
        # 旧路径失败：尝试注入经同余晋升并核验的奇偶事实（证据随证书保存）。
        promoted, items = _promoted_parities(info['residue_gamma'], set(info['source_eq'].names))
        fresh = [(v, b) for v, b in promoted if (v, b) not in info['parities']]
        if not fresh:
            return None
        state2, witnesses2, conjuncts2, orders2, info2 = _prepare(goal, given, promoted=tuple(promoted))
        got = _attempt(state2, witnesses2, conjuncts2, orders2, info2['source_eq'],
                       info2['given_vars'], discover(state2, 1))
        if got is None:
            return None
        proof, order_entries = got
        proof['residue_facts'] = items
        if order_entries is not None:
            proof['order'] = order_entries
        return proof
    except (ValueError, TypeError, KeyError, AttributeError, IndexError,
            ArithmeticError, RecursionError):
        return None


def verify(goal, proof, given, domain):
    """独立重放：由题面绑定 State 后逐步核验证据，不枚举、不调用发现端。"""
    try:
        if domain != 'positive':
            raise ValueError('幂见证接入只接受 positive 变量范围')
        if not isinstance(proof, dict) or not _ORIGINAL_FIELDS <= set(proof) or not set(proof) <= _ALLOWED_FIELDS:
            raise ValueError('证明节点字段不合法')
        if proof['kind'] != 'roots' or type(proof['source']) is not int or proof['source'] != 1:
            raise ValueError('证明节点与题面不匹配')
        goal, given, _names = compile_context(goal, given)
        source_eq, _cop, _par, _gv, residue_gamma = _parse_given_full(given)
        promoted = []
        if 'residue_facts' in proof:
            items = proof['residue_facts']
            if not isinstance(items, list) or not items or len(items) > 64:
                raise ValueError('同余事实字段不合法')
            seen_vars = {}
            for item in items:
                if not isinstance(item, dict) or set(item) != {'atom', 'fact'}:
                    raise ValueError('同余事实条目字段不合法')
                atom_node = formula_from_json(item['atom'])
                _residue_verify(item['fact'], tuple(residue_gamma), domain, atom_node)
                parsed = _parity_from_atom(atom_node)
                if parsed is None:
                    raise ValueError('同余事实不是可注入的奇偶事实')
                v, bit = parsed
                if v not in source_eq.names:
                    raise ValueError('同余事实变量不在来源等式中')
                if v in seen_vars and seen_vars[v] != bit:
                    raise ValueError(f'{v} 的晋升奇偶条件冲突')
                if v in seen_vars:
                    raise ValueError(f'{v} 的同余事实重复')
                seen_vars[v] = bit
                promoted.append((v, bit))
        state, witnesses, conjuncts, orders, info = _prepare(goal, given, promoted=tuple(promoted))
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
        if orders:
            if 'order' not in proof:
                raise ValueError('结论含有序关系但缺少序证据')
            entries = proof['order']
            if not isinstance(entries, list) or len(entries) != len(orders):
                raise ValueError('序证据条目数量不合法')
            rename = {r: var(w) for r, w in proof['bijection'].items()}
            renamed = [f.replace(rename) for f in new_facts if isinstance(f, Equation)]
            established = _established_polys(info['source_eq'], renamed, conjuncts)
            positive_vars = set(info['given_vars']) | set(witnesses)
            for entry, order in zip(entries, orders):
                if not isinstance(entry, dict) or 'atom' not in entry:
                    raise ValueError('序证据字段不合法')
                if formula_from_json(entry['atom']) != order['atom']:
                    raise ValueError('序证据与结论序原子不符')
                if not _check_order_entry(entry, order['left'], order['right'],
                                          order['strict'], established, sorted(positive_vars)):
                    raise ValueError('序证据无法核验')
        elif 'order' in proof:
            raise ValueError('结论没有序关系但证书带有序证据')
        return True
    except InvalidProof as error:
        raise ValueError(str(error)) from None
    except ValueError:
        raise
    except (TypeError, KeyError, AttributeError, IndexError,
            ArithmeticError, RecursionError) as error:
        raise ValueError(f'幂见证证据无法核验：{error}') from None
