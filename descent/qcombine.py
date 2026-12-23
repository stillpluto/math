"""局部组合器：基础精确组合 + 新事实的一次联合精确选择。

契约：``prove_atom(gamma, params, goal, domain, *, deadline,
descent_rules, tick, compose=True) -> (node_or_None, info_dict)``。

- 只处理最内层作用域的普通序/等式原子（``=``/``>=``/``>``）；不适用
  情形快速返回 ``(None, info)``，不作任何存在性主张。
- ``tick()`` 由调用者给出，在每次需核验的候选、每次精确组合与整树
  核验之前调用；预算异常原样上抛。本模块不缓存调用间状态，不调用
  qsearch，不做下游见证枚举，无新增可信规则。
- ``compose=False`` 是公平对照：与完整模式共用同一基础列池（含
  迟引入的平方列）、同一直接证据（乘积/等式倍式/全称实例的直证），
  唯一消融的是用非平凡候选联合闭合的 cut；直证不计为组合发现。
- ``compose=True``：先试便宜的基础列，再生成有证据的非平凡新事实
  （qdirection）；基础列与平方列（lemma_squares 有界发现）失败后，
  把新事实作可选列与基础/平方列一起交既有精确 ``solve_cone`` 一次
  选择满足目标的稀疏非负组合（等式列以正负两列表示自由系数）；
  严格性必须来自真实严格来源（严格前提/严格新事实/正域事实/正常
  数偏移；平方项按核验器口径只给非严格）。最终非零使用的新事实
  先逐项 qcheck，再编译 cut 并做整树
  ``qcheck._Verifier(..., qrep=False)`` 重放；核验失败只返回 None
  并记 reason，不吞实现异常（生成只窄捕获多项式规模异常）。
"""
from __future__ import annotations

import copy
import time
from fractions import Fraction

from .lemma_cone import solve_cone
from .lemma_squares import discover as _sq_discover
from .lemma_squares import discover_factors as _sq_discover_factors
from .qcheck import _Verifier, _fact_implies, _holds_const, _ratio
from .qdirection import generate as _generate_candidates
from .qformula import Atom, check_domain, formula_to_json, poly_to_json, poly_vars
from .statement import DOMAINS, TooLarge, add, mono, mul, scale

_MAX_GAMMA = 32
_MAX_GOAL_TERMS = 32
_MAX_UNIVERSE = 96
_MAX_COEFF_BITS = 1024
_MAX_TERMS_IN_NODE = 32
_MAX_PIVOTS = 256
_MAX_SQUARES = 16
_MAX_SQUARE_GOAL_TERMS = 16
_MAX_SQUARE_GOAL_DEGREE = 8
_MAX_SQUARE_BODY_DEGREE = 4
_MAX_SQUARE_BODY_TERMS = 8
_MAX_SQUARE_SUPPORT = 20
_LIMITS = {'max_gamma': _MAX_GAMMA, 'max_goal_terms': _MAX_GOAL_TERMS,
           'max_universe': _MAX_UNIVERSE, 'max_coeff_bits': _MAX_COEFF_BITS,
           'max_terms_in_node': _MAX_TERMS_IN_NODE,
           'max_pivots_per_solve': _MAX_PIVOTS, 'max_candidates': 48,
           'max_direct': 6, 'max_squares': _MAX_SQUARES,
           'max_square_goal_terms': _MAX_SQUARE_GOAL_TERMS,
           'max_square_goal_degree': _MAX_SQUARE_GOAL_DEGREE,
           'max_square_body_degree': _MAX_SQUARE_BODY_DEGREE,
           'max_square_body_terms': _MAX_SQUARE_BODY_TERMS,
           'max_square_support': _MAX_SQUARE_SUPPORT}


def _norm(p):
    return {k: Fraction(v) for k, v in p.items() if v}


def _vars_of(p):
    return set(poly_vars(p))


def _degree(p):
    return max((len(k) for k in p), default=0)


def _coeff_ok(c):
    c = Fraction(c)
    return (c.numerator.bit_length() <= _MAX_COEFF_BITS
            and c.denominator.bit_length() <= _MAX_COEFF_BITS)


def _entry(source, coeff, poly, op, reason=''):
    e = {'source': source, 'coeff': str(Fraction(coeff)),
         'poly': poly_to_json(poly), 'op': op}
    if reason:
        e['reason'] = reason
    return e


def prove_atom(gamma, params, goal, domain, *, deadline=None,
               descent_rules=None, tick=None, compose=True):
    """见模块文档。返回 (证明节点或 None, info_dict)。"""
    start = time.monotonic()
    gamma = tuple(gamma) if isinstance(gamma, (tuple, list)) else ()
    params = tuple(params) if isinstance(params, (tuple, list)) else ()
    pset = set(params)
    checked = [0]
    tick_calls = [0]
    eff_deadline = deadline if deadline is not None else start + 30.0
    info_cost = {'columns': 0, 'pivots_total': 0, 'solves': 0,
                 'solve_reasons': [], 'squares': 0, 'candidates': 0,
                 'candidates_generated': 0, 'generation_failed': None,
                 'direct_candidates': 0, 'ticks': 0}

    def _tick():
        tick_calls[0] += 1
        info_cost['ticks'] = tick_calls[0]
        if tick is not None:
            tick()  # 预算异常原样上抛

    def _finish(node, reason, direct=False, used=()):
        info_cost['elapsed_s'] = round(time.monotonic() - start, 6)
        info = {'reason': reason, 'proposed': info_cost['candidates']
                + info_cost['direct_candidates'] + info_cost.get('squares', 0),
                'checked': checked[0], 'used': list(used),
                'direct': bool(direct), 'compose': bool(compose),
                'cost': dict(info_cost), 'limits': dict(_LIMITS)}
        info['combination_cost'] = info['cost']
        return node, info

    _tick()

    # ---- 快速不受理：只处理普通序/等式原子 ----
    if domain not in DOMAINS:
        return _finish(None, 'invalid_domain')
    if not isinstance(goal, Atom) or goal.op not in ('=', '>=', '>') \
            or goal.modulus != 0:
        return _finish(None, 'unsupported_goal')
    if len(gamma) > _MAX_GAMMA:
        return _finish(None, 'gamma_too_large')
    goal_p = _norm(goal.p)
    if len(goal_p) > _MAX_GOAL_TERMS or not _vars_of(goal_p) <= pset:
        return _finish(None, 'goal_out_of_scope_or_too_large')
    if any(not _coeff_ok(v) for v in goal_p.values()):
        return _finish(None, 'coeff_too_large')
    try:
        check_domain(domain, goal, *gamma)
    except (ValueError, TypeError):
        return _finish(None, 'domain_scope_invalid')
    for g in gamma:
        if isinstance(g, Atom) and any(not _coeff_ok(v) for v in g.p.values()):
            return _finish(None, 'coeff_too_large')

    def _verify(node, g, prm, gl):
        checked[0] += 1
        return _Verifier(domain, descent_rules, qrep=False).verify_node(
            node, g, prm, gl)

    # ---- 常数目标：恒等直证 ----
    if not _vars_of(goal_p):
        if _holds_const(goal_p, goal.op) is True:
            _tick()
            node = {'rule': 'atom', 'evidence': {'method': 'identity'}}
            try:
                _verify(node, gamma, params, goal)
            except ValueError:
                return _finish(None, 'const_verify_failed')
            return _finish(node, 'identity_const', direct=True)
        return _finish(None, 'const_not_held')

    # ---- 列构造 ----
    # 平方列不进首轮便宜池：基础列与直证失败后才由 _square_columns
    # 有界引入（两臂共用同一池），扩展点见 _build_final 的 square 项。
    def _base_columns():
        cols = []  # (poly, meta) meta: ('ref',i,sign) | ('domain'|'domain1',v,1) | ('const',None,1)
        for i, g in enumerate(gamma):
            if not isinstance(g, Atom) or g.modulus != 0:
                continue
            p = _norm(g.p)
            if not p or not _vars_of(p) <= pset:
                continue
            if g.op == '=':
                cols.append((p, ('ref', i, 1)))
                cols.append((scale(p, -1), ('ref', i, -1)))
            elif goal.op in ('>=', '>') and g.op in ('>=', '>'):
                cols.append((p, ('ref', i, 1)))
        if goal.op in ('>=', '>'):
            if domain == 'natural':
                for v in dict.fromkeys(params):
                    cols.append((mono(v), ('domain', v, 1)))
            elif domain == 'positive':
                for v in dict.fromkeys(params):
                    cols.append((mono(v), ('domain', v, 1)))
                    cols.append((add(mono(v), {'': Fraction(1)}, -1),
                                 ('domain1', v, 1)))
            cols.append(({'': Fraction(1)}, ('const', None, 1)))
        return cols

    def _cut_columns(cands):
        cols = []
        for ci, cand in enumerate(cands):
            p = _norm(cand['poly'])
            if cand['op'] == '=':
                cols.append((p, ('cut', ci, 1)))
                cols.append((scale(p, -1), ('cut', ci, -1)))
            elif goal.op in ('>=', '>') and cand['op'] in ('>=', '>'):
                cols.append((p, ('cut', ci, 1)))
        return cols

    _square_bodies = []

    def _square_columns():
        """迟引入的普通平方列（两臂共用）：只取 atom.squares 可表达项。

        先决门禁保证 lemma_squares 的枚举有界：仅序目标、目标项数与
        次数有限、相关支撑单项式截断；调用前 tick 并传全局截止。
        返回 [(body^2, ('square', body下标, 1)), ...]，body 存于
        _square_bodies 供最终节点写入 squares 证据。
        """
        _square_bodies.clear()
        if goal.op == '=' or not goal_p:
            return []
        if len(goal_p) > _MAX_SQUARE_GOAL_TERMS \
                or _degree(goal_p) > _MAX_SQUARE_GOAL_DEGREE:
            return []
        if any(not _coeff_ok(v) for v in goal_p.values()):
            return []
        _tick()
        goal_vars = _vars_of(goal_p)
        support = set(goal_p)
        for g in gamma:
            if isinstance(g, Atom) and g.modulus == 0:
                gp = _norm(g.p)
                if _vars_of(gp) <= pset and _vars_of(gp) & goal_vars:
                    support.update(gp)
        outer = sorted(support, key=lambda m: (len(m), m))
        outer = outer[:_MAX_SQUARE_SUPPORT]
        if not outer:
            return []
        cols, seen = [], set()

        def _add(body):
            if not body or not _vars_of(body) <= pset \
                    or _degree(body) > _MAX_SQUARE_BODY_DEGREE \
                    or len(body) > _MAX_SQUARE_BODY_TERMS \
                    or any(not _coeff_ok(v) for v in body.values()):
                return False
            key = tuple(sorted(body.items()))
            if key in seen:
                return False
            sq = _norm(mul(body, body))
            if not sq or len(sq) > 16 or _degree(sq) > 8:
                return False
            seen.add(key)
            cols.append((sq, ('square', len(_square_bodies), 1)))
            _square_bodies.append(body)
            return True

        def _take(stream, binom_cap, multi_cap):
            got_b = got_m = 0
            for _sq_poly, node in stream:
                if len(cols) >= _MAX_SQUARES or (got_b >= binom_cap
                                                  and got_m >= multi_cap):
                    break
                try:
                    raw_body = node['squares'][0]['poly']
                    body = _norm({m: Fraction(str(c))
                                  for m, c in raw_body.items()})
                except (KeyError, IndexError, TypeError, ValueError):
                    continue
                # 配额内保留二项与多项两类，避免 discover(limit) 的二项
                # 记录占满上限而饿死三/四项平方；总列数硬顶不变。
                if len(body) <= 2:
                    if got_b >= binom_cap:
                        continue
                elif got_m >= multi_cap:
                    continue
                if not _add(body):
                    continue
                if len(body) <= 2:
                    got_b += 1
                else:
                    got_m += 1

        try:
            # discover 内部先产二项记录再产多项记录：消费时分流配额。
            _take(_sq_discover(goal_p, outer, outer, deadline=eff_deadline,
                               limit=48),
                  _MAX_SQUARES // 2, _MAX_SQUARES // 2)
            # 单项平方体兜底（同硬顶内）：发现器的多项门禁只看负交叉时
            # 全正交叉目标仍可由二项平方加单项平方精确组合。
            singles = sorted(
                {m[::2] for m in outer if m and m[::2] == m[1::2]}
                | {v for v in goal_vars if v in pset})
            for m in singles:
                if len(cols) >= _MAX_SQUARES:
                    break
                _add({m: Fraction(1)})
            if len(cols) < _MAX_SQUARES:
                _take(_sq_discover_factors(goal_p, outer, outer,
                                           deadline=eff_deadline,
                                           limit=_MAX_SQUARES),
                      _MAX_SQUARES, 0)
        except TooLarge:
            pass  # 已收集的列仍可精确求解；规模异常只截断补充池
        info_cost['squares'] = len(cols)
        return cols

    _MARK_S = '\x00u'

    def _col_strict(meta):
        kind, key, _sign = meta
        if kind == 'const':
            return True
        if kind == 'domain':
            return domain == 'positive'
        if kind == 'ref':
            return gamma[key].op == '>'
        if kind == 'cut':
            return _current_candidates[key]['op'] == '>'
        return False

    def _solve(cols):
        _tick()
        info_cost['columns'] = len(cols)
        info_cost['solves'] += 1
        polys = [c[0] for c in cols]
        universe = set(goal_p)
        for p in polys:
            universe.update(p)
        strict_goal = goal.op == '>'
        if strict_goal:
            universe.add(_MARK_S)
        if len(universe) > _MAX_UNIVERSE:
            info_cost['solve_reasons'].append('universe_too_large')
            return None
        diag = {}
        if strict_goal:
            # 严格标记行（键与真实单项式完全隔离，不进任何证明）：
            # 变量 λ(≥0)、s、r(≥0) 满足 Σλ_i p_i - s·g = g 且
            # Σ_{严格列}λ_i - r = 1，即 t=1+s≥1 的缩放表示且严格列
            # 总系数 ≥1；等式/域/平方列的严格标记按核验器口径取值。
            # 任一严格表示正比例放大即可满足两式，故可行性等价。
            aug_polys = []
            for poly, meta in cols:
                aug = dict(poly)
                if _col_strict(meta):
                    aug[_MARK_S] = Fraction(1)
                aug_polys.append(aug)
            neg_g = {k: -v for k, v in goal_p.items()}
            aug_polys.append(neg_g)
            aug_polys.append({_MARK_S: Fraction(-1)})
            aug_target = dict(goal_p)
            aug_target[_MARK_S] = Fraction(1)
            sol_aug = solve_cone(aug_target, aug_polys,
                                 deadline=eff_deadline,
                                 max_pivots=_MAX_PIVOTS, diag=diag)
            info_cost['solve_reasons'].append(diag.get('reason'))
            info_cost['pivots_total'] += diag.get('pivots') or 0
            if sol_aug is None:
                return None
            t_val = Fraction(1) + sol_aug[-2]
            if t_val <= 0:
                info_cost['solve_reasons'].append('strict_rescale_mismatch')
                return None
            sol = [c / t_val for c in sol_aug[:len(cols)]]
            total = {}
            for poly, coeff in zip(polys, sol):
                if coeff:
                    total = add(total, poly, coeff)
            if total != goal_p:
                info_cost['solve_reasons'].append('strict_rescale_mismatch')
                return None
        else:
            sol = solve_cone(goal_p, polys, deadline=eff_deadline,
                             max_pivots=_MAX_PIVOTS, diag=diag)
            info_cost['solve_reasons'].append(diag.get('reason'))
            info_cost['pivots_total'] += diag.get('pivots') or 0
            if sol is None:
                return None
        if any(not _coeff_ok(c) for c in sol if c):
            info_cost['solve_reasons'].append('coeff_too_large')
            return None
        return sol

    def _build_final(cols, sol, cut_ref_index):
        """由求解系数编译最终节点；cut_ref_index: 候选下标->扩展 gamma 下标。"""
        # 合并同一来源的多列（等式正负列、域列）。
        merged = {}
        used = []
        strict = False
        has_weak = False
        for (poly, meta), coeff in zip(cols, sol):
            if not coeff:
                continue
            kind, key, sign = meta
            eff = coeff * sign if kind in ('ref', 'cut') else coeff
            if key is None and kind == 'const':
                mkey = ('const', None)
            elif kind in ('domain', 'domain1'):
                mkey = (kind, key)
            else:
                mkey = (kind, key)
            prev = merged.get(mkey)
            if prev is None:
                merged[mkey] = {'coeff': eff, 'poly': poly, 'meta': meta}
            else:
                merged[mkey]['coeff'] += eff
        entries = []
        for (kind, key), item in merged.items():
            coeff = item['coeff']
            if not coeff:
                continue
            entries.append((kind, key, coeff, item))
        offset = Fraction(0)
        for kind, key, coeff, item in entries:
            if kind == 'const':
                offset += coeff
                strict = strict or coeff > 0
                used.append(_entry('const', coeff, {'': Fraction(1)}, '>='))
                continue
            if kind == 'ref':
                src = gamma[key]
                if src.op != '=' and coeff <= 0:
                    return None, 'coeff_sign', []
                if src.op == '>':
                    strict = strict or coeff > 0
                has_weak = has_weak or src.op in ('>', '>=')
                used.append(_entry(f'ref{key}', coeff, _norm(src.p), src.op))
            elif kind == 'cut':
                ci = key
                cand = _current_candidates[ci]
                if cand['op'] != '=' and coeff <= 0:
                    return None, 'coeff_sign', []
                if cand['op'] == '>':
                    strict = strict or coeff > 0
                has_weak = has_weak or cand['op'] in ('>', '>=')
                used.append(_entry(cand['source'], coeff,
                                   _norm(cand['poly']), cand['op'],
                                   cand['reason']))
            elif kind == 'square':
                if coeff <= 0:
                    return None, 'coeff_sign', []
                # atom.squares 在核验器口径只给非严格（weak），不产生严格性。
                has_weak = True
                body = _square_bodies[key]
                used.append(_entry('square', coeff, item['poly'], '>=',
                                   f"square({poly_to_json(body)})"))
            elif kind in ('domain', 'domain1'):
                if coeff <= 0:
                    return None, 'coeff_sign', []
                has_weak = True
                if kind == 'domain' and domain == 'positive':
                    strict = strict or coeff > 0
                pol = mono(key) if kind == 'domain' else \
                    add(mono(key), {'': Fraction(1)}, -1)
                used.append(_entry(kind, coeff, pol,
                                   '>' if kind == 'domain' and domain == 'positive'
                                   else '>='))
        if goal.op == '=':
            if offset or has_weak:
                return None, 'equality_needs_eq_only', []
            terms = []
            for kind, key, coeff, _item in entries:
                if kind == 'const':
                    continue
                ref = key if kind == 'ref' else cut_ref_index[key]
                terms.append({'ref': ref, 'multiplier': {'': str(coeff)}})
            if not terms or len(terms) > _MAX_TERMS_IN_NODE:
                return None, 'empty_eq_combination', []
            total = {}
            for kind, key, coeff, _item in entries:
                if kind == 'const':
                    continue
                pol = _norm(gamma[key].p) if kind == 'ref' \
                    else _norm(_current_candidates[key]['poly'])
                total = add(total, pol, coeff)
            if total != goal_p:
                return None, 'sum_mismatch', []
            return {'rule': 'eq_combination', 'terms': terms}, None, used
        op_ev = '>' if strict else ('>=' if (has_weak or offset) else '=')
        if goal.op == '>' and op_ev != '>':
            return None, 'strictness_unmet', []
        if not _fact_implies(goal_p, op_ev, goal):
            return None, 'implication_failed', []
        terms, squares = [], []
        for kind, key, coeff, _item in entries:
            if kind == 'const':
                continue
            if kind == 'ref':
                terms.append({'ref': key, 'coeff': str(coeff)})
            elif kind == 'cut':
                terms.append({'ref': cut_ref_index[key], 'coeff': str(coeff)})
            elif kind == 'square':
                squares.append({'poly': poly_to_json(_square_bodies[key]),
                                'coeff': str(coeff)})
            else:
                terms.append({kind: key, 'coeff': str(coeff)})
        # 核验器对 terms 与 squares 分别限 32 项，合并计数会误拒合法证据。
        if len(terms) > _MAX_TERMS_IN_NODE or len(squares) > _MAX_TERMS_IN_NODE:
            return None, 'too_many_terms', []
        if not terms and not squares and not offset:
            return None, 'empty_combination', []
        node = {'rule': 'atom',
                'evidence': {'method': 'combination', 'terms': terms,
                             'squares': squares, 'offset': str(offset)}}
        return node, None, used

    def _wrap_cuts(node, used_cis):
        """按候选顺序逐层包 cut；引用编号为 gamma 长度起的追加位置。"""
        cur = node
        for ci in reversed(used_cis):
            cand = _current_candidates[ci]
            cur = {'rule': 'cut', 'formula': formula_to_json(cand['fact']),
                   'proof': cand['proof'], 'then': cur}
        return cur

    def _used_cut_indices(cols, sol):
        eff = {}
        for (_poly, meta), coeff in zip(cols, sol):
            if coeff and meta[0] == 'cut':
                eff[meta[1]] = eff.get(meta[1], Fraction(0)) + coeff * meta[2]
        return [ci for ci in sorted(eff) if eff[ci] != 0]

    _current_candidates = []

    # ---- 基础组合（compose=True/False 共用，无新 cut）----
    base_cols = _base_columns()
    sol = _solve(base_cols)
    if sol is not None:
        node, _err, used = _build_final(base_cols, sol, {})
        if node is not None:
            _tick()
            try:
                _verify(node, gamma, params, goal)
                return _finish(node, 'direct_base_combination', direct=True,
                               used=used)
            except ValueError:
                pass  # 基础节点被核验拒绝，继续尝试组合路径
    # ---- 生成新事实候选并尝试直证（两臂共用，消融在直证之后）----
    _tick()
    try:
        cands, directs, gen_info = _generate_candidates(
            gamma, params, goal, domain, deadline=eff_deadline)
    except TooLarge:
        # 生成失败只关闭新事实/直证来源，两臂共用的平方直证仍须尝试；
        # 计量上以 candidates_generated=0 与 generation_failed 区分
        # “尝试生成”与“真正进入组合/证书”的候选。
        cands, directs = [], []
        gen_info = {'error': 'TooLarge', 'truncated': True}
        info_cost['generation_failed'] = 'TooLarge'
    _current_candidates = cands
    info_cost['candidates_generated'] = len(cands)
    # candidates 只计真正进入本臂联合组合的 cut 候选；False 臂生成数
    # 另见 candidates_generated，proposed 不再混入未用 cut 候选。
    info_cost['candidates'] = len(cands) if compose else 0
    info_cost['direct_candidates'] = len(directs)
    info_cost['generation'] = gen_info

    for cand in directs:
        _tick()
        try:
            _verify(cand['proof'], gamma, params, cand['fact'])
        except ValueError:
            continue
        ratio = _ratio(goal_p, _norm(cand['poly']))
        if ratio is None or not _coeff_ok(ratio):
            continue
        if cand['op'] != '=' and ratio <= 0:
            continue
        node = None
        if cand['source'] == 'forall_instance' and cand['fact'] == goal:
            node = cand['proof']
        elif cand['source'] == 'product_sign' and goal.op in ('>=', '>') \
                and cand['op'] in ('>=', '>') and ratio > 0 \
                and isinstance(cand['proof'], dict) \
                and cand['proof'].get('rule') == 'product_order':
            # 无切直证：X*Y=Z 中 Y 取正有理常数 1/ratio 恢复目标实际系数。
            y_val = Fraction(1) / ratio
            y_json = poly_to_json({'': y_val})
            node = {'rule': 'product_order', 'y': y_json,
                    'z': cand['proof']['z'], 'product_terms': [],
                    'y_sign': {'poly': y_json, 'op': '>',
                               'evidence': {'kind': 'combination',
                                            'terms': [], 'squares': [],
                                            'offset': str(y_val)}},
                    'z_sign': cand['proof']['z_sign']}
        elif cand['source'] == 'eq_multiple' and cand['op'] == '=' \
                and goal.op == '=':
            # 无切直证：等式倍式乘子整体乘 ratio，恰得目标多项式。
            node = copy.deepcopy(cand['proof'])
            for term in node.get('terms', []):
                mult = term.get('multiplier', {})
                term['multiplier'] = {m: str(Fraction(c) * ratio)
                                      for m, c in mult.items()}
        if node is None:
            if goal.op == '=':
                if cand['op'] != '=':
                    continue
                then = {'rule': 'eq_combination',
                        'terms': [{'ref': len(gamma),
                                   'multiplier': {'': str(ratio)}}]}
            else:
                then = {'rule': 'atom',
                        'evidence': {'method': 'combination',
                                     'terms': [{'ref': len(gamma),
                                                'coeff': str(ratio)}],
                                     'squares': [], 'offset': '0'}}
            node = {'rule': 'cut', 'formula': formula_to_json(cand['fact']),
                    'proof': cand['proof'], 'then': then}
        _tick()
        try:
            _verify(node, gamma, params, goal)
        except ValueError:
            continue
        used = [_entry(cand['source'], ratio, _norm(cand['poly']),
                       cand['op'], cand['reason'])]
        return _finish(node, f"direct_{cand['source']}", direct=True, used=used)

    # ---- 平方列（两臂共用池，无 cut）：优先于联合新事实 ----
    sq_cols = _square_columns()
    if sq_cols:
        sq_all = base_cols + sq_cols
        sol = _solve(sq_all)
        if sol is not None:
            node, _err, used = _build_final(sq_all, sol, {})
            if node is not None:
                _tick()
                try:
                    _verify(node, gamma, params, goal)
                    reason = 'direct_square_combination' \
                        if any(u['source'] == 'square' for u in used) \
                        else 'direct_base_combination'
                    return _finish(node, reason, direct=True, used=used)
                except ValueError:
                    pass  # 核验拒绝后仍可走联合路径
    if not compose:
        return _finish(None, 'no_direct_or_square_combination')

    if not cands:
        return _finish(None, 'no_candidates')

    # ---- 一次联合精确选择（基础/平方列在前，新事实作可选列）----
    cols = base_cols + sq_cols + _cut_columns(cands)
    sol = _solve(cols)
    if sol is None:
        return _finish(None, 'joint_no_solution')
    used_cis = _used_cut_indices(cols, sol)
    cut_ref_index = {ci: len(gamma) + pos for pos, ci in enumerate(used_cis)}
    for ci in used_cis:
        _tick()
        try:
            _verify(cands[ci]['proof'], gamma, params, cands[ci]['fact'])
        except ValueError:
            return _finish(None, 'candidate_verify_failed')
    inner, err, used = _build_final(cols, sol, cut_ref_index)
    if inner is None:
        return _finish(None, err or 'build_failed')
    node = _wrap_cuts(inner, used_cis) if used_cis else inner
    _tick()
    try:
        _verify(node, gamma, params, goal)
    except ValueError:
        return _finish(None, 'final_verify_failed')
    if used_cis:
        return _finish(node, 'joint_combination', direct=False, used=used)
    reason = 'direct_square_combination' \
        if any(u['source'] == 'square' for u in used) \
        else 'direct_base_combination'
    return _finish(node, reason, direct=True, used=used)
