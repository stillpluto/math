"""qsearch 到通用递降内核 (gdescent) 的可靠路由与独立重放。

数学依据：无限递降的良序原理——正整数集无无限严格递降链。假设
候选方程有正整数解，取最小解 (按右端底数)，通用递降步骤在保持
方程与正性的同时给出更小的正整数解，矛盾；故候选方程无正整数解，
而原方程的正整数解经指数映射给出候选解的正整数解 (gdcheck 逐项
复核该映射)，所以原方程亦无正整数解。gdescent/gdcheck 已对上述
良序与逐步变换给出独立核验，本模块只负责把量化命题的分支形状
可靠地对齐到那个单方程问题，不新增任何数学规则。

逻辑对齐 (plan/build)：以下目标在引入新鲜特征变量 (eigen) 后都
归约到同一纯算术分支问题——分支给出一个等式原子，变量全部有
严格正性出处 (positive 域自动给出，或分支中的显式 ``v>0`` /
``v>=1``)，于是“分支可满足 ⟹ 该等式有正整数解”，递降证书证明后
者不可能，前者亦不可能：

- ``FalseF``：分支等式直接与递降结论矛盾；
- ``Atom !=`` 与 ``Not(Atom =)``：假设等式成立即落入分支；
- ``Not(Exists ...)`` (¬∃)：对存在变量取特征变量并实例化正文；
- ``ForAll ...`` 后接上述形状 (∀¬ 形式)：对全称变量取特征变量。

防御性收紧（不满足即不路由，只返回搜索失败，不是反例）：

- 域只接受 integer/natural/positive；real 下递降的正整数语义不成立；
- 分支可含任意复合前提 (∃/∨ 消去后 qsearch 仍保留原复合式)：
  只取能经合取消去得到的根据叶 (Atom 与 ``gcd(a,b)=1`` 谓词)，
  其余叶 (析取/量词/蕴含/否定子树、其它谓词) 安全忽略——只用
  前提子集蕴含的等式与正性叶来反驳，已足够健全；
- 等式经约去内容 (g=<gcd 系数>) 并允许整体变号后，必须恰为
  “两个正项单项式之和等于一个单项式 (指数>=2、系数 1、三个不同
  变量)”，即 gdescent 的 parse 形状；不得有常数项或混合单项式；
- 等式每个变量必须已在作用域内且有严格正性出处 —— 这排除
  natural/integer 域的零解情形 (如 ``x^4+y^4=z^4`` 在自然数域有
  ``(0,0,0)`` 解)：递降只关于正整数解，不得冒充到允许零的分支；
- 出现的 ``gcd(a,b)=1`` (a、b 为单变量) 被提取并逐字绑定进节点，
  核验时从分支重建后比对；递降对原方程本身无条件成立，故互素
  只是来源绑定，不影响健全性 (无条件递降失败则整个路由失败)。

verify() 不信任搜索结果：它从节点自带的 eigen 列表重建分支，逐项
重算来源等式、作用域、正性、互素对与规则白名单绑定，然后调用
gdcheck.verify 对子证书独立重放。任一字段篡改都会被拒绝。

资源上限是搜索预算而非数学常数：单次递降尝试至多占用调用方
deadline 的剩余时间与 ``_MAX_ATTEMPT_SECONDS`` 秒的较小者，状态数
用 gdescent 自身默认值，深度用 DEFAULT_DEPTH。plan() 只做廉价
形状检查，通过后 build() 才真正启动递降搜索。
"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from math import gcd
from string import ascii_letters

from . import DEFAULT_DEPTH
from .algebra import Equation, Term
from .gdcheck import CONSTRUCTIVE_RULES, GENERIC_RULES, verify as _gd_verify
from .qformula import (MAX_VARS, Atom, And, Exists, FalseF, ForAll, Not,
                       Predicate, all_vars, atom, check_domain, mono,
                       poly_from_json, poly_to_json, subst)
from .statement import add, scale

_MAX_ATTEMPT_SECONDS = 2.0
_MAX_BRANCH = 64


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _is_letter(v):
    return isinstance(v, str) and len(v) == 1 and v in ascii_letters


def _mono_var(p, coeff=1):
    """p 恰为 coeff*mono(v) 时返回 v，否则 None。"""
    if not isinstance(p, dict) or len(p) != 1:
        return None
    (m, c), = p.items()
    if c != coeff or len(m) != 1:
        return None
    return m


def _normalize(gamma, params, goal, eigen_values=None):
    """把目标归一化为纯算术分支问题。

    返回 (branch_gamma, branch_params, leaf_goal, eigen_pairs)，
    leaf_goal 为 FalseF 或 Atom '!='；形状不支持返回 None。
    eigen_values 给定时 (核验重建) 必须按序恰好消费完节点给出的列表，
    且每个 eigen 在当步必须新鲜 (不在当前 params/前提/目标中)。
    """
    gamma = tuple(gamma)
    params = tuple(params)
    eigen = []
    values = iter(eigen_values) if eigen_values is not None else None

    def take(bound, cur_gamma, cur_params, cur_goal):
        if values is not None:
            try:
                e = next(values)
            except StopIteration:
                raise _Bad('eigen 列表与目标形状不匹配') from None
            _req(_is_letter(e), 'eigen 必须是单字母变量')
            _req(e not in cur_params, 'eigen 已在作用域内，会逃逸')
            _req(all(e not in all_vars(g) for g in cur_gamma), 'eigen 出现在前提中')
            _req(e not in all_vars(cur_goal), 'eigen 出现在目标中，会逃逸')
        else:
            forbidden = set(cur_params)
            for g in cur_gamma:
                forbidden.update(all_vars(g))
            forbidden.update(all_vars(cur_goal))
            e = next((c for c in ascii_letters if c not in forbidden), None)
            _req(e is not None, '没有可用的新鲜特征变量')
        eigen.append([bound, e])
        return e

    while True:
        _req(len(eigen) <= MAX_VARS, '特征变量过多')
        if isinstance(goal, ForAll):
            e = take(goal.var, gamma, params, goal)
            params = params + (e,)
            goal = subst(goal.body, goal.var, mono(e))
            continue
        if isinstance(goal, Not) and isinstance(goal.sub, Exists):
            cur = goal.sub
            while isinstance(cur, Exists):
                e = take(cur.var, gamma, params, cur)
                params = params + (e,)
                cur = subst(cur.body, cur.var, mono(e))
            gamma = gamma + (cur,)
            goal = FalseF()
            break
        if (isinstance(goal, Not) and isinstance(goal.sub, Atom)
                and goal.sub.op == '=' and goal.sub.modulus == 0):
            gamma = gamma + (goal.sub,)
            goal = FalseF()
            break
        if isinstance(goal, FalseF):
            break
        if isinstance(goal, Atom) and goal.op == '!=' and goal.modulus == 0:
            gamma = gamma + (atom(goal.p, '='),)
            break
        return None
    if values is not None:
        _req(next(values, None) is None, 'eigen 列表有多余项')
    return gamma, params, goal, eigen


def _leaves(gamma):
    """根据叶列表 [(idx, path, leaf)]：只沿 And 下探收集 Atom/Predicate 叶。

    非合取子树 (Or/Exists/ForAll/Imp/Not/FalseF) 不是已实例化的分支
    事实，其中的原子不能当作前提使用，整体忽略。原始复合前提在
    ∃/∨ 消去后仍留在 gamma 中，但实例化进入 gamma 的分支叶是另一
    条根据条目，不受影响。
    """
    out = []

    def walk(f, idx, path):
        if isinstance(f, And):
            walk(f.left, idx, path + ('left',))
            walk(f.right, idx, path + ('right',))
        elif isinstance(f, (Atom, Predicate)):
            out.append((idx, path, f))

    for i, g in enumerate(gamma):
        walk(g, i, ())
    return out


def _eq_poly(eq):
    """algebra.Equation.polynomial() 转回 qformula 单项式字典。"""
    out = {}
    for factors, c in eq.polynomial().items():
        out[''.join(v * e for v, e in factors)] = c
    return out


def _to_equation(p):
    """多项式 p=0 转 algebra 方程：约内容、允许整体变号后须为
    两正项 (系数 1 的纯幂单项) 之和等于一项纯幂单项的几何形状。
    返回 (Equation, flip) 或 None。"""
    if not p or any(v.denominator != 1 for v in p.values()):
        return None
    content = 0
    for v in p.values():
        content = gcd(content, abs(int(v)))
    prim = scale(p, Fraction(1, content)) if content > 1 else dict(p)
    for flip in (False, True):
        signed = scale(prim, -1) if flip else prim
        pos = [(m, c) for m, c in signed.items() if c > 0]
        neg = [(m, c) for m, c in signed.items() if c < 0]
        if len(pos) != 2 or len(neg) != 1:
            continue
        if any(c != 1 for _, c in pos) or neg[0][1] != -1:
            continue

        def pure_term(m):
            if len(m) < 2 or len(set(m)) != 1:
                return None
            return Term(((m[0], len(m)),), 1)

        lhs = [pure_term(m) for m, _ in pos]
        rhs = pure_term(neg[0][0])
        if any(t is None for t in lhs) or rhs is None:
            continue
        eq = Equation(tuple(lhs), rhs)
        if len(eq.names) != 3 or _eq_poly(eq) != signed:
            continue
        return eq, flip
    return None


def _strict_positive_var(leaf, params_set):
    """分支原子能严格推出某作用域变量 >0 时返回该变量。

    只认规范形态：``v>0`` (原子 p=mono(v), op='>') 与 ``v>=1``
    (p=mono(v)-1, op='>=')；整数域下后者等价于 v>0。
    带模原子 (modulus!=0) 不是序事实，不得充当正性出处。
    """
    if leaf.modulus != 0:
        return None
    v = _mono_var(leaf.p)
    if v is not None and leaf.op == '>' and v in params_set:
        return v
    if leaf.op == '>=':
        for m, c in leaf.p.items():
            if len(m) == 1 and c == 1:
                rest = add(leaf.p, mono(m), -1)
                if rest == {'': -1} and m in params_set:
                    return m
    return None


def _branch_info(branch_gamma, branch_params, domain):
    """重建分支信息：coprime 对、正性变量集、合格等式候选表。
    域/作用域畸形返回 None；复合前提与其它谓词叶按 _leaves 忽略。"""
    if domain not in ('integer', 'natural', 'positive'):
        return None
    if len(branch_gamma) > _MAX_BRANCH or len(branch_params) > MAX_VARS:
        return None
    if len(set(branch_params)) != len(branch_params) or not all(
            _is_letter(v) for v in branch_params):
        return None
    leaves = _leaves(branch_gamma)
    params_set = set(branch_params)
    coprime = set()
    positive = set(params_set) if domain == 'positive' else set()
    one = {'': Fraction(1)}
    for _idx, _path, leaf in leaves:
        if isinstance(leaf, Predicate):
            # 只收集规范的 gcd(a,b)=1 叶作绑定；其余谓词叶忽略
            # (路由只用前提子集，同合取叶取舍原则)。
            if leaf.name != 'gcd' or len(leaf.polys) != 3:
                continue
            a, b, t = leaf.polys
            va, vb = _mono_var(a), _mono_var(b)
            if t != one or va is None or vb is None or va == vb:
                continue
            if va not in params_set or vb not in params_set:
                continue
            coprime.add(tuple(sorted((va, vb))))
        elif domain != 'positive':
            v = _strict_positive_var(leaf, params_set)
            if v is not None:
                positive.add(v)
    candidates = {}
    for idx, path, leaf in leaves:
        if not (isinstance(leaf, Atom) and leaf.op == '=' and leaf.modulus == 0):
            continue
        conv = _to_equation(leaf.p)
        if conv is None:
            continue
        eq, flip = conv
        eq_vars = set(eq.names)
        if not eq_vars <= params_set or not eq_vars <= positive:
            continue
        candidates.setdefault(str(eq), (idx, path, leaf.p, eq, flip))
    return {'coprime': sorted(coprime), 'positive': positive,
            'candidates': candidates}


def plan(gamma, params, goal, domain):
    """廉价形状检查：返回内部计划 dict 或 None (不启动递降搜索)。"""
    try:
        norm = _normalize(gamma, params, goal)
        if norm is None:
            return None
        branch_gamma, branch_params, leaf, eigen = norm
        info = _branch_info(branch_gamma, branch_params, domain)
        if info is None or not info['candidates']:
            return None
        cands = [{'source_ref': i, 'source_path': list(path), 'poly': p,
                  'equation': eq, 'flip': flip,
                  'vars': sorted(eq.names)}
                 for i, path, p, eq, flip in info['candidates'].values()]
        return {'gamma': tuple(gamma), 'params': tuple(params), 'goal': goal,
                'domain': domain, 'branch_gamma': branch_gamma,
                'branch_params': branch_params, 'leaf': leaf, 'eigen': eigen,
                'coprime': [list(c) for c in info['coprime']],
                'candidates': cands}
    except Exception:
        return None


def build(info, deadline=None, allowed_rules=GENERIC_RULES):
    """对计划中的每个候选等式有界调用 gdescent，返回绑定节点或 None。

    allowed_rules 为调用方 descent_rules：必须落在通用或构造白名单内，
    否则不启动搜索 (禁用项不得被量词入口绕开)。
    """
    from .gdescent import search_equation
    if not info:
        return None
    allowed = GENERIC_RULES if allowed_rules is None else frozenset(allowed_rules)
    if not (allowed <= GENERIC_RULES or allowed <= CONSTRUCTIVE_RULES):
        return None
    for cand in info['candidates']:
        now = time.monotonic()
        if deadline is not None and now >= deadline:
            return None
        limit = _MAX_ATTEMPT_SECONDS
        if deadline is not None:
            limit = min(limit, deadline - now)
        if limit <= 0:
            return None
        try:
            result = search_equation(
                cand['equation'], max_depth=DEFAULT_DEPTH,
                max_states=200_000, time_limit=limit,
                rules=allowed, measure_mode='rhs')
        except Exception:
            continue
        if result.get('status') != 'proved' or not result.get('certificate'):
            continue
        try:
            cert = json.loads(json.dumps(result['certificate']))
        except Exception:
            continue
        node = {'rule': 'kernel_descent', 'domain': info['domain'],
                'scope': list(info['branch_params']),
                'eigen': [list(e) for e in info['eigen']],
                'source': {'kind': 'gamma', 'ref': cand['source_ref'],
                           'path': list(cand['source_path'])},
                'equation': poly_to_json(cand['poly']),
                'flip': cand['flip'],
                'positive': list(cand['vars']),
                'coprime': [list(c) for c in info['coprime']],
                'rules': list(cert['rules']),
                'certificate': cert}
        try:
            if verify(node, info['gamma'], info['params'], info['goal'],
                      info['domain'], allowed) is True:
                return node
        except Exception:
            continue
    return None


def propose(gamma, params, goal, domain, deadline=None, allowed_rules=GENERIC_RULES):
    """plan + build 的便捷入口；失败返回 None (搜索失败，不是反例)。"""
    info = plan(gamma, params, goal, domain)
    return build(info, deadline=deadline, allowed_rules=allowed_rules) if info else None


# ---------------- 独立重放 ----------------

_FIELDS = {'rule', 'domain', 'scope', 'eigen', 'source', 'equation', 'flip',
           'positive', 'coprime', 'rules', 'certificate'}


def verify(node, gamma, params, goal, domain, allowed_rules=GENERIC_RULES):
    """独立重建分支并重放递降子证书；成功返回 True，否则抛 ValueError。

    allowed_rules 是调用方的 descent_rules (None 表示完整 GENERIC)：
    子证书声明的规则必须全集落在其中。
    """
    try:
        return _verify(node, gamma, params, goal, domain, allowed_rules)
    except _Bad as e:
        raise ValueError(str(e)) from None
    except ValueError:
        raise
    except Exception as e:
        raise ValueError(f'kernel_descent 节点无法核验：{e}') from None


def _verify(node, gamma, params, goal, domain, allowed_rules=GENERIC_RULES):
    allowed = GENERIC_RULES if allowed_rules is None else frozenset(allowed_rules)
    _req(allowed <= GENERIC_RULES or allowed <= CONSTRUCTIVE_RULES,
         'descent_rules 超出通用白名单或混用预置与构造规则')
    _req(isinstance(domain, str) and domain in ('integer', 'natural', 'positive'),
         'kernel_descent 只适用于整数类域')
    _req(isinstance(gamma, (tuple, list)) and len(gamma) <= _MAX_BRANCH,
         'gamma 应为公式元组')
    gamma = tuple(gamma)
    _req(isinstance(params, (tuple, list)) and len(params) <= MAX_VARS
         and all(_is_letter(v) for v in params)
         and len(set(params)) == len(params), 'params 不合法')
    params = tuple(params)
    # 内部入口不得绕开域校验：同余原子 (modulus!=0) 不是分支等式/序事实。
    try:
        check_domain(domain, goal, *gamma)
    except Exception as e:
        raise _Bad(f'公式域不合法：{e}') from None
    _req(isinstance(node, dict) and set(node) == _FIELDS, 'kernel_descent 字段不合法')
    _req(node['rule'] == 'kernel_descent', '节点规则不是 kernel_descent')
    _req(node['domain'] == domain, '节点域与核验域不符')
    _req(type(node['flip']) is bool, 'flip 必须是布尔值')
    _req(isinstance(node['scope'], list)
         and all(_is_letter(v) for v in node['scope']), 'scope 不合法')
    _req(isinstance(node['eigen'], list)
         and all(isinstance(e, list) and len(e) == 2
                 and all(_is_letter(v) for v in e) for e in node['eigen']),
         'eigen 不合法')
    src = node['source']
    _req(isinstance(src, dict) and set(src) == {'kind', 'ref', 'path'}
         and src['kind'] == 'gamma' and type(src['ref']) is int
         and isinstance(src['path'], list) and len(src['path']) <= 16
         and all(p in ('left', 'right') for p in src['path']), 'source 不合法')
    _req(isinstance(node['positive'], list)
         and all(_is_letter(v) for v in node['positive']), 'positive 不合法')
    _req(isinstance(node['coprime'], list)
         and all(isinstance(c, list) and len(c) == 2
                 and all(_is_letter(v) for v in c) for c in node['coprime']),
         'coprime 不合法')
    _req(isinstance(node['rules'], list)
         and all(isinstance(r, str) for r in node['rules']), 'rules 不合法')
    cert = node['certificate']
    _req(isinstance(cert, dict)
         and set(cert) == {'goal', 'candidate', 'map', 'rules', 'tree'},
         '子证书字段不合法')
    _req(node['rules'] == cert.get('rules')
         and set(cert['rules']) <= allowed, '规则白名单绑定不符')
    eq_poly = poly_from_json(node['equation'])

    # 从节点 eigen 重建分支 (不采信搜索时挑的特征变量之外的任何声明)
    values = [e for _bound, e in node['eigen']]
    norm = _normalize(gamma, params, goal, eigen_values=values)
    _req(norm is not None, '目标形状不支持 kernel_descent')
    branch_gamma, branch_params, _leaf, eigen = norm
    _req(eigen == node['eigen'], 'eigen 与目标绑定变量不匹配')
    _req(list(branch_params) == node['scope'], 'scope 与重建的作用域不符')
    info = _branch_info(branch_gamma, branch_params, domain)
    _req(info is not None, '分支作用域或域不合法')
    _req(node['coprime'] == [list(c) for c in info['coprime']],
         'coprime 与分支重建不符')

    # 来源等式：按 ref/path 在分支中定位叶，逐项比对多项式与朝向
    _req(0 <= src['ref'] < len(branch_gamma), 'source 引用越界')
    cur = branch_gamma[src['ref']]
    for step in src['path']:
        _req(isinstance(cur, And), 'source 路径穿越了非合取公式')
        cur = cur.left if step == 'left' else cur.right
    _req(isinstance(cur, Atom) and cur.op == '=' and cur.modulus == 0
         and cur.p == eq_poly, 'source 等式与节点 equation 多项式不符')
    conv = _to_equation(eq_poly)
    _req(conv is not None, 'equation 不是两项纯幂之和等于一项纯幂的形状')
    eq, flip = conv
    _req(flip is node['flip'], 'flip 朝向与 equation 重算不符')
    eq_vars = sorted(eq.names)
    _req(set(eq_vars) <= set(branch_params), '等式变量逸出作用域')
    _req(node['positive'] == eq_vars, 'positive 与等式变量不符')
    _req(set(eq_vars) <= info['positive'],
         '等式变量缺少严格正性出处 (递降只覆盖正整数解)')
    _req(cert.get('goal') == str(eq), '子证书原题与重建的等式不符')

    # 子证书独立重放 (gdcheck 自带映射/gdcheck 白名单校验)
    try:
        depth = _gd_verify(str(eq), cert, allowed)
    except Exception as e:
        raise _Bad(f'递降子证书重放失败：{e}') from None
    _req(type(depth) is int and depth >= 0, '子证书未给出有效递降深度')
    return True
