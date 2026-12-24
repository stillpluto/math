"""量化命题的独立核验器：只重放自然演绎证书，不导入搜索器。"""
from __future__ import annotations

from fractions import Fraction
from math import gcd, isqrt
from collections import Counter
from string import ascii_letters

from .statement import DOMAINS, ONE, add, evaluate, mono, mul, power, scale
from .qformula import (MAX_DEPTH, Atom, And, Exists, FalseF, ForAll, Imp, Not, Or,
                       atom, bound_vars, check_domain, formula_from_json, free_vars,
                       is_quantifier_free,
                       Predicate, predicate, compile_context, expand_predicate,
                       parse_formula, parse_given, poly_from_json,
                       poly_vars, prepare, subst)


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _num(raw):
    _req(isinstance(raw, str) and len(raw) <= 2048, '应为有理数字符串')
    try:
        v = Fraction(raw)
    except (ValueError, ZeroDivisionError):
        raise _Bad('应为有理数字符串') from None
    _req(str(v) == raw, '有理数应为既约分数形式')
    return v


def _poly_node(data, params, what='多项式'):
    p = poly_from_json(data)
    _req(set(poly_vars(p)) <= set(params), f'{what}含有作用域外的变量')
    return p


def _sign_set(op):
    return {'=': {'zero'}, '!=': {'neg', 'pos'}, '>=': {'zero', 'pos'},
            '>': {'pos'}, '<=': {'neg', 'zero'}, '<': {'neg'}}[op]


def _flip_set(s):
    return {('pos' if x == 'neg' else 'neg' if x == 'pos' else x) for x in s}


def _ratio(p, q):
    """若 p = k*q 返回 k（q 非空多项式），否则 None。"""
    if not q or not p:
        return None
    if set(p) != set(q):
        return None
    k = None
    for key in q:
        r = p[key] / q[key]
        if k is None:
            k = r
        elif r != k:
            return None
    return k


def _fact_implies(p_ev, op_ev, goal):
    """事实 p_ev op_ev 0 是否蕴含原子 goal。"""
    if goal.op == '|':
        return op_ev == '=' and not p_ev and not goal.p
    gp = goal.p
    if not gp:
        return 'zero' in _sign_set(goal.op)
    if not p_ev:
        # 0=0（或恒等组合）绝不能推出非空多项式原子的任何关系
        return False
    k = _ratio(p_ev, gp)
    if k is None or k == 0:
        return False
    s = _sign_set(op_ev)
    if k < 0:
        s = _flip_set(s)
    return s <= _sign_set(goal.op)


def _facts_incompatible(p1, op1, p2, op2):
    if not p1:
        return 'zero' not in _sign_set(op1)
    if not p2:
        return 'zero' not in _sign_set(op2)
    if p1 == p2:
        return not (_sign_set(op1) & _sign_set(op2))
    k = _ratio(p2, p1)
    if k is None:
        return False
    s2 = _sign_set(op2)
    if k < 0:
        s2 = _flip_set(s2)
    return not (_sign_set(op1) & s2)


def _holds_const(p, op, modulus=0):
    if set(p) - {''}:
        return None
    v = p.get('', Fraction(0))
    if op == '|':
        return v.denominator == 1 and int(v) % modulus == 0
    return {'=': v == 0, '!=': v != 0, '>=': v >= 0, '>': v > 0}[op]


def _domain_fact(domain, term):
    """term: ('domain', v) 或 ('domain1', v)；返回 (poly, op) 或 None。"""
    kind, v = term
    if domain == 'natural':
        return (mono(v), '>=') if kind == 'domain' else None
    if domain == 'positive':
        if kind == 'domain':
            return (mono(v), '>')
        return (add(mono(v), {'': Fraction(1)}, -1), '>=')
    return None


def _check_term_domain(term, gamma, params, domain, node, verify_fn):
    """分数系数的整数见证须有整除依据。自然数、正整数还要单独检查符号。"""
    if domain != 'real' and any(v.denominator != 1 for v in term.values()):
        i = node.get('integer_ref')
        _req(type(i) is int and 0 <= i < len(gamma), '缺少整数商的整除依据')
        premise = gamma[i]
        _req(isinstance(premise, Atom) and premise.op == '|'
             and scale(term, premise.modulus) == premise.p, '整除前提与见证不匹配')
    else:
        _req('integer_ref' not in node, '多余的整数商依据')
    if domain == 'natural':
        obvious = all(v >= 0 for v in term.values())
        if obvious:
            _req('domain_proof' not in node, '多余的域证明')
        else:
            _req('domain_proof' in node, '见证项无法证明非负（不在自然数域内）')
            verify_fn(node['domain_proof'], gamma, params, atom(term, '>='))
    elif domain == 'positive':
        obvious = (bool(term) and all(v >= 0 for v in term.values())
                   and any(v > 0 for v in term.values()))
        if obvious:
            _req('domain_proof' not in node, '多余的域证明')
        else:
            _req('domain_proof' in node, '见证项无法证明为正（不在正整数域内）')
            verify_fn(node['domain_proof'], gamma, params, atom(term, '>'))
    else:
        _req('domain_proof' not in node, '该域下见证项不需要域证明')


def _predicate_value(f, env):
    """只计算已赋值整数上的数论关系，大整数素性超预算则不判定。"""
    if not set(free_vars(f)) <= set(env):
        return None
    values = [evaluate(p, env) for p in f.polys]
    if any(v.denominator != 1 for v in values):
        return None
    args = list(map(int, values))
    if f.name == 'gcd' and len(args) == 3:
        a, b, t = args
        return gcd(a, b) == t
    if f.name == 'divides':
        d, c = args
        return c % d == 0 if d else c == 0
    if f.name == 'is_prime':
        n, = args
        if n < 2:
            return False
        if isqrt(n) <= 10000:
            return all(n % d for d in range(2, isqrt(n) + 1))
    return None


def _premise(node, gamma, name):
    i = node['ref']
    _req(type(i) is int and 0 <= i < len(gamma), '数论前提下标无效')
    f = gamma[i]
    _req(isinstance(f, Predicate) and f.name == name, '数论前提类型不符')
    return f.polys


class _Verifier:
    def __init__(self, domain, descent_rules=None, qrep=True):
        self.domain = domain
        self.descent_rules = descent_rules
        # qrep 控制两类历史表示法证书的重放，与搜索是否启用实验无关。
        self.qrep = qrep
        self.count = 0

    def verify_node(self, node, gamma, params, goal, depth=0):
        self.count += 1
        if depth == 0:
            # 入口统一域校验：直接调用内部 API 时不得绕开 check_domain
            # (如 '=' 带 modulus!=0 的伪同余原子会冒充等式/序事实)。
            check_domain(self.domain, goal, *gamma)
        _req(self.count <= 2000, '证明节点过多')
        _req(depth <= MAX_DEPTH + 60, '证明嵌套过深')
        _req(isinstance(node, dict) and isinstance(node.get('rule'), str), '证明节点格式不合法')
        rule = node['rule']
        handler = getattr(self, '_r_' + rule, None)
        _req(handler is not None, f'未知规则 {rule}')
        return handler(node, gamma, params, goal, depth)

    def _r_residue_fact(self, node, gamma, params, goal, depth):
        from .qresidue import verify
        _req(verify(node, gamma, self.domain, goal) is True, '余数推论无效')

    def _r_residue_clash(self, node, gamma, params, goal, depth):
        from .qresidue import verify_clash
        _req(isinstance(goal, FalseF), '同余矛盾只能证明矛盾')
        _req(verify_clash(node, gamma, self.domain) is True, '同余矛盾无效')

    def _r_product_order(self, node, gamma, params, goal, depth):
        from .qorder import verify
        _req(verify(node, gamma, self.domain, goal) is True, '乘积序证据无效')

    def _r_poly_factor_order(self, node, gamma, params, goal, depth):
        from .qpolyorder import verify
        _req(verify(node, gamma, self.domain, goal) is True, '因子乘积序证据无效')

    def _r_well_order(self, node, gamma, params, goal, depth):
        from .qdescent import verify
        _req(verify(node, gamma, self.domain, goal) is True, '良序递降证据无效')

    def _r_residue_obstruction(self, node, gamma, params, goal, depth):
        from .qshift import verify
        _req(verify(node, gamma, self.domain, goal) is True, '平方和障碍证据无效')

    def _r_half_obstruction(self, node, gamma, params, goal, depth):
        from .qhalf import verify
        _req(verify(node, gamma, self.domain, goal, params) is True, '半和半差证据无效')

    def _r_recursive_witness(self, node, gamma, params, goal, depth):
        from .qrecurrence import verify
        _req(verify(node, gamma, params, goal, self.domain) is True,
             '通用递归见证归纳无效')

    def _r_difference_induction(self, node, gamma, params, goal, depth):
        from .qinvariant import verify
        _req(verify(node, gamma, params, goal, self.domain) is True,
             '辅助差分不变量归纳无效')

    def _r_interval_induction(self, node, gamma, params, goal, depth):
        from .qinterval_check import verify
        _req(verify(node, gamma, params, goal, self.domain) is True,
             '可变宽度区间分类归纳无效')

    def _r_finite_collision(self, node, gamma, params, goal, depth):
        from .qfinite_check import verify
        _req(verify(node, gamma, params, goal, self.domain) is True,
             '有限计数碰撞无效')

    def _r_poly_nonneg_nat(self, node, gamma, params, goal, depth):
        from . import qnonneg
        _req(set(node) == {'rule', 'cert'} and node['rule'] == qnonneg.RULES.get(self.domain),
             '多项式非负证书与域不匹配')
        coeffs = qnonneg.coefficients(goal, params)
        _req(coeffs is not None, '目标须为当前作用域内的整系数一元多项式非负式')
        qnonneg.check(node['cert'], coeffs, self.domain)
        return True

    _r_poly_nonneg_int = _r_poly_nonneg_nat

    def _r_qrep_goal(self, node, gamma, params, goal, depth):
        # 透明容器：只允许在顶层对当前全称原题调用 qrep_check.verify_goal，
        # 显式传入核验器实际在证的 wrapped goal、given 列表与 domain，绝不
        # 传证书内嵌自报的 goal/given/domain；子目标、具体实例、子结论
        # 请求与禁用开关一律拒绝。verify_goal 内部再强制 request 为整题
        # all_rep_nat、自然数域与原式形状（恰一全称参数），适配层不以
        # verify(weights, cert) 代替整题入口。老证书（无此规则）不受影响。
        _req(self.qrep, 'qrep_goal 已禁用')
        _req(depth == 0, 'qrep_goal 只允许证明顶层原题')
        _req(self.domain == 'natural', 'qrep_goal 只允许自然数域')
        head = goal
        while isinstance(head, Imp):
            head = head.right
        _req(isinstance(head, ForAll), 'qrep_goal 只允许全称原题结论')
        _req(set(node) == {'rule', 'cert'} and isinstance(node['cert'], dict),
             'qrep_goal 字段不合法')
        try:
            from . import qrep_check
        except Exception:
            _req(False, 'qrep 核验模块缺失')
        verify_goal = getattr(qrep_check, 'verify_goal', None)
        _req(callable(verify_goal), 'qrep 核验模块缺少 verify_goal')
        # given 上下文须为 list（verify_goal 严格类型）；goal 传 wrapped，
        # 它已包含 prepare 隐含全称化后的原题结构。
        _req(verify_goal(goal, list(gamma), self.domain, node['cert']) is True,
             'qrep 事实图核验无效')

    def _r_qspec_goal(self, node, gamma, params, goal, depth):
        # 通用实例化透明容器：与 qrep_goal 同受 qrep 消融开关控制（独立
        # 于 descent_rules）。仅顶层、仅 natural/integer 域全称原题；
        # 显式传入当前 wrapped AST、given 列表与 domain 给
        # qspec_check.verify_goal，其内部再强制基证书为全称表示引理、
        # P 整系数且已独立证明非负（整数域须覆盖负半轴）。positive
        # 见证域在此拒绝（基引理不给正见证）。
        _req(self.qrep, 'qspec_goal 已禁用（qrep 消融）')
        _req(depth == 0, 'qspec_goal 只允许证明顶层原题')
        _req(self.domain in ('natural', 'integer'),
             'qspec_goal 只允许 natural/integer 域（positive 拒绝）')
        head = goal
        while isinstance(head, Imp):
            head = head.right
        _req(isinstance(head, ForAll), 'qspec_goal 只允许全称原题结论')
        _req(set(node) == {'rule', 'cert'} and isinstance(node['cert'], dict),
             'qspec_goal 字段不合法')
        try:
            from . import qspec_check
        except Exception:
            _req(False, 'qspec 核验模块缺失')
        verify_goal = getattr(qspec_check, 'verify_goal', None)
        _req(callable(verify_goal), 'qspec 核验模块缺少 verify_goal')
        _req(verify_goal(goal, list(gamma), self.domain, node['cert']) is True,
             'qspec 实例化证书核验无效')

    def _r_kernel_descent(self, node, gamma, params, goal, depth):
        # kernel_route.verify 从节点 eigen 重建分支，独立重放 gdcheck 子证书，
        # 并受调用方 descent_rules 约束 (禁用规则不得绕开)。
        from .kernel_route import verify
        _req(verify(node, gamma, params, goal, self.domain,
                    self.descent_rules) is True, '通用递降路由证据无效')

    def _r_predicate_value(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule'} and isinstance(goal, Predicate)
             and _predicate_value(goal, {}) is True, '常值数论谓词不成立')

    def _r_unfold(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'proof'} and isinstance(goal, Predicate), '展开目标不符')
        body = expand_predicate(goal, self.domain, params)
        self._sub(node, 'proof', gamma, params, body, depth)

    def _r_definition(self, node, gamma, params, goal, depth):
        i = node['ref']
        _req(set(node) == {'rule', 'ref'} and type(i) is int and 0 <= i < len(gamma)
             and isinstance(gamma[i], Predicate), '被展开的谓词无效')
        _req(expand_predicate(gamma[i], self.domain, params) == goal, '定义展开不符')

    def _r_euclid_facts(self, node, gamma, params, goal, depth):
        # 续延规则：前缀模板逐项重放后，在扩展上下文验证任意 then 子证明。
        from .qeuclid import verify
        gamma2, params2 = verify(node, gamma, params, goal, self.domain)
        self.verify_node(node['then'], gamma2, params2, goal, depth + 1)

    def _r_divides_elim(self, node, gamma, params, goal, depth):
        """整除定义提取商：d|c ⟹ ∃k. c-d*k=0（整数域），自然/正域
        用差分形式 ∃u∃v. c-d*u+d*v=0（任意整数商都是两非负/正整数之差）。
        前提须逐项绑定：Predicate divides(d,c) 或常数模 Atom '|'。"""
        i = node.get('ref')
        _req(set(node) == {'rule', 'ref'} and type(i) is int
             and 0 <= i < len(gamma) and self.domain != 'real', '整除提取字段不合法')
        prem = gamma[i]
        if isinstance(prem, Predicate) and prem.name == 'divides' and len(prem.polys) == 2:
            d, c = prem.polys
        elif isinstance(prem, Atom) and prem.op == '|' and prem.modulus:
            d, c = scale(ONE, prem.modulus), prem.p
        else:
            _req(False, '整除提取前提必须是整除事实')
        _req(all(v.denominator == 1 for p in (d, c) for v in p.values())
             and not ((set(poly_vars(d)) | set(poly_vars(c))) - set(params)),
             '整除前提须为作用域内整数多项式')
        scope = set(poly_vars(d)) | set(poly_vars(c))
        if self.domain == 'integer':
            _req(isinstance(goal, Exists) and goal.var not in params
                 and goal.var not in scope
                 and isinstance(goal.body, Atom) and goal.body.op == '='
                 and goal.body.modulus == 0
                 and goal.body.p == add(c, mul(d, mono(goal.var)), -1),
                 '整除提取结论必须是商的存在式')
        else:
            _req(isinstance(goal, Exists) and isinstance(goal.body, Exists)
                 and goal.var != goal.body.var
                 and goal.var not in params and goal.body.var not in params
                 and goal.var not in scope and goal.body.var not in scope
                 and isinstance(goal.body.body, Atom) and goal.body.body.op == '='
                 and goal.body.body.modulus == 0
                 and goal.body.body.p == add(add(c, mul(d, mono(goal.var)), -1),
                                             mul(d, mono(goal.body.var)), 1),
                 '整除提取结论必须是差分商的存在式')

    def _r_gcd_divides(self, node, gamma, params, goal, depth):
        a, b, d = _premise(node, gamma, 'gcd')
        i = node['index']
        _req(set(node) == {'rule', 'ref', 'index'} and type(i) is int and i in (0, 1),
             '最大公约数投影无效')
        c = (a, b)[i]
        _req(goal == predicate('divides', d, c)
             or (isinstance(goal, Atom) and goal.op == '|' and goal.p == c
                 and scale(ONE, goal.modulus) == d), '公因子或被除数不符')

    def _r_prime_bound(self, node, gamma, params, goal, depth):
        p, = _premise(node, gamma, 'is_prime')
        _req(set(node) == {'rule', 'ref'} and goal == atom(add(p, ONE, -1), '>'),
             '素数下界不符')

    def _r_prime_split(self, node, gamma, params, goal, depth):
        """素数定义的两个全称变量实例化。乘积与两个正性前提分别重放。"""
        _req(set(node) == {'rule', 'ref', 'factors', 'positive', 'equation'}
             and isinstance(node['factors'], list) and len(node['factors']) == 2
             and isinstance(node['positive'], list) and len(node['positive']) == 2,
             '素数分解格式不符')
        p, = _premise(node, gamma, 'is_prime')
        factors = [_poly_node(t, params) for t in node['factors']]
        _req(all(c.denominator == 1 for t in factors for c in t.values()), '因子不是整系数多项式')
        for f, proof in zip(factors, node['positive']):
            self.verify_node(proof, gamma, params, atom(f, '>'), depth + 1)
        self._sub(node, 'equation', gamma, params, atom(add(p, mul(*factors), -1)), depth)
        _req(goal == Or(*(atom(add(f, ONE, -1)) for f in factors)), '因子为一的分类结论不符')

    def _r_divides_intro(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'quotient', 'equation'} and self.domain != 'real', '整除证据无效')
        if isinstance(goal, Predicate) and goal.name == 'divides':
            divisor, dividend = goal.polys
        else:
            _req(isinstance(goal, Atom) and goal.op == '|', '整除目标不符')
            divisor, dividend = scale(ONE, goal.modulus), goal.p
        quotient = _poly_node(node['quotient'], params)
        _req(all(c.denominator == 1 for c in quotient.values()), '商必须为整数')
        self._sub(node, 'equation', gamma, params, atom(add(dividend, mul(divisor, quotient), -1)), depth)

    def _r_eq_combination(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'terms'} and isinstance(node['terms'], list)
             and 1 <= len(node['terms']) <= 32 and isinstance(goal, Atom) and goal.op == '=',
             '等式倍式格式无效')
        total = {}
        for item in node['terms']:
            _req(isinstance(item, dict) and set(item) == {'ref', 'multiplier'}, '倍式记录无效')
            i = item['ref']
            _req(type(i) is int and 0 <= i < len(gamma) and isinstance(gamma[i], Atom)
                 and gamma[i].op == '=', '倍式前提须为等式')
            total = add(total, mul(gamma[i].p, _poly_node(item['multiplier'], params)))
        _req(total == goal.p, '等式倍式之和与目标不符')

    def _r_incompatible(self, node, gamma, params, goal, depth):
        i = node['ref']
        _req(set(node) == {'rule', 'ref', 'proof'} and type(i) is int and 0 <= i < len(gamma)
             and isinstance(gamma[i], Atom) and gamma[i].op == '=' and isinstance(goal, FalseF),
             '矛盾须引用等式')
        self._sub(node, 'proof', gamma, params, atom(gamma[i].p, '>'), depth)

    # --- 基础 ---
    def _r_assumption(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'index'}, 'assumption 字段不合法')
        i = node['index']
        _req(type(i) is int and 0 <= i < len(gamma), '引用了无效的前提')
        _req(gamma[i] == goal, '该前提不是当前结论')
        return True

    def _r_atom(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'evidence'}, 'atom 字段不合法')
        _req(isinstance(goal, (Atom, FalseF)), 'atom 规则只能证明原子或矛盾')
        ev = node['evidence']
        _req(isinstance(ev, dict) and ev.get('method') in ('identity', 'combination'), 'atom 证据不合法')
        if ev['method'] == 'identity':
            _req(set(ev) == {'method'}, 'identity 证据字段不合法')
            _req(isinstance(goal, Atom), '恒真式不能直接证明矛盾')
            held = _holds_const(goal.p, goal.op, goal.modulus)
            _req(held is True, '该原子不是恒真式')
            return True
        _req(set(ev) == {'method', 'terms', 'squares', 'offset'}, 'combination 证据字段不合法')
        _req(isinstance(ev['terms'], list) and len(ev['terms']) <= 32, '组合项过多')
        _req(isinstance(ev['squares'], list) and len(ev['squares']) <= 32, '平方项过多')
        p_ev, strict, weak = {}, False, False
        neq_terms = 0
        for t in ev['terms']:
            _req(isinstance(t, dict) and 'coeff' in t, '组合项格式不合法')
            coeff = _num(t['coeff'])
            if set(t) == {'ref', 'coeff'}:
                i = t['ref']
                _req(type(i) is int and 0 <= i < len(gamma), '组合引用无效')
                src = gamma[i]
                _req(isinstance(src, Atom) and src.op != '|', '组合前提必须是普通原子')
                if src.op == '=':
                    pass
                elif src.op == '!=':
                    _req(coeff != 0, '不等式前提系数不能为零')
                    neq_terms += 1
                else:
                    _req(coeff > 0, '不等式前提只能取正系数')
                    weak = True
                    if src.op == '>':
                        strict = True
                p_ev = add(p_ev, src.p, coeff)
            elif set(t) == {'domain', 'coeff'} or set(t) == {'domain1', 'coeff'}:
                kind = 'domain' if 'domain' in t else 'domain1'
                v = t[kind]
                _req(isinstance(v, str) and v in params, '域事实变量不在作用域内')
                fact = _domain_fact(self.domain, (kind, v))
                _req(fact is not None, '该域下没有这种域事实')
                _req(coeff > 0, '域事实只能取正系数')
                weak = True
                if fact[1] == '>':
                    strict = True
                p_ev = add(p_ev, fact[0], coeff)
            else:
                _req(False, '组合项字段不合法')
        for s in ev['squares']:
            _req(isinstance(s, dict) and set(s) == {'poly', 'coeff'}, '平方项格式不合法')
            coeff = _num(s['coeff'])
            _req(coeff > 0, '平方项系数必须为正')
            base = _poly_node(s['poly'], params, '平方底多项式')
            p_ev = add(p_ev, power(base, 2), coeff)
            weak = True
        offset = _num(ev['offset'])
        _req(offset >= 0, '常数偏移必须非负')
        if offset:
            p_ev = add(p_ev, {'': Fraction(1)}, offset)
            strict = True
        if neq_terms:
            # != 前提只能单独缩放使用：与平方/常数/其他项相加可能抵消为零
            _req(neq_terms == 1 and len(ev['terms']) == 1 and not ev['squares'] and offset == 0,
                 '不等式 != 前提只能单独缩放')
            op_ev = '!='
        else:
            op_ev = '>' if strict else ('>=' if weak else '=')
        if isinstance(goal, FalseF):
            # 仅当证据事实本身为假常量命题（如 0>0）或与某前提不相容才构成矛盾；
            # 0>=0、0=0 为真，绝不能推出矛盾
            if _holds_const(p_ev, op_ev) is False:
                return True
            for src in gamma:
                if isinstance(src, Atom) and src.op != '|' and _facts_incompatible(p_ev, op_ev, src.p, src.op):
                    return True
            _req(False, '该组合没有推出矛盾')
        _req(_fact_implies(p_ev, op_ev, goal), '该组合没有推出目标原子')
        return True

    def _r_false_elim(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'proof'}, 'false_elim 字段不合法')
        self.verify_node(node['proof'], gamma, params, FalseF(), depth + 1)
        return True

    # --- 联结词 ---
    def _sub(self, node, key, gamma, params, goal, depth):
        self.verify_node(node[key], gamma, params, goal, depth + 1)

    def _r_and_intro(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'left', 'right'} and isinstance(goal, And), 'and_intro 与结论不匹配')
        self._sub(node, 'left', gamma, params, goal.left, depth)
        self._sub(node, 'right', gamma, params, goal.right, depth)
        return True

    def _checked_formula(self, node, params):
        """手造 JSON 公式：自由变量必须已在作用域内，不得引入外层变量逃逸。"""
        f = formula_from_json(node['formula'])
        check_domain(self.domain, f)
        _req(set(free_vars(f)) <= set(params), '公式含有作用域外的自由变量')
        return f

    def _elim_pair(self, node, gamma, params, depth, name):
        _req(set(node) == {'rule', 'formula', 'proof'}, f'{name} 字段不合法')
        f = self._checked_formula(node, params)
        self.verify_node(node['proof'], gamma, params, f, depth + 1)
        return f

    def _r_and_elim_left(self, node, gamma, params, goal, depth):
        f = self._elim_pair(node, gamma, params, depth, 'and_elim_left')
        _req(isinstance(f, And) and f.left == goal, 'and_elim_left 结论不匹配')
        return True

    def _r_and_elim_right(self, node, gamma, params, goal, depth):
        f = self._elim_pair(node, gamma, params, depth, 'and_elim_right')
        _req(isinstance(f, And) and f.right == goal, 'and_elim_right 结论不匹配')
        return True

    def _r_or_intro_left(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'proof'} and isinstance(goal, Or), 'or_intro_left 与结论不匹配')
        self._sub(node, 'proof', gamma, params, goal.left, depth)
        return True

    def _r_or_intro_right(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'proof'} and isinstance(goal, Or), 'or_intro_right 与结论不匹配')
        self._sub(node, 'proof', gamma, params, goal.right, depth)
        return True

    def _r_or_elim(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'formula', 'premise', 'left', 'right'}, 'or_elim 字段不合法')
        f = self._checked_formula(node, params)
        _req(isinstance(f, Or), 'or_elim 前提不是析取')
        self.verify_node(node['premise'], gamma, params, f, depth + 1)
        self.verify_node(node['left'], gamma + (f.left,), params, goal, depth + 1)
        self.verify_node(node['right'], gamma + (f.right,), params, goal, depth + 1)
        return True

    def _r_order_cover(self, node, gamma, params, goal, depth):
        """order_cover（E1）：实数全序给出的覆盖析取，证书只含 rule。

        目标须为 2 或 3 个 Atom 叶的 Or；每叶多项式须为同一非零多项式
        P 的非零有理倍（方向由倍数符号决定），关系只取 =/>=/> 且无模数，
        自由变量须在当前作用域内。符号集按倍数方向翻转后并集必须恰为
        {负, 零, 正}：允许严格互补二分（P>=0 ∨ -P>0 等）与标准三分，
        也允许彼此重叠的叶（如 P>=0 ∨ -P>=0）——本规则只证覆盖，
        不宣称各支互斥。覆盖公式完全由目标叶决定，证书无自报字段可篡改；
        分支的证明仍由 or_elim 等既有规则在扩展上下文中重放。
        """
        _req(set(node) == {'rule'}, 'order_cover 字段不合法')

        def leaves(f):
            if isinstance(f, Or):
                return leaves(f.left) + leaves(f.right)
            return [f]

        _req(isinstance(goal, Or), 'order_cover 目标必须是析取')
        ls = leaves(goal)
        _req(len(ls) in (2, 3), 'order_cover 叶数必须为 2 或 3')
        base = None
        signs = set()
        for leaf in ls:
            _req(isinstance(leaf, Atom) and leaf.op in ('=', '>=', '>')
                 and leaf.modulus == 0 and bool(leaf.p),
                 'order_cover 叶必须是无模数的非零序原子')
            _req(set(poly_vars(leaf.p)) <= set(params), 'order_cover 含作用域外变量')
            if base is None:
                base = leaf.p
            k = _ratio(leaf.p, base)
            _req(k is not None and k != 0, 'order_cover 各叶须为同一多项式的比例倍')
            s = _sign_set(leaf.op)
            if k < 0:
                s = _flip_set(s)
            signs |= s
        _req(signs == {'neg', 'zero', 'pos'}, 'order_cover 符号并集未覆盖正/零/负')
        return True

    def _r_imp_intro(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'proof'} and isinstance(goal, Imp), 'imp_intro 与结论不匹配')
        _req(set(free_vars(goal.left)) <= set(params), '蕴含前件含有作用域外的自由变量')
        self._sub(node, 'proof', gamma + (goal.left,), params, goal.right, depth)
        return True

    def _r_imp_elim(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'formula', 'major', 'minor'}, 'imp_elim 字段不合法')
        f = self._checked_formula(node, params)
        _req(isinstance(f, Imp) and f.right == goal, 'imp_elim 结论不匹配')
        self.verify_node(node['major'], gamma, params, f, depth + 1)
        self.verify_node(node['minor'], gamma, params, f.left, depth + 1)
        return True

    def _r_not_intro(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'proof'} and isinstance(goal, Not), 'not_intro 与结论不匹配')
        self.verify_node(node['proof'], gamma + (goal.sub,), params, FalseF(), depth + 1)
        return True

    def _r_not_elim(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'formula', 'proof', 'arg'} and isinstance(goal, FalseF), 'not_elim 字段不合法')
        f = self._checked_formula(node, params)
        _req(isinstance(f, Not), 'not_elim 前提不是否定式')
        self.verify_node(node['proof'], gamma, params, f, depth + 1)
        self.verify_node(node['arg'], gamma, params, f.sub, depth + 1)
        return True

    def _r_cut(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'formula', 'proof', 'then'}, 'cut 字段不合法')
        f = self._checked_formula(node, params)
        _req(set(free_vars(f)) <= set(params), 'cut 公式含有作用域外的自由变量')
        self.verify_node(node['proof'], gamma, params, f, depth + 1)
        self.verify_node(node['then'], gamma + (f,), params, goal, depth + 1)
        return True

    # --- 量词 ---
    def _r_forall_intro(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'eigen', 'proof'} and isinstance(goal, ForAll), 'forall_intro 与结论不匹配')
        e = node['eigen']
        _req(isinstance(e, str) and len(e) == 1 and e in ascii_letters, '特征变量必须是单个字母')
        _req(e not in params, '特征变量已在作用域内，会逃逸到外层结论')
        _req(e not in set(free_vars(goal.body)) - {goal.var}, '特征变量在结论中自由出现，会逃逸')
        for g in gamma:
            _req(e not in free_vars(g), '特征变量出现在前提中，会逃逸')
        inst = subst(goal.body, goal.var, mono(e))
        self.verify_node(node['proof'], gamma, params + (e,), inst, depth + 1)
        return True

    def _r_exists_intro(self, node, gamma, params, goal, depth):
        _req(set(node) <= {'rule', 'witness', 'proof', 'domain_proof', 'integer_ref'}
             and {'rule', 'witness', 'proof'} <= set(node) and isinstance(goal, Exists), 'exists_intro 与结论不匹配')
        w = _poly_node(node['witness'], params, '见证项')
        _check_term_domain(w, gamma, params, self.domain, node,
                           lambda n, g, p, goal2: self.verify_node(n, g, p, goal2, depth + 1))
        inst = subst(goal.body, goal.var, w)
        self.verify_node(node['proof'], gamma, params, inst, depth + 1)
        return True

    def _r_forall_elim(self, node, gamma, params, goal, depth):
        _req(set(node) <= {'rule', 'term', 'formula', 'proof', 'domain_proof', 'integer_ref'}
             and {'rule', 'term', 'formula', 'proof'} <= set(node), 'forall_elim 字段不合法')
        f = self._checked_formula(node, params)
        _req(isinstance(f, ForAll), 'forall_elim 前提不是全称式')
        term = _poly_node(node['term'], params, '实例项')
        _check_term_domain(term, gamma, params, self.domain, node,
                           lambda n, g, p, g2: self.verify_node(n, g, p, g2, depth + 1))
        _req(subst(f.body, f.var, term) == goal, 'forall_elim 实例化与结论不匹配')
        self.verify_node(node['proof'], gamma, params, f, depth + 1)
        return True

    def _r_exists_elim(self, node, gamma, params, goal, depth):
        _req(set(node) == {'rule', 'formula', 'premise', 'eigen', 'body'}, 'exists_elim 字段不合法')
        f = self._checked_formula(node, params)
        _req(isinstance(f, Exists), 'exists_elim 前提不是存在式')
        e = node['eigen']
        _req(isinstance(e, str) and len(e) == 1 and e in ascii_letters, '特征变量必须是单个字母')
        _req(e not in params and e != f.var, '特征变量已在作用域内或与绑定变量相同')
        _req(e not in free_vars(f), '特征变量出现在存在前提的自由变量中')
        _req(e not in free_vars(goal), '特征变量在结论中自由出现，会逃逸')
        for g in gamma:
            _req(e not in free_vars(g), '特征变量出现在其他前提中，会逃逸')
        self.verify_node(node['premise'], gamma, params, f, depth + 1)
        inst = subst(f.body, f.var, mono(e))
        self.verify_node(node['body'], gamma + (inst,), params + (e,), goal, depth + 1)
        return True


# ------------- 反例判定（仅限可判定情形） -------------

def _subst_env(f, env, bound=frozenset()):
    if isinstance(f, Atom):
        p = f.p
        for v, val in env.items():
            if v not in bound and v in ''.join(p):
                from .statement import replace as _replace
                p = _replace(p, v, {'': val})
        return atom(p, f.op, f.modulus)
    if isinstance(f, Not):
        return Not(_subst_env(f.sub, env, bound))
    if isinstance(f, (And, Or, Imp)):
        return type(f)(_subst_env(f.left, env, bound), _subst_env(f.right, env, bound))
    if isinstance(f, (ForAll, Exists)):
        return type(f)(f.var, _subst_env(f.body, env, bound | {f.var}))
    return f


def _sign_all_atom(a):
    """偶次单项式的同号和，给出全域符号上界。不能判定时不作结论。"""
    if a.op == '|':
        return None
    p = a.p
    if not p:
        return {'zero'}
    if any(n % 2 for term in p for n in Counter(term).values()):
        return None
    signs = set() if '' in p else {'zero'}
    if all(c > 0 for c in p.values()):
        return signs | {'pos'}
    if all(c < 0 for c in p.values()):
        return signs | {'neg'}
    return None


def _truth(f, env):
    """只肯定证成：返回 True 表示已证明为真，其余一律 None（不得返回 False）。

    单点赋值只能证成 ∃ 为真，不能证成 ∃ 为假；∀ 只能靠全赋值符号判定证真，
    符号不足以判定不能返回 False。保守语义避免把未知伪装成否定。
    """
    if isinstance(f, Predicate):
        return True if _predicate_value(f, env) is True else None
    if isinstance(f, Atom):
        g = _subst_env(f, env)
        if poly_vars(g.p):
            signs = _sign_all_atom(g)
            if signs is not None and signs <= _sign_set(g.op):
                return True
            return None
        return True if _holds_const(g.p, g.op, g.modulus) is True else None
    if isinstance(f, FalseF):
        return None
    if isinstance(f, Not):
        return _falsity(f.sub, env)
    if isinstance(f, And):
        return True if (_truth(f.left, env) is True and _truth(f.right, env) is True) else None
    if isinstance(f, Or):
        return True if (_truth(f.left, env) is True or _truth(f.right, env) is True) else None
    if isinstance(f, Imp):
        return True if (_falsity(f.left, env) is True or _truth(f.right, env) is True) else None
    if isinstance(f, Exists):
        if f.var in env:
            inst = subst(f.body, f.var, {'': env[f.var]})
            return True if _truth(inst, env) is True else None
        return None
    if isinstance(f, ForAll):
        body = _subst_env(f.body, env, {f.var})
        if isinstance(body, Atom):
            signs = _sign_all_atom(body)
            if signs is not None and signs <= _sign_set(body.op):
                return True
        return None
    return None


def _falsity(f, env):
    """只肯定证成：返回 True 表示已证明为假，其余一律 None（不得返回 False）。"""
    if isinstance(f, Predicate):
        return True if _predicate_value(f, env) is False else None
    if isinstance(f, Atom):
        g = _subst_env(f, env)
        if poly_vars(g.p):
            signs = _sign_all_atom(g)
            if signs is not None and not (signs & _sign_set(g.op)):
                return True
            return None
        return True if _holds_const(g.p, g.op, g.modulus) is False else None
    if isinstance(f, FalseF):
        return True
    if isinstance(f, Not):
        return True if _truth(f.sub, env) is True else None
    if isinstance(f, And):
        return True if (_falsity(f.left, env) is True or _falsity(f.right, env) is True) else None
    if isinstance(f, Or):
        return True if (_falsity(f.left, env) is True and _falsity(f.right, env) is True) else None
    if isinstance(f, Imp):
        return True if (_truth(f.left, env) is True and _falsity(f.right, env) is True) else None
    if isinstance(f, ForAll):
        if f.var in env:
            inst = subst(f.body, f.var, {'': env[f.var]})
            return True if _falsity(inst, env) is True else None
        return None
    if isinstance(f, Exists):
        body = _subst_env(f.body, env, {f.var})
        if isinstance(body, Atom):
            signs = _sign_all_atom(body)
            if signs is not None and not (signs & _sign_set(body.op)):
                return True
        return None
    return None


def _tree_instance(goal_f, given_fs, env):
    """由原题与 env 确定性地构造树反例要否证的实例（不采信证书自报公式）。

    允许至多一层显式外层 ∀（其变量须在 env 中）或隐式自由参数；
    env 必须恰等于 given 与结论核心的自由变量并集（外层 ∀ 变量计
    入），且不得含有核心的内层绑定变量（捕获）。蕴含前件剥离前须
    在该地面赋值下可判定为真。返回已完全代入的实例。
    """
    outer = goal_f.var if isinstance(goal_f, ForAll) else None
    core = goal_f.body if outer is not None else goal_f
    required = set(free_vars(core))
    if outer is not None:
        required.add(outer)
    for g in given_fs:
        required |= set(free_vars(g))
    _req(set(env) == required, '树反例 env 与参数集合不一致')
    _req(not (set(env) & set(bound_vars(core))),
         '树反例 env 含有内层绑定变量（捕获）')
    # 逐变量捕获避免代入（同一 subst 也作用于 Predicate 参数）
    inst = core
    for v, val in env.items():
        inst = subst(inst, v, {'': val})
    while isinstance(inst, Imp):
        _req(_truth(inst.left, {}) is True, '蕴含前件在该赋值下不为真')
        inst = inst.right
    _req(not free_vars(inst), '反例实例仍含有未赋值自由变量')
    return inst


def _verify_counterexample(proof, goal_f, given_fs, domain, descent_rules=None,
                           qrep=True):
    _req(set(proof) in ({'kind', 'env'}, {'kind', 'env', 'tree'}),
         '反例证书字段不合法')
    env_raw = proof['env']
    _req(isinstance(env_raw, dict) and len(env_raw) <= 16, '反例环境不合法')
    env = {}
    for k, raw in env_raw.items():
        _req(isinstance(k, str) and len(k) == 1 and k in ascii_letters, '反例变量必须是单个字母')
        v = _num(raw)
        if domain != 'real':
            _req(v.denominator == 1, '反例不在整数域内')
        if domain == 'natural':
            _req(v >= 0, '反例不在自然数域内')
        if domain == 'positive':
            _req(v > 0, '反例不在正整数域内')
        env[k] = v
    if 'tree' in proof:
        # 新式树反例：given 须无量词且在 env 下为真（与 legacy 同口径），
        # 实例由 _tree_instance 从原题确定性构造，tree 须以原有自然
        # 演绎规则证明该实例的否定（not_intro/exists_elim + 模穷尽
        # residue_clash 或符号 atom 等既有规则在 _Verifier 内重放，
        # descent_rules/qrep 消融开关同样生效）；证书不携带自报实例。
        _req(isinstance(proof['tree'], dict), '反例树不合法')
        for g in given_fs:
            _req(is_quantifier_free(g), '带量词的已知条件暂不支持反例证书')
            _req(_truth(g, env) is True, '反例不满足全部已知条件')
        inst = _tree_instance(goal_f, given_fs, env)
        _Verifier(domain, descent_rules, qrep).verify_node(
            proof['tree'], (), (), Not(inst))
        return True
    _req(set(free_vars(goal_f)) <= set(env), '反例没有赋值全部结论自由变量')
    for g in given_fs:
        _req(is_quantifier_free(g), '带量词的已知条件暂不支持反例证书')
        _req(set(free_vars(g)) <= set(env), '反例没有赋值全部已知条件变量')
        _req(_truth(g, env) is True, '反例不满足全部已知条件')
    _req(_falsity(goal_f, env) is True, '该赋值没有推翻结论（或无法判定量词公式真假）')
    return True


def verify(goal, certificate, given='', domain='integer', *, descent_rules=None,
           qrep=True):
    """成功返回 True；任何不符/篡改/不支持情形抛 ValueError。

    qrep 是与 descent_rules 独立的消融开关（须为 bool）：False 时任何
    qrep_goal / qspec_goal 节点一律拒绝；默认 True 仅表示允许分派，
    老证书无该规则、行为不变，qrep/qspec 模块缺失时该规则仍 fail-closed。"""
    try:
        _req(type(qrep) is bool, 'qrep 应为 bool')
        _req(isinstance(goal, str) and isinstance(given, str), 'goal/given 应为文本')
        _req(isinstance(domain, str) and domain in DOMAINS, '未知变量范围')
        _req(isinstance(certificate, dict) and set(certificate) == {'goal', 'given', 'domain', 'proof'},
             '证书字段不合法')
        _req(isinstance(certificate['goal'], str) and isinstance(certificate['given'], str)
             and certificate['domain'] == domain, '证书与指定的结论、条件或变量范围不一致')
        proof = certificate['proof']
        _req(isinstance(proof, dict) and isinstance(proof.get('kind'), str), '证明格式不合法')
        encoded, premises, names = compile_context(goal, given)
        if proof['kind'] == 'roots':
            from .qroots import verify as verify_roots
            _req(certificate['goal'] == goal and certificate['given'] == given,
                 '根构造证书与原题不符')
            return verify_roots(encoded, proof, premises, domain)
        goal_f = parse_formula(encoded)
        given_fs = parse_given(premises)
        claimed, assumptions, mapping = compile_context(certificate['goal'], certificate['given'])
        _req(mapping == names, '证书标识符与原题不符')
        check_domain(domain, goal_f, *given_fs)
        # 允许空格/记号差异，但公式 AST 必须逐项相同（篡改数字、变量、量词都会被拒）
        _req(parse_formula(claimed) == goal_f
             and parse_given(assumptions) == given_fs,
             '证书与指定的结论、条件或变量范围不一致')
        if proof['kind'] == 'counterexample':
            return _verify_counterexample(proof, goal_f, given_fs, domain,
                                          descent_rules, qrep)
        _req(proof['kind'] == 'proved' and set(proof) == {'kind', 'tree'}, '证明类型不合法')
        gamma, wrapped, params, _ = prepare(goal_f, given_fs)
        _Verifier(domain, descent_rules, qrep).verify_node(proof['tree'], gamma, params, wrapped)
        return True
    except _Bad as e:
        raise ValueError(str(e)) from None
    except ValueError:
        raise
    except Exception as e:  # 格式/类型错误统一拒绝
        raise ValueError(f'证书无法核验：{e}') from None
