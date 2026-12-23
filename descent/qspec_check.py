"""通用全称实例化（specialize）的独立核验器（不导入任何搜索模块）。

数学规则（初等依据，逐条在本文件重放）：

假设已有经 ``qrep_check`` 重验的全称表示事实

- 自然版 ``all_rep_nat(W)``：``forall t in N, exists w in N^d, Q(w)=t``；
- 整数版 ``all_rep_int(W)``：``forall t in N, exists z in Z^d, Q(z)=t``
  （被表示数 t 的论域是自然数，整数只是见证域），

其中 ``Q`` 为正定整系数对角二次型。再设 ``P`` 为整系数一元多项式，
且已独立证明对（下述域上的）一切 n 都有 ``P(n)>=0``（见下）。
则对原题的任意参数 n：

- 域包含：n 为自然数（自然域）或整数（整数域）时，整系数给出
  ``P(n)`` 为整数；非负给出 ``P(n) in N``，故全称事实可用
  ``t := P(n)`` 实例化（全称实例化 + 域包含 N ⊆ Z 的取向由域决定）；
- 等式替换：实例化得到 ``Q(w)=P(n)``（自然域 w 为自然向量；整数域
  w 为整数向量），与原题体 ``Q(w)-P(n)=0`` 逐项相同。

整数域必须同时覆盖负半轴：``P`` 在 ``Z`` 上非负由两条半轴证书给出，
正半轴 ``n>=0`` 与负半轴代入 ``n=-m (m>=0)`` 的多项式 ``P(-m)``，
缺一条半轴即拒绝。``positive`` 域拒绝：正整数见证要求每个分量
``>=1``，而全称表示事实只给出自然/整数见证，不能冒充正见证。

非负证书（``poly_nonneg_nat`` / ``poly_nonneg_int``，等级 E1）的重放：

- 每条半轴给移位点 ``S``、有限前缀值 ``R(0),...,R(S-1)`` 与尾部
  ``R(S+m)`` 按 ``m`` 的二项式展开系数（``R`` 为 ``P`` 或 ``P(-·)``）；
- 核验器自算多项式求值与二项式展开逐项比对（有限前缀仅是完整证书
  的一部分，单独截断即因长度/系数不一致被拒），并要求前缀值全部
  ``>=0``、尾部系数全部 ``>=0``；于是 ``m>=0`` 时尾部为非负系数
  单项式之和 ``>=0``（E1 有序环事实），与前缀合起来覆盖整条半轴。

证书 ``qspec_plan`` v1 严格绑定：外部原式（经 ``verify_goal`` 强制与
内嵌 statement 逐项精确一致，禁止自证题面）、抽取的权重 ``W`` 与
多项式 ``P``（整系数、次数与系数有界、规范修剪）、域（仅 natural /
integer）、基证书请求（自然版须为 ``all_rep_nat(W)``，整数版须为
``all_rep_int(W)``，子结论降格拒绝）与非负证书的系数/域/半轴顺序。
基证书经 ``qrep_check.verify`` 完整重放其内部证明图，本文件不把
任何目标已证结论当作公理，也不导入搜索模块。
"""
from __future__ import annotations

from fractions import Fraction
from math import comb

from .qformula import (And, Atom, Exists, ForAll, Imp, compile_context,
                       formula_from_json, formula_to_json, parse_formula,
                       parse_given, poly_vars)
from .qrep_check import validate_weights as _validate_weights
from .qrep_check import verify as _qrep_verify

# 供 qsearch 适配层复用与 qrep_check 相同的严格权重校验（同一实现）
validate_weights = _validate_weights

MAX_DEGREE = 8
MAX_COEFF = 10 ** 6
MAX_SHIFT = 4096
_MAX_WEIGHT = 10 ** 6
_DOMAINS = ('natural', 'integer')
_BASE_REQUEST = {'natural': 'all_rep_nat', 'integer': 'all_rep_int'}
_POLY_KIND = {'natural': 'poly_nonneg_nat', 'integer': 'poly_nonneg_int'}


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _is_int(v):
    return type(v) is int


def _trim(coeffs):
    out = list(coeffs)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _check_coeffs(raw, what='多项式系数'):
    """规范系数表：list[int] 低次到高次、末项非零（常数表除外）、有界。"""
    _req(type(raw) is list and 1 <= len(raw) <= MAX_DEGREE + 1,
         f'{what} 须为长度 1..{MAX_DEGREE + 1} 的 list[int]')
    for c in raw:
        _req(_is_int(c) and abs(c) <= MAX_COEFF,
             f'{what} 须为有界真整数（bool/浮点/非整数系数拒绝）')
    _req(len(raw) == 1 or raw[-1] != 0, f'{what} 末项须非零（规范修剪）')
    return list(raw)


def _eval(coeffs, x):
    total = 0
    for c in reversed(coeffs):
        total = total * x + c
    return total


def _shifted(coeffs, shift):
    """R(shift+m) 按 m 的展开系数（整数二项式展开）。"""
    deg = len(coeffs) - 1
    out = []
    for j in range(deg + 1):
        total = 0
        for k in range(j, deg + 1):
            total += coeffs[k] * comb(k, j) * shift ** (k - j)
        out.append(total)
    return _trim(out)


# ---------------- 原题 AST 独立抽取（核验端） ----------------

def _check_given_atom(g, param):
    _req(isinstance(g, Atom) and g.op in ('>=', '>') and g.modulus == 0,
         'given 只许参数下界原子')
    _req(set(poly_vars(g.p)) <= {param}, 'given 不得引入参数以外的新前提')
    _req(g.p.get(param) == Fraction(1) and set(g.p) <= {param, ''}
         and g.p.get('', Fraction(0)).denominator == 1
         and g.p.get('', Fraction(0)) <= 0,
         'given 须形如 param-c>=0/>0（c 为非负整数常数）')


def _flatten_given(g, out):
    if isinstance(g, And):
        _flatten_given(g.left, out)
        _flatten_given(g.right, out)
    else:
        out.append(g)


def parse_spec_goal_ast(f, given_fs, domain):
    """抽取 ``forall n exists w. Q(w)=P(n)`` 形状（支持顶层蕴含包裹）。

    ``P`` 须为整系数一元多项式（分母非 1 的系数拒绝）、次数/系数有界；
    域只许 natural/integer（positive/real 拒绝）。返回
    {'weights', 'param', 'witness_vars', 'poly'}。
    """
    _req(type(domain) is str and domain in _DOMAINS,
         'specialize 只处理 natural/integer 域（positive 见证域拒绝）')
    imp_ants = []
    while isinstance(f, Imp):
        imp_ants.append(f.left)
        f = f.right
    _req(isinstance(f, ForAll), '原式须以恰一个全称参数开头（实例冒充全称拒绝）')
    param = f.var
    body = f.body
    _req(not isinstance(body, ForAll), '恰许一个全称参数，多个全称参数拒绝')
    exists = []
    while isinstance(body, Exists):
        exists.append(body.var)
        body = body.body
    _req(bool(exists), '须有 ∃ 见证链')
    _req(len(set(exists)) == len(exists) and param not in exists,
         '见证变量须互异且不同于参数（变量捕获拒绝）')
    flat = []
    for g in list(imp_ants) + list(given_fs or []):
        _flatten_given(g, flat)
    for g in flat:
        _check_given_atom(g, param)
    _req(isinstance(body, Atom) and body.op == '=' and body.modulus == 0,
         '体须为等式原子')
    exists_set = set(exists)
    sq, pmons = {}, {}
    for mon, c in body.p.items():
        if mon == '':
            pmons[0] = pmons.get(0, Fraction(0)) + c
        elif len(mon) == 2 and mon[0] == mon[1] and mon[0] in exists_set:
            sq[mon[0]] = sq.get(mon[0], Fraction(0)) + c
        elif set(mon) == {param}:
            pmons[len(mon)] = pmons.get(len(mon), Fraction(0)) + c
        else:
            raise _Bad('体中出现交叉项/混合项/见证高次项，拒绝')
    _req(set(sq) == exists_set, '平方项须恰覆盖全部见证变量')
    # 取向：乘以 f∈{1,-1} 化为 Q(w)-P(n)=0；须恰一取向使 Q 系数为正整数
    chosen = None
    for factor in (1, -1):
        qc = {v: factor * c for v, c in sq.items()}
        if all(c.denominator == 1 and 1 <= c <= _MAX_WEIGHT
               for c in qc.values()):
            _req(chosen is None, 'Q 取向不唯一，拒绝')
            chosen = (factor, qc)
    _req(chosen is not None, '平方系数须同号为正整数（Q 正定取向拒绝）')
    factor, qc = chosen
    pc = {d: -factor * c for d, c in pmons.items() if c != 0}
    for c in pc.values():
        _req(c.denominator == 1 and abs(c) <= MAX_COEFF,
             'P 系数须为有界整数（非整数系数/除法拒绝）')
    deg = max(pc) if pc else 0
    _req(deg <= MAX_DEGREE, 'P 次数超界，拒绝')
    poly = _trim([int(pc.get(d, Fraction(0))) for d in range(deg + 1)])
    weights = [int(qc[v]) for v in exists]
    return {'weights': weights, 'param': param,
            'witness_vars': list(exists), 'poly': poly}


def _decode_ast(raw):
    if isinstance(raw, dict):
        return formula_from_json(raw)
    return formula_from_json(formula_to_json(raw))


def _check_statement(statement, ws, domain, external=None):
    """内嵌原式严检；external=(goal_ast, given_asts, domain) 时强制一致。"""
    _req(isinstance(statement, dict)
         and set(statement) == {'goal_ast', 'given_ast', 'domain',
                                'goal_text', 'given_text'}, 'statement 字段不合法')
    _req(type(statement['domain']) is str
         and statement['domain'] in _DOMAINS
         and statement['domain'] == domain, 'statement 域不合法或与证书域不符')
    _req(type(statement['given_ast']) is list
         and len(statement['given_ast']) <= 16, 'given_ast 不合法')
    _req(statement['goal_text'] is None or type(statement['goal_text']) is str,
         'goal_text 不合法')
    _req(statement['given_text'] is None or type(statement['given_text']) is str,
         'given_text 不合法')
    if statement['goal_text'] is None:
        _req(statement['given_text'] in (None, ''),
             'goal_text 为空时 given_text 须为空（伪造前提拒绝）')
    _req(type(statement['goal_ast']) is dict,
         '内嵌 goal_ast 须为 JSON dict（AST 对象不得冒充）')
    _req(all(type(g) is dict for g in statement['given_ast']),
         '内嵌 given_ast 元素须为 JSON dict')
    f_cert = _decode_ast(statement['goal_ast'])
    _req(formula_to_json(f_cert) == statement['goal_ast'],
         '内嵌 goal_ast 非规范重编码（数值/字段篡改拒绝）')
    given_cert = [_decode_ast(g) for g in statement['given_ast']]
    _req([formula_to_json(g) for g in given_cert] == statement['given_ast'],
         '内嵌 given_ast 非规范重编码（数值/字段篡改拒绝）')
    if statement['goal_text'] is not None:
        _req(type(statement['given_text']) is str, 'given_text 不合法')
        encoded, enc_given, _ = compile_context(statement['goal_text'],
                                                statement['given_text'])
        _req(formula_to_json(parse_formula(encoded)) == statement['goal_ast'],
             '原文重解析与内嵌 goal_ast 不一致（原式篡改拒绝）')
        parsed_given = parse_given(enc_given) if enc_given.strip() else []
        _req([formula_to_json(g) for g in parsed_given] == statement['given_ast'],
             '原文重解析与内嵌 given_ast 不一致（前提篡改拒绝）')
    if external is not None:
        goal_ast, given_asts, ext_domain = external
        _req(type(ext_domain) is str and ext_domain == statement['domain'],
             '外部 domain 与 cert statement 域不一致')
        _req(type(given_asts) is list, '外部 given_asts 须为 list')
        f_ext = _decode_ast(goal_ast)
        given_ext = [_decode_ast(g) for g in given_asts]
        _req(f_ext == f_cert, '外部 goal_ast 与 cert 内嵌原式不完全一致（禁止自证题面）')
        _req(given_ext == given_cert, '外部 given_asts 与 cert 内嵌前提不完全一致')
        f, given_fs = f_ext, given_ext
    else:
        f, given_fs = f_cert, given_cert
    ex = parse_spec_goal_ast(f, given_fs, statement['domain'])
    _req(ex['weights'] == list(ws), '原式抽取权重与 weights 不一致（篡改拒绝）')
    return ex


# ---------------- 非负证书重放 ----------------

def _check_side(side, coeffs, want_side):
    _req(isinstance(side, dict)
         and set(side) == {'side', 'shift', 'prefix', 'tail'}, '半轴证书字段不合法')
    _req(side['side'] == want_side and type(side['side']) is str,
         f'半轴须按规范顺序为 {want_side}（截断/调包/重排拒绝）')
    shift = side['shift']
    _req(_is_int(shift) and 0 <= shift <= MAX_SHIFT, 'shift 须为有界真整数')
    prefix = side['prefix']
    _req(type(prefix) is list and len(prefix) == shift,
         '有限前缀长度须恰等于 shift（截断拒绝）')
    for i, v in enumerate(prefix):
        _req(_is_int(v), '前缀值须为真整数（bool/浮点拒绝）')
        _req(v == _eval(coeffs, i), '前缀值与 R(i) 精确求值不一致（篡改拒绝）')
        _req(v >= 0, '前缀出现负值，非负证书不成立')
    tail = side['tail']
    _req(type(tail) is list and all(_is_int(v) for v in tail),
         '尾部系数须为真整数 list')
    expect = _shifted(coeffs, shift)
    _req(tail == expect,
         '尾部系数与 R(shift+m) 二项式展开不一致（截断/改系数拒绝）')
    _req(all(v >= 0 for v in tail), '尾部系数须全部非负')


def _check_poly_cert(poly_cert, coeffs, domain):
    _req(isinstance(poly_cert, dict)
         and set(poly_cert) == {'kind', 'version', 'coeffs', 'domain', 'sides'},
         'poly_cert 字段不合法')
    _req(poly_cert['kind'] == _POLY_KIND[domain]
         and type(poly_cert['kind']) is str, 'poly_cert kind 与域不符（调包拒绝）')
    _req(_is_int(poly_cert['version']) and poly_cert['version'] == 1,
         'poly_cert version 须为真整数 1')
    _req(type(poly_cert['domain']) is str and poly_cert['domain'] == domain,
         'poly_cert domain 与证书域不符')
    got = _check_coeffs(poly_cert['coeffs'], 'poly_cert 系数')
    _req(got == list(coeffs), 'poly_cert 系数与原式抽取的 P 不一致（改系数拒绝）')
    sides = poly_cert['sides']
    _req(type(sides) is list, 'sides 须为 list')
    if domain == 'natural':
        _req(len(sides) == 1, '自然域非负证书须恰一条正半轴（截断/多余半轴拒绝）')
        _check_side(sides[0], list(coeffs), 'pos')
    else:
        _req(len(sides) == 2,
             '整数域非负证书须恰正负两条半轴（负半轴未覆盖拒绝）')
        _check_side(sides[0], list(coeffs), 'pos')
        neg = _trim([c if i % 2 == 0 else -c for i, c in enumerate(coeffs)])
        _check_side(sides[1], neg, 'neg')


# ---------------- 证书核验 ----------------

def _verify_inner(weights, cert, external=None):
    ws = _validate_weights(weights)
    _req(isinstance(cert, dict)
         and set(cert) == {'kind', 'version', 'weights', 'domain', 'poly',
                           'statement', 'base_cert', 'poly_cert'},
         '证书字段不合法')
    _req(cert['kind'] == 'qspec_plan' and type(cert['kind']) is str
         and _is_int(cert['version']) and cert['version'] == 1,
         '证书类型/版本不符（version 须为真整数 1）')
    _req(type(cert['domain']) is str and cert['domain'] in _DOMAINS,
         '证书域只许 natural/integer（positive 拒绝）')
    _req(_validate_weights(cert['weights']) == ws,
         '证书 weights 与指定不一致（跨形式/改权重拒绝）')
    poly = _check_coeffs(cert['poly'])
    _req(cert['statement'] is not None, '整题证书必须内嵌原式供比对')
    ex = _check_statement(cert['statement'], ws, cert['domain'], external=external)
    _req(ex['poly'] == poly, '证书 poly 与原式抽取不一致（调包拒绝）')
    # 基证书：完整重放内部证明图，且请求须恰为该域所需全称结论（防降格）
    base = cert['base_cert']
    _req(isinstance(base, dict), 'base_cert 须为 qrep 计划证书 dict')
    _req(_qrep_verify(ws, base) is True, '基证书 qrep 内部证明图重验失败')
    want_req = [_BASE_REQUEST[cert['domain']], list(ws)]
    got_req = base.get('request')
    _req(type(got_req) is list and len(got_req) == 2
         and type(got_req[0]) is str and got_req[0] == want_req[0]
         and type(got_req[1]) is list
         and all(_is_int(v) for v in got_req[1]) and got_req[1] == want_req[1],
         '基证书请求须恰为全称表示结论（子结论降格/跨形式拒绝）')
    _check_poly_cert(cert['poly_cert'], poly, cert['domain'])
    return True


def verify(weights, cert):
    """True 仅表示实例化链完整重放（原式自检 + 基图 + 非负证书）。畸形一律 False。"""
    try:
        return _verify_inner(weights, cert) is True
    except Exception:
        return False


def verify_goal(goal_ast, given_asts, domain, cert):
    """以外部原式 AST 验整题：强制与内嵌语义逐项精确一致、域只许
    natural/integer（positive 拒绝）。``goal_ast`` / ``given_asts``
    元素可为 AST 对象或其 JSON dict；``given_asts`` 须为 list（可空）。"""
    try:
        if not isinstance(cert, dict):
            return False
        return _verify_inner(cert.get('weights'), cert,
                             external=(goal_ast, given_asts, domain)) is True
    except Exception:
        return False
