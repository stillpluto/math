"""表示存在性符号化证明图的独立核验器（不导入任何搜索模块）。

结论均为带形式参数的签名（而非裸标签），例如
``("all_rep_nat", (1,1,1,1))``、``("rep_const", (1,1), 2)``、
``("k_not_dvd_prime",)``；每一步只由其 ``deps`` 的签名按下列
初等规则推出，整图不作可信一步。叶事实必须经对应局部核验器
重放，具体数值实例不能冒充全称结论：

- ``compose_fact(W)``：qcompose 通用证书经 ``qcompose_check``
  重算 Q(B(x,y))=Q(x)Q(y) 与 B_i(x,x)=λ_i·Q(x)；
- ``mul_closed(W)`` ← compose：双线性 → 乘法闭合。B(x,y) 为整数
  双线性值，Q(B(x,y))=Q(x)Q(y)，故表示数在乘法下闭合；
- ``div_quotient(W)`` ← compose：双线性 → 整除商。核验器独立
  重算对角系数 B[i][j][j]=λ_i·w_j 与非对角反对称性；于是任意
  整数 k>1 与 u≡w (mod k) 有 B_i(u,w)≡B_i(w,w)=λ_i·Q(w)，
  且 Q(B(u,w))=Q(u)Q(w)。若 Q(w)=k·n、Q(u)=k·k′，则
  z=B(u,w)/k 为整数向量且 Q(z)=k′·n（商式）；
- ``balance_fact(W)``：必须绑定 kind=``qbalance_bound`` 通用界
  证书（``qbalance_instance`` 实例证书一律拒绝冒充，见
  qbalance_check 文档：sum(weights)≤4 时对一切满足
  n>0、1<k、k∤n、Q(w)=k·n 的 (k,n,w) 给出 u≡w (mod k) 与
  Q(u)=k·k′、0<k′<k）；
- ``k_not_dvd_prime``：独立原子规则。素数定义（正 divisors 恰
  1 与 p）给出 1<k<p ⇒ k∤p：否则 k 是异于 1、p 的正因子；
- ``strict_descent(W)`` ← balance + div_quotient + k_not_dvd：
  对素数 p 与 1<k<p，k∤p（原子给出前提），balance 给出
  1≤k′<k（由 0<k′<k 取整保持），div_quotient 给出
  Q(z)=k′·p 的整数 z。严格性即 k′<k，1≤k′ 由 k′≥1 保持；
- ``collision_fact(W)``：qcollision 全素数证书经其核验器重放
  “∀素数 p ∃k,w 1≤k<p∧Q(w)=kp”；
- ``prime_rep(W)`` ← collision + strict_descent：对 k 强归纳：
  k=1 为 collision 见证本身；1<k<p 用 strict_descent 得更小
  k′ 的表示，再用归纳假设。良序保证终止；
- ``embed_*(W)`` ← 同目标子形式：子形式权重逐项等于大形式在
  映射坐标处的权重、映射单射且子形式维数严格更小；嵌入向量
  （其余坐标置零）满足 Q_big=Q_sub（代入逐项相等即可）。三维
  目标（nat/int/prime）各一条嵌规则，签名强制区分大小形式；
- ``const_rep(W,m)`` / ``zero_rep(W)``：有限基例的具体见证，
  Q(w)=m（或零向量 m=0）直接重算；
- ``all_rep_int(W)`` ← const(0)+const(1)+prime_rep+mul_closed：
  语义为 ∀n∈N ∃z∈Z^d Q(z)=n——被表示者 n 是自然数（全称命题的
  论域），整数向量 z 只是见证；名字中的 int 指见证域而非被
  表示数域。证明按 n 强归纳：0、1 基例；素数用 prime_rep；
  合数 n=a·b（a,b≥2<n）由归纳见证与 mul_closed 复合；
- ``sign_return(W)`` ← all_rep_int：逐坐标取绝对值回自然数域，
  Q 只依赖平方且权重为正。

整题接口 ``verify_goal(goal_ast, given_asts, domain, cert)``：
强制 request 为 all_rep_nat，外部 AST 与 cert 内嵌 statement
逐项精确一致（禁止自证题面），并经 ``verify`` 同一重放。
``verify(weights, cert)`` 仅凭 cert 内嵌原式自检（供子结论与
内部重放）。逐层严格类型：weights/m/version/映射/依赖 id 的
bool 与浮点一律拒绝。支持主入口已用全称量词（及顶层蕴含）包裹
的 AST。原式形状：恰一个 ∀ 参数（可带顶层/参数下界 given 蕴含）、
∃ 链恰 d 个互异见证、体 Q(x)=param 且系数等于 weights。
"""
from __future__ import annotations

from fractions import Fraction

from .qformula import (And, Atom, Exists, ForAll, Imp, compile_context,
                       formula_from_json, formula_to_json, parse_formula,
                       parse_given, poly_vars)
from .qcompose_check import parse_weights as _parse_weights
from .qbalance_check import verify as _balance_verify
from .qcollision_check import verify as _collision_verify
from .qcompose_check import verify as _compose_verify

MAX_NODES = 256
_MAX_ENTRY = 10 ** 6
_MAX_CONST_M = 10 ** 12

_FORM_RULES = {
    'compose_fact': 'compose',
    'collision_fact': 'collision_all',
    'balance_fact': 'balance_bound',
    'mul_closed': 'mul_closed',
    'div_quotient': 'div_quotient',
    'strict_descent': 'strict_descent',
    'prime_rep': 'prime_rep_int',
    'sign_return': 'all_rep_nat',
    'all_rep_int': 'all_rep_int',
    'zero_rep': 'rep_const',
}
_EMBED_RULES = {
    'embed_nat': 'all_rep_nat',
    'embed_int': 'all_rep_int',
    'embed_prime': 'prime_rep_int',
}
_REQUEST_NAMES = ('compose', 'collision_all', 'balance_bound', 'mul_closed',
                  'div_quotient', 'strict_descent', 'prime_rep_int',
                  'all_rep_int', 'all_rep_nat')


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _is_int(v):
    return type(v) is int


def _form_weights(raw):
    """严格形式权重（list[int]，拒绝 bool/浮点）；返回 tuple。"""
    _req(type(raw) is list, 'weights 须为 list[int]（bool/浮点/元组拒绝）')
    try:
        return tuple(_parse_weights(raw))
    except Exception:
        raise _Bad('weights 不合法') from None


def validate_weights(weights):
    """严格 weights（list[int] 拒绝 bool）；返回 list 副本。"""
    return list(_form_weights(weights))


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


def parse_universal_goal_ast(f, given_fs, domain):
    """抽取 ∀param ∃x Q(x)=param 全称形状（支持顶层蕴含包裹）。

    返回 {'weights', 'param', 'witness_vars'}。实例 AST（无全称
    参数/常数目标）、多参数、异域、越界前提一律拒绝。
    """
    _req(isinstance(domain, str) and domain == 'natural',
         '只处理自然数域全称表示命题（整数/正整数/实数域拒绝）')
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
    sq, lin, const = {}, {}, Fraction(0)
    for mon, c in body.p.items():
        if mon == '':
            const += c
        elif len(mon) == 2 and mon[0] == mon[1]:
            sq[mon[0]] = sq.get(mon[0], Fraction(0)) + c
        elif len(mon) == 1:
            lin[mon[0]] = lin.get(mon[0], Fraction(0)) + c
        else:
            raise _Bad('体中出现交叉项或高次项，拒绝')
    _req(set(sq) == set(exists), '平方项须恰覆盖全部见证变量')
    _req(set(lin) == {param} and const == 0
         and lin[param] in (Fraction(1), Fraction(-1)),
         '体须形如 Q(x)-param=0（或取负）')
    if lin[param] == 1:
        sq = {v: -c for v, c in sq.items()}
    weights = []
    for v in exists:
        c = sq[v]
        _req(c.denominator == 1 and 1 <= c <= 10 ** 6,
             '平方系数须为正整数（须与 weights 逐项一致）')
        weights.append(int(c))
    return {'weights': weights, 'param': param, 'witness_vars': list(exists)}


def _decode_ast(raw, what='AST'):
    if isinstance(raw, dict):
        return formula_from_json(raw)
    # AST 对象：经序列化往返校验类型（畸形对象在此拒绝）
    return formula_from_json(formula_to_json(raw))


def _check_statement(statement, ws, external=None):
    """内嵌原式严检；external=(goal_ast, given_asts, domain) 时强制与外部逐项一致。"""
    _req(isinstance(statement, dict)
         and set(statement) == {'goal_ast', 'given_ast', 'domain',
                                'goal_text', 'given_text'}, 'statement 字段不合法')
    _req(statement['domain'] == 'natural' and type(statement['domain']) is str,
         'statement 域须为 natural')
    _req(type(statement['given_ast']) is list
         and len(statement['given_ast']) <= 16, 'given_ast 不合法')
    _req(statement['goal_text'] is None or type(statement['goal_text']) is str,
         'goal_text 不合法')
    _req(statement['given_text'] is None or type(statement['given_text']) is str,
         'given_text 不合法')
    if statement['goal_text'] is None:
        # 无原文时 given_text 不得夹带伪造前提被静默忽略
        _req(statement['given_text'] in (None, ''),
             'goal_text 为空时 given_text 须为空（伪造前提拒绝）')
    # 内嵌 AST 必须是规范 JSON：解码后重编码须与内嵌 dict 逐项完全
    # 一致（bool/浮点冒充数值、非规范字段名、静默丢字段一律拒绝）。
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
        goal_ast, given_asts, domain = external
        _req(type(domain) is str and domain == statement['domain'],
             '外部 domain 与 cert statement 域不一致')
        _req(type(given_asts) is list, '外部 given_asts 须为 list')
        f_ext = _decode_ast(goal_ast)
        given_ext = [_decode_ast(g) for g in given_asts]
        _req(f_ext == f_cert, '外部 goal_ast 与 cert 内嵌原式不完全一致（禁止自证题面）')
        _req(given_ext == given_cert, '外部 given_asts 与 cert 内嵌前提不完全一致')
        f, given_fs = f_ext, given_ext
    else:
        f, given_fs = f_cert, given_cert
    ex = parse_universal_goal_ast(f, given_fs, statement['domain'])
    _req(ex['weights'] == list(ws), '原式抽取权重与 weights 不一致（篡改拒绝）')
    _req(len(ex['witness_vars']) == len(ws), '见证维数与 weights 不一致')
    return ex


def _check_request(raw):
    _req(type(raw) is list and len(raw) >= 1 and type(raw[0]) is str,
         'request 不合法')
    name = raw[0]
    if name == 'k_not_dvd_prime':
        _req(len(raw) == 1, 'k_not_dvd_prime 请求不得带形式')
        return ('k_not_dvd_prime',)
    if name == 'rep_const':
        _req(len(raw) == 3, 'rep_const 请求须带形式与 m')
        return ('rep_const', _form_weights(raw[1]), _check_m(raw[2]))
    _req(name in _REQUEST_NAMES and len(raw) == 2, '未知请求结论')
    return (name, _form_weights(raw[1]))


def _check_m(raw):
    _req(_is_int(raw) and 0 <= raw <= _MAX_CONST_M,
         'const m 须为非负真整数（bool/浮点拒绝）')
    return raw


def _conclusion_form(node, name):
    """结论须为 [name, Wlist]，返回 (name, Wtuple)。"""
    c = node.get('conclusion')
    _req(type(c) is list and len(c) == 2 and type(c[0]) is str and c[0] == name,
         f'结论须为 ["{name}", weights]')
    return (name, _form_weights(c[1]))


# ---------------- 节点核验 ----------------

def _parse_vec(raw, d):
    _req(type(raw) is list and len(raw) == d, '向量长度与维数不符')
    out = []
    for v in raw:
        _req(_is_int(v) and abs(v) <= _MAX_ENTRY, '向量分量须为有界真整数')
        out.append(v)
    return tuple(out)


def _parse_B_lambda(cert, ws):
    d = len(ws)
    B, lam = cert.get('B'), cert.get('lambda')
    _req(type(B) is list and len(B) == d and type(lam) is list and len(lam) == d,
         'compose B/lambda 形状不符')
    _req(all(_is_int(v) and abs(v) <= 10 ** 6 for v in lam), 'lambda 须为有界真整数')
    mats = []
    for mat in B:
        _req(type(mat) is list and len(mat) == d, 'B 矩阵形状不符')
        rows = []
        for row in mat:
            _req(type(row) is list and len(row) == d, 'B 矩阵行形状不符')
            _req(all(_is_int(v) and abs(v) <= 10 ** 6 for v in row),
                 'B 系数须为有界真整数')
            rows.append(list(row))
        mats.append(rows)
    for i in range(d):
        for j in range(d):
            _req(mats[i][j][j] == lam[i] * ws[j],
                 '对角条件 B[i][j][j]=λ_i·w_j 不成立（自代入整除前提缺失）')
            for k in range(j + 1, d):
                _req(mats[i][j][k] + mats[i][k][j] == 0,
                     '非对角反对称条件不成立（自代入整除前提缺失）')
    return mats, lam


def _deps(node, infos, wants):
    deps = node.get('deps')
    _req(type(deps) is list and len(deps) == len(wants)
         and all(type(x) is str for x in deps), 'deps 字段不合法（须为 id 字符串列表）')
    _req(len(set(deps)) == len(deps), 'deps 不得重复')
    for x in deps:
        _req(x in infos, 'deps 引用不存在或尚未出现的节点（前向/自引用拒绝）')
    got = [infos[x] for x in deps]
    for info, want in zip(got, wants):
        _req(info['conclusion'] == want,
             f'前提结论须为 {want}，得到 {info["conclusion"]}（缺前提/跨形式拒绝）')
    return got


def _fields(node, extra=()):
    want = {'id', 'rule', 'conclusion', 'deps'} | set(extra)
    _req(set(node) == want, f"节点字段须恰为 {sorted(want)}")


def _verify_node(node, infos):
    _req(isinstance(node, dict) and type(node.get('rule')) is str, '节点格式不合法')
    rule = node['rule']

    if rule in _FORM_RULES and rule not in ('zero_rep', 'const_rep'):
        name = _FORM_RULES[rule]
        conc = _conclusion_form(node, name)
        W = conc[1]
        if rule == 'compose_fact':
            _fields(node, ('cert',))
            _req(_deps(node, infos, []) == [], 'compose_fact 不得有前提')
            _req(_compose_verify(list(W), node['cert']) is True,
                 'qcompose 通用恒等式重验失败')
            return conc, {'cert': node['cert']}
        if rule == 'collision_fact':
            _fields(node, ('cert',))
            _req(_deps(node, infos, []) == [], 'collision_fact 不得有前提')
            _req(_collision_verify(list(W), node['cert']) is True,
                 'qcollision 全素数碰撞重验失败')
            return conc, {'cert': node['cert']}
        if rule == 'balance_fact':
            _fields(node, ('cert',))
            _req(_deps(node, infos, []) == [], 'balance_fact 不得有前提')
            cert = node['cert']
            _req(isinstance(cert, dict) and cert.get('kind') == 'qbalance_bound',
                 '通用缩小引理必须绑定 kind=qbalance_bound（实例证书不得冒充）')
            _req(_balance_verify(list(W), cert) is True, 'qbalance_bound 通用界重验失败')
            return conc, {'cert': cert}
        if rule == 'mul_closed':
            _fields(node)
            _deps(node, infos, [('compose', W)])
            return conc, {}
        if rule == 'div_quotient':
            _fields(node)
            (comp,) = _deps(node, infos, [('compose', W)])
            _parse_B_lambda(comp['cert'], W)
            return conc, {}
        if rule == 'strict_descent':
            _fields(node)
            _deps(node, infos, [('balance_bound', W), ('div_quotient', W),
                                ('k_not_dvd_prime',)])
            return conc, {}
        if rule == 'prime_rep':
            _fields(node)
            _deps(node, infos, [('collision_all', W), ('strict_descent', W)])
            return conc, {}
        if rule == 'all_rep_int':
            _fields(node)
            _deps(node, infos, [('rep_const', W, 0), ('rep_const', W, 1),
                                ('prime_rep_int', W), ('mul_closed', W)])
            return conc, {}
        if rule == 'sign_return':
            _fields(node)
            _deps(node, infos, [('all_rep_int', W)])
            return conc, {}

    if rule == 'k_not_dvd_prime':
        _fields(node)
        _req(node['conclusion'] == ['k_not_dvd_prime'], 'k_not_dvd_prime 结论不符')
        _req(_deps(node, infos, []) == [], 'k_not_dvd_prime 不得有前提')
        return ('k_not_dvd_prime',), {}

    if rule == 'zero_rep':
        _fields(node)
        c = node['conclusion']
        _req(type(c) is list and len(c) == 3 and c[0] == 'rep_const'
             and _is_int(c[2]) and c[2] == 0, 'zero_rep 结论须为 rep_const(W,0)')
        W = _form_weights(c[1])
        _req(_deps(node, infos, []) == [], 'zero_rep 不得有前提')
        return ('rep_const', W, 0), {'witness': tuple(0 for _ in W)}

    if rule == 'const_rep':
        _fields(node, ('m', 'w'))
        c = node['conclusion']
        _req(type(c) is list and len(c) == 3 and type(c[0]) is str
             and c[0] == 'rep_const', 'const_rep 结论须为 rep_const(W,m)')
        W = _form_weights(c[1])
        m = _check_m(c[2])
        _req(_is_int(node['m']) and node['m'] == m,
             'const m 与结论 m 不一致或类型不真（bool/浮点拒绝）')
        _req(_deps(node, infos, []) == [], 'const_rep 不得有前提')
        w = _parse_vec(node['w'], len(W))
        _req(sum(a * v * v for a, v in zip(W, w)) == m, '基例见证不满足 Q(w)=m')
        return ('rep_const', W, m), {'witness': w}

    if rule in _EMBED_RULES:
        _fields(node, ('sub_weights', 'mapping'))
        conc = _conclusion_form(node, _EMBED_RULES[rule])
        Wbig = conc[1]
        sub = _form_weights(node['sub_weights'])
        mapping = node['mapping']
        _req(type(mapping) is list and len(mapping) == len(sub)
             and all(_is_int(x) for x in mapping), 'mapping 须为真整数列表')
        _req(len(set(mapping)) == len(mapping)
             and all(0 <= x < len(Wbig) for x in mapping), 'mapping 须单射且在界内')
        _req(len(sub) < len(Wbig), '子形式维数须严格小于大形式（递归限制）')
        _req(all(Wbig[mapping[j]] == sub[j] for j in range(len(sub))),
             '子形式权重与大形式映射坐标不一致（嵌入映射错误拒绝）')
        _deps(node, infos, [(conc[0], sub)])
        return conc, {}

    raise _Bad(f'未知规则 {rule!r}')


def _verify_inner(weights, cert, external=None):
    ws = _form_weights(weights)
    _req(isinstance(cert, dict)
         and set(cert) == {'kind', 'version', 'weights', 'statement',
                           'request', 'nodes', 'root'}, '证书字段不合法')
    _req(cert['kind'] == 'qrep_plan' and _is_int(cert['version'])
         and cert['version'] == 2, '证书类型/版本不符（version 须为真整数 2）')
    _req(_form_weights(cert['weights']) == ws,
         '证书 weights 与指定不一致（跨形式拒绝）')
    request = _check_request(cert['request'])
    if request[0] == 'all_rep_nat':
        _req(cert['statement'] is not None
             and request[1] == ws, '整题请求必须内嵌原式且结论形式与 weights 一致')
    elif request[0] != 'k_not_dvd_prime':
        _req(request[1] == ws, '请求结论形式与 weights 不一致')
    if external is not None:
        _req(request[0] == 'all_rep_nat', 'verify_goal 只验整题请求（子结论降格拒绝）')
        _req(cert['statement'] is not None, '整题证书必须内嵌原式供外部比对')
    if cert['statement'] is not None:
        _check_statement(cert['statement'], ws, external=external)
    elif external is not None:
        raise _Bad('外部原式比对要求 cert 内嵌 statement')
    nodes = cert['nodes']
    _req(type(nodes) is list and 1 <= len(nodes) <= MAX_NODES, '节点数越界')
    _req(type(cert['root']) is str, 'root 须为节点 id 字符串')
    infos = {}
    for node in nodes:
        _req(isinstance(node, dict) and 'id' in node, '节点格式不合法')
        nid = node['id']
        _req(type(nid) is str and 1 <= len(nid) <= 32
             and all(ch.isalnum() or ch in '_-' for ch in nid), '节点 id 不合法')
        _req(nid not in infos, '节点 id 重复')
        conclusion, info = _verify_node(node, infos)
        info = dict(info)
        info['conclusion'] = conclusion
        infos[nid] = info
    _req(cert['root'] in infos, 'root 引用不存在的节点')
    _req(infos[cert['root']]['conclusion'] == request,
         'root 结论与所请求结论不一致（结论越权拒绝）')
    return True


def verify(weights, cert):
    """True 仅表示计划图闭合其请求结论（整题时内嵌原式自检）。畸形一律 False。"""
    try:
        return _verify_inner(weights, cert) is True
    except Exception:
        return False


def verify_goal(goal_ast, given_asts, domain, cert):
    """以外部原式 AST 验整题：强制整题请求且与内嵌语义逐项精确一致。

    ``goal_ast`` / ``given_asts`` 元素可为 qformula AST 对象或其
    JSON dict；``given_asts`` 须为 list（可空）。禁止以 cert 自带
    statement 自证题面：外部 AST 解码后须与内嵌 AST 完全相等，
    domain 须同为字符串 'natural'。任何不符/降格/畸形返回 False。
    """
    try:
        if not isinstance(cert, dict):
            return False
        return _verify_inner(cert.get('weights'), cert,
                             external=(goal_ast, given_asts, domain)) is True
    except Exception:
        return False
