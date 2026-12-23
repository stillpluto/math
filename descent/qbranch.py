"""条件见证的轻量分类提议（搜索侧，不进入可信闭包）。

只做两件有界的事：

1. ``local_witnesses`` 从目标正文顶层原子中与存在变量成线性关系
   的界导出等式点/中点/端点等局部见证补充（不进入量词、蕴含、
   否定或析取内部，不探测任何域证明，调用方按原有计数逐个试）。
2. ``prove_cases`` 只根据本节点实际试过的见证在代入后留下的剩余
   义务提出符号分类条件。每支候选见证统一按证据强度、失败义
   务数、复杂度与真实试错次序排名（键序按义务首次出现，去重
   确定可复现）；强蕴含对应候选优先，未知但不被精确符号/等式/
   严格负平方反证的见证保留一次真实回调机会。任一支无真实证
   明即整体回退，绝不以预测代替证明。

分类节点直接用 ``or_elim`` 且其 ``premise`` 为
``{'rule': 'order_cover'}``（同一非零多项式正/零/负的覆盖由核验
端独立重算），二分时无需额外 ``cut``；三分时外层同理、内层对
已引入的析取前提用 ``assumption`` 展开。各支的扩展上下文严格
按 ``qcheck`` 的 ``or_elim`` 语义累积（含三分内层析取本身）。

回调契约：``try_witness(extended_gamma, witness)`` 由调用方负责
见证的域合法性、真实证明与全部全局/子树计数，只对本节点实际
试过的见证返回在 ``extended_gamma`` 下对 ``goal`` 的证明节点
（普通失败返回 ``None`` 可继续；返回单例 ``NotImplemented``
表示调用方已无本地回调余量，立即以 ``callback_limit`` 停止且
不保存为证明；预算/超时等其他异常原样上抛）。每次回调返回后
都复核 ``deadline``，过期结果（含最后一次回调的证明）一律丢
弃并以 ``deadline`` 收尾。`info['checked']``/`requested` 只计
请求次数，实际计费由调用方代报。两函数
的 ``deadline`` 均为单调时钟绝对截止（与搜索器 ``_Prover`` 的同
口径），``None`` 表示不设截止。本模块不递归分类、不用猜测或
采样剪枝既有路径，返回的节点仍须由调用方对原题独立重放。
"""
from __future__ import annotations

import time
from fractions import Fraction
from itertools import islice
from math import isqrt

from .qformula import (And, Atom, Exists, Not, Or, atom, formula_to_json,
                       poly_to_json, poly_vars, subst)
from .statement import DOMAINS, add, checked, mul, scale

# 轻量上限：局部补充、待分析见证/候选、每支与总回调次数、符号
# 蕴含检查次数、多项式项数与失败义务数全部有界，截止统一收紧。
MAX_LOCAL_WITNESSES = 16
MAX_POLY_TERMS = 16
MAX_TRIED_WITNESSES = 64
MAX_FAILED_PER_WITNESS = 6
MAX_BOUNDS_PER_KIND = 8
MAX_CANDIDATES_ANALYZED = 4
MAX_ATTEMPTED_CANDIDATES = 2
MAX_PER_BRANCH_CALLBACKS = 3
MAX_BRANCH_CALLBACKS = 12
MAX_ENTAIL_CHECKS = 512
# 每条义务的相关 gamma 形上限（按单项式支持相关性先行）；存储的
# 去重后 gamma 形另有宽松界，避免无关前提按位置挤掉相关形。
MAX_GAMMA_FORMS = 32
_MAX_STORED_FORMS = 4 * MAX_GAMMA_FORMS

_OPS = ('=', '>=', '>', '<=', '<')


def _expired(deadline):
    return deadline is not None and time.monotonic() > deadline


def _clean_poly(p, params_set, forbidden=frozenset()):
    """有理多项式清洗：仅 Fraction/int 系数、项数与变量域有界。"""
    if not isinstance(p, dict) or len(p) > MAX_POLY_TERMS:
        return None
    out = {}
    for k, v in p.items():
        if not isinstance(k, str) or isinstance(v, bool) \
                or not isinstance(v, (Fraction, int)):
            return None
        fv = Fraction(v)
        if fv:
            out[k] = fv
    vs = set(poly_vars(out))
    if vs - set(params_set) or vs & set(forbidden):
        return None
    try:
        checked(dict(out))
    except ValueError:
        return None
    return out


def _canon(p):
    """正尺度规范形：首个单项式（排序序）系数化为 1 且为正。"""
    p = {k: Fraction(v) for k, v in p.items() if v}
    if not p:
        return {}
    first = p[sorted(p)[0]]
    if first < 0:
        p = {k: -v for k, v in p.items()}
        first = -first
    return {k: v / first for k, v in p.items()}


def _pos_unit(p):
    """正比例单位形：除以首项系数的绝对值，符号方向不变。

    与 ``_canon`` 的区别是不翻转负首项：`p` 与 `-p` 仍是不同
    方向（等式两向形、序方向不可混同），仅折叠正有理倍数。
    """
    p = {k: Fraction(v) for k, v in p.items() if v}
    if not p:
        return {}
    first = p[sorted(p)[0]]
    if abs(first) == 1:
        return p
    try:
        return scale(p, Fraction(1, 1) / abs(first))
    except ValueError:
        return p


def _key(p):
    return tuple(sorted((k, Fraction(v)) for k, v in p.items() if v))


def _ratio(p, q):
    """p = k*q 时返回 k，否则 None（p、q 均非空）。"""
    if not p or not q or set(p) != set(q):
        return None
    k = None
    for m in q:
        r = p[m] / q[m]
        if k is None:
            k = r
        elif r != k:
            return None
    return k


def _flatten_and(f, out):
    if isinstance(f, And):
        _flatten_and(f.left, out)
        _flatten_and(f.right, out)
    else:
        out.append(f)


def _flatten_or(f):
    out = []
    if isinstance(f, Or):
        out.extend(_flatten_or(f.left))
        out.extend(_flatten_or(f.right))
    else:
        out.append(f)
    return out


def _const_value(p):
    """无变量多项式的常数值（空多项式为 0），含变量返回 None。"""
    if poly_vars(p):
        return None
    return p.get('', Fraction(0))


def _const_holds(a):
    """常数原子的精确真假（1>0、0>=0 等）；非空变量返回 None。"""
    v = _const_value(a.p)
    if v is None:
        return None
    if a.op == '|':
        return bool(a.modulus) and v.denominator == 1 \
            and int(v) % a.modulus == 0
    return {'=': v == 0, '!=': v != 0, '>=': v >= 0, '>': v > 0,
            '<=': v <= 0, '<': v < 0}.get(a.op)


def _identical_true(f):
    if isinstance(f, Atom):
        return _const_holds(f) is True
    if isinstance(f, Not) and isinstance(f.sub, Atom):
        return _const_holds(f.sub) is False
    if isinstance(f, And):
        return _identical_true(f.left) and _identical_true(f.right)
    if isinstance(f, Or):
        return _identical_true(f.left) or _identical_true(f.right)
    return False


def _forms_of_atom(a):
    """原子转已知符号形 (多项式, 是否严格)，表示该多项式 >=0 或 >0。"""
    if a.modulus:
        return []
    if a.op == '>=':
        return [(dict(a.p), False)]
    if a.op == '>':
        return [(dict(a.p), True)]
    if a.op == '<=':
        return [(scale(a.p, -1), False)]
    if a.op == '<':
        return [(scale(a.p, -1), True)]
    if a.op == '=':
        return [(dict(a.p), False), (scale(a.p, -1), False)]
    return []


def _gamma_context(gamma):
    """gamma 顶层合取中的非恒真假常数原子：去重后的符号形/等式/原子。

    常数原子（真或假）不带变量信息，整体不入形表；重复形按
    正比例单位形（保方向）去重并保留严格形，形表存单位形——
    缩放重复的前提不再按条数挤掉后置相关形。存储只设宽松界
    （防异常大上下文），相关性筛选在每次蕴含时按义务进行。
    """
    forms, form_at, eqs, eq_seen, atoms = [], {}, [], set(), []
    for entry in gamma:
        comps = []
        _flatten_and(entry, comps)
        for c in comps:
            if not isinstance(c, Atom) or c.modulus \
                    or c.op not in _OPS + ('!=',):
                continue
            if _const_value(c.p) is not None:
                continue
            if len(atoms) < _MAX_STORED_FORMS:
                atoms.append(c)
            if c.op == '=' and _key(_pos_unit(c.p)) not in eq_seen \
                    and len(eqs) < _MAX_STORED_FORMS:
                eq_seen.add(_key(_pos_unit(c.p)))
                eqs.append(c)
            for fp, fs in _forms_of_atom(c):
                unit = _pos_unit(fp)
                k = _key(unit)
                if k in form_at:
                    i = form_at[k]
                    if fs and not forms[i][1]:
                        forms[i] = (unit, True)
                elif len(forms) < _MAX_STORED_FORMS:
                    form_at[k] = len(forms)
                    forms.append((unit, fs))
    return forms, eqs, atoms


def _form_of_obligation(a):
    """义务原子转 (kind, poly, strict)：eq 或 ge（poly>=0 / poly>0）。"""
    if a.op == '=':
        return ('eq', dict(a.p), False)
    if a.op in ('>=', '>'):
        return ('ge', dict(a.p), a.op == '>')
    if a.op in ('<=', '<'):
        return ('ge', scale(a.p, -1), a.op == '<')
    return None


def _single_entails(forms, eqs, a):
    """单个已知符号形/等式原子是否蕴含义务原子 a（比例+严格性）。"""
    ob = _form_of_obligation(a)
    if ob is None:
        return a in eqs
    kind, poly, strict = ob
    if kind == 'eq':
        return any(_ratio(g.p, poly) for g in eqs)
    for fp, fs in forms:
        k = _ratio(fp, poly)
        if k is not None and k > 0 and (fs or not strict):
            return True
    return False


def _failed_obligations(inst, forms, eqs):
    """实例顶层正向合取中未被 gamma 单形蕴含的义务；不可识别返回 None。

    只认普通序/等式原子合取（复用量词、析取非满足支、谓词、整除、
    ``!=`` 与常数假原子一律判脏），析取仅当某支已被满足时跳过。
    """
    comps = []
    _flatten_and(inst, comps)
    failed = []
    for c in comps:
        if _identical_true(c):
            continue
        if isinstance(c, Atom):
            if c.modulus or c.op not in _OPS or len(c.p) > MAX_POLY_TERMS:
                return None
            if _const_value(c.p) is not None:
                # 恒真已在上跳过；余为恒假常数义务，判脏不记候选。
                return None
            if _single_entails(forms, eqs, c):
                continue
            failed.append(_form_of_obligation(c))
            continue
        if isinstance(c, Or):
            if any(_identical_true(leaf)
                   or (isinstance(leaf, Atom) and leaf.modulus == 0
                       and leaf.op in _OPS and _single_entails(forms, eqs, leaf))
                   for leaf in _flatten_or(c)):
                continue
            return None
        return None
    if len(failed) > MAX_FAILED_PER_WITNESS:
        return None
    return failed


def _domain_obligation(w, domain):
    """见证的域义务：('ok'|'obl'|'dirty', 义务或 None)，只看显然性。"""
    if domain == 'real':
        return 'ok', None
    if any(v.denominator != 1 for v in w.values()):
        return 'dirty', None
    if domain == 'integer':
        return 'ok', None
    if domain == 'natural':
        if all(v >= 0 for v in w.values()):
            return 'ok', None
        if _const_value(w) is not None:
            return 'dirty', None
        return 'obl', ('ge', dict(w), False)
    # positive
    if not w:
        return 'dirty', None
    if all(v >= 0 for v in w.values()) and any(v > 0 for v in w.values()):
        return 'ok', None
    if _const_value(w) is not None:
        return 'dirty', None
    return 'obl', ('ge', dict(w), True)


_SIGN_SET = {'=': {'zero'}, '!=': {'neg', 'pos'}, '>=': {'zero', 'pos'},
             '>': {'pos'}, '<=': {'neg', 'zero'}, '<': {'neg'}}


def _flip(s):
    return {('pos' if x == 'neg' else 'neg' if x == 'pos' else x) for x in s}


def _branch_contradictory(atoms, branch):
    """gamma 中是否有原子与分支原子的符号集不交（同多项式比例）。"""
    bs = _SIGN_SET.get(branch.op)
    if bs is None:
        return False
    for g in atoms:
        gs = _SIGN_SET.get(g.op)
        if gs is None:
            continue
        if not g.p or not branch.p:
            if not g.p and not branch.p:
                if not (gs & bs):
                    return True
            continue
        k = _ratio(branch.p, g.p)
        if k is None or k == 0:
            continue
        s2 = _flip(bs) if k < 0 else bs
        if not (gs & s2):
            return True
    return False


def _charge(counter):
    """计一次比例比较；计数永不越过已声明硬顶。"""
    if counter[0] >= MAX_ENTAIL_CHECKS:
        return False
    counter[0] += 1
    return True


def _entails(forms, eqs, ob, counter):
    """轻量符号蕴含：单形或两形之和（正比例）；检查总数有硬顶。

    候选先按单项式支持索引：等式/单形与义务正比例当且仅当支持
    相同；两形之和与义务正比例，必要地要求两形在义务支持外有
    相同单项式集（否则外部项无法抵消）和为义务支持之超集。
    这些是精确比例的必要条件（不丢能力），使无关前提不白耗
    检查预算；计数只记实际尝试的比例比较，永不越硬顶。
    """
    kind, poly, strict = ob
    if kind == 'eq':
        for g in eqs:
            if set(g.p) != set(poly):
                continue
            if not _charge(counter):
                return False
            if _ratio(g.p, poly):
                return True
        return False
    sup = set(poly)
    for fp, fs in forms:
        if set(fp) != sup:
            continue
        if not _charge(counter):
            return False
        k = _ratio(fp, poly)
        if k is not None and k > 0 and (fs or not strict):
            return True
    groups = {}
    for fp, fs in forms:
        groups.setdefault(frozenset(set(fp) - sup), []).append((fp, fs))
    for flist in groups.values():
        if len(flist) > MAX_GAMMA_FORMS + 1:
            flist = flist[:MAX_GAMMA_FORMS + 1]
        for i in range(len(flist)):
            for j in range(i + 1, len(flist)):
                if not sup <= (set(flist[i][0]) | set(flist[j][0])):
                    continue
                if not (flist[i][1] or flist[j][1] or not strict):
                    continue
                if not _charge(counter):
                    return False
                try:
                    s = add(flist[i][0], flist[j][0])
                except ValueError:
                    continue
                k = _ratio(s, poly)
                if k is not None and k > 0:
                    return True
    return False


def _rsqrt(fr):
    if fr < 0:
        return None
    n, d = isqrt(fr.numerator), isqrt(fr.denominator)
    if n * n == fr.numerator and d * d == fr.denominator:
        return Fraction(n, d)
    return None


def _square_base(p):
    """小规模完全平方的底多项式（正比例不敏感），无则 None。

    先按正比例单位形归一（保号），故 `2*(y-a)^2` 与 `(y-a)^2`
    同判、负倍数仍判否。角项给出底单项式，符号至多 2^5 枚举。
    """
    p = _pos_unit(p)
    corners = []
    for m, c in sorted(p.items()):
        if all(m.count(v) % 2 == 0 for v in set(m)) and c > 0:
            r = _rsqrt(c)
            if r is not None:
                half = ''.join(v * (m.count(v) // 2) for v in sorted(set(m)))
                corners.append((m, half, r))
    if not corners or len(corners) > 6:
        return None
    monos = []
    for _m, half, _r in corners:
        if half not in monos:
            monos.append(half)
    if not monos or len(monos) > 6:
        return None
    coeffs = [dict((h, r) for _m, h, r in corners)[h] for h in monos]
    for mask in range(1 << (len(monos) - 1)):
        s = {monos[0]: coeffs[0]}
        for i in range(1, len(monos)):
            s[monos[i]] = -coeffs[i] if (mask >> (i - 1)) & 1 else coeffs[i]
        try:
            if mul(s, s) == p:
                return s
        except ValueError:
            continue
    return None


def _is_square_poly(p):
    return _square_base(p) is not None


def _plausible_square_ge(poly):
    """非严格序义务是否可由平方和/完全平方经真实证明闭合（仅预判）。

    偶次单项正系数和可用平方证据的正系数逐项表示；完全平方用
    上面的小规模判定。预判从不代替回调的真实证明。
    """
    if not poly:
        return True
    if all(c > 0 for c in poly.values()) and all(
            all(m.count(v) % 2 == 0 for v in set(m)) for m in poly):
        return True
    return _is_square_poly(poly)


def _can_close(info, forms, eqs, counter):
    if info['dom'] is not None and not _entails(forms, eqs, info['dom'], counter):
        return False
    return all(_entails(forms, eqs, ob, counter) for ob in info['obs'])


def _refuted(forms, eqs, ob, counter):
    """义务在分支假设下是否已知相冲（精确符号/等式/严格负平方）。

    只用已有轻量蕴含判定其否定是否成立：序义务的否定（翻严格
    性）被蕴含、等式义务被任一严格方向蕴含。负平方形须精确
    对待：严格义务 `-s^2>0` 由平方非负恒假；非严格义务
    `-s^2>=0` 仅当分支/gamma 严格推出底 `s` 非零（任一严格
    方向）时才相冲，底为零的等号情形保留（不判冲突）。未被
    判定时返回 False，表示“估计器未认出”——由真实回调决定。
    """
    kind, poly, strict = ob
    if kind == 'eq':
        return _entails(forms, eqs, ('ge', poly, True), counter) \
            or _entails(forms, eqs, ('ge', scale(poly, -1), True), counter)
    if _entails(forms, eqs, ('ge', scale(poly, -1), not strict), counter):
        return True
    if not poly:
        return False
    if strict:
        return _plausible_square_ge(scale(poly, -1))
    base = _square_base(scale(poly, -1))
    return base is not None and (
        _entails(forms, eqs, ('ge', base, True), counter)
        or _entails(forms, eqs, ('ge', scale(base, -1), True), counter))


def _linear_bounds(body, var, params_set):
    """正文顶层原子 ``A(p)+k*x``（x 只单项出现）导出的界分类。"""
    comps = []
    _flatten_and(body, comps)
    lowers, uppers, equals = [], [], []

    def push(lst, poly):
        key = _key(poly)
        if all(_key(q) != key for q in lst) and len(lst) < MAX_BOUNDS_PER_KIND:
            lst.append(poly)

    for a in comps:
        if not isinstance(a, Atom) or a.modulus or a.op not in _OPS + ('=',):
            continue
        if any(var in m and m != var for m in a.p):
            continue
        k = a.p.get(var, Fraction(0))
        if not k:
            continue
        rest = {m: c for m, c in a.p.items() if m != var}
        if set(poly_vars(rest)) - params_set:
            continue
        bound = {m: -c / k for m, c in rest.items() if c}
        op = a.op
        if op == '=':
            push(equals, bound)
            continue
        if op in ('<=', '<'):
            k, op = -k, ('>=' if op == '<=' else '>')
        push(lowers if k > 0 else uppers, bound)
    return lowers, uppers, equals


def local_witnesses(gamma, params, goal, domain, *, deadline=None):
    """有界局部见证补充：等式点、中点、端点与端点内侧修正。

    只看 ``goal`` 为 ``Exists`` 时正文顶层合取中对存在变量线性的
    原子（量词内部、蕴含/否定/析取内部不进入）；结果只含作用域
    内参数多项式且不含存在变量本身，顺序固定并去重。``gamma`` 与
    ``domain`` 不参与构造（界只能来自正文，且不做任何域探测）：
    整数域下可能的分数中点、严格界端点是否可用，由调用方按原有
    计数与真实证明决定，失败仅丢弃该候选。返回至多
    ``MAX_LOCAL_WITNESSES`` 个多项式，调用方应把它们排在原有池
    之后，不得挤出原有可达项。
    """
    if not isinstance(goal, Exists) or domain not in DOMAINS:
        return []
    if _expired(deadline):
        return []
    params_set = set(params or ())
    lowers, uppers, equals = _linear_bounds(goal.body, goal.var, params_set)
    cands = list(equals)
    for lo in lowers:
        for up in uppers:
            try:
                cands.append(scale(add(lo, up), Fraction(1, 2)))
            except ValueError:
                continue
    cands += list(lowers) + list(uppers)
    for lo in lowers:
        try:
            cands.append(add(lo, {'': Fraction(1)}))
        except ValueError:
            continue
    for up in uppers:
        try:
            cands.append(add(up, {'': Fraction(-1)}))
        except ValueError:
            continue
    out, seen = [], set()
    for p in cands:
        if _expired(deadline):
            break
        cp = _clean_poly(p, params_set, forbidden={goal.var})
        if cp is None:
            continue
        key = _key(cp)
        if key not in seen:
            seen.add(key)
            out.append(cp)
        if len(out) >= MAX_LOCAL_WITNESSES:
            break
    return out


def _dichotomy(p):
    return Or(atom(p, '>='), atom(scale(p, -1), '>'))


def _trichotomy(p):
    return Or(Or(atom(p, '>'), atom(p, '=')), atom(scale(p, -1), '>'))


def prove_cases(gamma, params, goal, domain, tried, *, deadline=None,
                tick=None, try_witness=None):
    """互补证据下的有界完整分类：返回 (节点或 None, info)。

    ``tried`` 须是本节点真实试过的有理多项式见证（顺序即试错序）；
    分支回调只使用去重后的这些见证，不凭空新增。``tick()`` 在每
    个重操作与每次回调前调用，其异常（预算/超时）原样上抛；
    ``try_witness`` 的异常同样上抛，普通失败应返回 ``None``。

    门控与统一排名：见证代入后的失败义务须可识别（普通原子
    合取，含显然性之外的域义务；恒真常数跳过、恒假常数判脏）。
    条件候选由目标/真实见证失败义务直接产生（规范键序按义务
    首次出现）。每支见证按被蕴含义务数、平方可判义务数、失败
    义务总数、复杂度、触及条件（仅平局项）、真实试错次序统一
    排序；被精确符号/等式/严格负平方反证或基线已可闭合者排
    除且不补回，单项式支持相同不作硬门槛。强候选（每支各有全
    部义务被蕴含的不同见证）优先尝试；其后至多一次统一补充
    二分：须有一支方向明确的锚定见证（触及条件且其条件义务仅
    在该支被蕴含），另一支取排名中不同见证（未知不相冲即可，
    剩余义务可不同）。预测只决定是否尝试，任一支回调无真实
    证明即回退 ``None``；回调返回 ``NotImplemented`` 立即以
    ``callback_limit`` 停止，回调返回后过期以 ``deadline``
    停止并丢弃结果。至多尝试 2 个强候选（另加至多 1 个补充
    候选、条件互不重复）、每支至多回调 3 次、总计至多请求
    12 次，绝不递归分类。``used.route`` 按实际用见证质量区
    分 ``strong/fallback/exploratory``。``info`` 为精简 JSON：
    ``reason/proposed/checked/requested/used/attempted``。
    """
    gamma = tuple(gamma or ())
    params = tuple(params or ())
    info = {'reason': 'no_evidence', 'proposed': [], 'checked': 0,
            'used': None, 'attempted': []}
    counter = [0]

    def finish(reason, node=None):
        info['reason'] = reason
        info['checks'] = counter[0]
        # checked/requested 只计向回调发出的请求次数；实际计费
        # （节点/见证/子树）由调用方代报，本模块不另行断言。
        info['requested'] = info['checked']
        return node, info

    if domain not in DOMAINS:
        return finish('bad_domain')
    if not isinstance(goal, Exists):
        return finish('not_exists')
    if not callable(try_witness):
        return finish('bad_callback')
    if _expired(deadline):
        return finish('deadline')
    params_set = set(params)
    if goal.var in params_set:
        return finish('capture_risk')
    _tick = tick if callable(tick) else (lambda: None)
    base_forms, base_eqs, gamma_atoms = _gamma_context(gamma)

    infos, seen_w, trivial = [], set(), False
    for raw in islice(tried or (), MAX_TRIED_WITNESSES):
        w = _clean_poly(raw, params_set, forbidden={goal.var})
        if w is None or _key(w) in seen_w:
            continue
        seen_w.add(_key(w))
        _tick()
        if _expired(deadline):
            return finish('deadline')
        try:
            inst = subst(goal.body, goal.var, w)
        except (ValueError, ArithmeticError, RecursionError):
            continue
        failed = _failed_obligations(inst, base_forms, base_eqs)
        status, dom = _domain_obligation(w, domain)
        if failed is None or status == 'dirty':
            continue
        obs = list(failed)
        if dom is not None:
            obs_all = obs + [dom]
        else:
            obs_all = obs
        # 剩余义务须只含作用域内自由变量（内层绑定同名字母视为捕获）。
        if any(set(poly_vars(o[1])) - params_set for o in obs_all):
            continue
        # 保序去重（按义务首次出现序）：禁止集合迭代决定平局顺序，
        # 否则同一输入跨进程的候选次序随哈希种子变化。
        keys = []
        for o in obs_all:
            if o[1]:
                k = _key(_canon(o[1]))
                if k not in keys:
                    keys.append(k)
        keys = tuple(keys)
        if not obs_all and dom is None:
            trivial = True
            break
        infos.append({'w': w, 'obs': obs, 'dom': dom, 'keys': keys})
    if trivial:
        return finish('trivial_witness')
    if not infos:
        return finish('no_evidence')

    support = {}
    for inf in infos:
        for key in inf['keys']:
            e = support.setdefault(key, {'sole': 0, 'support': 0,
                                         'gen': len(support)})
            e['support'] += 1
            if len(inf['keys']) == 1:
                e['sole'] += 1
    ranked = sorted(support.items(),
                    key=lambda kv: (-kv[1]['sole'], -kv[1]['support'],
                                    kv[1]['gen']))
    info['proposed'] = [poly_to_json(dict(k)) for k, _e in
                        ranked[:MAX_CANDIDATES_ANALYZED]]
    cands = [k for k, e in ranked
             if e['sole'] >= 1 and e['support'] >= 2]
    analyzed = cands[:MAX_CANDIDATES_ANALYZED]
    if analyzed:
        info['proposed'] = [poly_to_json(dict(k)) for k in analyzed]
    # 无同键强候选时不直接返回：探索阶段仍可凭方向明确的锚定见证
    # 与不相冲的另一侧见证尝试（见下方 exploratory），无此证据时
    # 在终局以 no_evidence/no_complementary 收尾。

    base_close = {}

    def _base_closable(idx):
        if idx not in base_close:
            _tick()
            base_close[idx] = _can_close(infos[idx], base_forms, base_eqs,
                                         counter)
        return base_close[idx]

    _rank_cache = {}

    def _branch_ranking(key, batom):
        """统一分支见证排名：被具体反证/基线可闭合者排除且不补回。

        排序键：全体义务已由分支蕴含者优先、被蕴含义务数降序、
        平方可判义务数降序、失败义务总数升序、复杂度升序、触及
        条件为平局项、真实试错次序。
        返回 None 表示截止已过。质量标记供 route 统计。
        """
        ck = (key, batom.op, _key(batom.p))
        if ck in _rank_cache:
            return _rank_cache[ck]
        forms = base_forms + _forms_of_atom(batom)
        eqs = base_eqs + ([batom] if batom.op == '=' else [])
        contra = _branch_contradictory(gamma_atoms, batom)
        rows, quality = [], {}
        for idx, inf in enumerate(infos):
            if _expired(deadline):
                return None
            if not contra and _base_closable(idx):
                continue
            obs_all = list(inf['obs']) + \
                ([inf['dom']] if inf['dom'] is not None else [])
            if contra:
                ent, sq = len(obs_all), 0
                all_ent = all_sq = True
            else:
                if any(_refuted(forms, eqs, ob, counter) for ob in obs_all):
                    continue
                ent = sq = 0
                all_sq = True
                for ob in obs_all:
                    if _entails(forms, eqs, ob, counter):
                        ent += 1
                    elif ob[0] == 'ge' and not ob[2] \
                            and _plausible_square_ge(ob[1]):
                        sq += 1
                    else:
                        all_sq = False
                all_ent = (ent == len(obs_all))
                all_sq = all_sq and (ent + sq == len(obs_all))
            complexity = sum(len(ob[1]) for ob in obs_all) + len(inf['w'])
            # 全体义务已蕴含（all_ent）者优先于尚有未知缺口者，其余
            # 顺序（蕴含数/平方数/义务数/复杂度/触及/试错序）不变。
            rows.append(((0 if all_ent else 1, -ent, -sq, len(obs_all),
                          complexity, 0 if key in inf['keys'] else 1, idx),
                         idx))
            quality[idx] = (all_ent, all_sq)
        rows.sort()
        result = ([idx for _k, idx in rows], quality)
        _rank_cache[ck] = result
        return result

    qualifying, dichotomy_rankings = [], {}
    for key in analyzed:
        _tick()
        if _expired(deadline):
            return finish('deadline')
        p = dict(key)
        modes = {}
        branch_specs = {
            'dichotomy': [('ge', atom(p, '>=')),
                          ('lt', atom(scale(p, -1), '>'))],
            'trichotomy': [('pos', atom(p, '>')), ('zero', atom(p, '=')),
                           ('neg', atom(scale(p, -1), '>'))],
        }
        for mode, specs in branch_specs.items():
            ranked_by, quality_by, closers, ok = {}, {}, {}, True
            for label, batom in specs:
                r = _branch_ranking(key, batom)
                if r is None:
                    return finish('deadline')
                ranked_list, quality = r
                ranked_by[label] = ranked_list
                quality_by[label] = quality
                closers[label] = [i for i in ranked_list if quality[i][0]]
                if not closers[label]:
                    ok = False
                    if mode != 'dichotomy':
                        break
            if mode == 'dichotomy':
                dichotomy_rankings[key] = (ranked_by, quality_by)
            if not ok:
                continue
            if mode == 'dichotomy':
                distinct = any(i != j for i in closers['ge']
                               for j in closers['lt'])
            else:
                distinct = any(i != j for i in closers['pos']
                               for j in closers['neg'])
            if distinct:
                modes[mode] = (specs, ranked_by, quality_by)
        if modes:
            qualifying.append((p, key, modes))

    def attempt(p, key, mode, specs, ranked_by, quality_by=None):
        """逐支回调（只走统一排名表）；返回节点/用见证或终止信号。"""
        if mode == 'dichotomy':
            cover = _dichotomy(p)
            leaf_gamma = {label: gamma + (batom,) for label, batom in specs}
        else:
            cover = _trichotomy(p)
            inner = cover.left
            leaf_gamma = {'pos': gamma + (inner, specs[0][1]),
                          'zero': gamma + (inner, specs[1][1]),
                          'neg': gamma + (specs[2][1],)}
        proofs, witnesses, used_idxs = {}, {}, {}
        for label, _batom in specs:
            proof = used_w = None
            for idx in ranked_by.get(label, [])[:MAX_PER_BRANCH_CALLBACKS]:
                if info['checked'] >= MAX_BRANCH_CALLBACKS:
                    return None, None
                _tick()
                if _expired(deadline):
                    return 'deadline', None
                info['checked'] += 1
                proof = try_witness(leaf_gamma[label], dict(infos[idx]['w']))
                if proof is NotImplemented:
                    return 'callback_limit', None
                if _expired(deadline):
                    return 'deadline', None
                if isinstance(proof, dict) and isinstance(proof.get('rule'), str) \
                        and proof['rule']:
                    used_w = infos[idx]['w']
                    used_idxs[label] = idx
                    break
                proof = None
            if proof is None:
                return None, None
            proofs[label] = proof
            witnesses[label] = used_w
        if mode == 'dichotomy':
            node = {'rule': 'or_elim', 'formula': formula_to_json(cover),
                    'premise': {'rule': 'order_cover'},
                    'left': proofs['ge'], 'right': proofs['lt']}
        else:
            inner_proof = {'rule': 'or_elim',
                           'formula': formula_to_json(cover.left),
                           'premise': {'rule': 'assumption',
                                       'index': len(gamma)},
                           'left': proofs['pos'], 'right': proofs['zero']}
            node = {'rule': 'or_elim', 'formula': formula_to_json(cover),
                    'premise': {'rule': 'order_cover'},
                    'left': inner_proof, 'right': proofs['neg']}
        if quality_by:
            quals = [quality_by.get(lab, {}).get(used_idxs[lab],
                                                  (False, False))
                     for lab, _b in specs]
            route = 'strong' if all(q[0] for q in quals) else (
                'fallback' if all(q[1] for q in quals) else 'exploratory')
        else:
            route = 'strong'
        used = {'condition': poly_to_json(p), 'mode': mode,
                'route': route,
                'witnesses': {lab: poly_to_json(w)
                              for lab, w in witnesses.items()},
                'cover': formula_to_json(cover)}
        # 终局元数据：标出真正不可达的分支。证据只有两种确切情形：
        # 分支原子与某条 gamma 原子的符号集不交（同多项式比例），或该支
        # 证明本身以 false_elim 直接矛盾闭合（根部或 exists_intro 直下）。
        # 找不到确切证据时不标记，也不改证明节点与搜索行为。
        contradictions = {}
        for label, batom in specs:
            hit = next((g for g in gamma_atoms
                        if _branch_contradictory([g], batom)), None)
            proof = proofs.get(label) or {}
            inner = proof.get('proof') if isinstance(proof, dict) else None
            by_clash = proof.get('rule') == 'false_elim' or (
                proof.get('rule') == 'exists_intro'
                and isinstance(inner, dict)
                and inner.get('rule') == 'false_elim')
            if hit is not None or by_clash:
                entry = {'branch': formula_to_json(batom)}
                if hit is not None:
                    entry['premise'] = formula_to_json(hit)
                if by_clash:
                    entry['proof'] = 'false_elim'
                contradictions[label] = entry
        if contradictions:
            used['contradictions'] = contradictions
        if route == 'fallback':
            used['fallback'] = True
        elif route == 'exploratory':
            used['exploratory'] = True
        return node, used

    attempted_keys = set()
    for p, key, modes in qualifying[:MAX_ATTEMPTED_CANDIDATES]:
        attempted_keys.add(key)
        info['attempted'].append(poly_to_json(p))
        for mode in ('dichotomy', 'trichotomy'):
            if mode not in modes or info['checked'] >= MAX_BRANCH_CALLBACKS:
                continue
            specs, ranked_by, quality_by = modes[mode]
            node, used = attempt(p, key, mode, specs, ranked_by, quality_by)
            if node in ('deadline', 'callback_limit'):
                return finish(node)
            if node is not None:
                info['used'] = used
                return finish('ok', node)

    # 统一补充（合并原回退/探索流程）：强候选未闭合时，对排序最靠前
    # 且未尝试过的条件做至多一次二分尝试。两支见证均取自统一排名
    # （被具体反证者已排除、不补回；同键/支持相交仅作排序平局项）。
    # 资格：两支排名非空，且有一侧方向明确的锚定见证（触及该条件、
    # 其条件义务仅在该支被蕴含）与另一支的不同见证配对。成败由
    # 回调真实证明决定，route 由实际用见证的质量标记区分。
    merged = None
    if info['checked'] < MAX_BRANCH_CALLBACKS:
        pool = [k for k, e in ranked
                if (e['sole'] >= 1 or e['support'] >= 2)
                and k not in attempted_keys]
        for key in pool[:MAX_CANDIDATES_ANALYZED]:
            _tick()
            if _expired(deadline):
                return finish('deadline')
            p = dict(key)
            specs_m = [('ge', atom(p, '>=')),
                       ('lt', atom(scale(p, -1), '>'))]
            if key in dichotomy_rankings:
                ranked_by, quality_by = dichotomy_rankings[key]
            else:
                ranked_by, quality_by, bad = {}, {}, False
                for label, batom in specs_m:
                    r = _branch_ranking(key, batom)
                    if r is None:
                        return finish('deadline')
                    ranked_by[label], quality_by[label] = r
            if not ranked_by.get('ge') or not ranked_by.get('lt'):
                continue
            anchor_idxs = [i for i, inf in enumerate(infos)
                           if key in inf['keys']]
            anchor_idxs.sort(key=lambda i: (infos[i]['keys'] != (key,), i))
            found = False
            for aidx in anchor_idxs:
                if _expired(deadline):
                    return finish('deadline')
                ainf = infos[aidx]
                aobs = list(ainf['obs']) + \
                    ([ainf['dom']] if ainf['dom'] is not None else [])
                p_obs = [ob for ob in aobs if _key(_canon(ob[1])) == key]
                sides = []
                for label, batom in specs_m:
                    if aidx not in ranked_by[label]:
                        continue
                    forms = base_forms + _forms_of_atom(batom)
                    if p_obs and all(_entails(forms, base_eqs, ob, counter)
                                     for ob in p_obs):
                        sides.append(label)
                if len(sides) != 1:
                    continue
                other_label = 'lt' if sides[0] == 'ge' else 'ge'
                if any(i != aidx for i in ranked_by[other_label]):
                    found = True
                    break
            if found:
                merged = (p, key, specs_m, ranked_by, quality_by)
                break
    if merged is not None:
        p, key, specs_m, ranked_by, quality_by = merged
        attempted_keys.add(key)
        info['attempted'].append(poly_to_json(p))
        node, used = attempt(p, key, 'dichotomy', specs_m, ranked_by,
                             quality_by)
        if node in ('deadline', 'callback_limit'):
            return finish(node)
        if node is not None:
            info['used'] = used
            return finish('ok', node)
    if info['attempted']:
        return finish('branch_not_closed')
    return finish('no_complementary' if any(
        e['sole'] >= 1 for _k, e in ranked) else 'no_evidence')
