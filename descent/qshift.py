"""二次型整除障碍的独立核验器（rule='residue_obstruction'）。

不导入任何搜索模块。节点以 JSON 多项式显式给出因子 A、B 与底 U、V；
核验器逐项精确重算恒等式、正性、剩余类与 gcd(U,V)=1，并要求文字
依据与由已验字段生成的文本逐字一致。

数学依据（初等数论）：
  形式 S = U^2 + c*V^2，c 为 1 或 2。A>0 且 A | S、gcd(U,V)=1 时：
  - c=1 且 A=3 (mod 4)：A 必有素因子 p=3 (mod 4)（3 mod 4 素因子的
    重数和为奇数）。p 不同时整除 U、V，于是平方 = -1 (mod p)，与
    p=3 (mod 4) 时 -1 非剩余矛盾（费马定理 + (-1)^((p-1)/2)=-1）。
  - c=2 且 A=5 或 7 (mod 8)：A 为奇数；素因子若都 =1 或 3 (mod 8)，
    其积只能 =1 或 3 (mod 8)，故 A 必有素因子 p=5 或 7 (mod 8)。
    令 h=(p-1)/2。2,4,...,2h 的绝对最小余数互异，恰为 1,...,h。
    其中 h-⌊p/4⌋ 个需变号。乘积约去 h!，得 2^h=(-1)^(h-⌊p/4⌋)
    (mod p)，故 (-2)^h=(-1)^⌊p/4⌋=-1。由费马小定理，非零平方
    的 h 次方必为 1，故 -2 非剩余。若 p|V 则 p|U，与
    gcd=1 矛盾；否则 (U*V^{-1})^2=-2 (mod p)，矛盾。
  子因子形式：dvd_const 允许 A 为源常数模数的正约数、dvd 允许源除数
  D=A*Q（节点给出 Q 并精确复核），此时 A | D | S 仍成立。

节点字段（严格校验，篡改任一字段都会被拒）：
  通用: rule, kind, source, assumed_goal, basis, factor_a, square_u,
        square_v, positive, coprime, 以及模证据键（见下）
  c=1（缺省，旧格式）：mod4 证据（const / enum 至多模 8，筛选只取自
        前提的必要条件：等式、整除、gcd=1 的 mod 2 必要条件，剩余类
        集合必须非空且全部幸存类给出 A=3 (mod 4)）
  c=2：另有 second_coeff='2' 与 mod8 证据（const 余数 5/7，或 enum
        模 8 且声明余数集恰等于全部幸存类的 A 模 8 余数集、非空且
        只含 5、7）
  kind='product'   另有 factor_b；源等式多项式 = A*B-S
  kind='shift'     另有 factor_b,left,right,shift,product_side；
                   源等式为 left=right，一侧 +shift = A*B，另一侧 +shift = S
  kind='dvd_const' 无 factor_b；源为正模数整除原子，A 为其常数约数
  kind='dvd'       无 factor_b；源为 Predicate('divides', D, S)（D 可为
                   变量多项式）；A=D 时无额外字段，A 为真子因子时另有
                   divisor_quotient Q 使 D=A*Q
source 是扩展前提（gamma 加上 != 目标的等式假设，若 assumed_goal）的下标。
正性证据 positive: const / domain / ref(ref,const) / sos(terms,const)
  sos 表示 A = sum(coeff_i * P_i^2) + const，其中 coeff_i 为正有理数、
  const 为正有理数，核验器逐项精确展开重算；平方非负且常数项为正，
  故对一切（整数）赋值 A>0。适用于正定二次型因子（如 x^2-2x+4 =
  (x-1)^2+3、x^2+x+1 = (x+1/2)^2+3/4）。
互素证据 coprime:  unit_const(which) / const / ref
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product as _cartesian
from math import gcd

from .statement import DOMAINS, add, mono, mul, power, scale, show
from .qformula import Atom, FalseF, Predicate, atom, check_domain, free_vars as formula_vars, poly_from_json, poly_to_json, poly_vars

_MAX_ENUM_VARS_4 = 6
_MAX_ENUM_VARS_8 = 5
_MAX_SHIFT_ABS = 10 ** 6


def _req(cond, msg):
    if not cond:
        raise ValueError(msg)


def _is_int_poly(p):
    return all(v.denominator == 1 for v in p.values())


def _const_int(p):
    if set(p) <= {''}:
        v = p.get('', Fraction(0))
        if v.denominator == 1:
            return int(v)
    return None


def _pred_parts(f):
    """Predicate 的 (name, polys)；非 Predicate 返回 None。"""
    if isinstance(f, Predicate):
        return f.name, f.polys
    return None


def _gcd_pair(f):
    """若 f 是 gcd(U,V)=1 的 Predicate，返回 (U,V)，否则 None。"""
    parts = _pred_parts(f)
    if parts is None:
        return None
    name, polys = parts
    if name != 'gcd':
        return None
    one = {'': Fraction(1)}
    if len(polys) == 3:
        if polys[2] != one:
            return None
        return polys[0], polys[1]
    return None


def _divides_pair(f):
    """若 f 是 Predicate('divides', A, S)，返回 (A,S)，否则 None。"""
    parts = _pred_parts(f)
    if parts is not None and parts[0] == 'divides' and len(parts[1]) == 2:
        return parts[1][0], parts[1][1]
    return None


def _canonical_int(raw, what='整数'):
    _req(isinstance(raw, str) and len(raw) <= 64, f'{what}应为规范整数字符串')
    try:
        v = int(raw)
    except ValueError:
        raise ValueError(f'{what}应为规范整数字符串') from None
    _req(str(v) == raw, f'{what}应为规范整数字符串')
    return v


def _canonical_fraction(raw, what='有理数'):
    _req(isinstance(raw, str) and len(raw) <= 64, f'{what}应为规范有理数字符串')
    try:
        v = Fraction(raw)
    except (ValueError, ZeroDivisionError):
        raise ValueError(f'{what}应为规范有理数字符串') from None
    _req(str(v) == raw, f'{what}应为规范有理数字符串')
    return v


# ---------------- 正性 ----------------

def _domain_positive(A, domain):
    if domain == 'natural':
        return bool(A) and all(v >= 0 for v in A.values()) and A.get('', Fraction(0)) > 0
    if domain == 'positive':
        return bool(A) and all(v >= 0 for v in A.values())
    return False


def _check_positive(ev, A, gamma, domain):
    _req(isinstance(ev, dict) and isinstance(ev.get('method'), str), '正性证据不合法')
    m = ev['method']
    if m == 'const':
        _req(set(ev) == {'method'}, 'const 正性证据字段不合法')
        c = _const_int(A)
        _req(c is not None and c > 0, 'A 不是正的整数常数')
        return
    if m == 'domain':
        _req(set(ev) == {'method'}, 'domain 正性证据字段不合法')
        _req(_domain_positive(A, domain), '该域下无法证明 A>0')
        return
    if m == 'ref':
        _req(set(ev) == {'method', 'ref', 'const'}, 'ref 正性证据字段不合法')
        i = ev['ref']
        _req(type(i) is int and 0 <= i < len(gamma), '正性引用无效')
        src = gamma[i]
        _req(isinstance(src, Atom) and src.op in ('>', '>='), '正性引用必须是严格/非负原子')
        k = _canonical_int(ev['const'], '正性偏移常数')
        want = add(A, {'': Fraction(1)}, -k) if k else dict(A)
        _req(src.p == want, '正性引用与 A 不匹配')
        _req((src.op == '>' and k >= 0) or (src.op == '>=' and k > 0),
             '正性引用的常数下界不足以推出 A>0')
        return
    if m == 'sos':
        _req(set(ev) == {'method', 'terms', 'const'}, 'sos 正性证据字段不合法')
        _req(isinstance(ev['terms'], list) and len(ev['terms']) <= 8, 'sos 项数过多')
        allowed = set(poly_vars(A))
        for g in gamma:
            allowed.update(formula_vars(g))
        total = {}
        for item in ev['terms']:
            _req(isinstance(item, dict) and set(item) == {'poly', 'coeff'}, 'sos 项不合法')
            coeff = _canonical_fraction(item['coeff'], 'sos 系数')
            _req(coeff > 0, 'sos 系数必须为正')
            P = poly_from_json(item['poly'])
            _req(bool(P) and len(P) <= 32 and max(len(k) for k in P) <= 4,
                 'sos 底过大')
            _req(set(poly_vars(P)) <= allowed, 'sos 底含有作用域外的变量')
            total = add(total, scale(power(P, 2), coeff))
        const = _canonical_fraction(ev['const'], 'sos 常数项')
        _req(const > 0, 'sos 常数项必须为正')
        total = add(total, {'': Fraction(1)}, const)
        _req(total == A, 'sos 分解与 A 不匹配')
        return
    raise ValueError('未知正性证据方法')


def _square_mono_root(m):
    cnt = {}
    for ch in m:
        cnt[ch] = cnt.get(ch, 0) + 1
    if any(v % 2 for v in cnt.values()):
        return None
    return ''.join(ch * (cnt[ch] // 2) for ch in sorted(cnt))


def _find_sos_evidence(A):
    """正定型正性：二次多项式逐变量配方，或正系数平方单项式分解。

    找到的分解由 _check_positive 逐项重算后才返回。
    """
    if not A or not _is_int_poly(A):
        return None
    varlist = poly_vars(A)
    if len(varlist) > 6:
        return None

    def finish(terms, const):
        if const <= 0:
            return None
        ev = {'method': 'sos',
              'terms': [{'poly': poly_to_json(P), 'coeff': str(c)} for P, c in terms],
              'const': str(Fraction(const))}
        try:
            _check_positive(ev, A, (), 'integer')
        except ValueError:
            return None
        return ev

    if max(len(m) for m in A) > 2:
        terms = []
        for m, c in A.items():
            if m == '':
                continue
            if c <= 0:
                return None
            rm = _square_mono_root(m)
            if rm is None:
                return None
            terms.append(({rm: Fraction(1)} if rm else {'': Fraction(1)}, c))
        return finish(terms, A.get('', Fraction(0)))
    remaining = dict(A)
    terms = []
    for v in varlist:
        a = remaining.get(v * 2, Fraction(0))
        if a <= 0:
            return None
        P = {v: Fraction(1)}
        for m, c in remaining.items():
            if m == v:
                P[''] = P.get('', Fraction(0)) + c / (2 * a)
            elif len(m) == 2 and v in m and m != v * 2:
                other = m[0] if m[1] == v else m[1]
                P[other] = P.get(other, Fraction(0)) + c / (2 * a)
        P = {k: val for k, val in P.items() if val}
        terms.append((P, a))
        remaining = {k: val for k, val in add(remaining, scale(power(P, 2), a), -1).items() if val}
    if set(remaining) - {''}:
        return None
    return finish(terms, remaining.get('', Fraction(0)))


def _find_positive_evidence(A, gamma, domain):
    if not _is_int_poly(A):
        return None
    c = _const_int(A)
    if c is not None and c > 0:
        return {'method': 'const'}
    for i, g in enumerate(gamma):
        if not isinstance(g, Atom) or g.op not in ('>', '>='):
            continue
        diff = add(A, g.p, -1)
        k = _const_int(diff) if set(diff) <= {''} else None
        if k is None:
            continue
        if (g.op == '>' and k >= 0) or (g.op == '>=' and k > 0):
            return {'method': 'ref', 'ref': i, 'const': str(k)}
    if _domain_positive(A, domain):
        return {'method': 'domain'}
    return _find_sos_evidence(A)


# ---------------- 模 4 ----------------

def _eval_mod(p, env, mod):
    total = 0
    for term, coeff in p.items():
        term_val = 1
        for ch in term:
            term_val = term_val * env[ch] % mod
        total = (total + int(coeff) * term_val) % mod
    return total


def _mod_filters(gamma, mod):
    """仅取自前提的必要模条件，返回 (filters, 涉及变量集)。"""
    filters, varset = [], set()
    for g in gamma:
        if isinstance(g, Atom) and g.op == '=' and _is_int_poly(g.p):
            filters.append(('eq', g.p, 0))
            varset.update(poly_vars(g.p))
        elif isinstance(g, Atom) and g.op == '|' and _is_int_poly(g.p) and g.modulus > 0 \
                and mod % g.modulus == 0:
            filters.append(('dvd', g.p, g.modulus))
            varset.update(poly_vars(g.p))
        else:
            pair = _gcd_pair(g)
            if pair is not None and all(_is_int_poly(p) for p in pair):
                filters.append(('cop2', pair[0], pair[1]))
                varset.update(poly_vars(pair[0]))
                varset.update(poly_vars(pair[1]))
                continue
            dpair = _divides_pair(g)
            if dpair is not None:
                k = _const_int(dpair[0])
                if k is not None and k > 0 and mod % k == 0 and _is_int_poly(dpair[1]):
                    filters.append(('dvd', dpair[1], k))
                    varset.update(poly_vars(dpair[1]))
    return filters, varset


def _check_mod4(ev, A, gamma):
    _req(isinstance(ev, dict) and isinstance(ev.get('method'), str), '模 4 证据不合法')
    m = ev['method']
    if m == 'const':
        _req(set(ev) == {'method', 'residue'} and ev['residue'] == '3', 'const 模证据不合法')
        c = _const_int(A)
        _req(c is not None and c % 4 == 3, 'A 不是模 4 余 3 的整数常数')
        return
    if m == 'enum':
        _req(set(ev) == {'method', 'modulus', 'residue', 'vars'} and ev['residue'] == '3',
             'enum 模证据不合法')
        mod = _canonical_int(ev['modulus'], '枚举模数')
        _req(mod in (4, 8), '枚举模数只允许 4 或 8')
        varlist = ev['vars']
        _req(isinstance(varlist, list)
             and all(isinstance(v, str) and len(v) == 1 and v.isalpha() and v.isascii()
                     for v in varlist)
             and varlist == sorted(set(varlist)), '枚举变量列表不合法')
        limit = _MAX_ENUM_VARS_4 if mod == 4 else _MAX_ENUM_VARS_8
        _req(len(varlist) <= limit, '枚举变量过多')
        filters, fvars = _mod_filters(gamma, mod)
        expected = sorted(set(poly_vars(A)) | fvars)
        _req(varlist == expected, '枚举变量与前提/A 不一致')
        _req(len(expected) <= limit, '枚举变量过多')
        survivors = 0
        for values in _cartesian(range(mod), repeat=len(varlist)):
            env = dict(zip(varlist, values))
            ok = True
            for f in filters:
                if f[0] == 'eq':
                    ok = _eval_mod(f[1], env, mod) == 0
                elif f[0] == 'dvd':
                    ok = _eval_mod(f[1], env, f[2]) == 0
                else:
                    ok = not (_eval_mod(f[1], env, 2) == 0 and _eval_mod(f[2], env, 2) == 0)
                if not ok:
                    break
            if not ok:
                continue
            survivors += 1
            _req(_eval_mod(A, env, 4) == 3, '并非所有可能剩余类都给出 A=3 (mod 4)')
        _req(survivors >= 1, '模类筛选为空，拒绝假晋升')
        return
    raise ValueError('未知模 4 证据方法')


def _find_mod4_evidence(A, gamma):
    if not _is_int_poly(A):
        return None
    c = _const_int(A)
    if c is not None:
        return {'method': 'const', 'residue': '3'} if c % 4 == 3 else None
    for mod in (4, 8):
        _, fvars = _mod_filters(gamma, mod)
        varlist = sorted(set(poly_vars(A)) | fvars)
        limit = _MAX_ENUM_VARS_4 if mod == 4 else _MAX_ENUM_VARS_8
        if len(varlist) > limit:
            continue
        ev = {'method': 'enum', 'modulus': str(mod), 'residue': '3', 'vars': varlist}
        try:
            _check_mod4(ev, A, gamma)
        except ValueError:
            continue
        return ev
    return None


def _survivor_residues_mod8(A, gamma, allowed=None):
    """枚举模 8 幸存赋值，返回 (vars, A 的模 8 余数集, 幸存数)。筛选同 _check_mod4。

    allowed 非空时一旦出现集合外余数立即早退返回 (vars, None, 幸存数)，
    仅供查找器剪枝；核验器始终全量枚举以精确比对余数集。
    """
    filters, fvars = _mod_filters(gamma, 8)
    varlist = sorted(set(poly_vars(A)) | fvars)
    if len(varlist) > _MAX_ENUM_VARS_8:
        return varlist, None, 0
    residues, survivors = set(), 0
    for values in _cartesian(range(8), repeat=len(varlist)):
        env = dict(zip(varlist, values))
        ok = True
        for f in filters:
            if f[0] == 'eq':
                ok = _eval_mod(f[1], env, 8) == 0
            elif f[0] == 'dvd':
                ok = _eval_mod(f[1], env, f[2]) == 0
            else:
                ok = not (_eval_mod(f[1], env, 2) == 0 and _eval_mod(f[2], env, 2) == 0)
            if not ok:
                break
        if ok:
            survivors += 1
            r = _eval_mod(A, env, 8)
            if allowed is not None and r not in allowed:
                return varlist, None, survivors
            residues.add(r)
    return varlist, residues, survivors


def _check_mod8(ev, A, gamma):
    _req(isinstance(ev, dict) and isinstance(ev.get('method'), str), '模 8 证据不合法')
    m = ev['method']
    if m == 'const':
        _req(set(ev) == {'method', 'residue'} and ev['residue'] in ('5', '7'),
             'const 模 8 证据不合法')
        c = _const_int(A)
        _req(c is not None and c % 8 == int(ev['residue']), 'A 的模 8 余数与证据不匹配')
        return
    if m == 'enum':
        _req(set(ev) == {'method', 'modulus', 'residue', 'vars'} and ev['modulus'] == '8',
             'enum 模 8 证据不合法（枚举模数必须为 8）')
        _req(isinstance(ev['residue'], str), '模 8 余数不合法')
        parts = ev['residue'].split(',')
        residues_declared = [_canonical_int(p, '模 8 余数') for p in parts]
        _req(residues_declared == sorted(set(residues_declared))
             and set(residues_declared) <= {5, 7} and residues_declared,
             '模 8 余数集只能是 {5}、{7} 或 {5,7}')
        varlist = ev['vars']
        _req(isinstance(varlist, list)
             and all(isinstance(v, str) and len(v) == 1 and v.isalpha() and v.isascii()
                     for v in varlist)
             and varlist == sorted(set(varlist)), '枚举变量列表不合法')
        expected, residues, survivors = _survivor_residues_mod8(A, gamma)
        _req(varlist == expected, '枚举变量与前提/A 不一致')
        _req(len(expected) <= _MAX_ENUM_VARS_8, '枚举变量过多')
        _req(survivors >= 1, '模类筛选为空，拒绝假晋升')
        _req(residues == set(residues_declared),
             '并非所有可能剩余类都给出声明的 A 模 8 余数（或余数集被篡改）')
        return
    raise ValueError('未知模 8 证据方法')


def _find_mod8_evidence(A, gamma):
    if not _is_int_poly(A):
        return None
    c = _const_int(A)
    if c is not None:
        return {'method': 'const', 'residue': str(c % 8)} if c % 8 in (5, 7) else None
    varlist, residues, survivors = _survivor_residues_mod8(A, gamma, allowed={5, 7})
    if survivors >= 1 and residues is not None and residues <= {5, 7}:
        return {'method': 'enum', 'modulus': '8',
                'residue': ','.join(str(r) for r in sorted(residues)), 'vars': varlist}
    return None


def _check_mod(ev, A, gamma, second_coeff=1):
    if second_coeff == 2:
        _check_mod8(ev, A, gamma)
    else:
        _check_mod4(ev, A, gamma)


def _find_mod_evidence(A, gamma, second_coeff=1):
    if second_coeff == 2:
        return _find_mod8_evidence(A, gamma)
    return _find_mod4_evidence(A, gamma)


# ---------------- 互素 ----------------

def _is_unit_const(p):
    return _const_int(p) in (1, -1)


def _check_coprime(ev, U, V, gamma):
    _req(isinstance(ev, dict) and isinstance(ev.get('method'), str), '互素证据不合法')
    m = ev['method']
    if m == 'unit_const':
        _req(set(ev) == {'method', 'which'}, 'unit_const 证据字段不合法')
        if ev['which'] == 'u':
            _req(_is_unit_const(U), 'U 不是 +-1 常数')
        elif ev['which'] == 'v':
            _req(_is_unit_const(V), 'V 不是 +-1 常数')
        else:
            raise ValueError('unit_const 的 which 不合法')
        return
    if m == 'const':
        _req(set(ev) == {'method'}, 'const 互素证据字段不合法')
        a, b = _const_int(U), _const_int(V)
        _req(a is not None and b is not None and gcd(abs(a), abs(b)) == 1,
             '两底数不是互素整数常数')
        return
    if m == 'ref':
        _req(set(ev) == {'method', 'ref'}, 'ref 互素证据字段不合法')
        i = ev['ref']
        _req(type(i) is int and 0 <= i < len(gamma), '互素引用无效')
        pair = _gcd_pair(gamma[i])
        _req(pair is not None, '互素引用不是 gcd=1 前提')
        _req(pair in ((U, V), (V, U)),
             '互素引用与两平方底不匹配')
        return
    raise ValueError('未知互素证据方法')


def _find_coprime_evidence(U, V, gamma):
    if not (_is_int_poly(U) and _is_int_poly(V)):
        return None
    if _is_unit_const(U):
        return {'method': 'unit_const', 'which': 'u'}
    if _is_unit_const(V):
        return {'method': 'unit_const', 'which': 'v'}
    a, b = _const_int(U), _const_int(V)
    if a is not None and b is not None and gcd(abs(a), abs(b)) == 1:
        return {'method': 'const'}
    for i, g in enumerate(gamma):
        pair = _gcd_pair(g)
        if pair is not None and pair in ((U, V), (V, U)):
            return {'method': 'ref', 'ref': i}
    return None


# ---------------- 文字依据 ----------------

def _basis_text(kind, source, assumed, A, B, U, V, positive, mod4, coprime,
                left=None, right=None, shift=None, product_side=None,
                second_coeff=1, divisor=None, divisor_quotient=None):
    if second_coeff == 2:
        au = f"({show(U)})^2+2*({show(V)})^2"
    else:
        au = f"({show(U)})^2+({show(V)})^2"
    if kind == 'dvd_const':
        if divisor is None:
            ident = f'source premise {source} states {show(A)} | {au}'
        else:
            ident = (f'source premise {source} states {show(divisor)} | {au}; '
                     f'({show(divisor)}) = ({show(A)})*({show(divisor_quotient)}), '
                     f'hence ({show(A)}) | {au}')
    elif kind == 'dvd':
        if divisor is None:
            ident = f'source premise {source} states divides({show(A)}, {au})'
        else:
            ident = (f'source premise {source} states divides({show(divisor)}, {au}); '
                     f'({show(divisor)}) = ({show(A)})*({show(divisor_quotient)}), '
                     f'hence divides({show(A)}, {au})')
    elif kind == 'product':
        ident = (f'source premise {source} gives, by exact polynomial expansion, '
                 f'({show(A)})*({show(B)}) = {au}')
    elif kind == 'shift':
        prod_side = left if product_side == 'left' else right
        sum_side = right if product_side == 'left' else left
        ident = (f'source premise {source} gives ({show(left)}) = ({show(right)}); '
                 f'adding the constant shift {shift} and expanding exactly gives '
                 f'({show(prod_side)})+({shift}) = ({show(A)})*({show(B)}) and '
                 f'({show(sum_side)})+({shift}) = {au}, hence '
                 f'({show(A)})*({show(B)}) = {au}')
    else:
        ident = 'exact polynomial identity bound to the source premise'
    if second_coeff == 2:
        residue_text = ' or '.join(str(mod4.get('residue', '')).split(','))
        mod_part = (f'{show(A)} = {residue_text} (mod 8) by mod8-evidence '
                    f'method {mod4.get("method")}; ')
        ending = (
            f'a positive integer congruent to 5 or 7 (mod 8) is odd and has a prime '
            f'divisor p congruent to 5 or 7 (mod 8), since a product of primes '
            f'congruent to 1 or 3 (mod 8) is congruent to 1 or 3 (mod 8); for such '
            f'a p, -2 is a non-residue mod p (Euler criterion with the supplementary '
            f'laws for -1 and 2 gives (-2)^((p-1)/2) = -1 (mod p) for '
            f'p = 5 or 7 (mod 8)); p divides {show(A)} and hence {au}, p cannot '
            f'divide both bases by coprimality, so if p does not divide ({show(V)}) '
            f'then (({show(U)})/({show(V)}))^2 = -2 (mod p), impossible; contradiction')
    else:
        mod_part = f'{show(A)} = 3 (mod 4) by mod4-evidence method {mod4.get("method")}; '
        ending = (
            f'a positive integer congruent to 3 (mod 4) has a prime divisor p congruent to '
            f'3 (mod 4); p divides {show(A)} and hence {au}, p cannot divide both bases '
            f'by coprimality, so -1 would be a quadratic residue mod p, impossible for '
            f'p = 3 (mod 4) by Fermat little theorem; contradiction')
    return (
        f'residue_obstruction: {ident}; '
        f'{show(A)} > 0 by positive-evidence method {positive.get("method")}; '
        f'{mod_part}'
        f'gcd(({show(U)}),({show(V)})) = 1 by coprime-evidence method {coprime.get("method")}; '
        f'{ending}'
        + (' (the equality of the != goal is assumed)' if assumed else '')
    )


# ---------------- 主核验 ----------------

def _node_poly(data, params, what):
    p = poly_from_json(data)
    _req(set(poly_vars(p)) <= set(params), f'{what}含有作用域外的变量')
    _req(_is_int_poly(p), f'{what}必须是整系数多项式')
    return p


def verify(node, gamma, domain, goal):
    """独立重算并核验单个 residue_obstruction 节点；成功返回 True，否则抛 ValueError。"""
    try:
        return _verify(node, gamma, domain, goal)
    except ValueError:
        raise
    except Exception as e:  # 格式/类型错误统一拒绝
        raise ValueError(f'节点无法核验：{e}') from None


def _verify(node, gamma, domain, goal):
    _req(isinstance(domain, str) and domain in DOMAINS, '未知变量范围')
    _req(domain != 'real', 'residue_obstruction 需要整数类变量范围')
    _req(isinstance(gamma, (tuple, list)), 'gamma 应为公式元组/列表')
    gamma = tuple(gamma)
    check_domain(domain, goal, *gamma)
    assumed = False
    eff = list(gamma)
    if isinstance(goal, FalseF):
        pass
    elif isinstance(goal, Atom) and goal.op == '!=' and goal.modulus == 0:
        eff.append(atom(goal.p, '=', 0))
        assumed = True
    else:
        raise ValueError('该规则只能证明 FalseF 或 Atom != 目标')
    params = []
    for f in list(eff) + [goal]:
        for v in formula_vars(f):
            if v not in params:
                params.append(v)

    _req(isinstance(node, dict) and node.get('rule') == 'residue_obstruction',
         '节点规则不是 residue_obstruction')
    kind = node.get('kind')
    _req(kind in ('product', 'shift', 'dvd_const', 'dvd'), '节点 kind 不合法')
    second_coeff = 1
    if 'second_coeff' in node:
        second_coeff = _canonical_int(node['second_coeff'], 'second_coeff')
        _req(second_coeff in (1, 2), 'second_coeff 只允许 1 或 2')
    mod_key = 'mod8' if second_coeff == 2 else 'mod4'
    common = {'rule', 'kind', 'source', 'assumed_goal', 'basis', 'factor_a',
              'square_u', 'square_v', 'positive', mod_key, 'coprime'}
    if 'second_coeff' in node:
        common |= {'second_coeff'}
    if kind == 'product':
        want_fields = common | {'factor_b'}
    elif kind == 'shift':
        want_fields = common | {'factor_b', 'left', 'right', 'shift', 'product_side'}
    elif kind == 'dvd' and 'divisor_quotient' in node:
        want_fields = common | {'divisor_quotient'}
    else:
        want_fields = common
    _req(set(node) == want_fields, '节点字段不合法')
    _req(node['assumed_goal'] is assumed, 'assumed_goal 与目标类型不匹配')
    _req(isinstance(node['basis'], str) and len(node['basis']) <= 8192, 'basis 不合法')
    source = node['source']
    _req(type(source) is int and 0 <= source < len(eff), 'source 引用无效')
    src = eff[source]

    A = _node_poly(node['factor_a'], params, '因子 A')
    U = _node_poly(node['square_u'], params, '平方底 U')
    V = _node_poly(node['square_v'], params, '平方底 V')
    _req(bool(U) or bool(V), '平方底不能同时为零')
    sumsq = add(power(U, 2), scale(power(V, 2), second_coeff))
    B = left = right = None
    shift = None
    product_side = None
    divisor = divisor_quotient = None
    if kind == 'dvd_const':
        _req(isinstance(src, Atom) and src.op == '|' and src.modulus > 0,
             'dvd_const 源必须是正模数整除原子')
        a_const = _const_int(A)
        _req(a_const is not None and a_const != 0 and src.modulus % a_const == 0,
             'A 不是源整除模数的约数')
        _req(src.p == sumsq, '源整除多项式与二次型不匹配')
        if a_const != src.modulus:
            divisor = {'': Fraction(src.modulus)}
            divisor_quotient = {'': Fraction(src.modulus // a_const)}
    elif kind == 'dvd':
        pair = _divides_pair(src)
        _req(pair is not None, 'dvd 源必须是 Predicate divides')
        _req(pair[1] == sumsq, '二次型与源 Predicate divides 不匹配')
        if 'divisor_quotient' in node:
            divisor_quotient = _node_poly(node['divisor_quotient'], params, '除数商')
            _req(bool(divisor_quotient) and mul(A, divisor_quotient) == pair[0],
                 'A*商 与源除数不匹配')
            divisor = pair[0]
        else:
            _req(pair[0] == A, 'A 与源 Predicate divides 除数不匹配')
    else:
        B = _node_poly(node['factor_b'], params, '因子 B')
        _req(bool(B), '因子 B 不能为零')
        prod = mul(A, B)
        _req(isinstance(src, Atom) and src.op == '=', '源必须是等式原子')
        if kind == 'product':
            _req(src.p == add(prod, sumsq, -1), '源等式与 A*B-(U^2+V^2) 不匹配')
        else:
            left = _node_poly(node['left'], params, '左端')
            right = _node_poly(node['right'], params, '右端')
            _req(src.p == add(left, right, -1), '源等式与 left-right 不匹配')
            shift = _canonical_int(node['shift'], '常数偏移')
            _req(abs(shift) <= _MAX_SHIFT_ABS, '常数偏移超出界限')
            product_side = node['product_side']
            _req(product_side in ('left', 'right'), 'product_side 不合法')
            cp = {'': Fraction(shift)} if shift else {}
            if product_side == 'left':
                _req(add(left, cp) == prod and add(right, cp) == sumsq,
                     '偏移后恒等式不成立')
            else:
                _req(add(right, cp) == prod and add(left, cp) == sumsq,
                     '偏移后恒等式不成立')

    _check_positive(node['positive'], A, eff, domain)
    _check_mod(node[mod_key], A, eff, second_coeff)
    _check_coprime(node['coprime'], U, V, eff)

    expected = _basis_text(kind, source, assumed, A, B, U, V,
                           node['positive'], node[mod_key], node['coprime'],
                           left=left, right=right, shift=shift,
                           product_side=product_side, second_coeff=second_coeff,
                           divisor=divisor, divisor_quotient=divisor_quotient)
    _req(node['basis'] == expected, '文字依据与已验字段不一致')
    return True
