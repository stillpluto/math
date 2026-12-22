"""三核共享的二次型非剩余障碍适配层（prover/logic、ntkernel/ntcheck 与 qsearch 共用）。

数学依据（初等数论，见 qshift 模块文档）：设 S = U^2 + c*V^2（c=1 或 2），
A>0、A | S、gcd(U,V)=1，且 A=3 (mod 4)（c=1）或 A=5,7 (mod 8)（c=2）。
则 A 必有素因子 p 使 -c 模 p 为非剩余（-1 的情形用费马小定理，
-2 的情形用半系乘积与费马小定理），而 p | S 且 p 不同时整除
U、V 给出有理数平方等于 -c (mod p)，矛盾。故任何能导出 A*B=S、
A | S（常数/变量除数）或移项后同加常数恒等式的前提集合在整数赋值
下无解；由此可证 FalseF 或以假定等式为源的 != 目标。

适用条件（适配层只做可证廉价门控，完整条件由 qshift.verify 重算）：
- 变量域为整数类（integer/natural/positive）；NT 域映射取最弱者
  （int<nnint<posint），弱者成立的证据在强者域下仍成立；
- gamma 至多 32 条、自由变量至多 8 个，全部多项式整系数；
- gamma 中须有可作源的等式、常数整除或 divides 谓词
  （!= 目标的假定等式也可作源）。

本模块顶层只导入核验器 qshift；搜索 qshift_search 在 propose 时
惰性导入，保证核验端导入本模块不会导入搜索代码。
"""
from __future__ import annotations

from fractions import Fraction

from .proofcheck import decode_poly
from .qformula import Atom, FalseF, Predicate, atom, free_vars, poly_vars, predicate
from .qshift import verify as _verify
from .statement import SUM_NAMES, add

INTEGER_DOMAINS = ('integer', 'natural', 'positive')
_NT_DOMAIN_MAP = {'int': 'integer', 'nnint': 'natural', 'posint': 'positive'}
_MAX_GAMMA = 32
_MAX_VARS = 8
_ONE = {'': Fraction(1)}


def _int_poly(poly):
    return isinstance(poly, dict) and all(
        isinstance(c, Fraction) and c.denominator == 1 for c in poly.values())


def _decode_int(data):
    try:
        poly = decode_poly(data)
    except Exception:
        return None
    if any(not isinstance(term, str) or list(term) != sorted(term)
           or set(term) & set(SUM_NAMES) or not all(ch.isascii() and ch.isalpha() for ch in term)
           for term in poly):
        return None
    return poly if _int_poly(poly) else None


def _const_int(poly):
    if set(poly) <= {''}:
        v = poly.get('', Fraction(0))
        if v.denominator == 1:
            return int(v)
    return None


def translate_nt_fact(fact):
    """一条 NT 事实 -> qformula 公式；不可无损翻译时返回 None。

    只翻译核验可独立重建的种类：eq/ge（原子）、divides（常数除数变
    整除原子、变量除数变 divides 谓词）、congruent（变整除原子）、
    coprime 与值为 1 的 gcd_eq（变 gcd 谓词）。其余种类返回 None。
    """
    try:
        if not isinstance(fact, dict):
            return None
        kind = fact.get('kind')
        if kind == 'eq':
            poly = _decode_int(fact['poly'])
            return atom(poly, '=') if poly is not None else None
        if kind == 'ge':
            poly = _decode_int(fact['poly'])
            return atom(poly, '>=') if poly is not None else None
        if kind == 'divides':
            divisor = _decode_int(fact['divisor'])
            expr = _decode_int(fact['expr'])
            if divisor is None or expr is None:
                return None
            const = _const_int(divisor)
            if const is not None:
                return atom(expr, '|', abs(const)) if const else None
            return predicate('divides', divisor, expr)
        if kind == 'congruent':
            expr = _decode_int(fact['expr'])
            modulus = fact['modulus']
            residue = fact['residue']
            if expr is None or type(modulus) is not int or type(residue) is not int \
                    or modulus <= 0:
                return None
            return atom(add(expr, {'': Fraction(-residue)}), '|', modulus)
        if kind == 'coprime':
            a = _decode_int(fact['a'])
            b = _decode_int(fact['b'])
            return predicate('gcd', a, b, _ONE) if a is not None and b is not None else None
        if kind == 'gcd_eq':
            if _const_int(_decode_int(fact['value']) or {}) != 1:
                return None
            a = _decode_int(fact['a'])
            b = _decode_int(fact['b'])
            return predicate('gcd', a, b, _ONE) if a is not None and b is not None else None
        return None
    except Exception:
        return None


def gamma_from_nt_facts(facts, *, strict=False):
    """NT 事实序列 -> (gamma, 来源下标元组)。

    strict 时任一事实不可翻译即返回 None（核验端重建须全量绑定）；
    否则跳过不可翻译事实并保留其余的原下标。
    """
    gamma, indices = [], []
    for i, fact in enumerate(facts):
        formula = translate_nt_fact(fact)
        if formula is None:
            if strict:
                return None
            continue
        gamma.append(formula)
        indices.append(i)
    return tuple(gamma), tuple(indices)


def gamma_from_statement_facts(facts):
    """statement.Fact 序列 -> qformula gamma；任一事实不可翻译返回 None。

    含求和符号的事实不可翻译。此函数要求全量绑定（与来源下标一一对应），
    供 prover/logic 以全部已知条件为 gamma 时使用。
    """
    gamma = []
    for fact in facts:
        poly = getattr(fact, 'p', None)
        if not isinstance(poly, dict) or set(''.join(poly)) & set(SUM_NAMES):
            return None
        try:
            gamma.append(atom(poly, fact.op, fact.modulus))
        except Exception:
            return None
    return tuple(gamma)


def nt_domain(domains, variables):
    """NT 变量域映射到最弱的整数类域；任一变量缺域或非整数类返回 None。"""
    kinds = []
    for var in variables:
        mapped = _NT_DOMAIN_MAP.get(domains.get(var))
        if mapped is None:
            return None
        kinds.append(mapped)
    if 'integer' in kinds or not kinds:
        return 'integer'
    if 'natural' in kinds:
        return 'natural'
    return 'positive'


def _gamma_vars(gamma):
    out = []
    for formula in gamma:
        for var in free_vars(formula):
            if var not in out:
                out.append(var)
    return out


def _is_source(formula):
    if isinstance(formula, Atom):
        return formula.op in ('=', '|') and bool(formula.p) and _int_poly(formula.p)
    return isinstance(formula, Predicate) and formula.name == 'divides'


def applicable(gamma, goal, domain):
    """廉价路由门控：通过才值得调用有界搜索；不做任何数学结论。"""
    if domain not in INTEGER_DOMAINS:
        return False
    if not isinstance(gamma, (tuple, list)) or len(gamma) > _MAX_GAMMA:
        return False
    if not (isinstance(goal, FalseF)
            or (isinstance(goal, Atom) and goal.op == '!=' and goal.modulus == 0)):
        return False
    if len(_gamma_vars(gamma)) > _MAX_VARS:
        return False
    for formula in gamma:
        if isinstance(formula, Atom):
            polys = (formula.p,)
        elif isinstance(formula, Predicate):
            polys = formula.polys
        else:
            return False
        if any(not _int_poly(p) for p in polys):
            return False
    if isinstance(goal, Atom) and len(poly_vars(goal.p)) > _MAX_VARS:
        return False
    return any(_is_source(f) for f in gamma) or isinstance(goal, Atom)


def propose(gamma, goal, domain, *, deadline=None):
    """搜索一条 residue_obstruction 节点（惰性导入搜索模块）；找不到返回 None。"""
    if not applicable(gamma, goal, domain):
        return None
    from . import qshift_search
    return qshift_search.propose(tuple(gamma), goal, domain, deadline=deadline)


def verify(node, gamma, domain, goal):
    """独立重放单个 residue_obstruction 节点（只调 qshift.verify，不运行搜索）。"""
    return _verify(node, tuple(gamma), domain, goal)
