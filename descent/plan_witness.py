"""阶段 12：proofplan 原始命题的有限反例见证（规划器之外）。
仅支持统一整数域、target 为 false、整系数 eq 前提；第一条转 ``!=0``、
其余保留前提，有界枚举候选须经转换等价、evaluate 精确核对与重放才返回。
"""
import math
import time
from fractions import Fraction
from itertools import product

from .proofcheck import InvalidProof, decode_poly, verify as _proofcheck_verify
from .statement import evaluate, parse_problem, show

__all__ = ['find_witness', 'verify_witness']

_DOMAIN_TEXT = {'int': 'integer', 'nnint': 'natural', 'posint': 'positive'}
_MAX_EVALS = 40000


class _Unsupported(ValueError):
    pass


def _prepare(givens, target, domains):
    """校验原始输入并构造转换命题；不支持时抛 _Unsupported。"""
    if target != {'kind': 'false'}:
        raise _Unsupported('target 必须是 {"kind": "false"}')
    if not isinstance(givens, (list, tuple)) or not givens \
            or not isinstance(domains, dict) or not domains:
        raise _Unsupported('givens/domains 必须是非空列表/字典')
    polys = []
    for given in givens:
        if not isinstance(given, dict) or set(given) != {'kind', 'poly'} \
                or given.get('kind') != 'eq' or not isinstance(given.get('poly'), dict):
            raise _Unsupported('前提必须是 eq 多项式事实')
        raw = given['poly']
        if any(isinstance(c, bool) or not isinstance(c, (str, int, Fraction)) for c in raw.values()):
            raise _Unsupported('系数必须是精确有理数表示')
        try:
            decoded = decode_poly(raw)
        except (TypeError, ValueError, ZeroDivisionError) as error:
            raise _Unsupported(f'系数无法解析：{error}') from error
        poly = {}
        for term, coeff in decoded.items():
            if not isinstance(term, str) or len(term) > 100 or not all(ch.isascii() and ch.isalpha() for ch in term):
                raise _Unsupported(f'非法单项式键：{term!r}')
            if coeff.denominator != 1 or coeff.numerator.bit_length() > 1024:
                raise _Unsupported('系数必须是适度大小的整数')
            canon = ''.join(sorted(term))
            poly[canon] = poly.get(canon, Fraction(0)) + coeff
        polys.append({t: c for t, c in poly.items() if c})

    variables = sorted({ch for poly in polys for term in poly for ch in term})
    if not variables or set(domains) != set(variables):
        raise _Unsupported('domains 变量集须与多项式变量集严格一致')
    if any(not isinstance(domains[v], str) or domains[v] not in _DOMAIN_TEXT for v in variables):
        raise _Unsupported('域必须在 int/nnint/posint 内')
    kinds = {domains[v] for v in variables}
    if len(kinds) != 1:
        raise _Unsupported('全部变量必须使用同一整数域')
    domain_kind = kinds.pop()
    domain_text = _DOMAIN_TEXT[domain_kind]

    goal_text = show(polys[0]) + '!=0'
    given_text = ','.join(show(poly) + '=0' for poly in polys[1:])
    if len(goal_text) > 256 or len(given_text) > 2048:
        raise _Unsupported('转换文本超过解析长度限制')
    try:
        problem = parse_problem(goal_text, given_text, domain_text)
    except ValueError as error:
        raise _Unsupported(f'转换命题无法解析：{error}') from error
    # 不信任文本转换：回读结果须与原始多项式、域、变量集逐项一致。
    if problem.sums or problem.domain != domain_text or problem.names != tuple(variables) \
            or problem.goal.fact.op != '!=' or problem.goal.fact.p != polys[0] \
            or [(s.fact.op, s.fact.p) for s in problem.given] != [('=', p) for p in polys[1:]]:
        raise _Unsupported('转换结果与原始命题不一致')
    return polys, variables, domain_kind, domain_text, goal_text, given_text, problem


def verify_witness(givens, target, domains, certificate):
    """独立回放反例证书；成功返回 True，失败抛 proofcheck.InvalidProof。"""
    try:
        polys, variables, kind, domain_text, goal_text, given_text, problem = \
            _prepare(givens, target, domains)
    except _Unsupported as error:
        raise InvalidProof(f'不支持的原始输入：{error}') from error
    if not isinstance(certificate, dict) or set(certificate) != {'goal', 'given', 'domain', 'proof'} \
            or certificate.get('goal') != problem.goal.source or certificate.get('given') != problem.header()['given'] \
            or certificate.get('domain') != problem.domain:
        raise InvalidProof('证书字段或绑定与原始命题不一致')
    proof = certificate['proof']
    if not isinstance(proof, dict) or set(proof) != {'rule', 'values'} \
            or proof.get('rule') != 'counterexample' or not isinstance(proof.get('values'), dict) \
            or set(proof['values']) != set(variables):
        raise InvalidProof('反例证书结构或变量集不正确')
    env = {}
    for var in variables:
        raw = proof['values'][var]
        if isinstance(raw, bool) or not isinstance(raw, (str, int, Fraction)):
            raise InvalidProof(f'赋值 {var} 不是精确有理数表示')
        try:
            env[var] = Fraction(raw)
        except (TypeError, ValueError, ZeroDivisionError) as error:
            raise InvalidProof(f'赋值 {var} 无法精确解析') from error
        if env[var].denominator != 1:
            raise InvalidProof(f'赋值 {var} 不是整数')
        if kind == 'nnint' and env[var] < 0 or kind == 'posint' and env[var] < 1:
            raise InvalidProof(f'赋值 {var} 不在 {kind} 域内')
    if any(evaluate(poly, env) != 0 for poly in polys):
        raise InvalidProof('赋值不满足全部原始等式')
    _proofcheck_verify(goal_text, certificate, given_text, domain_text)
    return True


def _search(polys, variables, kind, deadline):
    """有界确定性枚举；超时或达上限时返回 None（仅提出候选）。"""
    max_abs = {1: 500, 2: 120, 3: 45, 4: 18, 5: 10}.get(len(variables), 7)
    if kind == 'int':
        values = [0] + [s * m for m in range(1, max_abs + 1) for s in (1, -1)]
    else:
        values = range(1 if kind == 'posint' else 0, max_abs + 1)
    for count, combo in enumerate(product(values, repeat=len(variables)), 1):
        if count > _MAX_EVALS or time.monotonic() >= deadline:
            return None
        env = dict(zip(variables, combo))
        if all(evaluate(poly, env) == 0 for poly in polys):
            return env
    return None


def find_witness(givens, target, domains, *, time_budget=1.0):
    """有限反例搜索；经独立核验后返回证书，超时/失败返回 None。"""
    if isinstance(time_budget, bool) or not isinstance(time_budget, (int, float, Fraction)):
        return None
    try:
        budget = float(time_budget)
    except (TypeError, ValueError, OverflowError):
        return None
    if budget <= 0 or not math.isfinite(budget):
        return None
    deadline = time.monotonic() + budget
    try:
        polys, variables, kind, domain_text, goal_text, given_text, problem = \
            _prepare(givens, target, domains)
    except _Unsupported:
        return None
    env = _search(polys, variables, kind, deadline)
    if env is None:
        return None
    certificate = {'goal': problem.goal.source, 'given': problem.header()['given'],
                   'domain': problem.domain,
                   'proof': {'rule': 'counterexample',
                             'values': {var: str(env[var]) for var in variables}}}
    if verify_witness(givens, target, domains, certificate) is not True:
        return None
    return certificate
