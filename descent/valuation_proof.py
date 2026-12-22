"""素指数线性证明的独立核验。可信边界仅限基础算术：v_p(积) 为指数和、
v_p(X^k)=k*v_p(X)、有限支撑唯一分解。balance 是具体乘积恒等式得到的
sum c_i*v_i=0，coprime 是已证互素边，goals 给待证符号、k 与根名。
p 不整除 f 时 v_f=0；p 整除 f 时由互素边消去邻居，再对剩余组合取
gcd 模算（(H/gcd(c_f,H)) | v_f）推得 k|v_f；根由有限素支撑乘积重建。
不导入搜索端。"""
from math import gcd
import re

from .facts import InvalidProof, require

_NAME = re.compile(r'[A-Za-z][A-Za-z0-9_]*\Z')


def _name(x):
    return isinstance(x, str) and _NAME.match(x) is not None


def _int(x, lo=None, hi=None):
    if type(x) is not int:
        return False
    return (lo is None or x >= lo) and (hi is None or x <= hi)


def _inputs(balance, coprime, goals):
    require(isinstance(balance, dict) and balance, 'balance 必须是非空字典')
    for s, c in balance.items():
        require(_name(s) and _int(c, -10 ** 6, 10 ** 6), 'balance 符号或系数不合法')
    require(isinstance(coprime, (list, tuple)), 'coprime 必须是列表')
    edges = set()
    for e in coprime:
        require(isinstance(e, (list, tuple)) and len(e) == 2, '互素边格式不合法')
        a, b = e
        require(_name(a) and _name(b) and a != b, '互素边端点不合法')
        key = tuple(sorted((a, b)))
        require(key not in edges, '互素边重复')
        edges.add(key)
    require(isinstance(goals, dict) and goals, 'goals 必须是非空字典')
    roots = set()
    for f, spec in goals.items():
        require(_name(f) and f in balance and balance[f] != 0, '待证符号不在 balance 中')
        require(isinstance(spec, (list, tuple)) and len(spec) == 2, '待证规格不合法')
        k, root = spec
        require(_int(k, 1, 10 ** 6) and _name(root), '指数或根名不合法')
        require(root not in balance and root not in goals and root not in roots,
                '根名不新鲜或重复')
        roots.add(root)
    return edges


def _check_goal(f, entry, balance, edges, goals, proven_before):
    k, root = goals[f]
    require(isinstance(entry, dict)
            and set(entry) == {'k', 'root', 'coefficient', 'cases', 'construction'},
            '目标证明字段不合法')
    require(_int(entry['k']) and entry['k'] == k, '证明指数与 goals 不符')
    require(entry['root'] == root, '证明根名与 goals 不符或根被跨用')
    require(_int(entry['coefficient']) and entry['coefficient'] == balance[f],
            '系数与 balance 不符')
    cases = entry['cases']
    require(isinstance(cases, list) and len(cases) == 2, '素数分类必须是两类')
    c0, c1 = cases
    require(isinstance(c0, dict) and _int(c0.get('valuation')) and _int(c0.get('divisor')),
            '零指数与除数必须为整数')
    require(c0 == {'case': 'not_divides', 'symbol': f, 'valuation': 0, 'divisor': k},
            '不整除情形记录不符')
    require(isinstance(c1, dict)
            and set(c1) == {'case', 'symbol', 'eliminated', 'remaining',
                            'modulus', 'gcd', 'quotient', 'divisor'},
            '整除情形字段不合法')
    require(c1['case'] == 'divides' and c1['symbol'] == f
            and _int(c1['divisor']) and c1['divisor'] == k, '整除情形头部不符')
    elim = c1['eliminated']
    require(isinstance(elim, list), '消去列表不合法')
    elim_symbols = []
    for e in elim:
        require(isinstance(e, dict) and set(e) == {'symbol', 'edge'}, '消去记录不合法')
        g = e['symbol']
        require(_name(g) and g in balance and balance[g] != 0 and g != f,
                '消去符号不合法')
        require(e['edge'] == sorted((f, g)) and tuple(sorted((f, g))) in edges,
                '消去所引互素边不存在')
        elim_symbols.append(g)
    require(elim_symbols == sorted(elim_symbols) and len(set(elim_symbols)) == len(elim_symbols),
            '消去列表未排序或重复')
    expect = sorted(s for s, c in balance.items()
                    if c != 0 and s != f and s not in elim_symbols)
    rem = c1['remaining']
    require(isinstance(rem, list) and len(rem) == len(expect), '剩余符号与 balance 不符')
    h = 0
    for entry_r, s in zip(rem, expect):
        require(isinstance(entry_r, dict)
                and set(entry_r) == {'symbol', 'coefficient', 'known_multiple', 'depends_on'},
                '剩余记录不合法')
        t = goals[s][0] if s in proven_before else 1
        dep = s if s in proven_before else None
        require(_int(entry_r['coefficient']) and _int(entry_r['known_multiple']),
                '剩余系数与已知倍数必须为整数')
        require(entry_r == {'symbol': s, 'coefficient': balance[s],
                            'known_multiple': t, 'depends_on': dep},
                '剩余系数或已知倍数与规格不符')
        h = gcd(h, abs(balance[s] * t))
    g = gcd(abs(balance[f]), h)
    q = h // g if h else 0
    require(_int(c1['modulus']) and c1['modulus'] == h, '模 H 复算不符')
    require(_int(c1['gcd']) and c1['gcd'] == g, 'gcd 复算不符')
    require(_int(c1['quotient']) and c1['quotient'] == q, '商复算不符')
    if h:
        require(q % k == 0, '由剩余组合不能推出 k 整除 v_f')
    cons = entry['construction']
    require(isinstance(cons, dict)
            and set(cons) == {'root', 'base', 'exponent', 'exponent_rule', 'empty_product'},
            '根构造字段不合法')
    require(_int(cons['exponent']) and _int(cons['empty_product'])
            and isinstance(cons['exponent_rule'], dict)
            and _int(cons['exponent_rule'].get('denominator')), '根指数必须使用整数')
    require(cons == {'root': root, 'base': f, 'exponent': k,
                     'exponent_rule': {'numerator': 'v_p(base)', 'denominator': k},
                     'empty_product': 1},
            '根构造未与目标符号、指数和根名绑定')


def verify(balance, coprime, goals, proof):
    """重放素指数子证明；全部通过返回 True，否则抛 InvalidProof。"""
    try:
        edges = _inputs(balance, coprime, goals)
        require(isinstance(proof, dict)
                and set(proof) == {'version', 'order', 'goals'}, '证明字段不合法')
        require(_int(proof['version']) and proof['version'] == 1, '证明版本不合法')
        order = proof['order']
        require(isinstance(order, list) and all(_name(x) for x in order), '证明次序不合法')
        require(sorted(order) == sorted(goals) and len(set(order)) == len(order),
                '证明次序未覆盖全部目标或有重复')
        require(isinstance(proof['goals'], dict) and set(proof['goals']) == set(goals),
                '证明目标集合与 goals 不符')
        proven_before = set()
        for f in order:
            _check_goal(f, proof['goals'][f], balance, edges, goals, proven_before)
            proven_before.add(f)
        return True
    except InvalidProof:
        raise
    except (ValueError, TypeError, KeyError, IndexError, ArithmeticError) as error:
        raise InvalidProof(f'素指数证明无法核验：{error}') from error
