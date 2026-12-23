"""可变宽度整数区间分类的独立核验（``interval_induction``）。

本模块只重放证书，不生成轨道、不调用搜索端，也不针对题目、变量名、
系数或某个固定的幂次分派。目标形状沿用 ``qrecurrence._parse_goal``：
``ForAll(n, Exists(w1, ... Exists(wm, body)))``（``m>=1``、绑定变量互异），
``body`` 为整系数 ``=``、``>=``、``>`` 原子的合取且无作用域外自由变量；
域仅 ``natural``（下界 ``l=0``）或 ``positive``（下界 ``l=1``）；本规则只接受
空 ``gamma`` 与空 ``params``。

证书恰为::

    {'rule': 'interval_induction', 'index': P 的初差分, 'rows': [F1 初差分, ...]}

其中 ``P`` 与每个 ``Fi`` 都由非空整数初差分列表按 Newton 展开
``f(t)=sum_j c_j*binom(t,j)`` 定义（列表规范同 ``qinvariant``：真整数、
位宽与长度受限、非平凡列表末项非零）。区间族为 ``t>=0`` 时的

    n in [P(t), P(t+1)-1],   w_i = Fi(t).

覆盖。要求 ``P(0)=l`` 且对一切 ``t>=0`` 有 ``ΔP(t)>=1``。于是诸区间首尾
相接、互不重叠且并为整个域 ``n>=l``：每个域内 ``N`` 恰属一个区间。

端点核验。本模块不另造代数核验器，只直接调用
``qinvariant.verify_family`` 两次：一次取 ``index=P`` 的初差分，一次取
``P(t+1)-1`` 的初差分（Pascal 恒等式 ``binom(t+1,j)=binom(t,j)+binom(t,j-1)``
给出差分变换，删去规范尾零），两次的 ``rows`` 都是 ``Fi``。该函数已逐项
检查轨道的整值性、严格递增、域条件、每个原子的形式恒等与不等式；
本模块另严格检查节点字段、列表规范/类型、``P(0)=l``、空前提/参数，
以及每个原子对 ``n`` 至多一次（``n`` 与见证的乘积允许，见证自身的高次项
允许），并复用 ``_parse_goal`` 的绑定互异与自由变量检查以防捕获。

为何端点足够。因对 ``n`` 至多一次，固定 ``t`` 并代入 ``w=Fi(t)`` 后，
每个原子都是 ``n`` 的仿射整系数式 ``A(t)*n+B(t)``。等式在两端点为零时，
仿射式在端点不同为零多项式、端点相同为单点区间；``>=`` 在两端点非负时，
区间内值是端点值的凸组合故非负；``>`` 在两端点为正整数时，区间内整数点
的值仍是正整数（仿射且步长为整数）。这正是两端点核验对严格域与全称
（对一切 ``t``、一切区间内整数 ``n``）成立的理由；若原子含 ``n`` 二次项，
端点合法不推出中间合法，本模块直接拒绝。拒绝只意味着该充分核验未通过，
不解释为不存在证明。
"""
from __future__ import annotations

from .qinvariant import verify_family
from .qrecurrence import _parse_goal

_MAX_DIFF_LEN = 7
_MAX_ENTRY_BITS = 128


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _check_diff_list(value, what):
    """初差分列表规范（同 qinvariant）：列表、真整数、位宽、末项非零。"""
    _req(isinstance(value, list), f'{what}必须是列表')
    _req(1 <= len(value) <= _MAX_DIFF_LEN, f'{what}长度须在 1..{_MAX_DIFF_LEN}')
    for c in value:
        _req(type(c) is int and abs(c).bit_length() <= _MAX_ENTRY_BITS,
             f'{what}必须是 bit_length<={_MAX_ENTRY_BITS} 的真整数')
    _req(len(value) == 1 or value[-1] != 0,
         f'{what}末项为零须删零至规范形（全零只留 [0]）')
    return list(value)


def _right_index(index):
    """``P(t+1)-1`` 的初差分：由 Pascal 恒等式 d_j=c_j+c_{j+1}，再 d_0-=1。"""
    out = []
    for j, c in enumerate(index):
        nxt = index[j + 1] if j + 1 < len(index) else 0
        out.append(c + nxt)
    out[0] -= 1
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _verify_inner(node, gamma, params, goal, domain):
    _req(isinstance(domain, str) and domain in ('natural', 'positive'),
         '区间分类只适用于自然数域或正整数域')
    l = 1 if domain == 'positive' else 0
    _req(isinstance(gamma, (tuple, list)) and len(gamma) == 0,
         '区间分类不接受额外前提（gamma 必须为空）')
    _req(isinstance(params, (tuple, list)) and len(params) == 0,
         '区间分类不接受自由参数（params 必须为空）')
    _req(isinstance(node, dict)
         and set(node) == {'rule', 'index', 'rows'},
         '区间分类节点字段不合法')
    _req(node['rule'] == 'interval_induction', '规则名不符')
    # _parse_goal 已检查：ForAll/Exists 连续链、单字母且互异（防捕获）、
    # 原子合取与算子、整系数、无作用域外自由变量，并复核域。
    n, ws, atoms = _parse_goal(goal, domain)
    for p, _op in atoms:
        for mon in p:
            _req(mon.count(n) <= 1,
                 '区间分类要求每个原子对 n 至多一次（n 的高次项拒绝）')
    index = _check_diff_list(node['index'], 'index')
    _req(index[0] == l, 'P(0) 必须等于域下界 l（漏起点拒绝）')
    rows_raw = node['rows']
    _req(isinstance(rows_raw, list) and len(rows_raw) == len(ws),
         'rows 必须恰含与见证个数相同的列表')
    rows = [_check_diff_list(row, 'rows 见证行') for row in rows_raw]
    # 左端点族 n=P(t)：已检查 ΔP>=1、整值与域、精确原子与不等式。
    _req(verify_family(goal, domain, index, rows) is True,
         '左端点族 n=P(t) 未通过 qinvariant 家族核验')
    # 右端点族 n=P(t+1)-1：同一见证轨道在右端点成立。
    right = _right_index(index)
    _req(verify_family(goal, domain, right, rows) is True,
         '右端点族 n=P(t+1)-1 未通过 qinvariant 家族核验')
    return True


def verify(node, gamma, params, goal, domain):
    """重放 interval_induction 节点；成功返回 True，否则抛 ValueError。"""
    try:
        return _verify_inner(node, gamma, params, goal, domain) is True
    except _Bad as e:
        raise ValueError(str(e)) from None
    except ValueError:
        raise
    except Exception as e:  # 格式/类型错误统一拒绝
        raise ValueError(f'证书无法核验：{e}') from None
