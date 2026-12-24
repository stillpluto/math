"""有限计数碰撞搜索（实验性提议端，不拥有证明权限）。

从原题碰撞差式 ``D(a,b)`` 中通用地分离同一一元映射：要求
``D = F(b)-F(a)``，其中 ``F(t)=sum_j c_j t^j``、``c_j`` 为外部参数
的整系数多项式。展开后 D 的单项式只能是纯 b 幂项与纯 a 幂项
（参数部分相同、系数互为相反数），据此逐次恢复每个 ``c_j``；
含 a、b 混合项、常数项或配对系数不符时无此分离。映射完全由题面
差式决定（不预设目标常数或固定映射池，如 3t、n*t 均可分离），
分离出的节点交 ``qfinite_check.verify`` 独立重放；失败返回 None
并在 stats 记原因（不构成否定结论）。与主搜索共用同一总截止。
"""
from __future__ import annotations

import time
from fractions import Fraction

from .qfinite_check import _has_size, _rename, shape, verify
from .qformula import poly_to_json
from .statement import add


def _separate(dividend, a, b):
    """从 D(a,b) 分离 F（以 a 为变量、系数含参数）：D=F(b)-F(a) 时返回
    F 的多项式 dict，否则 None。"""
    pure_b = {}
    pure_a = {}
    for mono_key, coeff in dividend.items():
        ca = mono_key.count(a)
        cb = mono_key.count(b)
        if ca and cb:
            return None  # 混合项不能由纯差式分离
        if ca == 0 and cb == 0:
            return None  # 常数项
        rest = ''.join(sorted(ch for ch in mono_key if ch != a and ch != b))
        if cb:
            pure_b[(cb, rest)] = pure_b.get((cb, rest), Fraction(0)) + coeff
        else:
            pure_a[(ca, rest)] = pure_a.get((ca, rest), Fraction(0)) + coeff
    if set(pure_b) != set(pure_a):
        return None
    mapping = {}
    for (power, rest), coeff in pure_b.items():
        if pure_a[(power, rest)] != -coeff:
            return None
        key = ''.join(sorted(rest + a * power))
        mapping[key] = mapping.get(key, Fraction(0)) + coeff
    mapping = {k: v for k, v in mapping.items() if v}
    if not mapping:
        return None
    if add(_rename(mapping, a, b), mapping, -1) != dividend:
        return None
    return mapping


def search(gamma, params, goal, domain, deadline=None, stats=None):
    """尝试提议经核验的 finite_collision 节点；成功返回节点，否则 None。

    ``deadline`` 为绝对单调时钟（与调用方总限额共用）；``stats`` 字典
    （如提供）写入 attempted/reason/candidates_tried/family。
    """
    st = stats if isinstance(stats, dict) else {}
    st.update(attempted=False, reason='not_started', candidates_tried=0,
              family=None)
    if domain != 'natural':
        st['reason'] = 'inapplicable:domain'
        return None
    if deadline is not None and time.monotonic() >= deadline:
        st['reason'] = 'deadline'
        return None
    try:
        sh = shape(gamma, params, goal)
    except Exception as e:  # 形状不符：只记原因，不作否定结论
        st['reason'] = 'shape:%s' % e
        return None
    st['attempted'] = True
    a, b = sh['a'], sh['b']
    size_ok, pos_ok = _has_size(sh['gamma_all'], sh['high'], sh['modulus'])
    if not size_ok:
        st['reason'] = 'size_obligation_missing:K<=U'
        return None
    if not pos_ok:
        st['reason'] = 'size_obligation_missing:K>0'
        return None
    if deadline is not None and time.monotonic() >= deadline:
        st['reason'] = 'deadline'
        return None
    st['candidates_tried'] += 1
    mapping = _separate(sh['dividend'], a, b)
    if mapping is None:
        st['reason'] = 'no_unary_separation'
        return None
    degree = max(key.count(a) for key in mapping)
    node = {'rule': 'finite_collision',
            'mapping': poly_to_json(mapping),
            'high': poly_to_json(sh['high']),
            'modulus': poly_to_json(sh['modulus']),
            'dividend': poly_to_json(sh['dividend']),
            'vars': [a, b],
            'universals': list(sh['universals']),
            'imp_count': sh['imp_count'],
            'body_leaves': len(sh['leaves']),
            'body_shape': sh['body_shape']}
    try:
        if verify(node, gamma, params, goal, domain) is True:
            st['reason'] = 'found'
            st['family'] = 'degree%d' % degree
            return node
    except Exception:
        pass
    st['reason'] = 'internal_verify_failed'
    return None
