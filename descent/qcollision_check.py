"""素数初始倍数的两集合碰撞局部引理：独立核验（仅 pair 路径）。

只核验下述局部命题（``weights`` 为正整数列表，``Q(w)=sum weights[i]*w[i]**2``）：

    对每个素数 p，都存在整数向量 w 与整数 k，1<=k<p 且 Q(w)=k*p。

这只是初始倍数存在性，不涉及任何递降步骤，也不接入主搜索。它等价于
对每个素数 p 找到 w 使 ``0<Q(w)<p**2`` 且 ``p|Q(w)``（此时 ``k=Q(w)/p``）。

可信规则仅限本项目已有的初等规则：素数整除性、多项式差分因式、
两集合鸽巢原理与整数严格界。原先考虑的 ``sumset`` 路线（迭代
Cauchy-Davenport 大小界）不在项目白名单中，故不予采用：任何
``family="sumset"`` 证书都会被本核验器直接拒绝。

证书为 JSON 对象，字段恰为 ``rule/family/varying/fixed/distinguished/
threshold/small``，其中 ``family`` 必须为 ``"pair"``、``varying`` 恰含
两个互异坐标、``distinguished`` 必须为 ``null``；``fixed`` 与
``weights`` 等长，变坐标处为 ``null``，其余坐标处为整数常数，固定部分
的 ``Q`` 值记为 ``C0`` 且要求 ``C0>0``。``threshold=P0`` 时 ``small``
恰按递增顺序给出 ``p<=P0`` 的每个素数及直接见证 ``[p, w, k]``。

大于阈值时（``p>P0`` 为奇素数）的证明只用两集合鸽巢：

1. 单射。两变坐标取区间 ``[0,(p-1)/2]``。若 ``x!=y`` 却
   ``x^2=y^2 (mod p)``，由差分因式 ``x^2-y^2=(x-y)(x+y)`` 与素数整除性
   （``p|uv`` 蕴含 ``p|u`` 或 ``p|v``），必有 ``p`` 整除某个绝对值在
   ``1..p-1`` 的因子，矛盾；故平方映射在该区间单射。又
   ``p>P0>=max weights[i]`` 蕴含 ``p`` 不整除两变坐标的权重，与之相乘
   仍单射。于是 ``A={a*x^2 mod p}`` 与 ``B={-C0-b*y^2 mod p}`` 的大小
   均为 ``(p+1)/2``。
2. 鸽巢。``|A|+|B|=p+1>p``，故两集合相交：存在该区间内的 ``x,y`` 使
   ``a*x^2+b*y^2+C0`` 被 ``p`` 整除，其中 ``a,b`` 为两变坐标的权重。
3. 正值与严格上界。``Q(w)>=C0>0``。上界用二次多项式
   ``f(p)=4*p^2-(a+b)*(p-1)^2-4*C0>0`` 蕴含
   ``Q(w)<=(a+b)*((p-1)/2)^2+C0<p^2``。核验器检查 ``f`` 的首项系数
   非负、``f(P0+1)>0`` 以及 ``2*A*(P0+1)+B>=0``；由恒等式
   ``f(p)-f(P0+1)=(p-(P0+1))*(A*(p+P0+1)+B)``，后两条件推出对一切
   ``p>P0`` 均有 ``f(p)>0``。

阈值以下的素数逐个由 ``small`` 直接见证覆盖（含 p=2），核验器独立
枚举这些素数逐项重算。全部条件不满足或证书畸形时返回 ``False``；
只有返回 ``True`` 才表示该局部关系成立。
"""
from __future__ import annotations

from math import isqrt

_MAX_DIM = 6
_MAX_WEIGHT_BITS = 62
_MAX_INT_BITS = 63
_MAX_THRESHOLD = 10000

_FIELDS = {'rule', 'family', 'varying', 'fixed', 'distinguished',
           'threshold', 'small'}


class _Bad(ValueError):
    pass


def _req(cond, msg='invalid'):
    if not cond:
        raise _Bad(msg)


def _is_int(value):
    return type(value) is int  # bool 的 type 不是 int，故被拒绝


def validate_weights(weights):
    """校验并返回 weights 的列表副本；不合法抛 ValueError。"""
    try:
        return _validate_weights(weights)
    except _Bad as exc:
        raise ValueError('weights 不合法') from None
    except Exception:
        raise ValueError('weights 不合法') from None


def _validate_weights(weights):
    _req(isinstance(weights, (list, tuple)), 'weights 必须是列表')
    _req(1 <= len(weights) <= _MAX_DIM, 'weights 维数须在 1..6')
    out = []
    for value in weights:
        _req(_is_int(value), 'weights 必须为真整数（拒绝 bool）')
        _req(1 <= value and value.bit_length() <= _MAX_WEIGHT_BITS,
             'weights 必须为正整数且位宽受限')
        out.append(value)
    return out


def _primes_upto(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    if limit >= 0:
        sieve[0] = 0
    if limit >= 1:
        sieve[1] = 0
    for d in range(2, isqrt(limit) + 1):
        if sieve[d]:
            sieve[d * d::d] = b'\x00' * len(sieve[d * d::d])
    return [p for p in range(2, limit + 1) if sieve[p]]


def _quad_ok(a_coeff, b_coeff, c_coeff, start):
    """核查 f(p)=A p^2+B p+C 对一切整数 p>=start 为正（充分条件）。

    ``A>=0``、``f(start)>0``、``2*A*start+B>=0`` 时，
    ``f(p)-f(start)=(p-start)(A(p+start)+B)>=0``。
    """
    return (a_coeff >= 0
            and a_coeff * start * start + b_coeff * start + c_coeff > 0
            and 2 * a_coeff * start + b_coeff >= 0)


def _verify_inner(weights, cert):
    wts = _validate_weights(weights)
    dim = len(wts)
    _req(isinstance(cert, dict) and set(cert) == _FIELDS, '字段不合法')
    _req(cert['rule'] == 'prime_multiple_collision', 'rule 不符')
    # 仅 pair 路径在白名单内；sumset 等任何其他 family 一律拒绝。
    _req(cert['family'] == 'pair', '仅接受 pair 族证书')

    varying = cert['varying']
    _req(isinstance(varying, list) and len(varying) == 2, 'varying 须恰含 2 个坐标')
    for idx in varying:
        _req(_is_int(idx) and 0 <= idx < dim, 'varying 下标不合法')
    _req(varying[0] != varying[1], 'varying 两下标须互异')

    fixed = cert['fixed']
    _req(isinstance(fixed, list) and len(fixed) == dim, 'fixed 不合法')
    varying_set = set(varying)
    const_part = 0
    for i, value in enumerate(fixed):
        if i in varying_set:
            _req(value is None, '变坐标的 fixed 必须为 null')
        else:
            _req(_is_int(value) and value.bit_length() <= _MAX_INT_BITS,
                 'fixed 常数必须为受限真整数')
            const_part += wts[i] * value * value

    _req(cert['distinguished'] is None, 'pair 族 distinguished 必须为 null')
    _req(const_part > 0, '要求 C0>0（保证 Q(w)>0）')

    threshold = cert['threshold']
    _req(_is_int(threshold) and 2 <= threshold <= _MAX_THRESHOLD,
         'threshold 不合法')
    var_weights = [wts[i] for i in varying]
    _req(max(var_weights) <= threshold,
         'threshold 须 >= 变坐标权重最大值（保证 p 不整除权重）')
    start = threshold + 1  # p>threshold 的整数下界

    # f(p)=4p^2-(a+b)(p-1)^2-4*C0>0 蕴含 Q(w)<p^2。
    weight_sum = sum(var_weights)
    _req(_quad_ok(4 - weight_sum, 2 * weight_sum,
                  -weight_sum - 4 * const_part, start),
         '严格上界条件不满足')

    # 阈值以下的素数必须逐个由直接见证覆盖（含 2）。
    small = cert['small']
    expected_primes = _primes_upto(threshold)
    _req(isinstance(small, list) and len(small) == len(expected_primes),
         'small 须恰覆盖 p<=threshold 的全部素数')
    for entry, prime in zip(small, expected_primes):
        _req(isinstance(entry, list) and len(entry) == 3, 'small 条目不合法')
        p_seen, witness, k = entry
        _req(_is_int(p_seen) and p_seen == prime, 'small 素数顺序/覆盖不合法')
        _req(isinstance(witness, list) and len(witness) == dim,
             'small 见证长度不合法')
        total = 0
        for value, weight in zip(witness, wts):
            _req(_is_int(value) and value.bit_length() <= _MAX_INT_BITS,
                 'small 见证须为受限真整数')
            total += weight * value * value
        _req(_is_int(k) and 1 <= k < prime and total == k * prime,
             'small 见证不满足 Q(w)=k*p 且 1<=k<p')
    return True


def verify(weights, cert):
    """独立重放局部证书；仅当全部条件成立时返回 True，否则 False。"""
    try:
        return _verify_inner(weights, cert) is True
    except Exception:
        return False
