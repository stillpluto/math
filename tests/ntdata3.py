"""第十阶段补充：20 道多步组合盲测（只给初始事实与目标事实）。

与费马 n=3 诊断题无关的变元/素数/形状；expect 为系统在相应引擎下
应达到的状态，UNKNOWN 单独统计（intent_unknown 表示故意不可证）。
"""
from tests.ntdata import (P, congruent, coprime, divides, efactored, eq,
                          gcd_dvd, not_divides, perfect_power, valuation_eq,
                          valuation_ge)


def alloc(expr, power, const):
    return {'kind': 'alloc_power', 'expr': P(expr), 'power': power,
            'constant': P({'': const})}


def nonzero(poly):
    return {'kind': 'nonzero', 'poly': P(poly)}


def C(name, givens, domains, target, expect='proved', engines=('factC', 'bidirC')):
    return {'name': name, 'givens': givens, 'domains': domains, 'target': target,
            'expect': expect, 'engines': engines}


INT2 = {'a': 'int', 'b': 'int'}
POS2 = {'a': 'posint', 'b': 'posint'}

BLIND_CASES = [
    # 1. gcd 界两次约素: 30 --(5)--> 6 --(2)--> 3
    C('blind_gcd_reduce_chain',
      [gcd_dvd({'a': 1}, {'b': 1}, {'': 30}), not_divides(5, {'a': 1}),
       not_divides(2, {'a': 1})],
      INT2, gcd_dvd({'a': 1}, {'b': 1}, {'': 3})),
    # 2. 常数赋值 x 两变量零赋值取负: v7(-7ab)=1
    C('blind_val_neg_product',
      [not_divides(7, {'a': 1}), not_divides(7, {'b': 1}),
       nonzero({'a': 1}), nonzero({'b': 1})],
      POS2, valuation_eq(7, {'ab': -7}, 1)),
    # 3. 同余乘法: a=2,b=3 (mod 5) -> ab=1 (mod 5)
    C('blind_congruent_mul',
      [congruent({'a': 1}, 5, 2), congruent({'b': 1}, 5, 3)],
      INT2, congruent({'ab': 1}, 5, 1)),
    # 4. 同余模 9 残数推出不整除与零赋值
    C('blind_notdiv_zero_val',
      [congruent({'u': 1}, 9, 4)],
      {'u': 'posint'}, valuation_eq(3, {'u': 1}, 0)),
    # 5. 纯幂本身是完全幂: 8x^3 = (2x)^3
    C('blind_pp_of_pow',
      [],
      {'x': 'int'}, perfect_power({'xxx': 8}, 3)),
    # 6. 素数 5 平方分配
    C('blind_alloc_prime5',
      [efactored([{'p': 1}, {'q': 1}], {'rr': 1}), gcd_dvd({'p': 1}, {'q': 1}, {'': 5}),
       perfect_power({'rr': 1}, 2), valuation_eq(5, {'p': 1}, 1),
       {'kind': 'ge', 'poly': P({'p': 1})}, {'kind': 'ge', 'poly': P({'q': 1})}],
      {'p': 'posint', 'q': 'posint', 'r': 'posint'}, alloc({'q': 1}, 2, 5)),
    # 7. 分解幂赋值剩余类（素数 5）
    C('blind_factored_valmod5',
      [efactored([{'a': 1}, {'b': 1}], {'ccc': 1}), perfect_power({'ccc': 1}, 3),
       valuation_eq(5, {'b': 1}, 1), nonzero({'a': 1}), nonzero({'b': 1})],
      {'a': 'posint', 'b': 'posint', 'c': 'posint'},
      {'kind': 'valuation_mod', 'prime': 5, 'expr': P({'a': 1}), 'modulus': 3, 'residue': 2}),
    # 8. 最小解四次型 -> gcd(a,b)=1
    C('blind_minimal_quartic',
      [eq({'aaaa': 1, 'bbbb': 1, 'cccc': -1}),
       {'kind': 'minimal_solution', 'poly': P({'aaaa': 1, 'bbbb': 1, 'cccc': -1})}],
      {'a': 'posint', 'b': 'posint', 'c': 'posint'}, coprime({'a': 1}, {'b': 1})),
    # 9. 赋值下界幂与乘积: v3(a)>=1, v3(b)>=2 -> v3(a^3 b)>=5（前向）
    C('blind_ge_pow_product',
      [valuation_ge(3, {'a': 1}, 1), valuation_ge(3, {'b': 1}, 2)],
      POS2, valuation_ge(3, {'aaab': 1}, 5), engines=('factC',)),
    # 10. 整除差: 4|a, 4|b -> 4|(a-b)
    C('blind_divides_sub',
      [divides({'': 4}, {'a': 1}), divides({'': 4}, {'b': 1})],
      INT2, divides({'': 4}, {'a': 1, 'b': -1})),
    # 11. 同余差: a-b = 3 (mod 7)
    C('blind_congruent_sub',
      [congruent({'a': 1}, 7, 5), congruent({'b': 1}, 7, 2)],
      INT2, congruent({'a': 1, 'b': -1}, 7, 3)),
    # 12. 赋值下界+次幂不整除 -> 等值 (素数 11)
    C('blind_val_eq_of_ge_notdvd',
      [valuation_ge(11, {'u': 1}, 2), not_divides(1331, {'u': 1})],
      {'u': 'int'}, valuation_eq(11, {'u': 1}, 2)),
    # 13. gcd 等值 1 -> 互素 -> 因子完全幂提取
    C('blind_gcd1_extract',
      [efactored([{'a': 1}, {'b': 1}], {'cc': 1}),
       {'kind': 'gcd_eq', 'a': P({'a': 1}), 'b': P({'b': 1}), 'value': P({'': 1})},
       perfect_power({'cc': 1}, 2)],
      {'a': 'posint', 'b': 'posint', 'c': 'posint'}, perfect_power({'a': 1}, 2)),
    # 14. 赋值剩余类唯一决定分配常数 (bound 3, 立方)
    C('blind_alloc_via_other_valmod',
      [efactored([{'p': 1}, {'q': 1}], {'rrr': 1}), gcd_dvd({'p': 1}, {'q': 1}, {'': 3}),
       perfect_power({'rrr': 1}, 3),
       {'kind': 'valuation_mod', 'prime': 3, 'expr': P({'q': 1}), 'modulus': 3, 'residue': 1}],
      {'p': 'posint', 'q': 'posint', 'r': 'posint'}, alloc({'p': 1}, 3, 9)),
    # 15. 幂整除取底数整除: x^4 | y^4 -> x^2 | y^2
    C('blind_dvd_of_pow',
      [divides({'xxxx': 1}, {'yyyy': 1})],
      {'x': 'int', 'y': 'int'}, divides({'xx': 1}, {'yy': 1})),
    # 16. 商代换: a|b -> b = a*t
    C('blind_quotient_subst',
      [divides({'a': 1}, {'b': 1})],
      INT2, eq({'b': 1, 'at': -1})),
    # 17. 过滤模枚举: a 为偶且 a^2+b^2=c^2 -> b=c (mod 2)（无过滤时不唯一）
    C('blind_filter_congruent',
      [eq({'aa': 1, 'bb': 1, 'cc': -1}), congruent({'a': 1}, 2, 0)],
      {'a': 'int', 'b': 'int', 'c': 'int'},
      congruent({'b': 1, 'c': -1}, 2, 0)),
    # 18. 赋值剩余类乘积: v3(a)=v3(b)=1 (mod 3) -> v3(ab)=2 (mod 3)（前向）
    C('blind_valmod_product',
      [{'kind': 'valuation_mod', 'prime': 3, 'expr': P({'a': 1}), 'modulus': 3, 'residue': 1},
       {'kind': 'valuation_mod', 'prime': 3, 'expr': P({'b': 1}), 'modulus': 3, 'residue': 1},
       nonzero({'a': 1}), nonzero({'b': 1})],
      POS2,
      {'kind': 'valuation_mod', 'prime': 3, 'expr': P({'ab': 1}), 'modulus': 3, 'residue': 2}),
    # 19. gcd 等值由界与双整除确定
    C('blind_gcd_eq_via_divides',
      [gcd_dvd({'s': 1}, {'t': 1}, {'': 2}), divides({'': 2}, {'s': 1}),
       divides({'': 2}, {'t': 1})],
      {'s': 'posint', 't': 'posint'},
      {'kind': 'gcd_eq', 'a': P({'s': 1}), 'b': P({'t': 1}), 'value': P({'': 2})}),
    # 20. 完全幂由纯幂恒等式生成后提取因子
    C('blind_pp_extract_via_of_pow',
      [efactored([{'a': 1, 'b': 1}, {'aa': 1, 'ab': -1, 'bb': 1}], {'zzz': 1}),
       coprime({'a': 1, 'b': 1}, {'aa': 1, 'ab': -1, 'bb': 1})],
      {'a': 'posint', 'b': 'posint', 'z': 'posint'},
      perfect_power({'a': 1, 'b': 1}, 3)),
]
