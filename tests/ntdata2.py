"""第九阶段：非互素完全幂分配与组合推理测试（只给初始事实与目标）。"""
from tests.ntdata import (P, congruent, coprime, divides, efactored, eq,
                          gcd_dvd, not_divides, perfect_power, valuation_eq,
                          valuation_ge)

POS = {'x': 'posint', 'y': 'posint', 'z': 'posint', 'w': 'posint',
       'a': 'posint', 'b': 'posint', 'c': 'posint', 'd': 'posint'}


def C(name, givens, third, fourth=None, expect='proved', domains=None):
    # 兼容两种写法: (name, givens, target, ...) 与 (name, givens, domains, target, ...)
    if isinstance(third, dict) and 'kind' in third:
        target, doms = third, domains or POS
    else:
        target, doms = fourth, third
    return {'name': name, 'givens': givens, 'domains': doms,
            'target': target, 'expect': expect}


def alloc(expr, power, const):
    return {'kind': 'alloc_power', 'expr': P(expr), 'power': power,
            'constant': P({'': const})}


def ge(poly):
    return {'kind': 'ge', 'poly': P(poly)}


ALLOC_CASES = [
    C('alloc_unknown_bound2',
      [efactored([{'x': 1}, {'y': 1}], {'zz': 1}), gcd_dvd({'x': 1}, {'y': 1}, {'': 2}),
       perfect_power({'zz': 1}, 2), ge({'x': 1}), ge({'y': 1})],
      alloc({'x': 1}, 2, 1), expect='unknown'),
    C('alloc_square_val',
      [efactored([{'x': 1}, {'y': 1}], {'zz': 1}), gcd_dvd({'x': 1}, {'y': 1}, {'': 2}),
       perfect_power({'zz': 1}, 2), valuation_eq(2, {'x': 1}, 1),
       ge({'x': 1}), ge({'y': 1})],
      alloc({'y': 1}, 2, 2)),
    C('alloc_cube_three',
      [efactored([{'a': 1}, {'b': 1}, {'c': 1}], {'ddd': 1}),
       gcd_dvd({'a': 1}, {'b': 1}, {'': 2}), gcd_dvd({'a': 1}, {'c': 1}, {'': 2}),
       gcd_dvd({'b': 1}, {'c': 1}, {'': 2}), perfect_power({'ddd': 1}, 3),
       valuation_eq(2, {'a': 1}, 1), valuation_eq(2, {'b': 1}, 1)],
      alloc({'c': 1}, 3, 2)),
    C('alloc_cube_bound9',
      [efactored([{'x': 1}, {'y': 1}], {'zzz': 1}), gcd_dvd({'x': 1}, {'y': 1}, {'': 9}),
       perfect_power({'zzz': 1}, 3), valuation_eq(3, {'x': 1}, 2)],
      alloc({'y': 1}, 3, 3)),
    C('alloc_flt3_factors',
      [efactored([{'x': 1, 'y': 1}, {'xx': 1, 'xy': -1, 'yy': 1}], {'zzz': 1}),
       gcd_dvd({'x': 1, 'y': 1}, {'xx': 1, 'xy': -1, 'yy': 1}, {'': 3}),
       perfect_power({'zzz': 1}, 3), valuation_eq(3, {'x': 1, 'y': 1}, 2)],
      alloc({'xx': 1, 'xy': -1, 'yy': 1}, 3, 3)),
    C('alloc_square_prime5',
      [efactored([{'x': 1}, {'y': 1}, {'z': 1}], {'ww': 1}),
       gcd_dvd({'x': 1}, {'y': 1}, {'': 5}), gcd_dvd({'x': 1}, {'z': 1}, {'': 5}),
       gcd_dvd({'y': 1}, {'z': 1}, {'': 5}), perfect_power({'ww': 1}, 2),
       valuation_eq(5, {'x': 1}, 1), valuation_eq(5, {'y': 1}, 1), ge({'z': 1})],
      alloc({'z': 1}, 2, 1)),
    C('alloc_extract_combo',
      [efactored([{'x': 1}, {'y': 1}], {'zz': 1}), gcd_dvd({'x': 1}, {'y': 1}, {'': 2}),
       perfect_power({'zz': 1}, 2), valuation_eq(2, {'x': 1}, 1),
       ge({'x': 1}), ge({'y': 1})],
      eq({'y': 1, 'tt': -2})),
    C('alloc_exponent4',
      [efactored([{'x': 1}, {'y': 1}], {'zzzz': 1}), gcd_dvd({'x': 1}, {'y': 1}, {'': 3}),
       perfect_power({'zzzz': 1}, 4), valuation_eq(3, {'x': 1}, 1), ge({'y': 1})],
      alloc({'y': 1}, 4, 27)),
    C('alloc_unknown_multiple',
      [efactored([{'x': 1}, {'y': 1}], {'zzzz': 1}), gcd_dvd({'x': 1}, {'y': 1}, {'': 2}),
       perfect_power({'zzzz': 1}, 4), ge({'x': 1}), ge({'y': 1})],
      alloc({'x': 1}, 4, 1), expect='unknown'),
    C('alloc_three_square',
      [efactored([{'x': 1}, {'y': 1}, {'z': 1}], {'ww': 1}),
       gcd_dvd({'x': 1}, {'y': 1}, {'': 2}), gcd_dvd({'x': 1}, {'z': 1}, {'': 2}),
       gcd_dvd({'y': 1}, {'z': 1}, {'': 2}), perfect_power({'ww': 1}, 2),
       valuation_eq(2, {'x': 1}, 1), valuation_eq(2, {'y': 1}, 1), ge({'z': 1})],
      alloc({'z': 1}, 2, 1)),
    C('alloc_square_prime3_unique',
      [efactored([{'x': 1}, {'y': 1}], {'zz': 1}), gcd_dvd({'x': 1}, {'y': 1}, {'': 3}),
       perfect_power({'zz': 1}, 2), valuation_eq(3, {'x': 1}, 1),
       ge({'x': 1}), ge({'y': 1})],
      alloc({'y': 1}, 2, 3)),
    C('alloc_unknown_ge_missing',
      [efactored([{'x': 1}, {'y': 1}], {'zz': 1}), gcd_dvd({'x': 1}, {'y': 1}, {'': 2}),
       perfect_power({'zz': 1}, 2), valuation_eq(2, {'x': 1}, 1)],
      alloc({'y': 1}, 2, 2), expect='unknown',
      domains={'x': 'int', 'y': 'int', 'z': 'int'}),
    C('alloc_unknown_valge_only',
      [efactored([{'x': 1}, {'y': 1}], {'zzz': 1}), gcd_dvd({'x': 1}, {'y': 1}, {'': 9}),
       perfect_power({'zzz': 1}, 3), valuation_ge(3, {'x': 1}, 2)],
      alloc({'y': 1}, 3, 3), expect='unknown'),
    C('combo_congruent_weaken_divides',
      [congruent({'x': 1}, 6, 0)], {'x': 'int'}, divides({'': 2}, {'x': 1})),
    C('combo_valge_of_dvd2',
      [divides({'': 6}, {'x': 1})], {'x': 'int'}, valuation_ge(2, {'x': 1}, 1)),
    C('combo_valge_of_dvd3',
      [divides({'': 6}, {'x': 1})], {'x': 'int'}, valuation_ge(3, {'x': 1}, 1)),
    C('gcd_reduce_prime_case',
      [gcd_dvd({'x': 1}, {'y': 1}, {'': 6}), not_divides(2, {'x': 1})],
      {'x': 'int', 'y': 'int'}, gcd_dvd({'x': 1}, {'y': 1}, {'': 3})),
    C('dvd_of_pow_case',
      [divides({'xx': 1}, {'yy': 1})], {'x': 'int', 'y': 'int'},
      divides({'x': 1}, {'y': 1})),
    C('quotient_chain_case',
      [divides({'x': 1}, {'y': 1})], {'x': 'int', 'y': 'int'},
      eq({'y': 1, 'xt': -1})),
    C('contradiction_coprime_case',
      [coprime({'x': 1}, {'y': 1}), divides({'': 2}, {'x': 1}),
       divides({'': 2}, {'y': 1})], {'x': 'int', 'y': 'int'},
      {'kind': 'false'}),
    C('contradiction_congruent_case',
      [congruent({'x': 1}, 3, 1), congruent({'x': 1}, 3, 2)],
      {'x': 'int'}, {'kind': 'false'}),
    C('combo_substitute_divides',
      [congruent({'x': 1}, 4, 2)], {'x': 'int'}, divides({'': 2}, {'x': 1})),
    C('alloc_cube_bound3_val',
      [efactored([{'x': 1}, {'y': 1}], {'zzz': 1}), gcd_dvd({'x': 1}, {'y': 1}, {'': 3}),
       perfect_power({'zzz': 1}, 3), valuation_eq(3, {'x': 1}, 1)],
      alloc({'y': 1}, 3, 9)),
]
