"""第十一阶段：20 道分类讨论规划题（只给原始命题：givens + target）。

在规划器策略冻结后运行，结果如实记录在 expect 中
（proved = 规划器全闭合且经 verify_tree 复核；partial = 部分树未全闭合）。
"""
from tests.ntdata import (P, congruent, coprime, divides, efactored, eq,
                          gcd_dvd, perfect_power, valuation_eq, valuation_ge)

POS3 = {'x': 'posint', 'y': 'posint', 'z': 'posint'}
A = {'x': 1, 'y': 1}
B = {'xx': 1, 'xy': -1, 'yy': 1}


def C(name, givens, domains, target, expect):
    return {'name': name, 'givens': givens, 'domains': domains,
            'target': target, 'expect': expect}


CASES4 = [
    C('cls_no_sol_sq3', [eq({'xx': 1, 'yy': 1, 'zz': -3})], POS3,
      {'kind': 'false'}, 'proved'),
    C('cls_no_sol_sq7', [eq({'xx': 1, 'yy': 1, 'zz': -7})], POS3,
      {'kind': 'false'}, 'proved'),
    C('cls_no_sol_sq11', [eq({'xx': 1, 'yy': 1, 'zz': -11})], POS3,
      {'kind': 'false'}, 'proved'),
    C('cls_no_sol_sq19', [eq({'xx': 1, 'yy': 1, 'zz': -19})], POS3,
      {'kind': 'false'}, 'proved'),
    C('cls_no_sol_mixed4', [eq({'xx': 1, 'yy': 2, 'zz': -4})], POS3,
      {'kind': 'false'}, 'partial'),
    C('cls_pyth_xy_even', [eq({'xx': 1, 'yy': 1, 'zz': -1})], POS3,
      divides({'': 2}, {'xy': 1}), 'proved'),
    C('cls_cube_exists3', [eq({'xxx': 1, 'yyy': 1, 'zzz': -1})], POS3,
      {'kind': 'exists_divides', 'prime': 3,
       'exprs': [P({'x': 1}), P({'y': 1}), P({'z': 1})]}, 'proved'),
    C('cls_gcd_bound_cube', [eq({'xxx': 1, 'yyy': 1, 'zzz': -1})], POS3,
      gcd_dvd(A, B, {'xy': 3}), 'proved'),
    C('cls_sq_congruent_diff',
      [eq({'xx': 1, 'yy': 1, 'zz': -1}), congruent({'x': 1}, 2, 0)],
      {'x': 'int', 'y': 'int', 'z': 'int'},
      congruent({'y': 1, 'z': -1}, 2, 0), 'proved'),
    C('cls_valmod_factor',
      [efactored([A, B], {'zzz': 1}), perfect_power({'zzz': 1}, 3),
       valuation_eq(3, B, 1),
       {'kind': 'nonzero', 'poly': P(A)}, {'kind': 'nonzero', 'poly': P(B)}],
      POS3,
      {'kind': 'valuation_mod', 'prime': 3, 'expr': P(A), 'modulus': 3, 'residue': 2},
      'proved'),
    C('cls_gcd_eq_partial',
      [eq({'xxx': 1, 'yyy': 1, 'zzz': -1}), coprime({'x': 1}, {'y': 1})],
      POS3,
      {'kind': 'gcd_eq', 'a': P(A), 'b': P(B), 'value': P({'': 3})}, 'partial'),
    C('cls_flt3_partial', [eq({'xxx': 1, 'yyy': 1, 'zzz': -1})], POS3,
      {'kind': 'false'}, 'partial'),
    C('cls_sign_square', [eq({'y': 1, 'xx': -1})],
      {'x': 'int', 'y': 'int'}, {'kind': 'ge', 'poly': P({'y': 1})}, 'proved'),
    C('cls_parity_square', [eq({'y': 1, 'xx': -1})],
      {'x': 'int', 'y': 'int'},
      {'kind': 'not_congruent', 'expr': P({'y': 1}), 'modulus': 4, 'residue': 2},
      'proved'),
    C('cls_gcd1_pp',
      [eq({'xxx': 1, 'yyy': 1, 'zzz': -1}), coprime({'x': 1}, {'y': 1}),
       gcd_dvd(A, B, {'': 1})],
      POS3, perfect_power(A, 3), 'proved'),
    C('cls_dvd_of_square', [eq({'xx': 1, 'yy': -2})],
      {'x': 'int', 'y': 'int'}, divides({'': 2}, {'x': 1}), 'proved'),
    C('cls_no_sol_coeff4', [eq({'xx': 1, 'yy': 4, 'zz': -3})], POS3,
      {'kind': 'false'}, 'proved'),
    # 原设计 exactly_one_divides(3,[x,y]) 为假（1,8,0 mod 9 分支），
    # 改为 not_both 命题；互素是命题假设（最小作用域只能用于 false 目标）。
    C('cls_not_both_cube',
      [eq({'xxx': 1, 'yyy': 1, 'zzz': -1}), coprime({'x': 1}, {'y': 1})], POS3,
      {'kind': 'not_both_divides', 'prime': 3,
       'exprs': [P({'x': 1}), P({'y': 1})]}, 'proved'),
    C('cls_val_ge_sum',
      [valuation_eq(3, {'a': 1}, 1), valuation_eq(3, {'b': 1}, 1)],
      {'a': 'int', 'b': 'int'}, valuation_ge(3, {'a': 1, 'b': 1}, 1), 'proved'),
    C('cls_no_sol_sq6', [eq({'xx': 1, 'yy': 1, 'zz': -6})], POS3,
      {'kind': 'false'}, 'proved'),
]
