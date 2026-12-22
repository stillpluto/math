"""第八阶段初等数论测试：只给初始事实与目标事实（无证明路径）。"""
from fractions import Fraction


def P(d):
    return {k: str(Fraction(v)) for k, v in d.items()}


def eq(poly):
    return {'kind': 'eq', 'poly': P(poly)}


def efactored(factors, expr):
    return {'kind': 'eq_factored', 'factors': [P(f) for f in factors], 'expr': P(expr)}


def divides(divisor, expr):
    return {'kind': 'divides', 'divisor': P(divisor), 'expr': P(expr)}


def not_divides(prime, expr):
    return {'kind': 'not_divides', 'divisor': P({'': prime}), 'expr': P(expr)}


def congruent(expr, modulus, residue):
    return {'kind': 'congruent', 'expr': P(expr), 'modulus': modulus, 'residue': residue}


def coprime(a, b):
    return {'kind': 'coprime', 'a': P(a), 'b': P(b)}


def gcd_dvd(a, b, bound):
    return {'kind': 'gcd_dvd', 'a': P(a), 'b': P(b), 'bound': P(bound)}


def perfect_power(expr, power):
    return {'kind': 'perfect_power', 'expr': P(expr), 'power': power}


def valuation_eq(prime, expr, bound):
    return {'kind': 'valuation_eq', 'prime': prime, 'expr': P(expr), 'bound': bound}


def valuation_ge(prime, expr, bound):
    return {'kind': 'valuation_ge', 'prime': prime, 'expr': P(expr), 'bound': bound}


def exists_divides(prime, exprs):
    return {'kind': 'exists_divides', 'prime': prime, 'exprs': [P(e) for e in exprs]}


def not_both_divides(prime, exprs):
    return {'kind': 'not_both_divides', 'prime': prime, 'exprs': [P(e) for e in exprs]}


def C(name, givens, domains, target, expect='proved'):
    return {'name': name, 'givens': givens, 'domains': domains,
            'target': target, 'expect': expect}


INT3 = {'x': 'int', 'y': 'int', 'z': 'int'}
POS3 = {'x': 'posint', 'y': 'posint', 'z': 'posint'}

CASES = [
    C('fact_cube_sum', [eq({'xxx': 1, 'yyy': 1, 'zzz': -1})], POS3,
      efactored([{'x': 1, 'y': 1}, {'xx': 1, 'xy': -1, 'yy': 1}], {'zzz': 1})),
    C('fact_quartic', [eq({'xxxx': 1, '': -1})], {'x': 'int'},
      efactored([{'x': 1, '': -1}, {'x': 1, '': 1}, {'xx': 1, '': 1}], {'xxxx': 1, '': -1})),
    C('fact_quad_roots', [eq({'xx': 1, 'x': -5, '': 6})], {'x': 'int'},
      efactored([{'x': 1, '': -2}, {'x': 1, '': -3}], {'xx': 1, 'x': -5, '': 6})),
    C('gcd_bound_cube', [eq({'xxx': 1, 'yyy': 1, 'zzz': -1})], POS3,
      gcd_dvd({'x': 1, 'y': 1}, {'xx': 1, 'xy': -1, 'yy': 1}, {'xy': 3})),
    C('gcd_bound_const3', [eq({'xxx': 1, 'yyy': 1, 'zzz': -1}),
                           coprime({'x': 1}, {'y': 1})], POS3,
      gcd_dvd({'x': 1, 'y': 1}, {'xx': 1, 'xy': -1, 'yy': 1}, {'': 3})),
    C('gcd_bound_linears', [eq({'xx': 1, '': -1})], {'x': 'int'},
      gcd_dvd({'x': 1, '': -1}, {'x': 1, '': 1}, {'': 2})),
    C('coprime_via_bound', [gcd_dvd({'a': 1}, {'b': 1}, {'': 2}),
                            not_divides(2, {'a': 1})],
      {'a': 'int', 'b': 'int'}, coprime({'a': 1}, {'b': 1})),
    C('mod_exists_even', [eq({'xx': 1, 'yy': 1, 'zz': -1})], INT3,
      exists_divides(2, [{'x': 1}, {'y': 1}, {'z': 1}])),
    C('mod_cube_exists3', [eq({'xxx': 1, 'yyy': 1, 'zzz': -1})], POS3,
      exists_divides(3, [{'x': 1}, {'y': 1}, {'z': 1}])),
    C('congruent_linear', [eq({'y': 1, 'x': -2, '': -1})], {'x': 'int', 'y': 'int'},
      congruent({'y': 1}, 2, 1)),
    C('divides_of_square_eq', [eq({'xx': 1, 'yy': -2})], POS3,
      divides({'': 2}, {'x': 1})),
    C('not_divides_expr', [], {'x': 'int'},
      not_divides(2, {'xx': 1, 'x': 1, '': 1})),
    C('valuation_product', [valuation_eq(3, {'x': 1}, 2), valuation_eq(3, {'y': 1}, 1)],
      {'x': 'int', 'y': 'int'}, valuation_eq(3, {'xy': 1}, 3)),
    C('valuation_pow', [valuation_eq(3, {'x': 1}, 2)], {'x': 'int'},
      valuation_eq(3, {'xxx': 1}, 6)),
    C('valuation_sum_min', [valuation_eq(3, {'x': 1}, 1), valuation_eq(3, {'y': 1}, 3),
                            eq({'z': 1, 'x': -1, 'y': -1})], INT3,
      valuation_eq(3, {'z': 1}, 1)),
    C('valuation_ge_sum', [valuation_eq(3, {'x': 1}, 2), valuation_eq(3, {'y': 1}, 2),
                           eq({'z': 1, 'x': -1, 'y': -1})], INT3,
      valuation_ge(3, {'z': 1}, 2)),
    C('valuation_weaken', [valuation_eq(2, {'x': 1}, 3)], {'x': 'int'},
      valuation_ge(2, {'x': 1}, 2)),
    C('nonzero_valuation', [valuation_eq(5, {'x': 1}, 2)], {'x': 'int'},
      {'kind': 'nonzero', 'poly': P({'x': 1})}),
    # 第十一阶段审计失效的历史期望：int 域下 xy=z^2、gcd(x,y)=1
    # 不推出 x 为完全平方（x=y=-1, z=1 满足前提但 x=-1 非平方），
    # 偶次幂提取须因子非负前提，故期望改为 unknown。
    C('perfect_power_extract_square',
      [efactored([{'x': 1}, {'y': 1}], {'zz': 1}), coprime({'x': 1}, {'y': 1}),
       perfect_power({'zz': 1}, 2)],
      {'x': 'int', 'y': 'int', 'z': 'int'}, perfect_power({'x': 1}, 2), 'unknown'),
    C('perfect_power_extract_cube_factors',
      [efactored([{'x': 1, 'y': 1}, {'xx': 1, 'xy': -1, 'yy': 1}], {'zzz': 1}),
       coprime({'x': 1, 'y': 1}, {'xx': 1, 'xy': -1, 'yy': 1}),
       perfect_power({'zzz': 1}, 3)], POS3,
      perfect_power({'x': 1, 'y': 1}, 3)),
    C('gcd_eq_prime',
      [gcd_dvd({'x': 1, '': -1}, {'x': 1, '': 1}, {'': 2}),
       divides({'': 2}, {'x': 1, '': -1}), divides({'': 2}, {'x': 1, '': 1})],
      {'x': 'int'},
      {'kind': 'gcd_eq', 'a': P({'x': 1, '': -1}), 'b': P({'x': 1, '': 1}),
       'value': P({'': 2})}),
    C('exactly_one_divides',
      [exists_divides(3, [{'x': 1}, {'y': 1}]), not_both_divides(3, [{'x': 1}, {'y': 1}])],
      {'x': 'int', 'y': 'int'},
      {'kind': 'exactly_one_divides', 'prime': 3, 'exprs': [P({'x': 1}), P({'y': 1})]}),
    C('substitute_mod', [congruent({'x': 1}, 3, 1)], {'x': 'int'},
      eq({'x': 1, 't': -3, '': -1})),
    C('divides_trans_chain', [divides({'': 2}, {'x': 1}), divides({'x': 1}, {'y': 1})],
      {'x': 'int', 'y': 'int'}, divides({'': 2}, {'y': 1})),
    C('divides_add', [divides({'': 3}, {'x': 1}), divides({'': 3}, {'y': 1})],
      {'x': 'int', 'y': 'int'}, divides({'': 3}, {'x': 1, 'y': 1})),
    C('congruent_add', [congruent({'x': 1}, 5, 1), congruent({'y': 1}, 5, 2)],
      {'x': 'int', 'y': 'int'}, congruent({'x': 1, 'y': 1}, 5, 3)),
    C('not_congruent_square', [eq({'y': 1, 'xx': -1})], {'x': 'int', 'y': 'int'},
      {'kind': 'not_congruent', 'expr': P({'y': 1}), 'modulus': 4, 'residue': 2}),
    C('extract_root_eq', [perfect_power({'xx': 1}, 2)], {'x': 'int'},
      eq({'xx': 1, 'tt': -1})),
    C('unknown_perfect_power', [eq({'xxx': 1, 'yyy': 1, 'zzz': -1})], POS3,
      perfect_power({'x': 1, 'y': 1}, 3), expect='unknown'),
    C('unknown_congruent', [eq({'xx': 1, 'yy': 1, 'zz': -1})], INT3,
      congruent({'x': 1}, 4, 0), expect='unknown'),
    C('unknown_valuation', [valuation_eq(3, {'x': 1}, 1)], {'x': 'int', 'y': 'int'},
      valuation_eq(3, {'x': 1, 'y': 1}, 1), expect='unknown'),
    C('unknown_divides', [eq({'xx': 1, 'yy': 1, 'zz': -1})], INT3,
      divides({'': 2}, {'z': 1}), expect='unknown'),
]
