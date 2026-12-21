"""第十阶段专项诊断数据：费马 n=3 中间结论 1-7 的 L1/L2/L3 用例。

只给初始事实与目标事实（无证明路线）。L1 = 该步直接前提；
L2 = 仅互素（及对应分支条件）；L3 = 仅原始方程。
expect='unknown' 表示在该层前提下结论不可由当前规则推出
（对 L3 多数情形并非数学上假，而是缺少本原约化/分支条件）。
"""
from tests.ntdata import (P, congruent, coprime, divides, efactored, eq,
                          gcd_dvd, perfect_power, valuation_eq, valuation_ge)

POS3 = {'x': 'posint', 'y': 'posint', 'z': 'posint'}

A = {'x': 1, 'y': 1}
B = {'xx': 1, 'xy': -1, 'yy': 1}
A2 = {'xx': 1, 'xy': 2, 'yy': 1}

EQ3 = eq({'xxx': 1, 'yyy': 1, 'zzz': -1})
EF = efactored([A, B], {'zzz': 1})
COPXY = coprime({'x': 1}, {'y': 1})
COPAB = coprime(A, B)
GCD3XY = gcd_dvd(A, B, {'xy': 3})
GCD3 = gcd_dvd(A, B, {'': 3})
GCD1 = gcd_dvd(A, B, {'': 1})
DIV3A = divides({'': 3}, A)
DIV3B = divides({'': 3}, B)
CONG3A = congruent(A, 3, 0)
VB1 = valuation_eq(3, B, 1)
VA_GE2 = valuation_ge(3, A2, 2)
V_NEG3XY1 = valuation_eq(3, {'xy': -3}, 1)
VA_MOD = {'kind': 'valuation_mod', 'prime': 3, 'expr': P(A), 'modulus': 3, 'residue': 2}
PPZ3 = perfect_power({'zzz': 1}, 3)
MIN3 = {'kind': 'minimal_solution', 'poly': P({'xxx': 1, 'yyy': 1, 'zzz': -1})}


def alloc(expr, power, const):
    return {'kind': 'alloc_power', 'expr': P(expr), 'power': power,
            'constant': P({'': const})}


def gcd_eq(a, b, v):
    return {'kind': 'gcd_eq', 'a': P(a), 'b': P(b), 'value': P({'': v})}


ALLOC_A9 = alloc(A, 3, 9)
ALLOC_B3 = alloc(B, 3, 3)
PPA3 = perfect_power(A, 3)
PPB3 = perfect_power(B, 3)


def C(item, level, name, givens, target, expect):
    return {'item': item, 'level': level, 'name': name, 'givens': givens,
            'domains': dict(POS3), 'target': target, 'expect': expect}


CASES = [
    # 1. 最小解 -> gcd(x,y)=1
    C(1, 'L1', '1-L1-minimal', [EQ3, MIN3], COPXY, 'proved'),
    C(1, 'L1', '1-L1-ctrl-gcd1', [gcd_dvd({'x': 1}, {'y': 1}, {'': 1})], COPXY, 'proved'),
    C(1, 'L3', '1-L3-eqonly', [EQ3], COPXY, 'unknown'),
    # 2. 互素 -> gcd(A,B) | 3
    C(2, 'L1', '2-L1-direct', [GCD3XY, COPXY], GCD3, 'proved'),
    C(2, 'L2', '2-L2-coprime', [EQ3, COPXY], GCD3, 'proved'),
    C(2, 'L2', '2-L2-minimal', [EQ3, MIN3], GCD3, 'proved'),
    C(2, 'L3', '2-L3-eqonly', [EQ3], GCD3, 'unknown'),
    # 3. 互素 + 3|A -> gcd(A,B)=3
    C(3, 'L1', '3-L1-direct', [GCD3, DIV3A, DIV3B], gcd_eq(A, B, 3), 'proved'),
    C(3, 'L2', '3-L2-divides', [EQ3, COPXY, DIV3A], gcd_eq(A, B, 3), 'proved'),
    C(3, 'L2', '3-L2-congruent', [EQ3, COPXY, CONG3A], gcd_eq(A, B, 3), 'proved'),
    C(3, 'L3', '3-L3-eqonly', [EQ3], gcd_eq(A, B, 3), 'unknown'),
    # 4. 互素 + 3|A -> v3(B)=1
    C(4, 'L1', '4-L1-direct', [VA_GE2, V_NEG3XY1], VB1, 'proved'),
    C(4, 'L2', '4-L2-branch', [EQ3, COPXY, DIV3A], VB1, 'proved'),
    C(4, 'L3', '4-L3-eqonly', [EQ3], VB1, 'unknown'),
    # 5. AB=z^3, v3(B)=1 -> v3(A)=2 mod 3
    C(5, 'L1', '5-L1-direct', [EF, PPZ3, VB1], VA_MOD, 'proved'),
    C(5, 'L2', '5-L2-vb1', [EQ3, VB1], VA_MOD, 'proved'),
    C(5, 'L2', '5-L2-branch', [EQ3, COPXY, DIV3A], VA_MOD, 'proved'),
    C(5, 'L3', '5-L3-eqonly', [EQ3], VA_MOD, 'unknown'),
    # 6. 组合 -> A=9u^3, B=3v^3 (alloc 形式)
    C(6, 'L1', '6-L1-allocA9', [EF, GCD3, PPZ3, VA_MOD], ALLOC_A9, 'proved'),
    C(6, 'L1', '6-L1-allocB3', [EF, GCD3, PPZ3, VA_MOD], ALLOC_B3, 'proved'),
    C(6, 'L2', '6-L2-allocA9', [EQ3, COPXY, DIV3A], ALLOC_A9, 'proved'),
    C(6, 'L2', '6-L2-allocB3', [EQ3, COPXY, DIV3A], ALLOC_B3, 'proved'),
    C(6, 'L3', '6-L3-allocA9', [EQ3], ALLOC_A9, 'unknown'),
    C(6, 'L3', '6-L3-allocB3', [EQ3], ALLOC_B3, 'unknown'),
    # 7. gcd(A,B)=1 分支 -> A,B 皆完全立方
    C(7, 'L1', '7-L1-ppA', [EF, COPAB, PPZ3], PPA3, 'proved'),
    C(7, 'L1', '7-L1-ppB', [EF, COPAB, PPZ3], PPB3, 'proved'),
    C(7, 'L2', '7-L2-gcdeq1-ppA', [EQ3, COPXY, gcd_eq(A, B, 1)], PPA3, 'proved'),
    C(7, 'L2', '7-L2-gcdeq1-ppB', [EQ3, COPXY, gcd_eq(A, B, 1)], PPB3, 'proved'),
    C(7, 'L2', '7-L2-gcddvd1-ppA', [EQ3, COPXY, GCD1], PPA3, 'proved'),
    C(7, 'L3', '7-L3-eqonly', [EQ3], PPA3, 'unknown'),
]
