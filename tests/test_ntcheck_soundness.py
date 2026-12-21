"""第十一阶段：模枚举过滤健全性反向测试。

过滤条件只能在枚举模数足以决定该条件时排除剩余类；
模数不足时核验器必须拒绝（derive 返回 None / verify 抛错）。
"""
import unittest

from descent import ntcheck
from tests.ntdata import P, congruent, coprime, divides, eq


class ModEnumFilterSoundnessTests(unittest.TestCase):
    def test_congruent_filter_insufficient_modulus_rejected(self):
        # 前提: y=x^2, x=4 (mod 9)。用 enum_modulus=3 时过滤条件
        # x=4 (mod 9) 无法由模 3 剩余类判定，核验器必须忽略它，
        # 此时 y mod 3 不唯一，故派生必须失败。
        premises = [eq({'xx': 1, 'y': -1}), congruent({'x': 1}, 9, 4)]
        aux_bad = {'enum_modulus': 3, 'modulus': 3, 'residue': 0,
                   'expr': P({'y': 1}), 'variables': ['x', 'y']}
        self.assertIsNone(
            ntcheck.derive('mod_enum_congruent', premises, aux_bad, {'x': 'int', 'y': 'int'}))
        # 正控制: enum_modulus=9 时过滤生效, y=x^2=7 (mod 9) -> y=1 (mod 3)
        aux_good = {'enum_modulus': 9, 'modulus': 3, 'residue': 1,
                    'expr': P({'y': 1}), 'variables': ['x', 'y']}
        self.assertEqual(
            ntcheck.derive('mod_enum_congruent', premises, aux_good, {'x': 'int', 'y': 'int'}),
            congruent({'y': 1}, 3, 1))

    def test_congruent_filter_forged_certificate_rejected(self):
        cert = {
            'givens': [eq({'xx': 1, 'y': -1}), congruent({'x': 1}, 9, 4)],
            'domains': {'x': 'int', 'y': 'int'},
            'steps': [{'rule': 'mod_enum_congruent',
                       'fact': congruent({'y': 1}, 3, 0),
                       'premises': [0, 1],
                       'aux': {'enum_modulus': 3, 'modulus': 3, 'residue': 0,
                               'expr': P({'y': 1}), 'variables': ['x', 'y']}}],
            'target': 2,
        }
        with self.assertRaises(ntcheck.InvalidProof):
            ntcheck.verify(cert)

    def test_coprime_filter_requires_prime_dividing_enum(self):
        # 前提: x^2+y^2=z^2, gcd(x,y)=1。enum=2 时互素过滤只排除 x,y 同偶，
        # 不能推出 3 不整除 x；not_both_divides(3,[x,y]) 在 enum=3+过滤下可证
        # （无过滤时 (0,0,0) 元组同时被整除，使其不成立）。
        premises = [eq({'xx': 1, 'yy': 1, 'zz': -1}), coprime({'x': 1}, {'y': 1})]
        domains = {'x': 'int', 'y': 'int', 'z': 'int'}
        aux_bad = {'prime': 3, 'enum_modulus': 2,
                   'expr': P({'x': 1}), 'variables': ['x', 'y', 'z']}
        self.assertIsNone(
            ntcheck.derive('mod_enum_not_divides', premises, aux_bad, domains))
        aux_good = {'prime': 3, 'enum_modulus': 3,
                    'exprs': [P({'x': 1}), P({'y': 1})], 'variables': ['x', 'y', 'z']}
        self.assertEqual(
            ntcheck.derive('mod_enum_not_both', premises, aux_good, domains),
            {'kind': 'not_both_divides', 'prime': 3, 'exprs': [P({'x': 1}), P({'y': 1})]})
        # 无互素过滤时 (0,0,0) 元组同时被整除，not_both 不成立：
        self.assertIsNone(
            ntcheck.derive('mod_enum_not_both', premises[:1], aux_good, domains))

    def test_not_divides_filter_insufficient_modulus_rejected(self):
        # 前提: y=x^2, x=4 (mod 9)。enum=3 时不能推出 3 不整除 y
        # （过滤被跳过，y mod 3 可为 0）；enum=9 时 y=7 (mod 9)，可证。
        premises = [eq({'xx': 1, 'y': -1}), congruent({'x': 1}, 9, 4)]
        domains = {'x': 'int', 'y': 'int'}
        aux_bad = {'prime': 3, 'enum_modulus': 3,
                   'expr': P({'y': 1}), 'variables': ['x', 'y']}
        self.assertIsNone(
            ntcheck.derive('mod_enum_not_divides', premises, aux_bad, domains))
        aux_good = {'prime': 3, 'enum_modulus': 9,
                    'expr': P({'y': 1}), 'variables': ['x', 'y']}
        self.assertEqual(
            ntcheck.derive('mod_enum_not_divides', premises, aux_good, domains),
            {'kind': 'not_divides', 'divisor': P({'': 3}), 'expr': P({'y': 1})})

    def test_empty_tuples_from_contradictory_premises_is_ex_falso(self):
        # 前提自相矛盾时剩余类为空，任何模枚举结论都可派生——
        # 这是相对于真前提的爆炸原理，不是漏洞；此处仅记录语义。
        premises = [congruent({'x': 1}, 3, 0), congruent({'x': 1}, 3, 1)]
        aux = {'enum_modulus': 3, 'modulus': 3, 'residue': 2,
               'expr': P({'x': 1}), 'variables': ['x']}
        derived = ntcheck.derive('mod_enum_not_congruent', premises, aux, {'x': 'int'})
        self.assertEqual(derived, {'kind': 'not_congruent', 'expr': P({'x': 1}),
                                   'modulus': 3, 'residue': 2})


class MinimalConstraintSoundnessTests(unittest.TestCase):
    """第十一阶段补充第 5 项：最小反例约化须验证缩放后的解满足
    全部附加约束（不得仅检查主方程齐次性）。"""

    EQ3 = eq({'xxx': 1, 'yyy': 1, 'zzz': -1})
    DOM = {'x': 'posint', 'y': 'posint', 'z': 'posint'}
    AUX = {'a': 'x', 'b': 'y', 'c': 'z', 'exponent': 3}

    def _min(self, constraints=None):
        fact = {'kind': 'minimal_solution', 'poly': P({'xxx': 1, 'yyy': 1, 'zzz': -1})}
        if constraints is not None:
            fact['constraints'] = constraints
        return fact

    def test_constraint_must_be_passed_as_premise(self):
        dv = divides({'': 2}, {'x': 1})
        min_fact = self._min([dv])
        # 约束未作为前提传入：缩放后可能违反 2|x，派生必须被拒
        self.assertIsNone(ntcheck.derive(
            'coprime_of_minimal_solution', [self.EQ3, min_fact], self.AUX, self.DOM))

    def test_non_preserving_constraint_rejected(self):
        # 2|x 在同除以素数后一般不保持（如 x=6, p=3 -> 2 不整除？x/p=2 偶；
        # x=2, p=2 -> 1 不被 2 整除），规则须拒绝
        dv = divides({'': 2}, {'x': 1})
        min_fact = self._min([dv])
        self.assertIsNone(ntcheck.derive(
            'coprime_of_minimal_solution', [self.EQ3, min_fact, dv],
            self.AUX, self.DOM))

    def test_preserving_constraint_accepted(self):
        # coprime(x,y) 在缩放下保持：前提齐全时派生成功
        cp = coprime({'x': 1}, {'y': 1})
        min_fact = self._min([cp])
        self.assertEqual(
            ntcheck.derive('coprime_of_minimal_solution',
                           [self.EQ3, min_fact, cp], self.AUX, self.DOM),
            cp)

    def test_contradiction_minimal_smaller_constraints(self):
        img = eq({'ttt': 1, 'uuu': 1, 'vvv': -1})
        ge = {'kind': 'ge', 'poly': {'x': '1', 'y': '1', 'z': '1',
                                     't': '-1', 'u': '-1', 'v': '-1', '': '-1'}}
        dom = dict(self.DOM, t='posint', u='posint', v='posint')
        aux = {'poly': self.EQ3['poly'], 'vars': ['x', 'y', 'z'],
               'image_vars': ['t', 'u', 'v']}
        cp = coprime({'x': 1}, {'y': 1})
        dv = divides({'': 2}, {'x': 1})
        # 保持型约束：像解仍满足 -> 矛盾可派生
        mf_ok = self._min([cp])
        self.assertEqual(ntcheck.derive(
            'contradiction_minimal_smaller',
            [mf_ok, self.EQ3, img, ge, cp], aux, dom), {'kind': 'false'})
        # 不保持型约束：须拒绝（满足 2|x 的最小解缩放后可能不满足 2|x）
        mf_bad = self._min([dv])
        self.assertIsNone(ntcheck.derive(
            'contradiction_minimal_smaller',
            [mf_bad, self.EQ3, img, ge, dv], aux, dom))
        # 约束未传入：须拒绝
        self.assertIsNone(ntcheck.derive(
            'contradiction_minimal_smaller',
            [mf_bad, self.EQ3, img, ge], aux, dom))


if __name__ == '__main__':
    unittest.main()
