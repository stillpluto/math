"""只测翻译边界。真实编译（含平方和权重变异的负例）另行定向执行 Lean。"""
import unittest

from lean_replay.eliminate import Rejected, Unsupported, emit_eliminate


def _elim(var, expr, child):
    return dict(rule='eliminate', var=var, expr=expr, child=child)


def _sos(squares):
    return dict(rule='sos', squares=squares, multiplier=None)


# x^2+y^2>=50 在 x+y=10、消 y=10-x 后化为 2(x-5)^2>=0
SOS_CHILD = _sos([dict(poly={'x': '1', '': '-5'}, weight='2')])
GOAL = 'x^2+y^2>=50'
GIVEN = 'x+y=10'


class EliminateTests(unittest.TestCase):
    def emit(self, goal=GOAL, given=GIVEN, domain='real', proof=None, name='check_goal', **cert_edits):
        if proof is None:
            proof = _elim('y', {'': '10', 'x': '-1'}, SOS_CHILD)
        cert = dict(goal=goal, given=[given], domain=domain, proof=proof)
        cert.update(cert_edits)
        return emit_eliminate(goal, cert, name, domain=domain, given=given)

    def test_sos_example_and_given_forms(self):
        cert = dict(goal=GOAL, given=[GIVEN], domain='real',
                    proof=_elim('y', {'': '10', 'x': '-1'}, SOS_CHILD))
        by_list = emit_eliminate(GOAL, cert, 'check_goal', domain='real', given=[GIVEN])
        by_string = emit_eliminate(GOAL, cert, 'check_goal', domain='real', given=GIVEN)
        self.assertEqual(by_list, by_string)
        by_list = self.emit()
        self.assertIn('(h_given : (x_x + x_y) = (10 : ℝ))', by_list)
        self.assertIn('rw [h_subst]', by_list)
        self.assertIn('#check check_goal', by_list)
        self.assertIn('#print axioms check_goal', by_list)
        self.assertNotIn('sorry', by_list)
        self.assertNotIn('admit', by_list)

    def test_identity_child(self):
        source = self.emit(
            goal='x^2+y^2=100-2*x*y',
            proof=_elim('y', {'': '10', 'x': '-1'}, {'rule': 'identity'}),
        )
        self.assertIn('rw [h_subst]', source)
        self.assertTrue(source.rstrip().endswith('#print axioms check_goal'))

    def test_integer_domain(self):
        source = self.emit(domain='integer')
        self.assertIn(': ℤ)', source)
        self.assertIn('(h_given : (x_x + x_y) = (10 : ℤ))', source)

    def test_integer_sos_cannot_round_coefficients(self):
        # 8 * (x/2 - 5/2)^2 与 2 * (x - 5)^2 相等，但 ℤ 上不能直接用除法。
        child = _sos([dict(poly={'x': '1/2', '': '-5/2'}, weight='8')])
        proof = _elim('y', {'': '10', 'x': '-1'}, child)
        self.emit(proof=proof)
        with self.assertRaises(Unsupported):
            self.emit(domain='integer', proof=proof)

    def test_linear_implications_accepted(self):
        for given, expr in (('2*x=2', {'': '1'}), ('x=1', {'': '1'})):
            source = self.emit(
                goal='x>=1', given=given,
                proof=_elim('x', expr, _sos([])),
            )
            self.assertIn('rw [h_subst]', source)

    def test_not_implied_rejected(self):
        # 任取单根：x^2=1 不能消为 x=1（非零常数倍判据）
        with self.assertRaises(Rejected):
            self.emit(goal='x>=1', given='x^2=1',
                      proof=_elim('x', {'': '1'}, _sos([])))
        # 系数变异的代换未被恒等蕴含
        with self.assertRaises(Rejected):
            self.emit(proof=_elim('y', {'': '9', 'x': '-1'}, SOS_CHILD))

    def test_binding_and_scope_rejected(self):
        proof = _elim('y', {'': '10', 'x': '-1'}, SOS_CHILD)
        for cert in (
            dict(goal='x^2+y^2>=51', given=[GIVEN], domain='real', proof=proof),
            dict(goal=GOAL, given=['x+y=9'], domain='real', proof=proof),
            dict(goal=GOAL, given=[GIVEN], domain='integer', proof=proof),
        ):
            with self.assertRaises(Rejected):
                emit_eliminate(GOAL, cert, 'check_goal', domain='real', given=GIVEN)
        with self.assertRaises(Rejected):  # 消元变量未声明
            self.emit(proof=_elim('z', {}, SOS_CHILD))
        with self.assertRaises(Rejected):  # 消元变量只在前提中、不在目标中
            self.emit(goal='x>=1', proof=_elim('y', {'': '10', 'x': '-1'},
                                               _sos([dict(poly={'x': '1'}, weight='1')])))
        with self.assertRaises(Rejected):  # 代换式含被消变量
            self.emit(proof=_elim('y', {'y': '1'}, SOS_CHILD))
        with self.assertRaises(Rejected):  # 平方项含被消变量
            self.emit(proof=_elim('y', {'': '10', 'x': '-1'},
                                  _sos([dict(poly={'y': '1'}, weight='1')])))

    def test_child_rules(self):
        with self.assertRaises(Rejected):  # identity 配 >=
            self.emit(proof=_elim('y', {'': '10', 'x': '-1'}, {'rule': 'identity'}))
        with self.assertRaises(Rejected):  # sos 配 =
            self.emit(goal='x^2+y^2=100-2*x*y',
                      proof=_elim('y', {'': '10', 'x': '-1'}, SOS_CHILD))
        with self.assertRaises(Unsupported):  # 非 None 乘子
            bad = dict(SOS_CHILD, multiplier={'vars': ['x']})
            self.emit(proof=_elim('y', {'': '10', 'x': '-1'}, bad))
        with self.assertRaises(Unsupported):  # 未支持子规则
            self.emit(proof=_elim('y', {'': '10', 'x': '-1'}, {'rule': 'coeff'}))
        with self.assertRaises(Unsupported):  # 顶层非 eliminate
            self.emit(proof={'rule': 'sos', 'squares': [], 'multiplier': None})
        with self.assertRaises(Rejected):  # eliminate 字段多余
            bad = dict(_elim('y', {'': '10', 'x': '-1'}, SOS_CHILD), extra=1)
            self.emit(proof=bad)

    def test_unsupported_inputs(self):
        with self.assertRaises(Unsupported):  # 域不支持
            self.emit(domain='natural')
        with self.assertRaises(Unsupported):  # 无前提
            emit_eliminate(GOAL, dict(goal=GOAL, given=[], domain='real',
                                      proof=_elim('y', {}, SOS_CHILD)),
                           'check_goal', domain='real', given='')
        with self.assertRaises(Unsupported):  # 两条前提
            emit_eliminate(GOAL, dict(goal=GOAL, given=[GIVEN, 'x=1'], domain='real',
                                      proof=_elim('y', {}, SOS_CHILD)),
                           'check_goal', domain='real', given=[GIVEN, 'x=1'])
        with self.assertRaises(Unsupported):  # 原题除法
            self.emit(goal='x/y>=0')
        with self.assertRaises(Unsupported):  # 前提除法
            self.emit(given='x/y=1', goal='x>=1')


if __name__ == '__main__':
    unittest.main()
