"""通用韦达递降（well_order）：可解边界、无关前提、篡改下降与不变式。"""
import json
import unittest
from pathlib import Path

from fractions import Fraction

from descent import qdescent as qd
from descent import qformula as qf
from descent.qdescent import verify
from descent.qdescent_search import propose

ROOT = Path(__file__).resolve().parents[1]


def gamma_of(*parts):
    return tuple(qf.parse_formula(p) for p in parts)


class TestWellOrderProved(unittest.TestCase):
    def assertProved(self, gamma, goal=None, domain='positive'):
        goal = qf.FalseF() if goal is None else goal
        node = propose(gamma, goal, domain)
        self.assertIsNotNone(node, f'应找到递降证明: gamma={gamma} goal={goal} domain={domain}')
        self.assertEqual(node['rule'], 'well_order')
        node = json.loads(json.dumps(node))  # 必须可序列化、JSON 后可重放
        self.assertIs(verify(node, gamma, domain, goal), True)
        return node

    def test_classic_family_unsolvable_instances(self):
        # x^2+y^2+k=c*x*y 的若干无解实例（不按特定常数分派，逐个由条件判定）
        for txt in ('x^2+y^2+1=4*x*y', 'x^2+y^2+1=x*y', 'x^2+y^2+3=2*x*y',
                    'x^2+y^2+1=5*x*y', 'x^2+y^2+2=6*x*y'):
            self.assertProved(gamma_of(txt))

    def test_renamed_variables_and_scaled(self):
        self.assertProved(gamma_of('a^2+b^2+1=4*a*b'))
        self.assertProved(gamma_of('2*x^2+2*y^2+2=8*x*y'))

    def test_d_term_and_goal_not_equal(self):
        self.assertProved(gamma_of('x^2+y^2-4*x*y+x+y+1=0'))
        goal = qf.parse_formula('x^2+y^2+1!=4*x*y')
        self.assertProved((), goal)

    def test_param_k_c_le_2(self):
        self.assertProved(gamma_of('x^2+y^2+k=x*y', 'k>=1'))
        self.assertProved(gamma_of('x^2+y^2+k=2*x*y', 'k>=1'))

    def test_irrelevant_premise_with_jump_var_is_dropped(self):
        # 含跳跃变量的无关前提可不用：最小化集合扩大论证仍成立
        self.assertProved(gamma_of('x^2+y^2+1=4*x*y', 'x<=100'))
        self.assertProved(gamma_of('x^2+y^2+1=4*x*y', 'x>=y'))

    def test_large_k_unsolvable(self):
        # x^2+y^2+100000=4xy 无解（模 3：令 t=x-2y 得 t^2-3y^2=-100000 不可能）
        goal = qf.parse_formula('x^2+y^2+100000!=4*x*y')
        self.assertProved((), goal)
        self.assertProved(gamma_of('x^2+y^2+100000=4*x*y'))

    def test_natural_domain(self):
        self.assertProved(gamma_of('x^2+y^2+1=4*x*y'), domain='natural')


class TestWellOrderUnknown(unittest.TestCase):
    def test_solvable_boundary_returns_none(self):
        # c=3,k=1 有解 (1,1)、(1,2)...：不得假定无解
        self.assertIsNone(propose(gamma_of('x^2+y^2+1=3*x*y'), qf.FalseF(), 'positive'))
        self.assertIsNone(propose(gamma_of('x^2+y^2=2*x*y'), qf.FalseF(), 'positive'))
        self.assertIsNone(propose(gamma_of('x^2+y^2+k=3*x*y', 'k>=1'), qf.FalseF(), 'positive'))

    def test_large_k_solvable_returns_none(self):
        # x^2+y^2+10000=3xy 有解 (100,100)（及 (200,100) 等递推）：
        self.assertIsNone(propose(
            gamma_of('x^2+y^2+10000=3*x*y'), qf.FalseF(), 'positive'))
        # 手造配 c=3 的 well_order 节点亦须被核验器拒绝（极小解 (100,100) 存在）
        gamma = gamma_of('x^2+y^2+10000=3*x*y')
        branches = [{'larger': L, 'smaller': S,
                     'other_root': {S: '3', L: '-1'}, 'd_var': 'd'}
                    for L, S in (('x', 'y'), ('y', 'x'))]
        node = {'rule': 'well_order', 'eq_source': 'gamma', 'eq_ref': 0,
                'vars': ['x', 'y'], 'measure': 'sum', 'kept_refs': [],
                'branches': branches}
        with self.assertRaises(ValueError):
            verify(node, gamma, 'positive', qf.FalseF())

    def test_unsupported_shapes_return_none(self):
        self.assertIsNone(propose(gamma_of('x^2+2*y^2+1=4*x*y'), qf.FalseF(), 'positive'))  # 非对称
        self.assertIsNone(propose(gamma_of('x^2+y^2+1=4*x*y'), qf.FalseF(), 'integer'))  # 非正域
        self.assertIsNone(propose(gamma_of('x^2+y^2+1=4*x*y'), qf.FalseF(), 'real'))


class TestWellOrderTamper(unittest.TestCase):
    def setUp(self):
        self.gamma = gamma_of('x^2+y^2+1=4*x*y')
        node = propose(self.gamma, qf.FalseF(), 'positive')
        self.assertIsNotNone(node)
        self.node = json.loads(json.dumps(node))

    def assertRejected(self, node, gamma=None, domain='positive', goal=None):
        with self.assertRaises(ValueError):
            verify(node, self.gamma if gamma is None else gamma, domain,
                   qf.FalseF() if goal is None else goal)

    def test_tamper_other_root(self):
        bad = json.loads(json.dumps(self.node))
        bad['branches'][0]['other_root'] = {'y': '3', 'x': '-1'}  # 应为 4y-x
        self.assertRejected(bad)

    def test_tamper_other_root_for_solvable_equation(self):
        # 把 c=4 的另一根改成配 c=3 的方程并换 gamma：基例有极小解 (1,1)，须拒
        bad = json.loads(json.dumps(self.node))
        for br, big in ((bad['branches'][0], 'x'), (bad['branches'][1], 'y')):
            small = 'y' if big == 'x' else 'x'
            br['other_root'] = {small: '3', big: '-1'}
        self.assertRejected(bad, gamma=gamma_of('x^2+y^2+1=3*x*y'))

    def test_tamper_descent_branches_not_covering(self):
        bad = json.loads(json.dumps(self.node))
        bad['branches'][1] = json.loads(json.dumps(bad['branches'][0]))  # 重复同一序分支
        self.assertRejected(bad)

    def test_tamper_measure_and_rule(self):
        bad = json.loads(json.dumps(self.node))
        bad['measure'] = 'max'
        self.assertRejected(bad)
        bad2 = json.loads(json.dumps(self.node))
        bad2['rule'] = 'atom'
        self.assertRejected(bad2)

    def test_kept_ref_with_jump_var_rejected(self):
        gamma = gamma_of('x^2+y^2+1=4*x*y', 'x>=1')
        bad = json.loads(json.dumps(self.node))
        bad['kept_refs'] = [1]  # x>=1 含跳跃变量，不保持
        self.assertRejected(bad, gamma=gamma)

    def test_wrong_eq_ref_and_wrong_goal_and_wrong_domain(self):
        gamma = gamma_of('x>=1', 'x^2+y^2+1=4*x*y')
        node = propose(gamma, qf.FalseF(), 'positive')
        self.assertIsNotNone(node)
        bad = json.loads(json.dumps(node))
        bad['eq_ref'] = 0
        self.assertRejected(bad, gamma=gamma)
        self.assertRejected(json.loads(json.dumps(node)), gamma=gamma, domain='integer')
        goal = qf.parse_formula('x^2+y^2+1!=3*x*y')
        self.assertRejected(json.loads(json.dumps(node)), gamma=gamma, goal=goal)

    def test_d_var_capture_rejected(self):
        bad = json.loads(json.dumps(self.node))
        bad['branches'][0]['d_var'] = 'x'
        self.assertRejected(bad)

    def test_malicious_d_shift1_combination_rejected(self):
        # 恶意证书：(x-y)^2+k-1=0 在 k=1、x=y 有解，却用
        # -Eqd+(d-1)^2+2*(d-1)+(k-1)=-1 冒充基例；d 可为 0，d-1 不是生成元
        gamma = gamma_of('x^2+y^2+k-1=2*x*y', 'k>=1')
        branches = []
        for L, S in (('x', 'y'), ('y', 'x')):
            branches.append({
                'larger': L, 'smaller': S,
                'other_root': {S: '2', L: '-1'},
                'd_var': 'd',
                'rest_combination': {
                    'target': 'rest_minus1',
                    'terms': [
                        {'kind': 'square', 'poly': {S: '1', '': '-1'}, 'coeff': '1'},
                        {'kind': 'domain', 'var': S, 'shift': 1, 'coeff': '2'},
                        {'kind': 'ref', 'index': 1, 'coeff': '1'},
                    ],
                },
                'combination': {
                    'eq_coeff': '-1', 'ipoly_coeff': '0',
                    'terms': [
                        {'kind': 'square', 'poly': {'d': '1', '': '-1'}, 'coeff': '1'},
                        {'kind': 'domain', 'var': 'd', 'shift': 1, 'coeff': '2'},
                        {'kind': 'ref', 'index': 1, 'coeff': '1'},
                    ],
                },
            })
        node = {'rule': 'well_order', 'eq_source': 'gamma', 'eq_ref': 0,
                'vars': ['x', 'y'], 'measure': 'sum', 'kept_refs': [1],
                'branches': branches}
        with self.assertRaises(ValueError):
            verify(node, gamma, 'positive', qf.FalseF())
        # 搜索侧同步：该命题可解，不得找到（伪）证明
        self.assertIsNone(propose(gamma, qf.FalseF(), 'positive'))

    def test_d_zero_positivity_helpers(self):
        z = frozenset({'d'})
        self.assertFalse(qd._guaranteed_positive({'dd': Fraction(1)}, 'positive', z))
        self.assertFalse(qd._guaranteed_positive({'d': Fraction(1)}, 'positive', z))
        self.assertTrue(qd._guaranteed_positive(
            {'dd': Fraction(1), '': Fraction(1)}, 'positive', z))
        self.assertTrue(qd._guaranteed_positive(
            {'dy': Fraction(1), 'y': Fraction(1)}, 'positive', z))

    def test_concrete_unsat_boundaries_and_cost(self):
        # (x-y)^2=0：d=0 恒等且 i1=i0=0，基例系统有解
        self.assertFalse(qd._concrete_unsat(-2, 0, 0, 1))
        # E<0 时 2d>D 情形由 E-d^2>=0 不可能排除（d>=1 的 Eq 恒等情形亦然）
        self.assertTrue(qd._concrete_unsat(-2, 0, -1, 1))
        # 枚举范围过大须拒绝而非长跑
        with self.assertRaises(ValueError):
            qd._concrete_unsat(-4, 0, 10 ** 12, 1)

    def test_verifier_does_not_import_search(self):
        src = (ROOT / 'descent' / 'qdescent.py').read_text(encoding='utf-8')
        self.assertNotIn('qdescent_search', src)
        self.assertNotIn('import qsearch', src)


if __name__ == '__main__':
    unittest.main()
