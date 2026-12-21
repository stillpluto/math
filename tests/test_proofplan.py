import copy
import unittest

from descent.proofplan import prove_tree, summarize_tree, verify_tree
from tests.ntdata import eq
from tests.ntdata4 import CASES4

SQ3_GIVENS = [eq({'xx': 1, 'yy': 1, 'zz': -3})]
POS3 = {'x': 'posint', 'y': 'posint', 'z': 'posint'}


class ProofPlanTests(unittest.TestCase):
    def test_sq3_minimal_proved(self):
        tree = prove_tree(SQ3_GIVENS, {'kind': 'false'}, POS3, time_budget=30)
        self.assertEqual(tree['status'], 'proved')
        self.assertTrue(tree['fully_proved'])
        ok, fully, errors = verify_tree(tree)
        self.assertTrue(ok, errors)
        self.assertTrue(fully)
        kinds = [n['kind'] for n in tree['nodes']]
        self.assertIn('minimal_counterexample', kinds)
        self.assertIn('primitive_reduction', kinds)

    def test_partial_never_marked_proved(self):
        tree = prove_tree([eq({'xxx': 1, 'yyy': 1, 'zzz': -1})],
                          {'kind': 'false'}, POS3, time_budget=25)
        self.assertNotEqual(tree['status'], 'proved')
        self.assertFalse(tree['fully_proved'])
        ok, fully, _errors = verify_tree(tree)
        self.assertTrue(ok)
        self.assertFalse(fully)

    def test_forged_tree_rejected(self):
        tree = prove_tree(SQ3_GIVENS, {'kind': 'false'}, POS3, time_budget=30)
        self.assertTrue(tree['fully_proved'])
        # 1) 篡改叶子证书辅助数据
        forged = copy.deepcopy(tree)
        leaf = next(n for n in forged['nodes'] if n['kind'] == 'leaf')
        leaf['certificate']['steps'][0]['aux'] = {'bogus': 1}
        ok, fully, _ = verify_tree(forged)
        self.assertFalse(ok and fully)
        # 2) 删除一个分支节点（覆盖不完整）
        forged2 = copy.deepcopy(tree)
        split = next((n for n in forged2['nodes'] if n['kind'] == 'split'), None)
        if split is not None and split['children']:
            split['children'] = split['children'][:-1]
            ok2, fully2, _ = verify_tree(forged2)
            self.assertFalse(ok2 and fully2)
        # 3) 把部分树根状态伪造为 proved
        partial = prove_tree([eq({'xxx': 1, 'yyy': 1, 'zzz': -1})],
                             {'kind': 'false'}, POS3, time_budget=20)
        if partial['status'] != 'proved':
            forged3 = copy.deepcopy(partial)
            root = next(n for n in forged3['nodes'] if n['id'] == forged3['root'])
            root['status'] = 'proved'
            _ok3, fully3, _ = verify_tree(forged3)
            self.assertFalse(fully3)


class Classification20Tests(unittest.TestCase):
    def test_classification_cases(self):
        for case in CASES4:
            with self.subTest(case=case['name']):
                tree = prove_tree(case['givens'], case['target'], case['domains'],
                                  time_budget=30)
                ok, fully, errors = verify_tree(tree)
                self.assertTrue(ok, f"{case['name']}: {errors}")
                if case['expect'] == 'proved':
                    self.assertTrue(fully, f"{case['name']}: 未全闭合")
                    self.assertEqual(tree['status'], 'proved')
                else:
                    self.assertFalse(fully, f"{case['name']}: 不应全闭合")
                    self.assertNotEqual(tree['status'], 'proved')
                summary = summarize_tree(tree)
                self.assertIn('open_nodes', summary)


if __name__ == '__main__':
    unittest.main()
