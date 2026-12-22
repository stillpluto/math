"""量化命题：搜索、正反判定、篡改拒绝与独立重放。"""
import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

from descent import qcheck, qformula, qsearch


class TestQuantified(unittest.TestCase):
    def assertProved(self, goal, given='', domain='integer', budget=8.0):
        r = qsearch.prove(goal, given=given, domain=domain, time_budget=budget)
        self.assertEqual(r['status'], 'proved', f"{goal!r} given={given!r} domain={domain}: {r}")
        self.assertIs(qcheck.verify(goal, r['certificate'], given=given, domain=domain), True)
        # JSON 可独立重放
        cert2 = json.loads(json.dumps(r['certificate']))
        self.assertIs(qcheck.verify(goal, cert2, given=given, domain=domain), True)
        return r

    def assertUnknown(self, goal, given='', domain='integer', budget=8.0):
        r = qsearch.prove(goal, given=given, domain=domain, time_budget=budget)
        self.assertEqual(r['status'], 'unknown', f"{goal!r}: {r}")
        self.assertIsNone(r['certificate'])
        return r

    def test_is_quantified(self):
        self.assertTrue(qformula.is_quantified('forall x: exists y: y=x+1'))
        self.assertTrue(qformula.is_quantified('∀x. ∃y. y=x+1'))
        self.assertTrue(qformula.is_quantified('EXISTS y: y^2=-1'))
        self.assertFalse(qformula.is_quantified('y=x+1'))
        self.assertFalse(qformula.is_quantified(''))
        self.assertFalse(qformula.is_quantified(None))

    def test_basic_forall_exists_keyword_and_symbol(self):
        self.assertProved('forall x: exists y: y=x+1')
        self.assertProved('∀x. ∃y. y=x+1')

    def test_implicit_free_vars(self):
        self.assertProved('exists y: y=2*x')
        self.assertProved('exists y: y>x', domain='real')
        self.assertProved('∀x. ∀y. ∃z. z=x+y')

    def test_shared_witness_and_connectives(self):
        self.assertProved('forall x: exists y: (y=x+1 ∧ y>x)')
        self.assertProved('forall x: exists y: (y=x+1 ∨ y=x+2)')
        self.assertProved('forall x: exists y: ¬(y<x)')

    def test_quantifier_order_not_swapped(self):
        self.assertProved('forall x: exists y: y>x')
        self.assertUnknown('exists y: forall x: y>x')

    def test_exists_elim_in_antecedent(self):
        self.assertProved('(exists y: y=x+1) => (exists z: z=x+2)')

    def test_given_exists_elim(self):
        self.assertProved('exists z: z=x+2', given='exists y: y=x+1')

    def test_negation_of_square_exists(self):
        self.assertProved('¬(exists y: y^2=-1)')
        self.assertProved('¬(exists y: y^2=-1)', domain='real')

    def test_square_exists_disproved(self):
        r = qsearch.prove('exists y: y^2=-1', domain='integer', time_budget=8.0)
        self.assertEqual(r['status'], 'disproved', r)
        self.assertIs(qcheck.verify('exists y: y^2=-1', r['certificate'], domain='integer'), True)

    def test_integer_and_positivity(self):
        self.assertProved('forall x: exists y: y=x-1', domain='integer')
        self.assertUnknown('forall x: exists y: y=x-1', domain='natural')
        self.assertUnknown('forall x: exists y: y=x-1', domain='positive')
        self.assertProved('forall x: exists y: y=x+1', domain='positive')

    def test_failed_witness_is_not_counterexample(self):
        # 2y=x 对奇数无整数解：搜索失败只能 unknown，不得冒充反例
        self.assertUnknown('exists y: 2*y=x', domain='integer')

    def test_quantifier_free_counterexample_and_proof(self):
        r = qsearch.prove('x>=1', domain='integer', time_budget=8.0)
        self.assertEqual(r['status'], 'disproved', r)
        self.assertIs(qcheck.verify('x>=1', r['certificate'], domain='integer'), True)
        self.assertProved('x>0', given='x>=1', domain='integer')

    def test_capture_and_unsupported_rejected(self):
        with self.assertRaises(ValueError):
            qformula.parse_formula('forall x: exists x: y=x')
        with self.assertRaises(ValueError):
            qformula.parse_formula('forall x: exists y: y/x=1')
        f = qformula.parse_formula('forall xy: y=x')
        self.assertEqual(set(qformula.free_vars(f)), {'x', 'y'})
        self.assertNotIn(f.var, {'x', 'y'})
        r = qsearch.prove('forall x: exists x: y=x', time_budget=2.0)
        self.assertEqual(r['status'], 'unknown')

    def test_tamper_rejected(self):
        r = self.assertProved('forall x: exists y: y=x+1')
        cert = json.loads(json.dumps(r['certificate']))

        def find(node, rule):
            if isinstance(node, dict):
                if node.get('rule') == rule:
                    return node
                for v in node.values():
                    got = find(v, rule)
                    if got is not None:
                        return got
            if isinstance(node, list):
                for v in node:
                    got = find(v, rule)
                    if got is not None:
                        return got
            return None

        bad = json.loads(json.dumps(cert))
        find(bad['proof'], 'exists_intro')['witness'] = {'x': '1', '': '5'}
        with self.assertRaises(ValueError):
            qcheck.verify('forall x: exists y: y=x+1', bad, domain='integer')

        bad2 = json.loads(json.dumps(cert))
        bad2['goal'] = 'forall x: exists y: y=x+2'
        with self.assertRaises(ValueError):
            qcheck.verify('forall x: exists y: y=x+1', bad2, domain='integer')

        bad3 = json.loads(json.dumps(cert))
        bad3['domain'] = 'positive'
        with self.assertRaises(ValueError):
            qcheck.verify('forall x: exists y: y=x+1', bad3, domain='integer')

        bad4 = json.loads(json.dumps(cert))
        node = find(bad4['proof'], 'forall_intro')
        self.assertIsNotNone(node)
        node['eigen'] = 'x'
        with self.assertRaises(ValueError):
            qcheck.verify('forall x: exists y: y=x+1', bad4, domain='integer')

    def test_eigen_escape_rejected(self):
        # x 已由全称引入重命名，碰撞测试必须使用证明中的实际外层参数。
        goal = '(exists y: y^2=x) => (exists z: z^2=x)'
        cert = self.assertProved(goal)['certificate']
        outer = cert['proof']['tree']
        elim = outer['proof']['proof']
        self.assertEqual(elim['rule'], 'exists_elim')
        self.assertEqual(elim['body']['rule'], 'exists_intro')
        elim['eigen'] = outer['eigen']
        with self.assertRaises(ValueError):
            qcheck.verify(goal, cert, domain='integer')

    def test_neq_premise_not_misused_as_nonneg(self):
        bad = {'goal': 'x>=0', 'given': 'x!=0', 'domain': 'integer',
               'proof': {'kind': 'proved', 'tree': {'rule': 'atom', 'evidence': {
                   'method': 'combination', 'terms': [{'ref': 0, 'coeff': '1'}],
                   'squares': [], 'offset': '0'}}}}
        with self.assertRaises(ValueError):
            qcheck.verify('x>=0', bad, given='x!=0', domain='integer')
        # 合法的 != 单独缩放仍可证
        self.assertProved('x!=0', given='x!=0', domain='integer')
        self.assertProved('2*x!=0', given='x!=0', domain='integer')

    def test_forall_counterexample(self):
        r = qsearch.prove('forall x: x>=1', domain='integer', time_budget=8.0)
        self.assertEqual(r['status'], 'disproved', r)
        self.assertIs(qcheck.verify('forall x: x>=1', r['certificate'], domain='integer'), True)

    def test_zero_combination_cannot_prove_nonempty_atom(self):
        # 0=0 不得推出 x=0：空组合证据（terms/squares 空、offset 0）应被拒
        bad = {'goal': 'x=0', 'given': '', 'domain': 'integer',
               'proof': {'kind': 'proved', 'tree': {
                   'rule': 'forall_intro', 'eigen': 'a',
                   'proof': {'rule': 'atom', 'evidence': {
                       'method': 'combination', 'terms': [], 'squares': [], 'offset': '0'}}}}}
        with self.assertRaises(ValueError):
            qcheck.verify('x=0', bad, domain='integer')

    def test_zero_ge_zero_is_not_contradiction(self):
        # 零多项式平方项使 op_ev='>='（即 0>=0 为真），不得冒充矛盾证明 ¬(x>=0)
        bad = {'goal': '¬(x>=0)', 'given': 'x<0', 'domain': 'integer',
               'proof': {'kind': 'proved', 'tree': {
                   'rule': 'not_intro',
                   'proof': {'rule': 'atom', 'evidence': {
                       'method': 'combination', 'terms': [],
                       'squares': [{'poly': {}, 'coeff': '1'}], 'offset': '0'}}}}}
        with self.assertRaises(ValueError):
            qcheck.verify('¬(x>=0)', bad, given='x<0', domain='integer')

    def test_exists_cannot_be_refuted_by_single_value(self):
        # ∃y. y=2 不能用单个值 y=0 反驳
        bad = {'goal': 'exists y: y=2', 'given': '', 'domain': 'integer',
               'proof': {'kind': 'counterexample', 'env': {'y': '0'}}}
        with self.assertRaises(ValueError):
            qcheck.verify('exists y: y=2', bad, domain='integer')
        # 蕴含后件为 ∃ 时同样不得单点判假：x=1 ⇒ ∃y. y=2，env x=1,y=0 不是反例
        bad2 = {'goal': 'x=1 => exists y: y=2', 'given': '', 'domain': 'integer',
                'proof': {'kind': 'counterexample', 'env': {'x': '1', 'y': '0'}}}
        with self.assertRaises(ValueError):
            qcheck.verify('x=1 => exists y: y=2', bad2, domain='integer')

    def test_cross_premise_capture_rejected(self):
        # exists_elim 特征变量 x 同时是另一前提（given）的自由变量/参数，实例 assumption 不得成立
        bad = {'goal': 'x=x+1', 'given': 'exists y: y=x+1', 'domain': 'integer',
               'proof': {'kind': 'proved', 'tree': {
                   'rule': 'exists_elim',
                   'formula': {'kind': 'exists', 'var': 'y',
                               'body': {'kind': 'atom', 'op': '=', 'modulus': 0,
                                        'poly': {'': '-1', 'x': '-1', 'y': '1'}}},
                   'premise': {'rule': 'assumption', 'index': 0},
                   'eigen': 'x',
                   'body': {'rule': 'assumption', 'index': 1}}}}
        with self.assertRaises(ValueError):
            qcheck.verify('x=x+1', bad, given='exists y: y=x+1', domain='integer')

    def test_integer_domain_denominator_witness_rejected(self):
        # 整数域见证 a/2 不得通过（分母非整数），同一证书在实数域应通过
        tree = {'rule': 'forall_intro', 'eigen': 'a',
                'proof': {'rule': 'exists_intro', 'witness': {'a': '1/2'},
                          'proof': {'rule': 'atom', 'evidence': {'method': 'identity'}}}}
        cert = {'goal': 'exists y: 2*y=x', 'given': '', 'domain': 'integer',
                'proof': {'kind': 'proved', 'tree': tree}}
        with self.assertRaises(ValueError):
            qcheck.verify('exists y: 2*y=x', cert, domain='integer')
        cert_real = {'goal': 'exists y: 2*y=x', 'given': '', 'domain': 'real',
                     'proof': {'kind': 'proved', 'tree': json.loads(json.dumps(tree))}}
        self.assertIs(qcheck.verify('exists y: 2*y=x', cert_real, domain='real'), True)

    def test_quotient_requires_the_right_divisibility_fact(self):
        goal = '∀x. (3|x+1 ⇒ ∃y. 3*y=x+1)'
        cert = self.assertProved(goal)['certificate']
        bad = goal.replace('3|', '2|')
        cert['goal'] = bad
        with self.assertRaises(ValueError):
            qcheck.verify(bad, cert)
        self.assertUnknown('∃y. 2*y=x', given='2|x-1')
        self.assertUnknown('∃y. 2*y=x-1', given='2|x-1', domain='positive')

    def test_reject_real_divisibility_and_internal_tokens(self):
        goal = '∀x. 2|x'
        self.assertUnknown(goal, domain='real')
        cert = dict(goal=goal, given='', domain='real',
                    proof={'kind': 'counterexample', 'env': {'x': '1'}})
        with self.assertRaises(ValueError):
            qcheck.verify(goal, cert, domain='real')
        with self.assertRaises(ValueError):
            qformula.parse_formula('@A x: x=x')

    def test_implicit_binder_avoids_local_names(self):
        f = qformula.parse_formula('(∀x. x=0) ⇒ x=0')
        _, wrapped, _, _ = qformula.prepare(f, [])
        self.assertEqual(qformula.formula_from_json(qformula.formula_to_json(wrapped)), wrapped)
        self.assertProved('∀x. (x=1 ⇒ ¬¬(x=1))')

    def test_oversized_formula_in_certificate(self):
        node = {'kind': 'false'}
        for _ in range(10):
            node = {'kind': 'and', 'left': node, 'right': node}
        with self.assertRaises(ValueError):
            qformula.formula_from_json(node)

    def test_nonpositive_time_budget_is_unknown(self):
        for budget in (0, -1.0):
            r = qsearch.prove('forall x: exists y: y=x+1', domain='integer', time_budget=budget)
            self.assertEqual(r['status'], 'unknown', r)
            self.assertIsNone(r['certificate'])

    def test_verifier_does_not_import_searcher(self):
        code = ("import sys; import descent.qcheck; "
                "assert 'descent.qsearch' not in sys.modules, 'qcheck 导入了 qsearch'; print('ok')")
        out = subprocess.run([sys.executable, '-c', code], cwd=str(ROOT),
                             capture_output=True, text=True, timeout=60)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertIn('ok', out.stdout)


if __name__ == '__main__':
    unittest.main()
