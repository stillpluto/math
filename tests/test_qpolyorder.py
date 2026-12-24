"""poly_factor_order（F/O）消融：四臂入口、核验器负测与 Lean 转译形状。

四臂共用原搜索后端与既有路线：开关关时恢复原行为，F/O 只在既有
product_order 路线未给出节点后追加，且终局证书实际使用以
stats['polyorder']['used_in_final']（证书树遍历）为准。
"""
import copy
import unittest
from fractions import Fraction

from descent.qformula import parse_formula, parse_given
from descent.qpolyorder import verify
from descent.qsearch import prove


def _node(given, goal_text, domain, **kw):
    result = prove(goal_text, given, domain, time_budget=8, **kw)
    return result


class TestFourArms(unittest.TestCase):
    def test_dev08_factor_only(self):
        r = _node('a>=b\nb>=0', 'a^2>=b^2', 'integer')
        self.assertEqual(r['status'], 'unknown')
        self.assertFalse(r['stats']['polyorder']['used_in_final'])
        r = _node('a>=b\nb>=0', 'a^2>=b^2', 'integer', poly_factor=True)
        self.assertEqual(r['status'], 'proved')
        self.assertTrue(r['stats']['polyorder']['used_in_final'])
        actions = [x['action'] for x in r['stats']['polyorder']['records']
                   if x['status'] == 'proposed']
        self.assertIn('F', actions)

    def test_strict_order_only(self):
        r = _node('a>b\nb>0', 'a^2>b^2', 'integer')
        self.assertEqual(r['status'], 'unknown')
        r = _node('a>b\nb>0', 'a^2>b^2', 'integer', poly_order=True)
        self.assertEqual(r['status'], 'proved')
        self.assertTrue(r['stats']['polyorder']['used_in_final'])
        actions = [x['action'] for x in r['stats']['polyorder']['records']
                   if x['status'] == 'proposed']
        self.assertIn('O', actions)

    def test_both_and_switch_validation(self):
        r = _node('a>=b\nb>=0', 'a^2>=b^2', 'integer',
                  poly_factor=True, poly_order=True)
        self.assertEqual(r['status'], 'proved')
        self.assertTrue(r['stats']['polyorder']['used_in_final'])
        r = _node('a>=b\nb>=0', 'a^2>=b^2', 'integer', poly_factor=1)
        self.assertEqual(r['status'], 'unknown')
        self.assertIn('拒绝', r['stats']['reason'])

    def test_dev_samples_exists_unaffected(self):
        # dir_development 的 dev-05/dev-06 小样本（不是丢番图十题 #5/#6，
        # 正确定位见 test_diophantine_problems_localization）：Exists 目标
        # 不进入 F/O 叶子，既有见证路线保持不变。status 仅为 Python 阶段
        # 候选结论，不称为正式证明（正式须 CLI prove+新进程 verify+Lean）。
        for goal in ('exists y: y=x+1', 'exists y: y=x^2-3*x'):
            r = _node('', goal, 'integer', poly_factor=True, poly_order=True)
            self.assertEqual(r['status'], 'proved')
            self.assertFalse(r['stats']['polyorder']['used_in_final'])
            self.assertEqual(r['stats']['polyorder']['reason'], 'not_triggered')

    def test_diophantine_problems_localization(self):
        # 正确原题定位以 benchmarks/diophantine_benchmark.py PROBLEMS 为准：
        # #5 仅单步韦达替换且 formal_complete=False；#6 为双向等价+唯一性；
        # #8 为素数二平方和双向。dev-05/06/08_arrow 与之无关，不得混标。
        import importlib.util
        spec = importlib.util.spec_from_file_location(
            'diophantine_benchmark', 'benchmarks/diophantine_benchmark.py')
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        by_id = {p['id']: p for p in mod.PROBLEMS}
        self.assertFalse(by_id[5]['formal_complete'])
        self.assertIn('单步', by_id[5]['note'])
        self.assertEqual(by_id[5]['domain'], 'positive')
        self.assertIn('=>', by_id[6]['goal'])
        self.assertIn('p=5', by_id[6]['goal'])
        self.assertIn('is_prime(p)', by_id[8]['given'])
        self.assertIn('4|(p-1)', by_id[8]['goal'])

    def test_failed_attempt_is_not_proposal(self):
        # dev-10 小样本四臂均未闭合（Python 候选阶段）：失败诊断记录
        # 不计 proposals，reason 为 attempted_no_proposal。
        r = _node('', '(x+2*y)^2>=8*x*y', 'real',
                  poly_factor=True, poly_order=True)
        self.assertEqual(r['status'], 'unknown')
        self.assertEqual(r['stats']['polyorder']['proposals'], 0)
        self.assertEqual(r['stats']['polyorder']['final_leaves'], 0)
        self.assertEqual(r['stats']['polyorder']['reason'],
                         'attempted_no_proposal')


class TestVerifierRejections(unittest.TestCase):
    def setUp(self):
        r = _node('a>=b\nb>=0', 'a^2>=b^2', 'integer', poly_factor=True)
        self.gamma = tuple(parse_given('a>=b\nb>=0'))
        self.goal = parse_formula('a^2>=b^2')
        self.node = r['certificate']['proof']['tree']
        self.assertTrue(verify(copy.deepcopy(self.node), self.gamma,
                               'integer', self.goal))

    def reject(self, mutate, gamma=None, goal=None):
        node = copy.deepcopy(self.node)
        mutate(node)
        with self.assertRaises(ValueError):
            verify(node, gamma if gamma is not None else self.gamma,
                   'integer', goal if goal is not None else self.goal)

    def test_wrong_and_degenerate_factors(self):
        self.reject(lambda n: n['factors'].__setitem__(0, {}))
        self.reject(lambda n: n['factors'].__setitem__(0, {'': '1'}))
        self.reject(lambda n: n['factors'].__setitem__(0, {'a': '1', 'b': '1'}))

    def test_sign_reversal_forgery(self):
        def mutate(n):
            n['factors'][0] = {'a': '-1', 'b': '1'}
            n['factor_signs'][0] = {
                'poly': {'a': '-1', 'b': '1'}, 'op': '>=',
                'evidence': {'kind': 'combination',
                             'terms': [{'ref': 0, 'coeff': '-1'}],
                             'squares': [], 'offset': '0'}}
        self.reject(mutate)

    def test_strictness_boundary_and_goal_binding(self):
        self.reject(lambda n: None, goal=parse_formula('a^2>b^2'))
        self.reject(lambda n: None, goal=parse_formula('c^2>=0'))
        self.reject(lambda n: n['goal_poly'].__setitem__('aa', '2'))
        self.reject(lambda n: n['remainder_poly'].__setitem__('a', '1'))

    def test_forged_and_missing_premises(self):
        self.reject(lambda n: n['remainder_terms'].append({'ref': 99, 'coeff': '1'}))
        self.reject(lambda n: None, gamma=self.gamma[:1])
        self.reject(lambda n: n.__setitem__('remainder_strict', True))


class TestSignPoolInvalidation(unittest.TestCase):
    def test_pool_change_invalidates_cached_failure(self):
        # 旧池下失败的乘积补充不应被缓存挡住新池下的有效组合（FO 达成路径）。
        import time
        from descent.qorder import formula_params
        from descent.qpolyorder_search import _key, _provable_pool, _SignCache
        from descent.statement import add, mono, mul
        gamma = tuple(parse_given('a>=b\nc>=d\ne>=0'))
        goal = parse_formula('a-b+c-d>=0')
        params = formula_params(gamma, goal)
        pool = _provable_pool(gamma, goal, params)
        u = add(add(mono('a'), mono('b'), -1), add(mono('c'), mono('d'), -1))
        self.assertIn(u, pool)
        target = mul(u, mono('e'))
        cache = _SignCache(gamma, 'integer', time.monotonic() + 30, True, [])
        # 预置与旧池失败等价的缓存，再经 set_pool 失效后重试
        cache.cache[(_key(target), False, True)] = None
        cache.set_pool(pool)
        ev = cache.get(target, False, True)
        self.assertIsNotNone(ev)

    def test_fo_arm_used_in_final_binds_leaf(self):
        r = _node('a>b\nb>0', 'a^2>b^2', 'integer',
                  poly_factor=True, poly_order=True)
        self.assertEqual(r['status'], 'proved')
        po = r['stats']['polyorder']
        self.assertGreaterEqual(po['final_leaves'], 1)
        self.assertTrue(po['used_in_final'])
        self.assertGreaterEqual(po['proposals'], 1)
        actions = [x['action'] for x in po['records'] if x['status'] == 'proposed']
        self.assertTrue(set(actions) <= {'F', 'O', 'FO'})


class TestLeanTranslationShape(unittest.TestCase):
    def test_explicit_obligations_no_fallback(self):
        from lean_replay.check import translate
        r = _node('a>b\nb>0', 'a^2>b^2', 'integer', poly_factor=True)
        self.assertEqual(r['status'], 'proved')
        src = translate({'goal': 'a^2>b^2', 'given': ['a>b', 'b>0'],
                         'domain': 'integer', 'certificate': r['certificate']})
        self.assertNotIn('sorry', src)
        self.assertIn('_id :', src)
        self.assertIn('by ring', src)
        self.assertIn('nlinarith only [h0]', src)
        self.assertIn('nlinarith only [pf', src)
        # 新叶子只允许 ring / nlinarith only[显式引用]：无 close()/兜底，
        # 无 mul_pos/mul_nonneg 等乘积序定理直用，无 linarith/positivity。
        body = src.split('theorem checked_candidate', 1)[1]
        for bad in ('elementary_arith', 'positivity', 'mul_pos', 'mul_nonneg',
                    'norm_num', 'omega'):
            self.assertNotIn(bad, body)
        import re
        self.assertIsNone(re.search(r'(?<!n)linarith only', body))

    def test_positive_even_strict_keeps_domain_exclusion(self):
        from lean_replay.check import translate
        r = _node('', 'a^2*b^2>=0', 'positive', poly_factor=True)
        # Python 阶段候选。注意：该搜索证书的因子符号实际走 product
        # 证据（因子 ac×ac），不是 even 路径；even 路径由下个手工反测覆盖。
        self.assertEqual(r['status'], 'proved')
        src = translate({'goal': 'a^2*b^2>=0', 'given': [],
                         'domain': 'positive', 'certificate': r['certificate']})
        body = src.split('theorem checked_candidate', 1)[1]
        self.assertIn('domain_a', body)
        self.assertNotIn('positivity', body)
        self.assertNotIn('mul_pos', body)

    def test_even_and_negative_square_base_strict(self):
        # 手工节点直接覆盖 even 严格证据与负系数单项式平方底：
        # 因子 a^2 的符号用 combination（平方底 -a），因子 c^2 用 even。
        from descent.qformula import parse_given
        from lean_replay.check import translate
        gamma = tuple(parse_given(''))
        goal = parse_formula('a^2*c^2>=0')
        node = {'rule': 'poly_factor_order',
                'goal_poly': {'aacc': '1'},
                'factors': [{'aa': '1'}, {'cc': '1'}],
                'remainder_terms': [], 'remainder_poly': {},
                'remainder_strict': False, 'squares': [], 'offset': '0',
                'factor_signs': [
                    {'poly': {'aa': '1'}, 'op': '>',
                     'evidence': {'kind': 'combination', 'terms': [],
                                  'squares': [{'poly': {'a': '-1'},
                                               'coeff': '1'}],
                                  'offset': '0'}},
                    {'poly': {'cc': '1'}, 'op': '>',
                     'evidence': {'kind': 'even'}}]}
        self.assertTrue(verify(node, gamma, 'positive', goal))
        wrapped = {'rule': 'forall_intro', 'eigen': 'a',
                   'proof': {'rule': 'forall_intro', 'eigen': 'c',
                             'proof': node}}
        cert = {'goal': 'a^2*c^2>=0', 'given': '', 'domain': 'positive',
                'proof': {'kind': 'proved', 'tree': wrapped}}
        src = translate({'goal': 'a^2*c^2>=0', 'given': [],
                         'domain': 'positive', 'certificate': cert})
        body = src.split('theorem checked_candidate', 1)[1]
        self.assertIn('domain_a', body)
        self.assertIn('domain_c', body)
        for bad in ('mul_pos', 'mul_nonneg', 'positivity', 'elementary_arith',
                    'norm_num'):
            self.assertNotIn(bad, body)
        import re
        self.assertIsNone(re.search(r'(?<!n)linarith only', body))


if __name__ == '__main__':
    unittest.main()
