"""qspec 通用实例化单元测试：抽取、非负证书、域门禁与变异拒绝。

题目均为原创开发题（不同权重/次数/半轴负值），显式开启表示法实验
规划基引理后由 qspec_search 完成代换；核验只经 qspec_check 独立重放。
"""
import copy
import unittest
from fractions import Fraction

from descent.qformula import Exists, ForAll, atom
from descent.qrep_search import discover as qrep_discover
from descent.qspec_check import parse_spec_goal_ast, verify, verify_goal
from descent.qrep_experiment import discover_specialization as discover


def _goal(ws, rhs):
    letters = 'abcdefgh'[:len(ws)]
    terms = '+'.join(f'{a}^2' if w == 1 else f'{w}*{a}^2'
                     for a, w in zip(letters, ws))
    return f"forall n exists {' '.join(letters)}. {terms}={rhs}"


class TestSpecDiscovery(unittest.TestCase):
    def test_nat_prefix_and_shift(self):
        # P(0)=5,P(1)=2 前缀后在 S=2 处展开为 m^2+1
        cert = discover([1, 1, 1, 1], goal=_goal([1, 1, 1, 1], 'n^2-4*n+5'),
                        domain='natural')
        self.assertIsNotNone(cert)
        self.assertTrue(verify([1, 1, 1, 1], cert))
        self.assertEqual(cert['poly'], [5, -4, 1])
        self.assertEqual(cert['poly_cert']['sides'][0]['shift'], 2)
        self.assertEqual(cert['poly_cert']['sides'][0]['prefix'], [5, 2])
        self.assertEqual(cert['poly_cert']['sides'][0]['tail'], [1, 0, 1])
        self.assertEqual(cert['base_cert']['request'],
                         ['all_rep_nat', [1, 1, 1, 1]])

    def test_int_covers_negative_half(self):
        cert = discover([1, 1, 1, 1], goal=_goal([1, 1, 1, 1], 'n^2-4*n+5'),
                        domain='integer')
        self.assertIsNotNone(cert)
        self.assertTrue(verify([1, 1, 1, 1], cert))
        self.assertEqual([s['side'] for s in cert['poly_cert']['sides']],
                         ['pos', 'neg'])
        # 负半轴 P(-m)=m^2+4m+5 在 S=0 即全非负
        self.assertEqual(cert['poly_cert']['sides'][1]['shift'], 0)
        self.assertEqual(cert['base_cert']['request'],
                         ['all_rep_int', [1, 1, 1, 1]])

    def test_int_degree4_and_nat_degree3(self):
        c4 = discover([1, 1, 1, 1], goal=_goal([1, 1, 1, 1], 'n^4-2*n^2+2'),
                      domain='integer')
        self.assertIsNotNone(c4)
        self.assertTrue(verify([1, 1, 1, 1], c4))
        self.assertEqual(c4['poly'], [2, 0, -2, 0, 1])
        c3 = discover([1, 1, 1, 1],
                      goal=_goal([1, 1, 1, 1], '2*n^3-n^2+3*n+1'),
                      domain='natural')
        self.assertIsNotNone(c3)
        self.assertTrue(verify([1, 1, 1, 1], c3))

    def test_different_weights_via_embed_base(self):
        ws = [2, 1, 1, 1, 1]
        cert = discover(ws, goal=_goal(ws, 'n^2+n'), domain='natural')
        self.assertIsNotNone(cert)
        self.assertTrue(verify(ws, cert))
        rules = [nd['rule'] for nd in cert['base_cert']['nodes']]
        self.assertTrue(any(r.startswith('embed') for r in rules), rules)

    def test_identity_poly_nat_only(self):
        goal = _goal([1, 1, 1, 1], 'n')
        self.assertIsNotNone(discover([1, 1, 1, 1], goal=goal,
                                      domain='natural'))
        stats = {}
        # 同一 P 在整数域负半轴取负，必须失败（不能截断当全称）
        self.assertIsNone(discover([1, 1, 1, 1], goal=goal,
                                   domain='integer', stats=stats))
        self.assertEqual(stats['reason'], 'poly_nonneg_not_found')
        self.assertTrue(stats['poly_reason'].startswith('neg:'), stats)


class TestSpecRejections(unittest.TestCase):
    def test_ablation_applies_to_experimental_provider(self):
        weights = [1, 1, 1, 1]
        stats = {}
        self.assertIsNone(discover(weights, _goal(weights, 'n^2+n+1'),
                                   capabilities={'direct'}, stats=stats))
        self.assertEqual(stats['reason'], 'base_fact_missing')
        self.assertIn('reason', stats['base'])

    def test_negative_value_search_fails(self):
        stats = {}
        # P(2)=-1：前缀出现负值，搜索如实失败（不冒充反例/证明）
        self.assertIsNone(discover(
            [1, 1, 1, 1], goal=_goal([1, 1, 1, 1], 'n^2-4*n+3'),
            domain='natural', stats=stats))
        self.assertEqual(stats['poly_reason'], 'pos:poly_negative_at_2')
        stats2 = {}
        # 整数域负半轴：P(-1)=-2
        self.assertIsNone(discover(
            [1, 1, 1, 1], goal=_goal([1, 1, 1, 1], 'n^3+n'),
            domain='integer', stats=stats2))
        self.assertTrue(stats2['poly_reason'].startswith('neg:'), stats2)

    def test_shift_budget(self):
        stats = {}
        self.assertIsNone(discover(
            [1, 1, 1, 1], goal=_goal([1, 1, 1, 1], 'n^2-4*n+5'),
            domain='natural', max_shift=0, stats=stats))
        self.assertEqual(stats['poly_reason'], 'pos:shift_budget_exceeded')

    def test_positive_domain_and_fraction_rejected(self):
        with self.assertRaises(ValueError):
            discover([1, 1, 1, 1], goal=_goal([1, 1, 1, 1], 'n^2+1'),
                     domain='positive')
        frac = ForAll('n', Exists('a', atom(
            {'aa': Fraction(1), 'nn': Fraction(-1, 2)}, '=')))
        with self.assertRaises(ValueError):
            parse_spec_goal_ast(frac, [], 'natural')
        with self.assertRaises(ValueError):
            parse_spec_goal_ast(frac, [], 'positive')

    def test_bad_params_raise(self):
        goal = _goal([1, 1, 1, 1], 'n^2+1')
        for kw in ({'max_shift': -1}, {'max_shift': True},
                   {'time_budget_s': 0}):
            with self.assertRaises(ValueError, msg=str(kw)):
                discover([1, 1, 1, 1], goal=goal, domain='natural', **kw)
        stats = {}
        self.assertIsNone(discover([1, 1, 1, 1], stats=stats))
        self.assertEqual(stats['reason'], 'full_statement_required')


class TestSpecMutations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ws = [1, 1, 1, 1]
        cls.cert = discover(cls.ws, goal=_goal(cls.ws, 'n^2-4*n+5'),
                            domain='integer')
        assert cls.cert is not None and verify(cls.ws, cls.cert)
        cls.nat_cert = discover(cls.ws, goal=_goal(cls.ws, 'n^2-4*n+5'),
                                domain='natural')
        assert cls.nat_cert is not None and verify(cls.ws, cls.nat_cert)

    def _bad(self, mutate, cert=None):
        bad = copy.deepcopy(cert if cert is not None else self.cert)
        mutate(bad)
        self.assertFalse(verify(self.ws, bad))

    def test_side_truncation_swap_and_resorder(self):
        self._bad(lambda c: c['poly_cert']['sides'].pop())
        self._bad(lambda c: c['poly_cert']['sides'].reverse())
        self._bad(lambda c: c['poly_cert']['sides'][0].update(
            prefix=c['poly_cert']['sides'][0]['prefix'][:-1]))
        self._bad(lambda c: c['poly_cert']['sides'][0].update(
            tail=c['poly_cert']['sides'][0]['tail'][:-1]))
        self._bad(lambda c: c['poly_cert']['sides'][0].update(
            shift=c['poly_cert']['sides'][0]['shift'] + 1))
        self._bad(lambda c: c['poly_cert']['sides'].append(
            copy.deepcopy(c['poly_cert']['sides'][0])))

    def test_value_and_coeff_tamper(self):
        self._bad(lambda c: c['poly_cert']['sides'][0]['prefix'].__setitem__(0, 999))
        self._bad(lambda c: c['poly_cert']['sides'][0]['tail'].__setitem__(0, 999))
        self._bad(lambda c: c['poly'].__setitem__(0, 6))
        self._bad(lambda c: c['poly_cert']['coeffs'].__setitem__(0, 6))
        self._bad(lambda c: c['poly_cert'].update(coeffs=[5, -4, 1, 0]))
        self._bad(lambda c: c.update(poly_cert=None))
        self._bad(lambda c: c['poly'].__setitem__(0, True))
        self._bad(lambda c: c.update(version=1.0))
        self._bad(lambda c: c.update(weights=[1, 1, 1, 2]))
        self._bad(lambda c: c.update(domain='natural'))
        self._bad(lambda c: c.update(domain='positive'))

    def test_base_swap_downgrade_and_corruption(self):
        sub = qrep_discover(self.ws, request='prime_rep_int')
        self._bad(lambda c: c.update(base_cert=sub))
        # 自然域证书装整数域基证书（调包）
        self._bad(lambda c: c.update(base_cert=self.cert['base_cert']),
                  cert=self.nat_cert)

        def corrupt(c):
            nd = next(n for n in c['base_cert']['nodes']
                      if n['rule'] == 'compose_fact')
            nd['cert']['lambda'][0] = 99
        self._bad(corrupt)

        def drop_leaf(c):
            c['base_cert']['nodes'] = [
                n for n in c['base_cert']['nodes']
                if n['rule'] != 'balance_fact']
        self._bad(drop_leaf)

    def test_statement_tamper_and_wrong_external(self):
        def tamper(c):
            ast = c['statement']['goal_ast']
            while ast['kind'] in ('forall', 'exists'):
                ast = ast['body']
            ast['poly']['nn'] = '2'
        self._bad(tamper)
        self._bad(lambda c: c.update(statement=None))
        self.assertFalse(verify_goal(None, [], 'integer', self.cert))
        self.assertFalse(verify_goal({}, [], 'positive', self.cert))

    def test_checker_independence_source(self):
        import pathlib
        src = (pathlib.Path(__file__).resolve().parents[1]
               / 'descent' / 'qspec_check.py').read_text(encoding='utf-8')
        self.assertNotIn('qspec_search', src)
        for line in src.splitlines():
            if line.startswith('from .') or line.startswith('import '):
                self.assertNotIn('_search', line, line)


if __name__ == '__main__':
    unittest.main()
