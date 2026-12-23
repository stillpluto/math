import copy
import json
import unittest

from descent import qbalance_check as bal_check
from descent import qcompose_check as comp_check
from descent.qformula import (Imp, atom, compile_context, formula_to_json,
                              parse_formula)
from descent.qrep_check import (parse_universal_goal_ast, validate_weights,
                                verify, verify_goal)
from descent.qrep_search import discover


def _goal(ws):
    letters = 'abcdefgh'[:len(ws)]
    terms = '+'.join(f'{a}^2' if w == 1 else f'{w}*{a}^2'
                     for a, w in zip(letters, ws))
    return f"forall n exists {' '.join(letters)}. {terms}=n"


def _ext_ast(ws):
    enc, _, _ = compile_context(_goal(ws), '')
    return parse_formula(enc)


class TestStrictTypes(unittest.TestCase):
    def test_weights_bool_float_tuple_rejected(self):
        for bad in ([1, True], [1.0, 1], (1, 1), [], [1] * 7, [0], '11', None):
            with self.assertRaises(ValueError, msg=repr(bad)):
                validate_weights(bad)
            self.assertFalse(verify(bad, {}))

    def test_cert_level_type_tamper(self):
        ws = [1, 1, 1, 1]
        cert = discover(ws, goal=_goal(ws))
        self.assertTrue(verify(ws, cert))
        for field, val in (('version', True), ('version', 2.0),
                           ('version', '2'), ('weights', [1, 1, 1, 1.0]),
                           ('weights', [1, 1, 1, True])):
            bad = copy.deepcopy(cert)
            bad[field] = val
            self.assertFalse(verify(ws, bad), (field, val))
        bad = copy.deepcopy(cert)
        nd = next(x for x in bad['nodes'] if x['rule'] == 'const_rep')
        nd['m'] = float(nd['m'])
        self.assertFalse(verify(ws, bad))
        bad = copy.deepcopy(cert)
        nd = next(x for x in bad['nodes'] if x['rule'] == 'const_rep')
        nd['m'] = True
        nd['conclusion'][2] = True
        self.assertFalse(verify(ws, bad))
        bad = copy.deepcopy(cert)
        bad['nodes'][0]['deps'] = [1]
        self.assertFalse(verify(ws, bad))
        bad = copy.deepcopy(cert)
        bad['root'] = 8
        self.assertFalse(verify(ws, bad))


class TestSubConclusionsSeparate(unittest.TestCase):
    """子结论可单独请求并复用；它们不是整题证书（报告/计数分离）。"""

    def test_each_atom_request(self):
        ws = [1, 1, 1, 1]
        for req in ('compose', 'collision_all', 'balance_bound', 'mul_closed',
                    'div_quotient', 'descent_step', 'strict_descent',
                    'k_not_dvd_prime', 'prime_rep_int', 'all_rep_int',
                    'rep_const_0', 'rep_const_1'):
            cert = discover(ws, request=req)
            self.assertIsNotNone(cert, req)
            self.assertTrue(verify(ws, cert), req)
            self.assertNotEqual(cert['request'][0], 'all_rep_nat', req)
            # 子结论证书不能通过整题接口（降格拒绝）
            self.assertFalse(verify_goal(_ext_ast(ws), [], 'natural', cert), req)

    def test_direct_const_for_other_form(self):
        cert = discover([2, 2], request='rep_const_2',
                        capabilities={'direct'})
        self.assertIsNotNone(cert)
        self.assertTrue(verify([2, 2], cert))
        self.assertEqual(cert['request'], ['rep_const', [2, 2], 2])


class TestFullStatementAndVerifyGoal(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ws = [1, 1, 1, 1]
        cls.cert = discover(cls.ws, goal=_goal(cls.ws))
        assert cls.cert is not None and verify(cls.ws, cls.cert)

    def test_full_closure_rules_split(self):
        rules = [nd['rule'] for nd in self.cert['nodes']]
        for need in ('compose_fact', 'mul_closed', 'div_quotient',
                     'balance_fact', 'k_not_dvd_prime', 'strict_descent',
                     'collision_fact', 'prime_rep', 'const_rep', 'zero_rep',
                     'all_rep_int', 'sign_return'):
            self.assertIn(need, rules)
        self.assertEqual(self.cert['request'], ['all_rep_nat', self.ws])

    def test_verify_goal_external_ast_forms(self):
        f = _ext_ast(self.ws)
        self.assertTrue(verify_goal(f, [], 'natural', self.cert))
        self.assertTrue(verify_goal(formula_to_json(f), [], 'natural', self.cert))
        # 主入口已包裹为全称量词的 AST（parse 结果即该形态）与蕴含包裹
        wrapped = Imp(atom({'n': 1}, '>='), f)
        ex = parse_universal_goal_ast(wrapped, [], 'natural')
        self.assertEqual(ex['weights'], self.ws)
        # 外部换题（系数/域/前提）逐项拒绝
        self.assertFalse(verify_goal(_ext_ast([1, 1, 1]), [], 'natural', self.cert))
        self.assertFalse(verify_goal(f, [], 'integer', self.cert))
        self.assertFalse(verify_goal(f, [], 'natural', self.cert) is False)
        from descent.qformula import parse_given
        enc, enc_given, _ = compile_context(_goal(self.ws), 'n>=0')
        f2 = parse_formula(enc)
        g_ext = parse_given(enc_given)
        # given 不一致（外部多一条下界）拒绝
        self.assertFalse(verify_goal(f2, g_ext, 'natural', self.cert))
        self.assertFalse(verify_goal(f, tuple(), 'natural', self.cert))
        self.assertFalse(verify_goal(f, None, 'natural', self.cert))

    def test_verify_goal_downgrade_and_selfcert(self):
        sub = discover(self.ws, request='prime_rep_int')
        self.assertFalse(verify_goal(_ext_ast(self.ws), [], 'natural', sub))
        bad = copy.deepcopy(self.cert)
        bad['request'] = ['prime_rep_int', self.ws]
        self.assertFalse(verify(self.ws, bad))
        self.assertFalse(verify_goal(_ext_ast(self.ws), [], 'natural', bad))
        bad = copy.deepcopy(self.cert)
        bad['statement'] = None
        self.assertFalse(verify_goal(_ext_ast(self.ws), [], 'natural', bad))

    def test_full_requires_statement_and_shape(self):
        self.assertIsNone(discover(self.ws))
        self.assertIsNone(discover(
            self.ws, goal='exists a b c d. a^2+b^2+c^2+d^2=7'))
        self.assertIsNone(discover([1, 2], goal=_goal(self.ws)))
        cert = discover(self.ws, goal=_goal(self.ws), given='n>=0')
        self.assertTrue(verify(self.ws, cert))


class TestMultiPathEmbed(unittest.TestCase):
    def test_five_squares_via_embedding(self):
        stats = {}
        cert = discover([1] * 5, goal=_goal([1] * 5),
                        compose_max_nodes=20000, stats=stats)
        self.assertIsNotNone(cert, stats)
        self.assertTrue(verify([1] * 5, cert))
        rules = [nd['rule'] for nd in cert['nodes']]
        self.assertTrue(any(r.startswith('embed') for r in rules), rules)

    def test_five_squares_without_embed_fails(self):
        caps = {'compose', 'collision', 'balance', 'direct', 'trivial',
                'zero', 'range_lemma'}
        self.assertIsNone(discover([1] * 5, goal=_goal([1] * 5),
                                   capabilities=caps,
                                   compose_max_nodes=20000))

    def test_permuted_embedding_mapping(self):
        cert = discover([2, 1, 1, 1, 1], goal=_goal([2, 1, 1, 1, 1]),
                        compose_max_nodes=20000)
        self.assertIsNotNone(cert)
        self.assertTrue(verify([2, 1, 1, 1, 1], cert))
        embeds = [nd for nd in cert['nodes'] if nd['rule'].startswith('embed')]
        self.assertTrue(embeds)
        self.assertEqual(embeds[-1]['mapping'], [1, 2, 3, 4])
        self.assertEqual(embeds[-1]['sub_weights'], [1, 1, 1, 1])

    def test_embed_prime_route(self):
        cert = discover([1] * 5, request='prime_rep_int',
                        compose_max_nodes=20000)
        self.assertIsNotNone(cert)
        self.assertTrue(verify([1] * 5, cert))
        self.assertIn('embed_prime', [nd['rule'] for nd in cert['nodes']])

    def test_embed_disabled_by_budget(self):
        self.assertIsNone(discover([1] * 5, goal=_goal([1] * 5),
                                   embed_max_attempts=0,
                                   compose_max_nodes=20000))


class TestCapabilityDifferences(unittest.TestCase):
    def test_range_lemma_disable_breaks_prime_route(self):
        caps = {'compose', 'collision', 'balance', 'embed', 'direct',
                'trivial', 'zero'}
        self.assertIsNone(discover([1, 1, 1, 1], request='prime_rep_int',
                                   capabilities=caps))
        self.assertIsNone(discover([1, 1, 1, 1], goal=_goal([1, 1, 1, 1]),
                                   capabilities=caps))

    def test_compose_disable_breaks_closure(self):
        caps = {'collision', 'balance', 'embed', 'direct', 'trivial',
                'zero', 'range_lemma'}
        self.assertIsNone(discover([1, 1, 1, 1], goal=_goal([1, 1, 1, 1]),
                                   capabilities=caps))

    def test_const_capability_switching(self):
        # trivial 与 direct 任一可用即可得 rep_const_2；两者皆禁则失败
        self.assertIsNotNone(discover([2, 2], request='rep_const_2',
                                      capabilities={'trivial'}))
        self.assertIsNotNone(discover([2, 2], request='rep_const_2',
                                      capabilities={'direct'}))
        self.assertIsNone(discover([2, 2], request='rep_const_2',
                                   capabilities={'zero'}))
        self.assertIsNone(discover([1, 1, 1, 1], request='rep_const_1',
                                   capabilities={'zero'}))

    def test_balance_instance_cannot_impersonate(self):
        ws = [1, 1, 1, 1]
        inst = bal_check.instance_certificate(ws, [3, 3, 2, 2], 2, n=13)
        self.assertTrue(bal_check.verify(ws, inst))  # 单独为真
        stats = {}
        self.assertIsNone(discover(ws, request='balance_bound',
                                   supplied={'balance_bound': inst},
                                   stats=stats))
        self.assertEqual(stats.get('reason'), 'balance_instance_not_generic')


class TestGraphTamperSplitAtoms(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ws = [1, 1, 1, 1]
        cls.cert = discover(cls.ws, goal=_goal(cls.ws))
        assert cls.cert is not None and verify(cls.ws, cls.cert)

    def _node(self, cert, rule):
        return next(nd for nd in cert['nodes'] if nd['rule'] == rule)

    def test_remove_each_atom(self):
        for rule in ('compose_fact', 'mul_closed', 'div_quotient',
                     'balance_fact', 'k_not_dvd_prime', 'strict_descent',
                     'collision_fact', 'prime_rep', 'sign_return'):
            cert = copy.deepcopy(self.cert)
            cert['nodes'] = [nd for nd in cert['nodes'] if nd['rule'] != rule]
            self.assertFalse(verify(self.ws, cert), rule)

    def test_dep_order_and_cross_form(self):
        cert = copy.deepcopy(self.cert)
        nd = self._node(cert, 'strict_descent')
        nd['deps'] = list(reversed(nd['deps']))
        self.assertFalse(verify(self.ws, cert))
        cert = copy.deepcopy(self.cert)
        self._node(cert, 'mul_closed')['conclusion'] = ['mul_closed', [1, 1, 1]]
        self.assertFalse(verify(self.ws, cert))
        cert = copy.deepcopy(self.cert)
        nd = self._node(cert, 'div_quotient')
        nd['deps'] = [self._node(cert, 'collision_fact')['id']]
        self.assertFalse(verify(self.ws, cert))

    def test_leaf_and_statement_tamper(self):
        cert = copy.deepcopy(self.cert)
        self._node(cert, 'compose_fact')['cert']['lambda'][0] = 9
        self.assertFalse(verify(self.ws, cert))
        cert = copy.deepcopy(self.cert)
        ast = cert['statement']['goal_ast']
        while ast['kind'] in ('forall', 'exists', 'imp'):
            ast = ast['body'] if ast['kind'] != 'imp' else ast['right']
        ast['poly']['aa'] = '2'
        self.assertFalse(verify(self.ws, cert))
        cert = copy.deepcopy(self.cert)
        cert['statement']['goal_text'] = cert['statement']['goal_text'].replace(
            'a^2', '2*a^2', 1)
        self.assertFalse(verify(self.ws, cert))
        cert = copy.deepcopy(self.cert)
        cert['statement']['domain'] = 'integer'
        self.assertFalse(verify(self.ws, cert))

    def test_embed_mapping_tamper(self):
        ws = [2, 1, 1, 1, 1]
        cert = discover(ws, goal=_goal(ws), compose_max_nodes=20000)
        self.assertIsNotNone(cert)
        emb = [nd for nd in cert['nodes'] if nd['rule'].startswith('embed')][-1]
        for mutate in (
                lambda nd: nd.update(mapping=[0, 1, 2, 3]),
                lambda nd: nd.update(mapping=[1, 1, 2, 3]),
                lambda nd: nd.update(mapping=[1, 2, 3, 9]),
                lambda nd: nd.update(mapping=[1.0, 2, 3, 4]),
                lambda nd: nd.update(sub_weights=[1, 1, 1, 2]),
                lambda nd: nd.update(sub_weights=[1, 1, 1, 1, 1],
                                     mapping=[0, 1, 2, 3, 4])):
            bad = copy.deepcopy(cert)
            nd = [x for x in bad['nodes'] if x['rule'].startswith('embed')][-1]
            mutate(nd)
            self.assertFalse(verify(ws, bad), nd)


class TestBudgets(unittest.TestCase):
    def test_over_budget_cases(self):
        ws = [1, 1, 1, 1]
        self.assertIsNone(discover(ws, goal=_goal(ws), max_nodes=2))
        self.assertIsNone(discover(ws, request='compose',
                                   compose_max_nodes=1))
        self.assertIsNone(discover(ws, request='prime_rep_int',
                                   collision_max_candidates=0))
        self.assertIsNone(discover([2, 2], request='rep_const_2',
                                   capabilities={'direct'},
                                   direct_max_candidates=0))

    def test_bad_budgets_raise(self):
        with self.assertRaises(ValueError):
            discover([1, 1], request='compose', capabilities={'magic'})
        with self.assertRaises(ValueError):
            discover([1, 1], request='compose', embed_max_attempts=-1)


class TestDeterminism(unittest.TestCase):
    def test_same_plan_twice(self):
        a = discover([1, 1, 1, 1], request='prime_rep_int')
        b = discover([1, 1, 1, 1], request='prime_rep_int')
        self.assertEqual(a, b)

    def test_checker_independence_source(self):
        import pathlib
        src = (pathlib.Path(__file__).resolve().parents[1]
               / 'descent' / 'qrep_check.py').read_text(encoding='utf-8')
        self.assertNotIn('qrep_search', src)
        for line in src.splitlines():
            if line.startswith('from .') or line.startswith('import '):
                self.assertNotIn('_search', line, line)


class TestTimeoutAndStatementStrict(unittest.TestCase):
    def test_zero_slice_no_raise_for_leaf_searches(self):
        from unittest import mock
        from descent import qrep_search
        for req in ('collision_all', 'compose', 'balance_bound'):
            with mock.patch.object(qrep_search._Planner, '_slice',
                                   lambda self: 0.0):
                stats = {}
                cert = qrep_search.discover([1, 1, 1, 1], request=req,
                                            stats=stats)
            self.assertIsNone(cert, req)
            self.assertEqual(stats.get('reason'), 'time_budget_exceeded', req)

    def test_leaf_time_budget_coordination(self):
        with self.assertRaises(ValueError):
            discover([1, 1, 1, 1], request='collision_all',
                     leaf_time_budget_s=601)
        cert = discover([1, 1, 1, 1], request='collision_all',
                        leaf_time_budget_s=5, time_budget_s=30)
        self.assertIsNotNone(cert)
        self.assertTrue(verify([1, 1, 1, 1], cert))

    def test_forged_given_text_without_goal_text_rejected(self):
        ws = [1, 1, 1, 1]
        cert = discover(ws, goal_ast=_ext_ast(ws))
        self.assertIsNotNone(cert)
        self.assertIsNone(cert['statement']['goal_text'])
        self.assertTrue(verify(ws, cert))
        self.assertTrue(verify_goal(_ext_ast(ws), [], 'natural', cert))
        bad = copy.deepcopy(cert)
        bad['statement']['given_text'] = 'n>=999'
        self.assertFalse(verify(ws, bad))
        self.assertFalse(verify_goal(_ext_ast(ws), [], 'natural', bad))
        ok = copy.deepcopy(cert)
        ok['statement']['given_text'] = ''
        self.assertTrue(verify(ws, ok))

    def test_embedded_ast_must_be_canonical_json(self):
        ws = [1, 1, 1, 1]
        cert = discover(ws, goal=_goal(ws), given='n>=0')
        self.assertTrue(verify(ws, cert))
        bad = copy.deepcopy(cert)
        bad['statement']['goal_ast'] = _ext_ast(ws)  # AST 对象冒充 JSON
        self.assertFalse(verify(ws, bad))
        bad = copy.deepcopy(cert)
        ast = bad['statement']['goal_ast']
        while ast['kind'] in ('forall', 'exists'):
            ast = ast['body']
        ast['poly']['aa'] = 1  # 整数冒充有理数字符串
        self.assertFalse(verify(ws, bad))
        bad = copy.deepcopy(cert)
        ast = bad['statement']['goal_ast']
        while ast['kind'] in ('forall', 'exists'):
            ast = ast['body']
        ast['modulus'] = 0.0  # 浮点冒充整数
        self.assertFalse(verify(ws, bad))
        bad = copy.deepcopy(cert)
        from descent.qformula import parse_given
        bad['statement']['given_ast'] = parse_given('n>=0')  # 对象元素
        self.assertFalse(verify(ws, bad))


if __name__ == '__main__':
    unittest.main()
