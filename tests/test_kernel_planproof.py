"""proofplan 核验修复回归（独立手造树变异）。

覆盖：递降 derive 顺序依赖（自假设/循环/缺失子节点拒绝、前序依赖
合法通过）、最小反例本原约化未证引理不得污染主分支、最小声明多项式/
约束/正整数域绑定、对称复用双射与域/目标/上下文不变性、sign_split
整值覆盖；并含真生成器树证书重放与篡改拒绝。
"""
import copy
import time
import unittest
from fractions import Fraction

from descent.proofcheck import encode_poly
from descent.proofplan import _Planner, _expected_branches, prove_tree, verify_tree
from tests.ntdata import eq


def ge(poly):
    return {'kind': 'ge', 'poly': encode_poly(poly)}


def _cert(givens, domains, steps, target):
    return {'givens': list(givens), 'domains': dict(domains),
            'steps': steps, 'target': target}


def _descent_tree():
    """合法顺序递降：链接由整除商替换逐步导出（像变量整数见证域），
    像方程由前序链接线性组合导出，大小关系引用前序像方程导出。"""
    eq_main = eq({'x': 1, 'y': 1, 'z': -1})
    min_fact = {'kind': 'minimal_solution', 'poly': eq_main['poly'],
                'constraints': []}
    divs = [{'kind': 'divides', 'divisor': encode_poly({'': 2}),
             'expr': encode_poly({v: 1})} for v in 'xyz']
    eqx, eqy = eq({'x': 1, '': -1}), eq({'y': 1, '': -1})
    givens = [eq_main, min_fact] + divs + [eqx, eqy]
    base = {'x': 'posint', 'y': 'posint', 'z': 'posint'}
    ext = dict(base, a='posint', b='posint', c='posint')
    wide_int = dict(base, a='int', b='int', c='int')
    link = {v: eq({v: 1, iv: -2}) for v, iv in zip('xyz', 'abc')}
    image_eq = eq({'a': 1, 'b': 1, 'c': -1})
    ge_diff = ge({'x': 1, 'y': 1, 'z': 1, 'a': -1, 'b': -1, 'c': -1, '': -1})

    def derive(nid, goal, ctx, node_domains, cert_domains, steps, target):
        return {'id': nid, 'kind': 'derive', 'goal': goal,
                'context': list(ctx), 'domains': dict(node_domains),
                'status': 'proved', 'children': [],
                'certificate': _cert(ctx, cert_domains, steps, target)}

    def quotient(new_var):
        return [{'rule': 'quotient_substitute', 'premises': [],
                 'aux': {'new_var': new_var, 'domain': 'int'}, 'fact': None}]

    ctx3 = givens + [link['x']]
    ctx4 = ctx3 + [link['y']]
    ctx5 = ctx4 + [link['z']]
    ctx6 = ctx5 + [image_eq]
    # 商链接证书：premises 指向各自的 divides 给定（下标 2/3/4）
    qx = quotient('a')[0]
    qx.update(premises=[2], fact=link['x'])
    qy = quotient('b')[0]
    qy.update(premises=[3], fact=link['y'])
    qz = quotient('c')[0]
    qz.update(premises=[4], fact=link['z'])
    image_step = {'rule': 'eq_linear_combination', 'premises': [0, 7, 8, 9],
                  'aux': {'coeffs': ['1/2', '-1/2', '-1/2', '1/2']},
                  'fact': image_eq}
    ge_steps = [
        {'rule': 'ge_of_domain', 'premises': [],
         'aux': {'poly': encode_poly({'': 1})}, 'fact': ge({'': 1})},
        {'rule': 'ge_of_ge_eq', 'premises': [11, 5], 'aux': {'sign': 1},
         'fact': ge({'x': 1})},
        {'rule': 'ge_of_ge_eq', 'premises': [12, 6], 'aux': {'sign': 1},
         'fact': ge({'x': 1, 'y': 1, '': -1})},
        {'rule': 'ge_of_ge_eq', 'premises': [13, 9], 'aux': {'sign': 1},
         'fact': ge({'x': 1, 'y': 1, 'z': 1, 'c': -2, '': -1})},
        {'rule': 'ge_of_ge_eq', 'premises': [14, 10], 'aux': {'sign': -1},
         'fact': ge_diff},
    ]
    nodes = [
        {'id': 0, 'kind': 'descent_root', 'goal': {'kind': 'false'},
         'context': list(givens), 'domains': dict(base),
         'status': 'proved', 'children': [1]},
        {'id': 1, 'kind': 'descent_close', 'goal': {'kind': 'false'},
         'context': list(givens), 'domains': dict(ext),
         'status': 'proved', 'children': [2, 3, 4, 5, 6, 7],
         'aux': {'poly': eq_main['poly'], 'vars': ['x', 'y', 'z'],
                 'image_vars': ['a', 'b', 'c']}},
        {'id': 2, 'kind': 'introduce_vars', 'goal': ge({'a': 1}),
         'context': list(givens), 'domains': dict(ext),
         'status': 'proved', 'children': [],
         'aux': {'vars': ['x', 'y', 'z'], 'image_vars': ['a', 'b', 'c']}},
        # 商见证须不在节点（外层）域中，证书内预声明为 int
        derive(3, link['x'], givens, base, wide_int, [qx], 7),
        derive(4, link['y'], ctx3, dict(base, a='int'), wide_int, [qy], 8),
        derive(5, link['z'], ctx4, dict(base, a='int', b='int'),
               wide_int, [qz], 9),
        derive(6, image_eq, ctx5, wide_int, wide_int, [image_step], 10),
        derive(7, ge_diff, ctx6, wide_int, wide_int, ge_steps, 15),
    ]
    return {'kind': 'root', 'givens': givens, 'target': {'kind': 'false'},
            'domains': base, 'root': 0, 'nodes': nodes, 'status': 'proved'}


def _minimal_pollution_tree():
    """未证 primitive_reduction 之下，主分支叶子假设 false 自证。"""
    eq_pyth = eq({'xx': 1, 'yy': 1, 'zz': -1})
    min_pyth = {'kind': 'minimal_solution', 'poly': eq_pyth['poly'],
                'constraints': []}
    ctx_main = [eq_pyth, min_pyth]
    base = {'x': 'posint', 'y': 'posint', 'z': 'posint'}
    false_goal = {'kind': 'false'}
    nodes = [
        {'id': 0, 'kind': 'minimal_counterexample', 'goal': false_goal,
         'context': [eq_pyth], 'domains': dict(base), 'status': 'proved',
         'children': [1, 3],
         'aux': {'poly': eq_pyth['poly'], 'vars': ['x', 'y', 'z'],
                 'measure': 'sum'}},
        {'id': 1, 'kind': 'primitive_reduction', 'goal': false_goal,
         'context': list(ctx_main), 'domains': dict(base),
         'status': 'open', 'children': [2]},
        {'id': 2, 'kind': 'derive', 'goal': false_goal,
         'context': list(ctx_main), 'domains': dict(base),
         'status': 'unknown', 'children': [], 'certificate': None},
        {'id': 3, 'kind': 'leaf', 'goal': false_goal,
         'context': ctx_main + [false_goal], 'domains': dict(base),
         'status': 'proved', 'children': [],
         'certificate': _cert(ctx_main + [false_goal], base, [], 2)},
    ]
    return {'kind': 'root', 'givens': [eq_pyth], 'target': false_goal,
            'domains': base, 'root': 0, 'nodes': nodes, 'status': 'proved'}


def _sym_tree(domains, goal, cert_factory, perm=None):
    eq_sum = eq({'xx': 1, 'yy': 1, '': -2})
    b_gt = ge({'x': 1, 'y': -1, '': -1})
    b_eq = eq({'x': 1, 'y': -1})
    b_lt = ge({'y': 1, 'x': -1, '': -1})

    def leaf(nid, branch):
        ctx = [eq_sum, branch]
        return {'id': nid, 'kind': 'leaf', 'goal': goal, 'context': ctx,
                'domains': dict(domains), 'status': 'proved', 'children': [],
                'certificate': cert_factory(ctx, domains)}

    nodes = [
        {'id': 0, 'kind': 'split', 'goal': goal, 'context': [eq_sum],
         'domains': dict(domains), 'status': 'proved', 'children': [1, 3, 5],
         'split': {'kind': 'sign_split',
                   'aux': {'expr': encode_poly({'x': 1, 'y': -1})}}},
        {'id': 1, 'kind': 'branch', 'goal': goal, 'context': [eq_sum, b_gt],
         'domains': dict(domains), 'status': 'proved',
         'assumption': b_gt, 'children': [2]},
        leaf(2, b_gt),
        {'id': 3, 'kind': 'branch', 'goal': goal, 'context': [eq_sum, b_eq],
         'domains': dict(domains), 'status': 'proved',
         'assumption': b_eq, 'children': [4]},
        leaf(4, b_eq),
        {'id': 5, 'kind': 'symmetry_reuse', 'goal': goal,
         'context': [eq_sum, b_lt], 'domains': dict(domains),
         'status': 'proved', 'assumption': b_lt, 'children': [],
         'aux': {'perm': perm or {'x': 'y', 'y': 'x'}, 'reuse_of': 1}},
    ]
    return {'kind': 'root', 'givens': [eq_sum], 'target': goal,
            'domains': dict(domains), 'root': 0, 'nodes': nodes,
            'status': 'proved'}


def _sym_cert(ctx, domains):
    goal = ge({'xx': 1, 'yy': 1, '': -2})
    return _cert(ctx, domains, [
        {'rule': 'ge_of_domain', 'premises': [], 'aux': {'poly': {}},
         'fact': ge({})},
        {'rule': 'ge_of_ge_eq', 'premises': [2, 0], 'aux': {'sign': 1},
         'fact': goal},
    ], 3)


def _asym_goal_cert(ctx, domains):
    return _cert(ctx, domains, [
        {'rule': 'ge_of_domain', 'premises': [], 'aux': {'poly': encode_poly({'x': 1})},
         'fact': ge({'x': 1})},
    ], 2)


class DescentOrderTests(unittest.TestCase):
    def test_sequential_preceding_dependency_accepted(self):
        ok, fully, errors = verify_tree(_descent_tree())
        self.assertTrue(ok and fully, errors)

    def test_self_assumption_rejected(self):
        tree = copy.deepcopy(_descent_tree())
        node = tree['nodes'][7]  # ge_diff derive
        node['context'] = node['context'] + [node['goal']]
        node['certificate']['givens'] = list(node['context'])
        node['certificate']['target'] = len(node['context']) - 1
        ok, fully, _ = verify_tree(tree)
        self.assertFalse(ok and fully)

    def test_forward_reference_cycle_rejected(self):
        tree = copy.deepcopy(_descent_tree())
        # 第一个 derive（link_x）引用后面的 image 目标，形成前向引用
        first = tree['nodes'][3]
        image_goal = tree['nodes'][6]['goal']
        first['context'] = first['context'] + [image_goal]
        first['certificate']['givens'] = list(first['context'])
        ok, fully, _ = verify_tree(tree)
        self.assertFalse(ok and fully)

    def test_swapped_derive_order_rejected(self):
        tree = copy.deepcopy(_descent_tree())
        children = tree['nodes'][1]['children']
        children[2], children[3] = children[3], children[2]
        ok, fully, _ = verify_tree(tree)
        self.assertFalse(ok and fully)

    def test_missing_child_rejected(self):
        tree = copy.deepcopy(_descent_tree())
        tree['nodes'][1]['children'] = tree['nodes'][1]['children'] + [999]
        ok, fully, errors = verify_tree(tree)
        self.assertFalse(ok and fully)
        self.assertTrue(any('999' in e for e in errors), errors)

    def test_child_domain_tamper_rejected(self):
        tree = copy.deepcopy(_descent_tree())
        tree['nodes'][3]['domains'] = dict(tree['nodes'][3]['domains'], x='int')
        ok, fully, _ = verify_tree(tree)
        self.assertFalse(ok and fully)


def _shadow_tree():
    """同名像变量在不同 derive 中被独立引入为不同整数见证的伪证树
    （原方程 x^2-1=0 有正整数解 x=1，命题为假）。"""
    false_goal = {'kind': 'false'}
    eq_x2m1 = eq({'xx': 1, '': -1})
    min_x2m1 = {'kind': 'minimal_solution', 'poly': eq_x2m1['poly'],
                'constraints': []}
    eq_x2a2 = eq({'xx': 1, 'aa': -1})
    eq_a2m1 = eq({'aa': 1, '': -1})
    ge_xam1 = ge({'x': 1, 'a': -1, '': -1})
    base1 = {'x': 'posint'}
    ext1 = {'x': 'posint', 'a': 'posint'}
    ctx_e = [eq_x2m1, min_x2m1]
    ctx_e2 = ctx_e + [eq_x2a2]
    c1 = _cert(ctx_e, base1, [
        {'rule': 'perfect_power_of_pow', 'premises': [],
         'aux': {'expr': encode_poly({'xx': 1}), 'power': 2,
                 'root': encode_poly({'x': 1})},
         'fact': {'kind': 'perfect_power', 'expr': encode_poly({'xx': 1}),
                  'power': 2}},
        {'rule': 'extract_root', 'premises': [2], 'aux': {'new_var': 'a'},
         'fact': eq_x2a2},
    ], 3)
    c2 = _cert(ctx_e2, ext1, [
        {'rule': 'eq_linear_combination', 'premises': [0, 2],
         'aux': {'coeffs': ['1', '-1']}, 'fact': eq_a2m1},
    ], 3)
    c3 = _cert(ctx_e, base1, [
        {'rule': 'divides_of_multiple', 'premises': [],
         'aux': {'divisor': encode_poly({'': 1}),
                 'expr': encode_poly({'x': 1, '': -1}),
                 'factor': encode_poly({'x': 1, '': -1})},
         'fact': {'kind': 'divides', 'divisor': encode_poly({'': 1}),
                  'expr': encode_poly({'x': 1, '': -1})}},
        {'rule': 'quotient_substitute', 'premises': [2],
         'aux': {'new_var': 'a'},
         'fact': eq({'x': 1, 'a': -1, '': -1})},
        {'rule': 'ge_of_domain', 'premises': [], 'aux': {'poly': {}},
         'fact': ge({})},
        {'rule': 'ge_of_ge_eq', 'premises': [4, 3], 'aux': {'sign': 1},
         'fact': ge_xam1},
    ], 5)
    nodes = [
        {'id': 0, 'kind': 'minimal_counterexample', 'goal': false_goal,
         'context': [eq_x2m1], 'domains': dict(base1), 'status': 'proved',
         'children': [1],
         'aux': {'poly': eq_x2m1['poly'], 'vars': ['x'], 'measure': 'sum'}},
        {'id': 1, 'kind': 'descent_root', 'goal': false_goal,
         'context': list(ctx_e), 'domains': dict(base1),
         'status': 'proved', 'children': [2]},
        {'id': 2, 'kind': 'descent_close', 'goal': false_goal,
         'context': list(ctx_e), 'domains': dict(ext1),
         'status': 'proved', 'children': [3, 4, 5, 6],
         'aux': {'poly': eq_x2m1['poly'], 'vars': ['x'], 'image_vars': ['a']}},
        {'id': 3, 'kind': 'introduce_vars',
         'goal': ge({'a': 1}), 'context': list(ctx_e),
         'domains': dict(ext1), 'status': 'proved', 'children': [],
         'aux': {'vars': ['x'], 'image_vars': ['a']}},
        {'id': 4, 'kind': 'derive', 'goal': eq_x2a2, 'context': list(ctx_e),
         'domains': dict(base1), 'status': 'proved', 'children': [],
         'certificate': c1},
        {'id': 5, 'kind': 'derive', 'goal': eq_a2m1, 'context': list(ctx_e2),
         'domains': dict(ext1), 'status': 'proved', 'children': [],
         'certificate': c2},
        {'id': 6, 'kind': 'derive', 'goal': ge_xam1, 'context': list(ctx_e),
         'domains': dict(base1), 'status': 'proved', 'children': [],
         'certificate': c3},
    ]
    return {'kind': 'root', 'givens': [eq_x2m1], 'target': false_goal,
            'domains': base1, 'root': 0, 'nodes': nodes, 'status': 'proved'}


class DescentBindingTests(unittest.TestCase):
    def test_shadow_reintroduction_and_missing_positivity_rejected(self):
        ok, fully, errors = verify_tree(_shadow_tree())
        self.assertFalse(ok and fully)
        self.assertTrue(any('绑定' in e for e in errors), errors)
        self.assertTrue(any('正整数性' in e for e in errors), errors)

    def test_image_var_colliding_parent_domain_rejected(self):
        eq_x = eq({'x': 1, '': -1})
        min_x = {'kind': 'minimal_solution', 'poly': eq_x['poly'],
                 'constraints': []}
        ctx = [eq_x, min_x]
        dom = {'x': 'posint', 'a': 'int'}
        nodes = [
            {'id': 0, 'kind': 'descent_root', 'goal': {'kind': 'false'},
             'context': list(ctx), 'domains': dict(dom),
             'status': 'proved', 'children': [1]},
            {'id': 1, 'kind': 'descent_close', 'goal': {'kind': 'false'},
             'context': list(ctx),
             'domains': {'x': 'posint', 'a': 'posint'},
             'status': 'proved', 'children': [2],
             'aux': {'poly': eq_x['poly'], 'vars': ['x'], 'image_vars': ['a']}},
            {'id': 2, 'kind': 'introduce_vars', 'goal': ge({'a': 1}),
             'context': list(ctx),
             'domains': {'x': 'posint', 'a': 'posint'},
             'status': 'proved', 'children': [],
             'aux': {'vars': ['x'], 'image_vars': ['a']}},
        ]
        tree = {'kind': 'root', 'givens': list(ctx),
                'target': {'kind': 'false'}, 'domains': dom, 'root': 0,
                'nodes': nodes, 'status': 'proved'}
        ok, fully, _ = verify_tree(tree)
        self.assertFalse(ok and fully)

    def test_nonlist_minimal_constraints_rejected_without_crash(self):
        tree = copy.deepcopy(_minimal_pollution_tree())
        leaf = tree['nodes'][3]
        leaf['context'][1] = dict(leaf['context'][1], constraints='bogus')
        leaf['certificate']['givens'] = list(leaf['context'])
        ok, fully, _ = verify_tree(tree)
        self.assertFalse(ok and fully)


class MinimalCounterexampleTests(unittest.TestCase):
    def test_unproved_primitive_does_not_pollute_main(self):
        ok, fully, _ = verify_tree(_minimal_pollution_tree())
        self.assertFalse(ok and fully)

    def test_minimal_poly_mismatch_rejected(self):
        tree = copy.deepcopy(_minimal_pollution_tree())
        other_min = {'kind': 'minimal_solution',
                     'poly': eq({'x': 1})['poly'], 'constraints': []}
        leaf = tree['nodes'][3]
        leaf['context'] = [tree['nodes'][0]['context'][0], other_min,
                            {'kind': 'false'}]
        leaf['certificate']['givens'] = list(leaf['context'])
        ok, fully, _ = verify_tree(tree)
        self.assertFalse(ok and fully)

    def test_minimal_aux_vars_binding_rejected(self):
        tree = copy.deepcopy(_minimal_pollution_tree())
        tree['nodes'][0]['aux']['vars'] = ['x', 'y']
        ok, fully, _ = verify_tree(tree)
        self.assertFalse(ok and fully)


class SymmetryReuseTests(unittest.TestCase):
    def test_legit_symmetric_reuse_accepted(self):
        tree = _sym_tree({'x': 'int', 'y': 'int'},
                         ge({'xx': 1, 'yy': 1, '': -2}), _sym_cert)
        ok, fully, errors = verify_tree(tree)
        self.assertTrue(ok and fully, errors)

    def test_asymmetric_domains_rejected(self):
        tree = _sym_tree({'x': 'posint', 'y': 'int'},
                         ge({'xx': 1, 'yy': 1, '': -2}), _sym_cert)
        ok, fully, _ = verify_tree(tree)
        self.assertFalse(ok and fully)

    def test_asymmetric_goal_rejected(self):
        tree = _sym_tree({'x': 'posint', 'y': 'posint'},
                         ge({'x': 1}), _asym_goal_cert)
        ok, fully, _ = verify_tree(tree)
        self.assertFalse(ok and fully)

    def test_non_bijective_perm_rejected(self):
        tree = _sym_tree({'x': 'int', 'y': 'int'},
                         ge({'xx': 1, 'yy': 1, '': -2}), _sym_cert,
                         perm={'x': 'y', 'y': 'y'})
        ok, fully, _ = verify_tree(tree)
        self.assertFalse(ok and fully)

    def test_perm_introducing_outside_var_rejected(self):
        tree = _sym_tree({'x': 'int', 'y': 'int'},
                         ge({'xx': 1, 'yy': 1, '': -2}), _sym_cert,
                         perm={'x': 'y', 'y': 'x', 'z': 'z'})
        ok, fully, _ = verify_tree(tree)
        self.assertFalse(ok and fully)

    def test_generator_symmetry_perm(self):
        deadline = time.monotonic() + 10
        asym = _Planner([eq({'xy': 1, '': 1})], {'kind': 'false'},
                        {'x': 'posint', 'y': 'int'}, deadline)
        self.assertIsNone(asym._symmetry_perm(asym.givens, asym.target))
        sym = _Planner([eq({'xx': 1, 'yy': 1, '': -2})],
                       ge({'xx': 1, 'yy': 1, '': -2}),
                       {'x': 'int', 'y': 'int'}, deadline)
        self.assertEqual(sym._symmetry_perm(sym.givens, sym.target),
                         {'x': 'y', 'y': 'x'})
        asym_goal = _Planner([], ge({'x': 1}),
                             {'x': 'posint', 'y': 'posint'}, deadline)
        self.assertIsNone(asym_goal._symmetry_perm([], ge({'x': 1})))


class SignSplitCoverageTests(unittest.TestCase):
    def test_expected_branches_integer_valued_only(self):
        branches, err = _expected_branches(
            'sign_split', {'expr': encode_poly({'x': 1})}, [], {'x': 'real'})
        self.assertIsNone(branches)
        self.assertTrue(err)
        branches, err = _expected_branches(
            'sign_split', {'expr': encode_poly({'x': Fraction(1, 2)})},
            [], {'x': 'int'})
        self.assertIsNone(branches)
        self.assertTrue(err)
        branches, err = _expected_branches(
            'sign_split', {'expr': encode_poly({'x': 1, 'y': 1})},
            [], {'x': 'int', 'y': 'real'})
        self.assertIsNone(branches)
        self.assertTrue(err)
        branches, err = _expected_branches(
            'sign_split', {'expr': encode_poly({'x': 1, 'y': 1})},
            [], {'x': 'int', 'y': 'nnint'})
        self.assertIsNone(err)
        self.assertEqual(len(branches), 3)

    def test_real_domain_sign_split_tree_rejected(self):
        goal = ge({'xx': 1, 'x': -1})
        r_dom = {'x': 'real'}
        b1, b2, b3 = (ge({'x': 1, '': -1}), eq({'x': 1}), ge({'x': -1, '': -1}))
        nodes = [
            {'id': 0, 'kind': 'split', 'goal': goal, 'context': [],
             'domains': dict(r_dom), 'status': 'proved', 'children': [1, 2, 3],
             'split': {'kind': 'sign_split',
                       'aux': {'expr': encode_poly({'x': 1})}}},
            {'id': 1, 'kind': 'branch', 'goal': goal, 'context': [b1],
             'domains': dict(r_dom), 'status': 'partial',
             'assumption': b1, 'children': []},
            {'id': 2, 'kind': 'branch', 'goal': goal, 'context': [b2],
             'domains': dict(r_dom), 'status': 'partial',
             'assumption': b2, 'children': []},
            {'id': 3, 'kind': 'branch', 'goal': goal, 'context': [b3],
             'domains': dict(r_dom), 'status': 'partial',
             'assumption': b3, 'children': []},
        ]
        tree = {'kind': 'root', 'givens': [], 'target': goal,
                'domains': r_dom, 'root': 0, 'nodes': nodes,
                'status': 'proved'}
        ok, fully, errors = verify_tree(tree)
        self.assertFalse(ok and fully)
        self.assertTrue(any('sign_split' in e for e in errors), errors)


class GenuineTreeTests(unittest.TestCase):
    def test_genuine_tree_replay_and_tamper(self):
        tree = prove_tree([eq({'xx': 1, 'yy': 1, 'zz': -3})],
                          {'kind': 'false'},
                          {'x': 'posint', 'y': 'posint', 'z': 'posint'},
                          time_budget=30)
        self.assertTrue(tree['fully_proved'])
        ok, fully, errors = verify_tree(copy.deepcopy(tree))
        self.assertTrue(ok and fully, errors)
        # 已证本原引理合法进入主分支（主叶子上下文含 coprime 引理）
        leaf = next(n for n in tree['nodes'] if n['kind'] == 'leaf')
        self.assertTrue(any(f['kind'] == 'coprime' for f in leaf['context']))
        forged = copy.deepcopy(tree)
        forged_leaf = next(n for n in forged['nodes'] if n['kind'] == 'leaf')
        forged_leaf['certificate'] = None
        ok2, fully2, _ = verify_tree(forged)
        self.assertFalse(ok2 and fully2)


if __name__ == '__main__':
    unittest.main()
