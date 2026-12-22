"""从未闭合叶子提出候选。验收使用原始命题与独立核验器。"""
from copy import deepcopy
import unittest

from descent import ntcheck
from descent.plan_witness import verify_witness
from descent.refine import refine, verify_fact


def partial(givens, target, domains, derived=()):
    node = dict(id=0, kind='goal', goal=target, context=givens, domains=domains,
                children=[], status='partial', derived=list(derived))
    return dict(root=0, nodes=[node], status='partial', givens=givens,
                target=target, domains=domains)


class RefineTests(unittest.TestCase):
    def test_merge_two_nontrivial_dependencies(self):
        a, b, two = {'x': '1'}, {'y': '1'}, {'': '2'}
        domains = dict(x='int', y='int')
        target = dict(kind='gcd_eq', a=a, b=b, value=two)
        givens = [dict(kind='gcd_dvd', a=a, b=b, bound=two),
                  dict(kind='congruent', expr=a, modulus=4, residue=0),
                  dict(kind='congruent', expr=b, modulus=6, residue=0)]
        args = givens, target, domains
        result = refine(*args, partial(*args))
        self.assertEqual(result['status'], 'proved')
        self.assertEqual(len(result['lemmas']), 2)
        cert = result['certificate']
        self.assertTrue(verify_fact(*args, cert))
        bad = deepcopy(cert)
        refs = bad['steps'][-1]['premises']
        refs[2] = refs[1]
        with self.assertRaises(ntcheck.InvalidProof):
            verify_fact(*args, bad)
        with self.assertRaises(ntcheck.InvalidProof):
            verify_fact(givens, dict(target, value={'': '1'}), domains, cert)

    def test_parity_and_budget(self):
        args = ([dict(kind='eq', poly={'x': '1', 'y': '-1', '': '-1'})],
                dict(kind='exactly_one_divides', prime=2, exprs=[{'x': '1'}, {'y': '1'}]),
                dict(x='int', y='int'))
        tree = partial(*args)
        result = refine(*args, tree, time_budget=0)
        self.assertEqual(result['status'], 'unknown')
        self.assertEqual(len(result['unresolved']), 2)
        result = refine(*args, tree)
        self.assertTrue(verify_fact(*args, result['certificate']))

    def test_local_fact_does_not_become_a_given(self):
        args = ([dict(kind='eq', poly={'x': '1', 'y': '-1'})],
                dict(kind='false'), dict(x='int', y='posint'))
        claim = dict(kind='not_both_divides', prime=2, exprs=[{'x': '1'}, {'y': '1'}])
        tree = partial(*args, derived=[claim, dict(claim, exprs=[{'z': '1'}, {'y': '1'}])])
        result = refine(*args, tree, time_budget=0.5)
        self.assertEqual(result['unresolved'], [claim])
        self.assertEqual(result['lemmas'], [])
        self.assertEqual(result['status'], 'unknown')
        self.assertIsNone(result['certificate'])

    def test_bad_context_or_false_closure_rejected(self):
        args = ([dict(kind='eq', poly={'x': '1'})], dict(kind='false'), dict(x='int'))
        tree = partial(*args)
        with self.assertRaises(ValueError):
            refine(*args, dict(tree, domains={'x': 'posint'}))
        tree['nodes'][0]['status'] = 'proved'
        with self.assertRaises(ValueError):
            refine(*args, tree)

    def test_counterexample_first(self):
        args = ([dict(kind='eq', poly={'xx': '1', 'yy': '2', 'zz': '-4'})],
                dict(kind='false'), dict(x='posint', y='posint', z='posint'))
        result = refine(*args, partial(*args))
        self.assertEqual(result['status'], 'disproved')
        self.assertTrue(verify_witness(*args, result['certificate']))
