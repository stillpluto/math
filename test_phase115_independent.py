"""Independent checks against stillpluto/math 7534d37.
Place this file at the repository root, run python3 -m unittest -v test_phase115_independent.
Tests assert the desired behavior. The audited revision fails seven tests.
"""
from copy import deepcopy
import unittest
from descent.proofcheck import encode_poly, verify, InvalidProof
from descent.proofplan import verify_tree
from descent.unified import prove_unified

FLT = 'x^4+y^4!=z^4'

def cert(goal, domain, proof):
    return dict(goal=goal, domain=domain, given=[], proof=proof)

class IndependentReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.valid = prove_unified(FLT, domain='positive', time_budget=10)['certificate']

    def reject(self, c):
        with self.assertRaises(InvalidProof):
            verify(c['goal'], c, domain=c['domain'])

    def test_valid_flt4_control(self):
        self.assertIsNotNone(self.valid)
        verify(FLT, self.valid, domain='positive')

    def test_negative_denominator(self):
        # x=-1 is admissible and 1/x=-1.
        r = prove_unified('1/x>=0', 'x>=-2,x=-1', 'real', 2)
        self.assertIn(r['status'], ('unknown', 'disproved'))

    def test_descent_integer_zero_solution(self):
        c = deepcopy(self.valid)
        c['domain'] = 'integer'
        self.reject(c)

    def test_zero_equation_factor(self):
        c = deepcopy(self.valid)
        c['goal'] = '0!=0'
        c['proof']['factor'] = '0'
        self.reject(c)

    def test_leaf_cannot_assume_goal(self):
        goal = dict(kind='eq', poly=encode_poly({'x':1}))
        dom = {'x':'int'}
        root = dict(id=0, kind='goal', goal=goal, domains=dom,
                    context=[], status='proved', children=[1])
        leaf = dict(id=1, kind='leaf', goal=goal, domains=dom,
                    context=[goal], status='proved', children=[],
                    certificate=dict(givens=[goal], steps=[], domains=dom, target=0))
        tree = dict(givens=[], domains=dom, target=goal, root=0, nodes=[root,leaf])
        self.assertFalse(verify_tree(tree)[1])

    def test_empty_valuation_partition(self):
        # x=1 solves the assumed equation.
        x = encode_poly({'x':1})
        eq = dict(kind='eq',poly=encode_poly({'x':1,'':-1}))
        steps = [dict(rule='nonzero_of_posint_coeff',premises=[],
                      aux=dict(poly=x),fact=dict(kind='nonzero',poly=x)),
                 dict(rule='case_false',premises=[1],
                      aux=dict(prime=2,modulus=0,branches={},expr=x),fact=dict(kind='false'))]
        nt = dict(givens=[eq],domains={'x':'posint'},steps=steps,target=2)
        self.reject(cert('x!=1','positive',dict(rule='nt_kernel',kernel_cert=nt)))

    def test_split_cannot_restrict_unrelated_variable(self):
        # x=0, y=-1 contradicts the claim.
        cases = [dict(pattern=k,new_var='t',subst=encode_poly(s),
                      domains={'t':'nnint','y':'nnint'},child=dict(rule='coeff',multiplier=None))
                 for k,s in [('pos',{'t':1}),('neg',{'t':-1,'':-1})]]
        self.reject(cert('x^2+y>=0','integer',
                         dict(rule='case_split',split='sign_int',var='x',cases=cases)))

    def test_all_sum_components_must_be_checked(self):
        c = deepcopy(self.valid)
        def change(n):
            if 'action' not in n:
                return 0
            a = n['action']
            if a[0] == 'MIN':
                chains = {'A':a[2], 'x':[['bad','<','wrong']]}
                n['action'] = ['MIN',a[1],chains,dict(kind='sum',vars=['A','x'])]
                return 1
            return sum(change(v) for v in n['branches'].values())
        self.assertGreater(change(c['proof']['cert']['tree']),0)
        self.reject(c)

if __name__ == '__main__':
    unittest.main()
