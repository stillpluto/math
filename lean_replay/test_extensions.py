"""新重放路径的真实编译、原题绑定及伪证测试。"""
import json
import shutil
import subprocess
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

from descent.qsearch import prove
from descent.unified import prove_unified
from .check import check, run_lean, translate
from .tactics import IMPORTS, ROOT_LEMMAS


def request(goal, domain, given='', *, discovery=False):
    if discovery:
        result = prove(goal, given, domain, discovery=True)
    else:
        result = prove_unified(goal, given, domain)
    if result['status'] == 'unknown':
        raise AssertionError((goal, result['stats']))
    return dict(goal=goal, given=given, domain=domain, certificate=result['certificate'])


class BindingTests(unittest.TestCase):
    def test_witness_and_eigen_are_checked(self):
        for field, value in [('eigen', 'y\n#eval 1'), ('witness', {'': '3'})]:
            query = request('forall n. exists m. m=n+1', 'integer')
            node = query['certificate']['proof']['tree']
            (node if field == 'eigen' else node['proof'])[field] = value
            self.assertEqual(check(query)['status'], 'rejected')

    def test_missing_induction_branch(self):
        query = archived('c')
        query['certificate']['proof']['tree']['base'].pop()
        self.assertEqual(check(query)['status'], 'rejected')

    def test_unsupported_never_promoted(self):
        cert = json.loads((FIXTURES / 'kernel-api.json').read_text())
        query = dict(cert, certificate=cert)
        del query['proof']
        self.assertEqual(check(query)['status'], 'unsupported')

    def test_shift_requires_valid_factor(self):
        query = request('y^2!=x^3+7', 'integer', discovery=True)
        node = query['certificate']['proof']['tree']
        while node['rule'] == 'forall_intro':
            node = node['proof']
        node['factor_a'][''] = '5'
        with patch('lean_replay.check.run_lean') as lean:
            self.assertEqual(check(query)['status'], 'rejected')
            lean.assert_not_called()

    def test_independent_imports_and_raw_goal(self):
        program = """
import sys
from lean_replay.check import translate
from descent.plancheck import verify_tree
from descent.proofplan import verify_tree as public_verify
assert public_verify is verify_tree
goal = 'forall x. x*x=x^2'
proof = dict(kind='proved', tree=dict(rule='forall_intro', eigen='a',
    proof=dict(rule='atom', evidence=dict(method='identity'))))
args = dict(goal=goal, given='', domain='real')
src = translate(dict(args, certificate=dict(args, proof=proof)))
assert 'x_x * x_x' in src and 'x_x ^ 2' in src
for name in ['qsearch', 'proofengine', 'ntkernel', 'bidir', 'unified', 'qrefute', 'qwitnesses']:
    assert 'descent.' + name not in sys.modules, name
"""
        subprocess.run([sys.executable, '-c', program], check=True)


FIXTURES = Path(__file__).resolve().parents[1] / 'tests' / 'fixtures'


def archived(letter):
    cert = json.loads((FIXTURES / f'rec-{letter}-api.proof.json').read_text())
    return dict(goal=cert['goal'], given='', domain='natural', certificate=cert)


@unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
class CompilationTests(unittest.TestCase):
    def compile_cases(self, queries):
        # 单次编译降低启动开销。逐项检查完整定理和公理列表，拒绝漏项。
        header = IMPORTS + ROOT_LEMMAS if queries[0]['certificate']['proof'].get('kind') == 'roots' else IMPORTS
        parts = [header]
        for i, query in enumerate(queries):
            src = translate(query, name=f'cert_{i}')
            self.assertTrue(src.startswith(header), src)
            parts.append(src.removeprefix(header))
        result = run_lean('\n'.join(parts), timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn('sorry', result.stdout)
        for i in range(len(queries)):
            self.assertRegex(result.stdout, rf'(?m)^cert_{i}[ (]')
            self.assertRegex(result.stdout, rf"(?m)^'cert_{i}' (depends on axioms: \[(propext|Classical\.choice|Quot\.sound|, )+\]|does not depend on any axioms)$")

    def test_integer_square_hint_clears_denominators(self):
        # 展开式本身不含平方底。整数除法会丢掉非整的交叉项。
        goal = 'forall x,y. 9*x^4+4*y^2>=12*x^2*y'
        square = dict(poly={'aa': '1/2', 'b': '-1/3'}, coeff='36')
        evidence = dict(method='combination', terms=[], squares=[square], offset='0')
        node = dict(rule='atom', evidence=evidence)
        for v in ('b', 'a'):
            node = dict(rule='forall_intro', eigen=v, proof=node)
        args = dict(goal=goal, given='', domain='integer')
        cert = dict(args, proof=dict(kind='proved', tree=node))
        self.compile_cases([dict(args, certificate=cert)])

    def test_product_order_uses_equation_and_square(self):
        # 由 x³=y³，原式乘 2 是 2(x-2y)² 加上两倍等式差。
        args = dict(goal='x^3+x^2+4*y^2>=y^3+4*x*y', given='x^3=y^3', domain='real')
        y, z = {'': '2'}, {'xx': '2', 'xy': '-8', 'yy': '8'}
        square = dict(poly={'x': '1', 'y': '-2'}, coeff='2')
        y_ev = dict(kind='combination', terms=[], squares=[], offset='2')
        z_ev = dict(kind='combination', terms=[], squares=[square], offset='0')
        tree = dict(rule='product_order', y=y, z=z, product_terms=[dict(ref=0, coeff='2')],
                    y_sign=dict(poly=y, op='>', evidence=y_ev),
                    z_sign=dict(poly=z, op='>=', evidence=z_ev))
        cert = dict(args, proof=dict(kind='proved', tree=tree))
        self.compile_cases([dict(args, certificate=cert)])

    def test_nested_product_order(self):
        from descent.qdirection import _product_node
        from descent.qformula import parse_given

        given = 'x>=2;y>=3;z>=5'
        factors = [(g.p, False, [dict(ref=i, coeff='1')])
                   for i, g in enumerate(parse_given(given))]
        tree, _, _ = _product_node(factors)
        goal = 'x*y*z+6*z+10*y+15*x>=5*x*y+3*x*z+2*y*z+30'
        args = dict(goal=goal, given=given, domain='real')
        cert = dict(args, proof=dict(kind='proved', tree=tree))
        query = dict(args, certificate=cert)
        self.compile_cases([query])
        # 仅改变右侧常数。即使预检放行，Lean 仍须按原目标拒绝。
        query['goal'] = cert['goal'] = goal.replace('+30', '+31')
        with patch('descent.qcheck.verify', return_value=True):
            outcome = check(query)
        self.assertEqual((outcome['status'], outcome.get('stage')), ('rejected', 'lean'))

    def test_python_cannot_authorize_a_false_witness(self):
        query = request('forall n. exists m. m=n+1', 'integer')
        query['certificate']['proof']['tree']['proof']['witness'] = {'': '3'}
        with patch('descent.qcheck.verify', return_value=True):
            outcome = check(query)
        self.assertEqual((outcome['status'], outcome.get('stage')), ('rejected', 'lean'))

    def test_square_divisor(self):
        for query in [request('y^2!=x^3+7', 'integer'),
                      request('a*b!=y^2+z^2', 'positive', '4|a-3;gcd(y,z)=1')]:
            result = check(query)
            self.assertEqual(result.get('verdict'), 'PROVED', result)

    def test_lean_recomputes_shift_from_original_equation(self):
        query = request('y^2!=x^3+7', 'integer')
        # x=1, y=3 满足改写后的等式，沿用旧因式无法重放。
        query['goal'] = query['certificate']['goal'] = 'y^2!=x^3+8'
        with patch('descent.qcheck.verify', return_value=True):
            result = check(query)
        self.assertEqual((result['status'], result.get('stage')), ('rejected', 'lean'), result)

    def test_roots(self):
        from tests.test_qroots import (PROD2_GOAL, PROD2_GIVEN, PROD3_GOAL, PROD3_GIVEN,
                                       PYTH_GOAL, PYTH_GIVEN)
        self.compile_cases([request(g, 'positive', h) for g,h in [
            (PROD2_GOAL, PROD2_GIVEN), (PROD3_GOAL, PROD3_GIVEN), (PYTH_GOAL, PYTH_GIVEN)]])

    def test_gcd_and_divisibility_under_conjunction(self):
        from benchmarks.diophantine_benchmark import PROBLEMS
        problem = PROBLEMS[0]
        self.compile_cases([request(problem['goal'], problem['domain'],
                                    '\n'.join(problem['given']), discovery=True)])

    def test_deduction(self):
        self.compile_cases([
            request('∀x. ∃y. y=x+1 ∧ y>x', 'integer'),
            request('exists y. y>0 and y*y=p*p', 'real', 'p!=0', discovery=True),
            request('exists y. y>a and y<b', 'real', 'b<=a', discovery=True),
            request('forall n. n^4+n^2>=2*n^3', 'integer'),
            request('x^2+y^2+1!=4*x*y', 'positive'),
            request('exists x: exists y: a*x+b*y=d', 'integer', 'gcd(a,b)=d'),
            request('gcd(a,b)|c', 'integer', 'a*x+b*y=c'),
            request('a=1 or b=1', 'integer', 'is_prime(p); p=a*b; a>0; b>0', discovery=True),
            request('x^2+y^2!=n', 'integer', '4|n-3', discovery=True),
            request('x^2!=n', 'integer', '3|n-2'),
        ])

    def test_induction(self):
        def case(goal, tree):
            args = dict(goal=goal, domain='natural', given='')
            proof = dict(kind='proved', tree=tree)
            return dict(args, certificate=dict(args, proof=proof))
        self.compile_cases([
            archived('c'), archived('f'),
            case('forall n. exists w. w=n', dict(rule='recursive_witness', mode='radix',
                 k=2, base=[[0]], steps=[[[0, 2, 0]], [[1, 2, 0]]])),
            case('forall n. exists w. 2*w=n^2+n', dict(rule='difference_induction',
                 k=1, branches=[[[0, 1, 1]]])),
            case('forall n. exists w. n>=w*w and w*w+2*w+1>n',
                 dict(rule='interval_induction', index=[0, 1, 2], rows=[[0, 1]])),
        ])

    def test_order_sign_and_multiplier(self):
        from descent.proofengine import prove_proposition
        from tests.phase5_data import CASES
        queries = []
        for name in ('nn_schur3', 'nn_cube_product', 'fact_deep_hole_lower_bound'):
            case = next(c for c in CASES if c['name'] == name)
            args = {k: case[k] for k in ('goal', 'given', 'domain')}
            queries.append(dict(args, certificate=prove_proposition(**args)['certificate']))
        self.compile_cases(queries)
        branches = queries[0]['certificate']['proof']['branches']
        branches.pop(next(iter(branches)))
        self.assertEqual(check(queries[0])['status'], 'rejected')

    def test_algebra(self):
        self.compile_cases([
            request('x^2!=2*y^2', 'positive'),
            request('x^4*y^2+x^2*y^4+1>=3*x^2*y^2', 'real'),
            request('x^2+y^2>=2', 'real', 'x*y=1,x>=0,y>=0'),
        ])
