"""通用算术语法层：多字符编码、数论谓词、链式比较、多变量量词与一阶展开。"""
import json
import unittest
from dataclasses import FrozenInstanceError
from fractions import Fraction

from descent import qformula as q


def _mono(v):
    return {v: Fraction(1)}


def _eval_ground(f, env, domain, bound=14):
    """在有界整数点上求值闭公式（仅供展开的语义冒烟测试，范围覆盖所选小值）。"""
    if domain == 'integer':
        vals = list(range(-bound, bound + 1))
    elif domain == 'natural':
        vals = list(range(0, bound + 1))
    else:
        vals = list(range(1, bound + 1))

    def value(poly):
        total = Fraction(0)
        for k, coeff in poly.items():
            term = coeff
            for ch in k:
                term *= env[ch]
            total += term
        return total

    def ev(g):
        if isinstance(g, q.Atom):
            lhs = value(g.p)
            if g.op == '=':
                return lhs == 0
            if g.op == '!=':
                return lhs != 0
            if g.op == '>=':
                return lhs >= 0
            if g.op == '>':
                return lhs > 0
            if g.op == '|':
                return lhs % g.modulus == 0
            raise AssertionError(g.op)
        if isinstance(g, q.FalseF):
            return False
        if isinstance(g, q.Not):
            return not ev(g.sub)
        if isinstance(g, q.And):
            return ev(g.left) and ev(g.right)
        if isinstance(g, q.Or):
            return ev(g.left) or ev(g.right)
        if isinstance(g, q.Imp):
            return (not ev(g.left)) or ev(g.right)
        if isinstance(g, (q.ForAll, q.Exists)):
            results = []
            for v in vals:
                env[g.var] = Fraction(v)
                results.append(ev(g.body))
            del env[g.var]
            return all(results) if isinstance(g, q.ForAll) else any(results)
        raise AssertionError(f'展开结果不应含 Predicate 等节点：{g!r}')

    return ev(f)


def _ground_value(pred, values, domain):
    f = q.expand_predicate(pred, domain)
    for var, val in values.items():
        f = q.subst(f, var, {'': Fraction(val)})
    return _eval_ground(f, {}, domain)


class TestCompileContext(unittest.TestCase):
    def test_shared_mapping_reserves_single_letters(self):
        goal, given, mapping = q.compile_context(
            'exists foo_bar1: foo_bar1>x1+a', 'x1>=1; bar=foo_bar1')
        self.assertEqual(mapping['a'], 'a')
        self.assertNotEqual(mapping['foo_bar1'], 'a')
        self.assertNotEqual(mapping['foo_bar1'], mapping['x1'])
        self.assertEqual(len(set(mapping.values())), len(mapping))
        # 编码文本在同一词法环境下可解析，且 goal/given 中的同名指向同一字母
        gf = q.parse_formula(goal)
        given_fs = q.parse_given(given)
        self.assertIn(mapping['foo_bar1'], q.all_vars(gf))
        self.assertIn(mapping['foo_bar1'], q.all_vars(given_fs[-1]))
        self.assertIn(mapping['x1'], q.free_vars(given_fs[0]))

    def test_multi_never_takes_later_single_letter(self):
        _, _, mapping = q.compile_context('foo+a=b', '')
        self.assertNotEqual(mapping['foo'], 'a')
        self.assertEqual(mapping['a'], 'a')
        self.assertEqual(mapping['b'], 'b')

    def test_keywords_and_known_functions_preserved(self):
        goal, given, mapping = q.compile_context(
            'forall x1: exists y_2: gcd(x1,y_2)=t and is_prime(x1)', 'not false')
        self.assertIn('forall', goal)
        self.assertIn('exists', goal)
        self.assertIn('gcd(', goal)
        self.assertIn('is_prime(', goal)
        self.assertIn('and', goal)
        self.assertNotIn('x1', goal)
        self.assertNotIn('y_2', goal)
        f = q.parse_formula(goal)
        self.assertIsInstance(f.body.body.left, q.Predicate)

    def test_unknown_function_rejected(self):
        for text in ('foo(x)=1', 'sin(x)=0', 'foo_bar(x)=1', 'sqrt(x)>=0'):
            with self.assertRaises(ValueError, msg=text):
                q.compile_context(text, '')
            with self.assertRaises(ValueError, msg=text):
                q.parse_formula(text)

    def test_compile_given_list_and_none(self):
        goal, given, mapping = q.compile_context('foo>=0', ['foo>=1', 'bar>=foo'])
        self.assertEqual(len(given.splitlines()), 2)
        self.assertIn('foo', mapping)
        goal2, given2, _ = q.compile_context('x>=0', None)
        self.assertEqual((goal2, given2), ('x>=0', ''))

    def test_non_text_rejected(self):
        with self.assertRaises(ValueError):
            q.compile_context(None, '')
        with self.assertRaises(ValueError):
            q.compile_context('x>=0', 3)


class TestParseMultiChar(unittest.TestCase):
    def test_single_parse_mapping_accessors(self):
        encoded, _, mapping = q.compile_context('exists foo_bar: foo_bar>=x1', '')
        f = q.parse_formula(encoded)
        self.assertNotEqual(mapping['foo_bar'], mapping['x1'])
        self.assertFalse(hasattr(q, '_LAST_MAPPING'))
        self.assertFalse(hasattr(q, 'last_parse_mapping'))
        self.assertEqual(q.variable_mapping('exists foo_bar: foo_bar>=x1'), mapping)
        self.assertEqual(q.free_vars(f), (mapping['x1'],))
        self.assertEqual(q.all_vars(f)[0], mapping['foo_bar'])
        # 单独 parse_formula 对同一文本内部编码一致
        self.assertEqual(q.parse_formula('exists foo_bar: foo_bar>=x1'), f)

    def test_forall_xy_is_one_variable(self):
        f = q.parse_formula('forall xy: y=x')
        self.assertIsInstance(f, q.ForAll)
        self.assertNotIn(f.var, ('x', 'y'))
        self.assertEqual(q.free_vars(f), ('x', 'y'))

    def test_multi_quantifiers(self):
        for text in ('∃u,v. u=v', 'forall x y: x>=y', 'exists x y. x=y',
                     '∀x y. x=y', 'forall x, y: x=y'):
            f = q.parse_formula(text)
            self.assertEqual(len(q.bound_vars(f)), 2, text)
        self.assertEqual(q.bound_vars(q.parse_formula('∃u,v. u=v')), ('u', 'v'))
        # 无终止符时不吞正文首变量
        f = q.parse_formula('forall x y=x')
        self.assertEqual(q.bound_vars(f), ('x',))
        self.assertEqual(q.free_vars(f), ('y',))

    def test_duplicate_binder_rejected(self):
        for text in ('forall x x: x=x', 'exists u,u. u=u', 'forall x: forall x y: x=y'):
            with self.assertRaises(ValueError, msg=text):
                q.parse_formula(text)

    def test_chained_comparisons(self):
        f = q.parse_formula('a>b>0')
        self.assertIsInstance(f, q.And)
        self.assertEqual(f.left.op, '>')
        self.assertEqual(f.right.p, {'b': Fraction(1)})
        f2 = q.parse_formula('a>=b>=0')
        self.assertIsInstance(f2, q.And)
        f3 = q.parse_formula('0<a<b<c')
        self.assertIsInstance(f3, q.And)
        self.assertIsInstance(f3.left, q.And)
        # 单比较仍是 Atom 而非 And 套娃
        self.assertIsInstance(q.parse_formula('a>b'), q.Atom)
        self.assertIsInstance(q.parse_formula('a>b>0>=-1'), q.And)

    def test_old_implicit_multiplication_preserved(self):
        # 单字母连写的隐式乘法仍相乘（旧量化层行为）
        self.assertEqual(q.parse_formula('2x*y>=0'), q.parse_formula('2*x*y>=0'))
        # xy 无空格连写在新词法下是一个多字符变量名，而非 x*y；
        # is_quantified 对它返回 False，旧命题层仍可按乘法解析（见路由测试）。
        _, _, mapping = q.compile_context('2xy>=0', '')
        f = q.parse_formula('2xy>=0')
        self.assertEqual(q.free_vars(f), (mapping['xy'],))
        self.assertEqual(q.formula_to_json(f)['kind'], 'atom')


class TestPredicate(unittest.TestCase):
    def test_factory_polys_hash_immutable(self):
        p = q.predicate('gcd', {'a': 1}, {'b': 1}, {'t': 1})
        self.assertEqual(p.name, 'gcd')
        self.assertEqual(p.polys, ({'a': Fraction(1)}, {'b': Fraction(1)}, {'t': Fraction(1)}))
        self.assertEqual(hash(p), hash(q.predicate('gcd', {'a': 1}, {'b': 1}, {'t': 1})))
        self.assertEqual({p}, {q.Predicate('gcd', ({'a': 1}, {'b': 1}, {'t': 1}))})
        with self.assertRaises(FrozenInstanceError):
            p.name = 'divides'
        copied = p.polys
        copied[0]['a'] = Fraction(99)
        self.assertEqual(p.polys[0], {'a': Fraction(1)})

    def test_factory_rejects_bad_name_and_arity(self):
        with self.assertRaises(ValueError):
            q.predicate('lcm', {'a': 1}, {'b': 1})
        with self.assertRaises(ValueError):
            q.predicate('is_prime', {'a': 1}, {'b': 1})
        with self.assertRaises(ValueError):
            q.predicate('divides', {'a': 1})
        with self.assertRaises(ValueError):
            q.Predicate('bogus', ())

    def test_parse_forms(self):
        g1 = q.parse_formula('gcd(a,b)=t')
        g2 = q.parse_formula('t=gcd(a,b)')
        self.assertEqual(g1, g2)
        self.assertEqual(g1.name, 'gcd')
        self.assertEqual(len(g1.polys), 3)
        self.assertEqual(q.parse_formula('is_prime(p+1)').name, 'is_prime')
        d = q.parse_formula('d|c')
        self.assertEqual(d, q.predicate('divides', _mono('d'), _mono('c')))
        dexpr = q.parse_formula('(x+1)|(y^2+1)')
        self.assertEqual(dexpr.name, 'divides')
        const = q.parse_formula('3|x+1')
        self.assertIsInstance(const, q.Atom)
        self.assertEqual((const.op, const.modulus), ('|', 3))

    def test_parse_predicate_rejections(self):
        for text in ('gcd(a,b)>1', '1<gcd(a,b)', 'gcd(a,b)=1=2', 'is_prime(x)=1',
                     'gcd(a)=1', 'is_prime(x,y)', 'gcd(a,b,c)=1', 'gcd(a,b)+1=t'):
            with self.assertRaises(ValueError, msg=text):
                q.parse_formula(text)

    def test_json_round_trip_and_tamper(self):
        for text in ('gcd(a,b)=t', 'is_prime(p)', 'd|c', 'forall x: is_prime(x) and gcd(x,6)=t'):
            f = q.parse_formula(text)
            data = json.loads(json.dumps(q.formula_to_json(f)))
            self.assertEqual(q.formula_from_json(data), f, text)

        f = q.parse_formula('is_prime(p)')
        bad = json.loads(json.dumps(q.formula_to_json(f)))
        bad['name'] = 'prime'
        with self.assertRaises(ValueError):
            q.formula_from_json(bad)
        bad2 = json.loads(json.dumps(q.formula_to_json(f)))
        bad2['args'] = bad2['args'] * 2
        with self.assertRaises(ValueError):
            q.formula_from_json(bad2)
        bad3 = json.loads(json.dumps(q.formula_to_json(f)))
        bad3['extra'] = 1
        with self.assertRaises(ValueError):
            q.formula_from_json(bad3)
        bad4 = json.loads(json.dumps(q.formula_to_json(f)))
        bad4['args'][0] = {'p': '1/0'}
        with self.assertRaises(ValueError):
            q.formula_from_json(bad4)
        bad5 = json.loads(json.dumps(q.formula_to_json(q.parse_formula('gcd(a,b)=t'))))
        bad5['args'] = bad5['args'][:1]
        with self.assertRaises(ValueError):
            q.formula_from_json(bad5)

    def test_free_all_vars_subst_prepare(self):
        f = q.parse_formula('forall x: gcd(x,y)=t')
        self.assertEqual(q.free_vars(f), ('y', 't'))
        self.assertEqual(set(q.all_vars(f)), {'x', 'y', 't'})
        substituted = q.subst(q.parse_formula('gcd(x,y)=t'), 'x', {'': Fraction(2)})
        self.assertEqual(substituted.polys[0], {'': Fraction(2)})
        # 捕获安全：替换自由 x 时内层绑定的同名/冲突变量被 alpha 改名
        captured = q.subst(q.parse_formula('forall y: gcd(x,y)=t'), 'x', _mono('y'))
        self.assertIsInstance(captured, q.ForAll)
        self.assertNotEqual(captured.var, 'y')
        self.assertEqual(q.free_vars(captured), ('y', 't'))
        # prepare 对谓词自由变量全称化
        gamma, wrapped, params, wrapped_vars = q.prepare(
            q.parse_formula('is_prime(foo)'), [])
        self.assertEqual(params, ())
        self.assertEqual(len(wrapped_vars), 1)
        self.assertIsInstance(wrapped, q.ForAll)
        self.assertTrue(isinstance(wrapped.body, q.Predicate))

    def test_check_domain(self):
        for text in ('is_prime(p)', 'gcd(a,b)=1', 'd|c', 'forall x: d|x'):
            f = q.parse_formula(text)
            with self.assertRaises(ValueError, msg=text):
                q.check_domain('real', f)
            q.check_domain('integer', f)
            q.check_domain('positive', f)

    def test_check_domain_fractional_predicate_all_domains(self):
        bad = q.predicate('divides', {'': Fraction(1, 2)}, _mono('c'))
        nested = q.Not(q.ForAll('x', bad))
        for domain in ('real', 'integer', 'natural', 'positive'):
            with self.assertRaises(ValueError, msg=domain):
                q.check_domain(domain, nested)
        # 手造 JSON 同样被 check_domain 拦下（先经 formula_from_json 构造）
        hand = {'kind': 'predicate', 'name': 'is_prime',
                'args': [{'p': '1/2'}]}
        f = q.formula_from_json(hand)
        for domain in ('real', 'integer', 'natural', 'positive'):
            with self.assertRaises(ValueError, msg=domain):
                q.check_domain(domain, f)
        with self.assertRaises(ValueError):
            q.expand_predicate(f, 'integer')

    def test_gcd_case_and_multichar_names(self):
        for text in ('GCD(a,b)=t', 'Gcd(a,b)=t', 'gcd(a,b)=t'):
            self.assertEqual(q.parse_formula(text), q.parse_formula('gcd(a,b)=t'), text)
        for text in ('IS_PRIME(p)', 'Is_Prime(p)', 'is_prime(p)'):
            self.assertEqual(q.parse_formula(text).name, 'is_prime', text)
        self.assertTrue(q.is_quantified('GCD(a,b)=1'))
        self.assertTrue(q.is_quantified('IS_PRIME(p)'))
        encoded, _, mapping = q.compile_context('GCD(foo,bar)=baz', '')
        self.assertIn('GCD(', encoded)
        self.assertEqual(set(mapping), {'foo', 'bar', 'baz'})
        # 以 gcd/is_prime 为前缀的多字符名是普通变量名，不是函数
        self.assertIn('gcd1', q.variable_mapping('gcd1>=0'))
        self.assertIn('is_prime1', q.variable_mapping('is_prime1>=0'))
        self.assertEqual(q.parse_formula('gcd1>=0').p,
                         {q.variable_mapping('gcd1>=0')['gcd1']: Fraction(1)})
        for text in ('mygcd(x)=1', 'gcd1(x)=1', 'prime(x)=1', 'isprime(x)'):
            with self.assertRaises(ValueError, msg=text):
                q.parse_formula(text)


class TestIsQuantified(unittest.TestCase):
    def test_routes(self):
        for text in ('gcd(a,b)=1', 'is_prime(p)', 'd|c', 'x1>=0', 'foo_bar>0',
                     '_x>=0', 'x>=0 and y>=0', 'x>=0∧y>=0', 'not(x=1)',
                     'forall x: x=x', '∃y. y=x'):
            self.assertTrue(q.is_quantified(text), text)

    def test_non_routes_preserve_old_parsing(self):
        for text in ('y=x+1', 'xy=z', '2xy>=0', '3|x+1', '', 'sum(k,1,n,k)>=0'):
            self.assertFalse(q.is_quantified(text), text)
        self.assertFalse(q.is_quantified(None))


class TestExpandPredicate(unittest.TestCase):
    def test_divides_semantics_integer(self):
        pred = q.predicate('divides', _mono('d'), _mono('c'))
        cases = {(2, 6): True, (2, 7): False, (-2, 6): True, (2, -6): True,
                 (-3, -6): True, (0, 0): True, (0, 5): False, (5, 0): True}
        for (dv, cv), expected in cases.items():
            self.assertEqual(_ground_value(pred, {'d': dv, 'c': cv}, 'integer'),
                             expected, (dv, cv))

    def test_divides_semantics_nonnegative_domains(self):
        pred = q.predicate('divides', _mono('d'), _mono('c'))
        for domain in ('natural', 'positive'):
            lo = 0 if domain == 'natural' else 1
            self.assertTrue(_ground_value(pred, {'d': 2, 'c': 6}, domain))
            self.assertFalse(_ground_value(pred, {'d': 3, 'c': 7}, domain))
            self.assertTrue(_ground_value(pred, {'d': 3, 'c': 0}, domain) if lo == 0 else True)
            if domain == 'natural':
                self.assertFalse(_ground_value(pred, {'d': 0, 'c': 3}, domain))
                self.assertTrue(_ground_value(pred, {'d': 0, 'c': 0}, domain))
        # 负商只能靠双新鲜变量的差表示：表达式层含两个量词
        expanded = q.expand_predicate(pred, 'natural')
        self.assertIsInstance(expanded, q.Exists)
        self.assertIsInstance(expanded.body, q.Exists)

    def test_is_prime_expansion_shape_and_capture(self):
        # p>1 ∧ ∀u,v. (u>0 ∧ v>0 ∧ p=u*v ⇒ u=1 ∨ v=1)，u/v 为避开自由变量与 avoid 的新鲜字母
        pred = q.predicate('is_prime', _mono('a'))
        expanded = q.expand_predicate(pred, 'integer', avoid=('b',))
        self.assertIsInstance(expanded, q.And)
        self.assertEqual(expanded.left.op, '>')
        self.assertEqual(expanded.left.p, {'a': Fraction(1), '': Fraction(-1)})
        self.assertIsInstance(expanded.right, q.ForAll)
        u = expanded.right.var
        self.assertIsInstance(expanded.right.body, q.ForAll)
        v = expanded.right.body.var
        self.assertNotIn(u, ('a', 'b'))
        self.assertNotIn(v, ('a', 'b', u))
        imp = expanded.right.body.body
        self.assertIsInstance(imp, q.Imp)
        self.assertIsInstance(imp.right, q.Or)
        self.assertEqual(q.free_vars(expanded), ('a',))
        # 自由变量就是 a、b 时两个量词都须避开它们
        expanded2 = q.expand_predicate(q.predicate('is_prime', {'a': Fraction(1), 'b': Fraction(1)}), 'integer')
        bound = q.bound_vars(expanded2)
        self.assertEqual(len(bound), 2)
        self.assertTrue(set(bound).isdisjoint({'a', 'b'}))
        self.assertEqual(set(q.free_vars(expanded2)), {'a', 'b'})

    def test_is_prime_semantics(self):
        pred = q.predicate('is_prime', _mono('p'))
        for domain in ('integer', 'natural', 'positive'):
            for val, expected in ((2, True), (3, True), (4, False), (9, False),
                                  (1, False), (0, False) if domain != 'positive' else (1, False),
                                  (-7, False) if domain == 'integer' else (7, True)):
                self.assertEqual(_ground_value(pred, {'p': val}, domain), expected, (domain, val))

    def test_gcd_semantics(self):
        pred = q.predicate('gcd', _mono('a'), _mono('b'), _mono('t'))
        cases = {(6, 4, 2): True, (6, 4, 1): False, (6, 4, 3): False,
                 (12, 8, 4): True, (-6, 4, 2): True, (6, -4, 2): True,
                 (0, 5, 5): True, (5, 0, 5): True, (0, 0, 0): True,
                 (0, 0, 1): False, (6, 4, -2): False, (7, 5, 1): True}
        for (av, bv, tv), expected in cases.items():
            self.assertEqual(_ground_value(pred, {'a': av, 'b': bv, 't': tv}, 'integer'),
                             expected, (av, bv, tv))
        self.assertTrue(_ground_value(pred, {'a': 6, 'b': 4, 't': 2}, 'positive'))
        self.assertTrue(_ground_value(pred, {'a': 0, 'b': 5, 't': 5}, 'natural'))
        self.assertFalse(_ground_value(pred, {'a': 0, 'b': 0, 't': 3}, 'natural'))

    def test_expand_rejections_and_capture_avoidance(self):
        with self.assertRaises(ValueError):
            q.expand_predicate(q.predicate('is_prime', _mono('p')), 'real')
        with self.assertRaises(ValueError):
            q.expand_predicate(q.predicate('is_prime', _mono('p')), 'bogus')
        with self.assertRaises(ValueError):
            q.expand_predicate(q.predicate('gcd', _mono('a'), _mono('b')), 'integer')
        with self.assertRaises(ValueError):
            q.expand_predicate(q.predicate('divides', {'': Fraction(1, 2)}, _mono('c')), 'integer')
        with self.assertRaises(ValueError):
            q.expand_predicate(q.parse_formula('x=1'), 'integer')
        # avoid 与自由变量均不得被新鲜量词占用
        pred = q.predicate('divides', _mono('a'), _mono('x'))
        expanded = q.expand_predicate(pred, 'integer', avoid=('b',))
        self.assertIsInstance(expanded, q.Exists)
        self.assertNotIn(expanded.var, ('a', 'b', 'x'))
        self.assertEqual(set(q.free_vars(expanded)), {'a', 'x'})

    def test_expand_result_is_ordinary_and_json_round_trip(self):
        for pred, domain in ((q.parse_formula('gcd(a,b)=t'), 'integer'),
                             (q.parse_formula('is_prime(p)'), 'natural'),
                             (q.parse_formula('d|c'), 'positive')):
            expanded = q.expand_predicate(pred, domain)
            self.assertIsInstance(expanded, (q.And, q.Or, q.Exists))

            def walk(g):
                self.assertNotIsInstance(g, q.Predicate)
                for c in q.children(g):
                    walk(c)
            walk(expanded)
            self.assertEqual(q.formula_from_json(q.formula_to_json(expanded)), expanded)


if __name__ == '__main__':
    unittest.main()
