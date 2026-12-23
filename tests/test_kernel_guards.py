"""内核守卫：多字符/gcd/整除/否定整除/is_prime 展开的公开入口对齐，
以及 qsearch 的 ∀∃ 独立预算熔断、低阶多项式快速预判与反例语义。

独立性：所有 proved 证书均经 proofcheck/qcheck 重放，篡改与伪造
反例必须被拒绝；预算熔断与快速预判只产生 UNKNOWN，永不冒充反例。
"""
import json
import unittest
from fractions import Fraction
from math import gcd as _math_gcd

from descent import proofcheck, qcheck, qformula, qsearch, whitelist
from descent.unified import prove_unified

# 两侧 Exists 各需 8/9 个候选（左 (n+1) 第 8 位、右 (n-1) 第 9 位），
# 全局计数 17；exists_budget=9 时每节点独立计数均达标，=8 时右节点熔断。
_TWO_EXISTS = '(exists k. k^2=(n+1)^2) and (exists m. m^2=(n-1)^2)'


def _tamper_first_rule(cert):
    cert = json.loads(json.dumps(cert))

    def walk(node):
        if isinstance(node, dict):
            if 'rule' in node:
                node['rule'] = 'bogus_rule'
                return True
            return any(walk(v) for v in node.values())
        if isinstance(node, list):
            return any(walk(v) for v in node)
        return False

    assert walk(cert['proof'])
    return cert


def _find_rule(cert, rule):
    cert = json.loads(json.dumps(cert))

    def walk(node):
        if isinstance(node, dict):
            if node.get('rule') == rule:
                return node
            for v in node.values():
                got = walk(v)
                if got is not None:
                    return got
        elif isinstance(node, list):
            for v in node:
                got = walk(v)
                if got is not None:
                    return got
        return None

    node = walk(cert['proof'])
    assert node is not None, rule
    return cert, node


def _eval_bounded(f, env, domain):
    """在有界值域上求值一阶公式（含 Predicate），供翻译语义冒烟测试。"""
    if domain == 'positive':
        vals = list(range(1, 8))
    elif domain == 'natural':
        vals = list(range(0, 8))
    else:
        vals = list(range(-7, 8))

    def value(poly):
        total = Fraction(0)
        for k, coeff in poly.items():
            term = coeff
            for ch in k:
                term *= env[ch]
            total += term
        return total

    def ev(g):
        if isinstance(g, qformula.Atom):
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
                return lhs.denominator == 1 and int(lhs) % g.modulus == 0
            raise AssertionError(g.op)
        if isinstance(g, qformula.Predicate):
            args = [int(value(p)) for p in g.polys]
            if g.name == 'gcd':
                return _math_gcd(args[0], args[1]) == args[2]
            if g.name == 'divides':
                return args[1] == 0 if args[0] == 0 else args[1] % args[0] == 0
            raise AssertionError(g.name)
        if isinstance(g, qformula.FalseF):
            return False
        if isinstance(g, qformula.Not):
            return not ev(g.sub)
        if isinstance(g, qformula.And):
            return ev(g.left) and ev(g.right)
        if isinstance(g, qformula.Or):
            return ev(g.left) or ev(g.right)
        if isinstance(g, qformula.Imp):
            return (not ev(g.left)) or ev(g.right)
        if isinstance(g, (qformula.ForAll, qformula.Exists)):
            out, missing = [], g.var not in env
            for v in vals:
                env[g.var] = Fraction(v)
                out.append(ev(g.body))
            if missing:
                del env[g.var]
            return all(out) if isinstance(g, qformula.ForAll) else any(out)
        raise AssertionError(g)

    return ev(f)


class TestGcdDividesSyntax(unittest.TestCase):
    """gcd(a,b)|c 与 !(gcd(a,b)|c) 的一阶翻译：零零、捕获与否定组合。"""

    def test_translation_shape_and_roundtrip(self):
        f = qformula.parse_formula('gcd(a,b)|c')
        self.assertIsInstance(f, qformula.Or)
        self.assertIsInstance(f.right, qformula.Exists)
        fresh = f.right.var
        self.assertNotIn(fresh, ('a', 'b', 'c'))
        self.assertEqual(qformula.formula_from_json(
            json.loads(json.dumps(qformula.formula_to_json(f)))), f)
        self.assertEqual(qformula.parse_formula('!(gcd(a,b)|c)'),
                         qformula.Not(f))
        self.assertEqual(qformula.parse_formula('not (gcd(a,b)|c)'),
                         qformula.Not(f))

    def test_capture_avoidance_and_renaming(self):
        # 外层绑定与被除数中的同名字母不得被翻译的新鲜变量捕获。
        f = qformula.parse_formula('forall d. gcd(a,b)|d')
        self.assertEqual(f.var, 'd')
        self.assertNotEqual(f.body.right.var, 'd')
        self.assertEqual(set(qformula.free_vars(f)), {'a', 'b'})
        def exists_vars(f):
            out = [f.var] if isinstance(f, qformula.Exists) else []
            for c in qformula.children(f):
                out.extend(exists_vars(c))
            return out

        for text, forbidden in (('gcd(a,b)|d', set('abd')),
                                ('gcd(d,b)|c', set('dbc')),
                                ('exists d. gcd(a,d)|c', set('acd'))):
            with self.subTest(text=text):
                g = qformula.parse_formula(text)
                translated = [v for v in exists_vars(g)
                              if v not in forbidden]
                self.assertEqual(len(translated), 1)
        # 多字符变名下新鲜变量不与映射后的参数字母冲突。
        mapping = qformula.variable_mapping('gcd(quantity,other)|total')
        g = qformula.parse_formula('gcd(quantity,other)|total')
        self.assertNotIn(g.right.var, set(mapping.values()))

    def test_rejections_not_extended(self):
        for text in ('gcd(a,b)|c=d', 'gcd(a,b)+1|c', '2*gcd(a,b)|c',
                     'gcd(a,b)>1', 'c|gcd(a,b)'):
            with self.assertRaises(ValueError, msg=text):
                qformula.parse_formula(text)

    def test_semantics_integer_and_natural(self):
        f = qformula.parse_formula('gcd(a,b)|c')
        neg = qformula.parse_formula('!(gcd(a,b)|c)')
        cases = {(0, 0, 0): True, (0, 0, 5): False, (6, 4, 8): True,
                 (6, 4, 5): False, (0, 5, 10): True, (0, 5, 3): False,
                 (-6, 4, 8): True, (5, 0, 0): True}
        for domain in ('integer', 'natural'):
            for (a, b, c), expected in cases.items():
                if domain == 'natural' and min(a, b, c) < 0:
                    continue
                env = {'a': Fraction(a), 'b': Fraction(b), 'c': Fraction(c)}
                with self.subTest(domain=domain, case=(a, b, c)):
                    self.assertEqual(_eval_bounded(f, dict(env), domain),
                                     expected)
                    self.assertEqual(_eval_bounded(neg, dict(env), domain),
                                     not expected)

    def test_semantics_positive_zero_zero(self):
        # 正整数域中参数多项式可同时为零：gcd(0,0)=0，须靠零支处理，
        # 纯 ∃d（d 为正）翻译会在此误判。
        f = qformula.parse_formula('gcd(x-y,z-w)|u-v')
        base = {'x': 7, 'y': 1, 'z': 5, 'w': 1, 'u': 9, 'v': 1}  # gcd(6,4)|8
        cases = [
            (dict(base), True),
            (dict(base, u=6), False),                    # gcd(6,4)|5
            ({'x': 2, 'y': 2, 'z': 3, 'w': 3, 'u': 5, 'v': 5}, True),   # 0|0
            ({'x': 2, 'y': 2, 'z': 3, 'w': 3, 'u': 6, 'v': 5}, False),  # 0|1
        ]
        for vals, expected in cases:
            env = {k: Fraction(v) for k, v in vals.items()}
            with self.subTest(vals=vals):
                self.assertEqual(_eval_bounded(f, dict(env), 'positive'),
                                 expected)

    def test_public_entry_positive_and_zero(self):
        for goal, given, domain in (
                ('gcd(a,b)|c', 'gcd(a,b)=t;c=t*k', 'integer'),
                ('gcd(a,b)|c', 'gcd(a,b)=2;c=6', 'integer'),
                ('gcd(a,b)|c', 'a=0;b=0;c=0', 'integer'),
                ('gcd(a,b)|c', 'a=0;b=0;c=0', 'natural'),
                ('gcd(a,b)|c', 'a=0;b=0;c=0', 'positive'),
                ('gcd(x-y,x-y)|(x-x)', 'x=y;x>=1', 'positive')):
            with self.subTest(goal=goal, given=given, domain=domain):
                result = qsearch.prove(goal, given=given, domain=domain,
                                       time_budget=6.0)
                self.assertEqual(result['status'], 'proved', result['stats'])
                self.assertTrue(qcheck.verify(
                    goal, result['certificate'], given=given, domain=domain))

    def test_public_entry_multichar_and_capture(self):
        result = prove_unified('gcd(quantity,other)|total',
                               'gcd(quantity,other)=result;total=result*copy',
                               'integer', time_budget=6.0)
        self.assertEqual(result['status'], 'proved', result['stats'])
        cert = json.loads(json.dumps(result['certificate']))
        self.assertTrue(proofcheck.verify(
            'gcd(quantity,other)|total', cert,
            'gcd(quantity,other)=result;total=result*copy', 'integer'))
        # 外层绑定 d 时新鲜变量须避开 d（捕获回归）。
        result = qsearch.prove('forall d. gcd(a,b)|c',
                               given='gcd(a,b)=t;c=t*k;d>=0',
                               domain='integer', time_budget=6.0)
        self.assertEqual(result['status'], 'proved', result['stats'])
        self.assertTrue(qcheck.verify('forall d. gcd(a,b)|c',
                                      result['certificate'],
                                      given='gcd(a,b)=t;c=t*k;d>=0',
                                      domain='integer'))

    def test_negation_premise_and_soundness(self):
        # 否定整除作为前提：与 gcd(a,b)=t、c=t*k 矛盾，可推出任意结论；
        # 证书经独立重放，篡改前提后必须被拒。
        goal = 'a>=0'
        given = '!(gcd(a,b)|c);gcd(a,b)=t;c=t*k'
        result = qsearch.prove(goal, given=given, domain='integer',
                               time_budget=6.0)
        self.assertEqual(result['status'], 'proved', result['stats'])
        cert = json.loads(json.dumps(result['certificate']))
        self.assertTrue(qcheck.verify(goal, cert, given=given,
                                      domain='integer'))
        with self.assertRaises(ValueError):
            qcheck.verify(goal, _tamper_first_rule(cert), given=given,
                          domain='integer')
        # 假的否定命题不得被证出（搜索完备性限制下只 UNKNOWN）。
        result = qsearch.prove('!(gcd(6,4)|4)', domain='integer',
                               time_budget=6.0)
        self.assertEqual(result['status'], 'unknown')
        self.assertIsNone(result['certificate'])


class TestPredicateAlignmentPublicEntry(unittest.TestCase):
    def replay_unified(self, goal, given='', domain='integer'):
        result = prove_unified(goal, given, domain, time_budget=6.0)
        self.assertEqual(result['status'], 'proved', result['stats'])
        cert = json.loads(json.dumps(result['certificate']))
        self.assertTrue(proofcheck.verify(goal, cert, given, domain))
        return cert

    def test_multichar_quantifiers(self):
        goal = 'forall quantity. exists copy. copy=quantity+1'
        cert = self.replay_unified(goal)
        with self.assertRaises(ValueError):
            proofcheck.verify(goal, _tamper_first_rule(cert), '', 'integer')
        with self.assertRaises(ValueError):
            proofcheck.verify(goal.replace('quantity', 'other'), cert, '', 'integer')

    def test_gcd_projection_multichar(self):
        goal, given = 'result|quantity', 'gcd(quantity,other)=result'
        cert = self.replay_unified(goal, given)
        tampered, node = _find_rule(cert, 'gcd_divides')
        self.assertEqual(node['index'], 0)
        node['index'] = 1
        with self.assertRaises(ValueError):
            proofcheck.verify(goal, tampered, given, 'integer')

    def test_divides_variable_and_constant(self):
        for goal, given in (('exists quotient. dividend=divisor*quotient',
                             'divisor|dividend'),
                            ('3|b', 'b=3*k')):
            with self.subTest(goal=goal):
                result = qsearch.prove(goal, given=given, domain='integer',
                                       time_budget=6.0)
                self.assertEqual(result['status'], 'proved', result['stats'])
                cert = json.loads(json.dumps(result['certificate']))
                self.assertTrue(qcheck.verify(goal, cert, given=given,
                                              domain='integer'))
                with self.assertRaises(ValueError):
                    qcheck.verify(goal, _tamper_first_rule(cert), given=given,
                                  domain='integer')

    def test_not_divides_bang_public_entry(self):
        goal = '!(a | y^2+z^2)'
        given = '4|a-3;a>0;gcd(y,z)=1'
        cert = self.replay_unified(goal, given, 'positive')
        # 前提模数改成 4|a-1 时结论可被 a=1 推翻，原证书必须被拒。
        with self.assertRaises(ValueError):
            proofcheck.verify(goal, cert, '4|a-1;a>0;gcd(y,z)=1', 'positive')

    def test_is_prime_expansion_public_entry(self):
        goal = ('prime_qty>1 and forall u,v. '
                '(u>0 and v>0 and prime_qty=u*v => u=1 or v=1)')
        given = 'is_prime(prime_qty)'
        cert = self.replay_unified(goal, given)
        with self.assertRaises(ValueError):
            proofcheck.verify(goal.replace('prime_qty>1', 'prime_qty>2'),
                              cert, given, 'integer')

    def test_pure_letter_implicit_preserved(self):
        # 原纯字母连写 xy 在旧命题层仍是 x*y，不得被多字符变量词法吞并。
        self.assertFalse(qformula.is_quantified('xy>=0'))
        from descent.statement import parse_problem
        prob = parse_problem('xy>=0', 'x>=0;y>=0', 'integer')
        self.assertEqual(prob.goal.fact.p, {'xy': Fraction(1)})
        cert = self.replay_unified('xy>=0', 'x>=0;y>=0')
        with self.assertRaises(ValueError):
            proofcheck.verify('xy>=0', _tamper_first_rule(cert),
                              'x>=0;y>=0', 'integer')

    def test_old_implicit_multiplication_preserved(self):
        # 旧命题层仍把连写按乘法解析（2xy = 2*x*y），走原证明入口。
        self.assertFalse(qformula.is_quantified('2xy>=0'))
        self.assertEqual(qformula.parse_formula('2x*y>=0'),
                         qformula.parse_formula('2*x*y>=0'))
        cert = self.replay_unified('2xy>=0', 'x>=0;y>=0')
        with self.assertRaises(ValueError):
            proofcheck.verify('2xy>=0', _tamper_first_rule(cert),
                              'x>=0;y>=0', 'integer')

    def test_qroots_path_preserved(self):
        goal = ('exists big,small. leg=big^2-small^2 and even_leg=2*big*small '
                'and hyp=big^2+small^2 and big>small>0')
        given = 'leg^2+even_leg^2=hyp^2;gcd(leg,even_leg)=1;4|even_leg'
        cert = self.replay_unified(goal, given, 'positive')
        self.assertIn('ROOTS', whitelist.rules_used(cert['proof']))
        del cert['proof']['order']
        with self.assertRaises(ValueError):
            proofcheck.verify(goal, cert, given, 'positive')


class TestIsPrimeExpandedDefinitions(unittest.TestCase):
    """is_prime 前提/目标与展开因子定义全称的各种形状（不限常数、不限同形）。"""

    EXPANDED = ('p>1 and forall u,v. '
                '(u>0 and v>0 and p=u*v => u=1 or v=1)')

    def prove_q(self, goal, given='', domain='integer'):
        result = qsearch.prove(goal, given=given, domain=domain,
                               time_budget=6.0)
        self.assertEqual(result['status'], 'proved', result['stats'])
        cert = json.loads(json.dumps(result['certificate']))
        self.assertTrue(qcheck.verify(goal, cert, given=given, domain=domain))
        return cert

    def test_prime_premise_to_expanded_goal_variants(self):
        cases = [
            # 展开目标：绑定名、合取次序、全称次序、因子书写次序均可变
            ('p>1 and forall s,t. (s>0 and t>0 and p=s*t => s=1 or t=1)',
             'is_prime(p)'),
            ('forall u,v. (u>0 and v>0 and p=u*v => u=1 or v=1) and p>1',
             'is_prime(p)'),
            ('p>1 and forall v,u. (u>0 and v>0 and p=u*v => u=1 or v=1)',
             'is_prime(p)'),
            ('forall u,v. (u>0 and v>0 and p=v*u => u=1 or v=1)',
             'is_prime(p)'),
            # 仅全称部分（无 p>1 合取支）、具体变量名实例化形态
            ('forall u,v. (u>0 and v>0 and p=u*v => u=1 or v=1)',
             'is_prime(p)'),
            ('forall a,b. (a>0 and b>0 and p=a*b => a=1 or b=1)',
             'is_prime(p)'),
            # 非单变元的素数论证多项式
            ('forall u,v. (u>0 and v>0 and a*b=u*v => u=1 or v=1)',
             'is_prime(a*b);a>0;b>0'),
        ]
        for goal, given in cases:
            with self.subTest(goal=goal):
                self.prove_q(goal, given)

    def test_expanded_premise_to_is_prime(self):
        cases = [
            ('is_prime(p)', self.EXPANDED),
            ('is_prime(p)',
             'p>1 and forall s,t. (s>0 and t>0 and p=s*t => s=1 or t=1)'),
            ('is_prime(a*b)',
             'a*b>1 and forall u,v. (u>0 and v>0 and a*b=u*v => u=1 or v=1)'),
        ]
        for goal, given in cases:
            with self.subTest(goal=goal, given=given):
                cert = self.prove_q(goal, given)
                with self.assertRaises(ValueError):
                    qcheck.verify(goal, _tamper_first_rule(cert), given=given,
                                  domain='integer')
        # 把展开定义的结论支改成 u=1∨v=2 后原证书必须被拒。
        cert = self.prove_q('is_prime(p)', self.EXPANDED)
        tampered_given = self.EXPANDED.replace('u=1 or v=1', 'u=1 or v=2')
        with self.assertRaises(ValueError):
            qcheck.verify('is_prime(p)', cert, given=tampered_given,
                          domain='integer')

    def test_expanded_premise_factor_instance(self):
        cases = [
            ('a=1 or b=1', self.EXPANDED + ';p=a*b;a>0;b>0'),
            ('b=1 or a=1', self.EXPANDED + ';p=a*b;a>0;b>0'),
            # 裸全称前提（无 p>1 合取支，p>1 另行给出）
            ('a=1 or b=1',
             'forall u,v. (u>0 and v>0 and p=u*v => u=1 or v=1);p=a*b;a>0;b>0;p>1'),
            # 定义结论支次序交换
            ('a=1 or b=1',
             'p>1 and forall u,v. (u>0 and v>0 and p=u*v => v=1 or u=1);p=a*b;a>0;b>0'),
        ]
        for goal, given in cases:
            with self.subTest(goal=goal, given=given):
                cert = self.prove_q(goal, given)
                with self.assertRaises(ValueError):
                    qcheck.verify(goal, _tamper_first_rule(cert), given=given,
                                  domain='integer')

    def test_expanded_premise_contradiction(self):
        cert = self.prove_q('not (p=a*b)',
                            self.EXPANDED + ';p=a*b;a>1;b>1')
        with self.assertRaises(ValueError):
            qcheck.verify('not (p=a*b)', cert,
                          given=self.EXPANDED + ';p=a*b;a>0;b>0',
                          domain='integer')


class TestExistsBudget(unittest.TestCase):
    def test_independent_exists_budget(self):
        result = qsearch.prove(_TWO_EXISTS, domain='integer', time_budget=5.0,
                                exists_budget=9)
        self.assertEqual(result['status'], 'proved', result['stats'])
        self.assertEqual(result['stats']['candidates'], 17)
        self.assertEqual(result['stats']['exists_nodes'], 2)
        self.assertEqual(result['stats']['reasons']['exists_budget'], 0)
        self.assertTrue(qcheck.verify(_TWO_EXISTS, result['certificate'],
                                      given='', domain='integer'))
        # 每节点上限收紧到 8：左节点（含第 8 个候选）仍可达，右节点在第 9 个
        # 候选前本地熔断；这是搜索失败（UNKNOWN），不是反例。
        result = qsearch.prove(_TWO_EXISTS, domain='integer', time_budget=5.0,
                                exists_budget=8)
        self.assertEqual(result['status'], 'unknown')
        self.assertIsNone(result['certificate'])
        self.assertGreaterEqual(result['stats']['reasons']['exists_budget'], 1)

    def test_global_budgets_preserved(self):
        goal = 'forall x. exists y,z. y^3+z^3=x'
        result = qsearch.prove(goal, witness_budget=5)
        self.assertEqual((result['status'], result['stats']['candidates'],
                          result['stats']['reason']),
                         ('unknown', 5, 'witness_budget'))
        self.assertEqual(result['stats']['reasons']['witness_budget'], 1)
        result = qsearch.prove(goal, node_budget=2)
        self.assertEqual((result['status'], result['stats']['nodes'],
                          result['stats']['reason']),
                         ('unknown', 2, 'node_budget'))
        self.assertEqual(result['stats']['reasons']['node_budget'], 1)

    def test_invalid_exists_budget(self):
        for bad in (0, -1, 2.5, True):
            with self.subTest(exists_budget=bad):
                result = qsearch.prove('exists k. k>=0', exists_budget=bad)
                self.assertEqual(result['status'], 'unknown')
                self.assertIsNone(result['certificate'])
                self.assertTrue(result['stats']['reason'].startswith('拒绝'))

    def test_quantifier_subtree_cap_independent_of_globals(self):
        # 交替量词子树累计节点硬限在 _tick 落地：放大全局预算不能解除它。
        huge = dict(node_budget=100000, witness_budget=100000)
        result = qsearch.prove(_TWO_EXISTS, domain='integer', time_budget=5.0,
                                quantifier_budget=3, **huge)
        self.assertEqual(result['status'], 'unknown')
        self.assertIsNone(result['certificate'])
        self.assertGreaterEqual(result['stats']['reasons']['quantifier_budget'], 1)
        # 子树上限放宽后同一命题仍可证（未放弃已有可解题），默认值为独立常量。
        result = qsearch.prove(_TWO_EXISTS, domain='integer', time_budget=5.0,
                                quantifier_budget=50, **huge)
        self.assertEqual(result['status'], 'proved', result['stats'])
        self.assertEqual(result['stats']['quantifier_budget'], 50)
        result = qsearch.prove(_TWO_EXISTS, domain='integer', time_budget=5.0,
                                **huge)
        self.assertEqual(result['status'], 'proved', result['stats'])
        self.assertEqual(result['stats']['quantifier_budget'], 256)

    def test_enlarged_budgets_unsolvable_witness(self):
        # 无多项式见证（整数平方根）时，即使全局预算放大也只能 UNKNOWN，
        # 不得冒充反例；候选计数仍受单节点独立上限约束。
        result = qsearch.prove(
            'forall a,b,c,d. exists k. k^2<=a and a<(k+1)^2',
            domain='natural', time_budget=10.0,
            node_budget=100000, witness_budget=100000)
        self.assertEqual(result['status'], 'unknown')
        self.assertIsNone(result['certificate'])
        self.assertLessEqual(result['stats']['candidates'], 48)
        self.assertTrue(result['stats']['reason'].startswith('unknown'))

    def test_invalid_quantifier_budget(self):
        for bad in (0, -1, 1.5, True):
            with self.subTest(quantifier_budget=bad):
                result = qsearch.prove('exists k. k>=0',
                                       quantifier_budget=bad)
                self.assertEqual(result['status'], 'unknown')
                self.assertIsNone(result['certificate'])
                self.assertTrue(result['stats']['reason'].startswith('拒绝'))

    def test_unified_wires_exists_budget(self):
        proved = prove_unified(_TWO_EXISTS, '', 'integer', time_budget=5.0,
                               exists_budget=9)
        self.assertEqual(proved['status'], 'proved', proved['stats'])
        self.assertEqual(proved['stats']['candidates'], 17)
        broken = prove_unified(_TWO_EXISTS, '', 'integer', time_budget=5.0,
                               exists_budget=8)
        self.assertEqual(broken['status'], 'unknown')
        self.assertGreaterEqual(broken['stats']['reasons']['exists_budget'], 1)
        capped = prove_unified(_TWO_EXISTS, '', 'integer', time_budget=5.0,
                               quantifier_budget=3,
                               node_budget=100000, witness_budget=100000)
        self.assertEqual(capped['status'], 'unknown')
        self.assertGreaterEqual(capped['stats']['reasons']['quantifier_budget'], 1)


class TestQuickRejectSemantics(unittest.TestCase):
    def test_low_degree_quick_reject_unknown_not_disproved(self):
        # 原意隔离：默认入口现由 interval_induction 补救闭合（见下例），
        # 关闭 invariants 后主搜索的原精确断言逐字成立：12 个低阶候选
        # 全部被小值预判淘汰，未进入递归搜索（nodes=2），失败见证不
        # 构成反例。
        goal = '∀n. ∃k. k^2<=n and n<(k+1)^2'
        result = qsearch.prove(goal, domain='natural', time_budget=5.0,
                               invariants=False)
        self.assertEqual(result['status'], 'unknown')
        self.assertIsNone(result['certificate'])
        # 12 个低阶候选全部被小值预判淘汰，未进入递归搜索（nodes=2）。
        self.assertEqual(result['stats']['reasons']['quick_reject'], 12)
        self.assertEqual(result['stats']['nodes'], 2)
        self.assertEqual(result['stats']['invariants']['reason'], 'disabled')

    def test_low_degree_default_entry_proved_by_interval_induction(self):
        # 同一公式的默认入口：主搜索快速预判不变（quick_reject=12、
        # nodes=2），随后 interval_induction 路线闭合且证书经
        # qcheck 独立重放。其等价常态形式的精确覆盖（含轨道篡改细节）
        # 见 tests/test_qinvsearch.py 的 SQRT_GOAL 用例，此处不重复。
        goal = '∀n. ∃k. k^2<=n and n<(k+1)^2'
        result = qsearch.prove(goal, domain='natural', time_budget=5.0)
        self.assertEqual(result['status'], 'proved', result['stats'])
        self.assertIsNotNone(result['certificate'])
        self.assertEqual(result['certificate']['proof']['tree']['rule'],
                         'interval_induction')
        self.assertIs(qcheck.verify(goal, result['certificate'],
                                     domain='natural'), True)
        self.assertEqual(result['stats']['reasons']['quick_reject'], 12)
        self.assertEqual(result['stats']['nodes'], 2)

    def test_degree_parity_reject_symbolic(self):
        # k^2=n 无多项式见证：2·deg(w) 为偶而 deg(n)=1，符号幂次预判
        # 排除非平凡次数候选，常数候选由小值采样排除；仍只是 UNKNOWN。
        result = qsearch.prove('exists k. k^2=n', given='n>=0',
                               domain='natural', time_budget=5.0)
        self.assertEqual(result['status'], 'unknown')
        self.assertIsNone(result['certificate'])
        self.assertGreaterEqual(result['stats']['reasons']['degree_reject'], 1)
        self.assertGreaterEqual(result['stats']['reasons']['quick_reject'], 1)
        # 可解的幂次见证不被符号预判误伤。
        result = qsearch.prove('exists k. k=n^2', given='n>=0',
                               domain='natural', time_budget=5.0)
        self.assertEqual(result['status'], 'proved', result['stats'])
        self.assertTrue(qcheck.verify('exists k. k=n^2',
                                      result['certificate'],
                                      given='n>=0', domain='natural'))

    def test_polynomial_witness_failure_not_disproof(self):
        result = qsearch.prove('∀n. ∃k. k^2=n', domain='natural',
                               time_budget=5.0)
        self.assertEqual(result['status'], 'unknown')
        self.assertIsNone(result['certificate'])

    def test_counterexample_replay_and_tamper(self):
        result = qsearch.prove('forall x. x>=1', domain='integer',
                               time_budget=5.0)
        self.assertEqual(result['status'], 'disproved', result['stats'])
        cert = json.loads(json.dumps(result['certificate']))
        self.assertTrue(qcheck.verify('forall x. x>=1', cert, given='',
                                      domain='integer'))
        cert['proof']['env']['x'] = '1'
        with self.assertRaises(ValueError):
            qcheck.verify('forall x. x>=1', cert, given='', domain='integer')

    def test_fake_counterexample_rejected(self):
        goal = '∀n. ∃k. k^2<=n and n<(k+1)^2'
        cert = {'goal': goal, 'given': '', 'domain': 'natural',
                'proof': {'kind': 'counterexample', 'env': {'n': '2'}}}
        with self.assertRaises(ValueError):
            qcheck.verify(goal, cert, given='', domain='natural')


if __name__ == '__main__':
    unittest.main()
