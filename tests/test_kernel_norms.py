import json
import unittest
from copy import deepcopy
from dataclasses import replace
from itertools import product
from math import gcd

from descent.algebra import Equation, Term, parse, var
from descent.check import _check_norm, verify, verify_norm_local
from descent.facts import RULES, Coprime, InvalidProof, Record, State
from descent.forms import Form, PrimeTo, Representation, Value
from descent.normring import build_local_proof, spec_for_form
from descent.rules import apply
from descent.search import proposals, search
from tests.test_descent import nodes

# (普通正定型等式, 系数, p, k, 期望分支系数)
CASES = [
    ("a^2+b^2=2*f^2", (1, 0, 1), 2, 2, {(-1, -1), (-1, 1), (1, -1), (1, 1)}),
    ("a^2+b^2=2*f^3", (1, 0, 1), 2, 3, {(1, -1), (1, 1)}),
    ("a^2+b^2=2*f^4", (1, 0, 1), 2, 4, {(-1, -1), (-1, 1), (1, -1), (1, 1)}),
    ("a^2+2*b^2=2*f^2", (1, 0, 2), 2, 2, {(0, -1), (0, 1)}),
    ("a^2+2*b^2=2*f^3", (1, 0, 2), 2, 3, {(0, 1)}),
    ("a^2-a*b+b^2=3*f^3", (1, -1, 1), 3, 3, {(1, -1), (1, 2), (2, 1)}),
    ("a^2+a*b+b^2=3*f^3", (1, 1, 1), 3, 3, {(1, -2), (1, 1), (2, -1)}),
    ("a^2-a*b+b^2=3*f^2", (1, -1, 1), 3, 2,
     {(-2, -1), (-1, -2), (-1, 1), (1, -1), (1, 2), (2, 1)}),
]

# scale=1：根与 2d 互素。d=3 对角型的系数是 Eisenstein 单位/系数（模 2 约束后）。
SCALE1_CASES = [
    ("a^2+b^2=f^2", (1, 0, 1), 1, 2, {(-1, 0), (0, -1), (0, 1), (1, 0)}),
    ("a^2+b^2=f^3", (1, 0, 1), 1, 3, {(0, 1), (1, 0)}),
    ("a^2+2*b^2=f^2", (1, 0, 2), 1, 2, {(-1, 0), (1, 0)}),
    ("a^2+2*b^2=f^3", (1, 0, 2), 1, 3, {(1, 0)}),
    ("a^2-a*b+b^2=f^2", (1, -1, 1), 1, 2,
     {(-1, -1), (-1, 0), (0, -1), (0, 1), (1, 0), (1, 1)}),
    ("a^2-a*b+b^2=f^3", (1, -1, 1), 1, 3, {(0, 1), (1, 0), (1, 1)}),
    ("a^2+3*b^2=f^2", (1, 0, 3), 1, 2, {(-1, 0), (1, 0)}),
    ("a^2+3*b^2=f^3", (1, 0, 3), 1, 3, {(1, 0)}),
]


def q(coeffs, a, b):
    A, B, C = coeffs
    return A*a*a + B*a*b + C*b*b


def mul(coeffs, left, right):
    # 测试内独立实现的整数环乘法（基 {1,w}，w²=B*w-C）。
    _, B, C = coeffs
    a, b = left
    c, d = right
    return a*c - C*b*d, a*d + b*c + B*b*d


def ppow(coeffs, pair, k):
    result = (1, 0)
    for _ in range(k):
        result = mul(coeffs, result, pair)
    return result


def kth_root(value, k):
    f = 1
    while f ** k < value:
        f += 1
    return f if f ** k == value else None


class NormLocalTests(unittest.TestCase):
    def test_specs_branch_sets_and_independent_verification(self):
        for text, coeffs, p, k, expected in CASES:
            with self.subTest(text=text):
                proof = build_local_proof(text)
                self.assertTrue(verify_norm_local(proof))
                self.assertEqual({tuple(b['coeff']) for b in proof['branches']}, expected)
                self.assertEqual(proof['statement']['d'], spec_for_form(Form(coeffs)).d)
                r, s = proof['divisor']
                self.assertEqual(q(coeffs, r, s), p)

    def test_power_expansion_and_norm_identity(self):
        for text, coeffs, p, k, _ in CASES:
            proof = build_local_proof(text)
            for branch in proof['branches']:
                images = [Form(tuple(im)) for im in branch['images']]
                for u, v in product(range(-3, 4), repeat=2):
                    got = tuple(im.value(u, v) for im in images)
                    want = mul(coeffs, tuple(branch['coeff']), ppow(coeffs, (u, v), k))
                    self.assertEqual(got, want)
                    self.assertEqual(q(coeffs, *got), p * q(coeffs, u, v) ** k)

    def test_extraction_direction_on_enumerated_primitive_pairs(self):
        # 直接枚举数值解（不经生成器），再逐一验证存在分支与 G 使 P=(a,b)*G^k。
        for text, coeffs, p, k, expected in CASES:
            proof = build_local_proof(text)
            branch_set = {tuple(b['coeff']) for b in proof['branches']}
            known = []
            for x, y in product(range(-20, 21), repeat=2):
                if gcd(x, y) != 1 or q(coeffs, x, y) % p:
                    continue
                f = kth_root(q(coeffs, x, y) // p, k)
                if f is not None and gcd(f, p) == 1:
                    known.append((x, y))
            self.assertTrue(known, text)
            for x, y in known:
                covered = any(mul(coeffs, c, ppow(coeffs, (g, h), k)) == (x, y)
                              for c in branch_set for g, h in product(range(-10, 11), repeat=2))
                self.assertTrue(covered, (text, x, y))

    def test_d1_even_exponent_keeps_all_units(self):
        # i 不是单位的平方：偶指数时 i 的分支不能丢（k=2 有 4 支，k=4 亦然）。
        for text in ("a^2+b^2=2*f^2", "a^2+b^2=2*f^4"):
            proof = build_local_proof(text)
            self.assertEqual(len(proof['branches']), 4)
        proof = build_local_proof("a^2+b^2=2*f^2")
        coeffs = {tuple(b['coeff']) for b in proof['branches']}
        # (1,1) 乘单位 i 得 (-1,1)，它单独成支且覆盖对应数值对。
        self.assertIn((-1, 1), coeffs)
        self.assertEqual(mul((1, 0, 1), (-1, 1), ppow((1, 0, 1), (1, 0), 2)), (-1, 1))

    def test_diag3_via_eisenstein_not_sqrt_minus_3_order(self):
        spec = spec_for_form(Form((1, 0, 3)))
        self.assertEqual((spec.d, spec.mul_coeffs, spec.disc_abs), (3, (1, -1, 1), 3))
        # 次序 Z[sqrt(-3)] 中 4=(1+w)(1-w)=2*2，而其单位只有 ±1，两分解不相伴；
        # 对角型经 (x+y,2y) 映至 Eisenstein 后范数相等（此处独立复算）。
        zmul = lambda l, r: (l[0]*r[0] - 3*l[1]*r[1], l[0]*r[1] + l[1]*r[0])
        self.assertEqual(zmul((1, 1), (1, -1)), (4, 0))
        self.assertEqual(zmul((2, 0), (2, 0)), (4, 0))
        for x, y in product(range(-6, 7), repeat=2):
            self.assertEqual(q((1, -1, 1), x + y, 2 * y), x*x + 3*y*y)

    def test_pure_power_rejects_degenerate_prime(self):
        from descent.binary import _pure_power
        for n, p in [(8, 1), (8, 0), (8, -2), (8, True), (0, 2), (1, 2), (-8, 2)]:
            self.assertFalse(_pure_power(n, p), (n, p))
        self.assertTrue(_pure_power(8, 2))
        self.assertTrue(_pure_power(9, 3))
        self.assertFalse(_pure_power(12, 2))

    def test_scale1_branch_sets_and_premises(self):
        for text, coeffs, p, k, expected in SCALE1_CASES:
            with self.subTest(text=text):
                proof = build_local_proof(text)
                self.assertTrue(verify_norm_local(proof))
                self.assertEqual({tuple(b['coeff']) for b in proof['branches']}, expected)
                self.assertEqual(proof['divisor'], [1, 0])
                d = spec_for_form(Form(coeffs)).d
                want = [['f', 2], ['f', 3]] if d == 3 else [['f', 2]]
                self.assertEqual(proof['premises']['prime_to'], want)

    def test_diag_expansion_identity_u2_dv2(self):
        # (u²+d·v²)^k = A²+d·B² 对每个分支作为多项式恒等式成立（d=1,2,3 对角型）。
        for text, coeffs, p, k, _ in SCALE1_CASES:
            d = coeffs[2]
            if coeffs[1] or coeffs[0] != 1:
                continue
            proof = build_local_proof(text)
            for branch in proof['branches']:
                A, B = (Form(tuple(im)) for im in branch['images'])
                self.assertEqual(A*A + d*(B*B), Form((1, 0, d)) ** k)

    def test_diag_integer_values_match_ring_power(self):
        for text, coeffs, p, k, _ in SCALE1_CASES:
            if coeffs[1] or coeffs[0] != 1:
                continue
            proof = build_local_proof(text)
            for branch in proof['branches']:
                A, B = (Form(tuple(im)) for im in branch['images'])
                for u, v in product(range(-4, 5), repeat=2):
                    got = (A.value(u, v), B.value(u, v))
                    if coeffs == (1, 0, 3):
                        eis = mul((1, -1, 1), tuple(branch['coeff']),
                                  ppow((1, -1, 1), (u + v, 2 * v), k))
                        self.assertEqual(eis[1] % 2, 0)
                        want = (eis[0] - eis[1] // 2, eis[1] // 2)
                    else:
                        want = mul(coeffs, tuple(branch['coeff']), ppow(coeffs, (u, v), k))
                    self.assertEqual(got, want)

    def test_diag3_ramified_via_eisenstein(self):
        for text, k, expected in [("a^2+3*b^2=3*f^3", 3, {(1, 2)}),
                                  ("a^2+3*b^2=3*f^2", 2, {(-1, -2), (1, 2)})]:
            with self.subTest(text=text):
                proof = build_local_proof(text)
                self.assertTrue(verify_norm_local(proof))
                self.assertEqual({tuple(b['coeff']) for b in proof['branches']}, expected)
                self.assertEqual(proof['premises']['prime_to'], [['f', 2], ['f', 3]])
                for branch in proof['branches']:
                    A, B = (Form(tuple(im)) for im in branch['images'])
                    self.assertEqual(A*A + 3*(B*B), 3 * Form((1, 0, 3)) ** k)

    def test_scale1_and_diag_extraction_on_enumerated_pairs(self):
        cases = [(text, coeffs, p, k) for text, coeffs, p, k, _ in SCALE1_CASES
                 if coeffs[1] == 0] + [("a^2+3*b^2=3*f^3", (1, 0, 3), 3, 3),
                                       ("a^2+3*b^2=3*f^2", (1, 0, 3), 3, 2)]
        for text, coeffs, s, k in cases:
            d = coeffs[2]
            proof = build_local_proof(text)
            images = [[Form(tuple(im)) for im in b['images']] for b in proof['branches']]
            known = []
            for x, y in product(range(-28, 29), repeat=2):
                if gcd(x, y) != 1 or q(coeffs, x, y) % s:
                    continue
                f = kth_root(q(coeffs, x, y) // s, k)
                if f is not None and gcd(f, 2 * d) == 1:
                    known.append((x, y))
            self.assertTrue(known, text)
            for x, y in known:
                covered = any(tuple(im.value(u, v) for im in pair) == (x, y)
                              for pair in images for u, v in product(range(-14, 15), repeat=2))
                self.assertTrue(covered, (text, x, y))

    def test_axis_order_does_not_change_d2_shape(self):
        proof = build_local_proof("b^2+2*a^2=2*f^3")
        self.assertTrue(verify_norm_local(proof))
        self.assertEqual(tuple(proof['statement']['axes']), ('b', 'a'))
        self.assertEqual({tuple(b['coeff']) for b in proof['branches']}, {(0, 1)})

    def test_non_ramified_or_composite_prime_rejected(self):
        for text in ("a^2+b^2=5*f^2", "a^2-a*b+b^2=7*f^2", "a^2+b^2=4*f^2",
                     "a^2+2*b^2=3*f^2", "a^2+3*b^2=5*f^2", "a^2+b^2=3*f^2"):
            with self.subTest(text=text), self.assertRaises(InvalidProof):
                build_local_proof(text)

    def test_local_tampering_rejected(self):
        base = build_local_proof("a^2+2*b^2=2*f^3")

        def broken(mutate):
            proof = deepcopy(base)
            mutate(proof)
            return proof

        mutations = [
            lambda p: p.update(branches=[]),
            lambda p: p['branches'][0].update(coeff=[0, -1]),
            lambda p: p['branches'][0]['images'][0].__setitem__(0, 99),
            lambda p: p.update(divisor=[1, 1]),
            lambda p: p['statement'].update(prime=3),
            lambda p: p['statement'].update(text='a^2+b^2=2*f^3'),
            lambda p: p['premises'].update(prime_to=['f', 3]),
            lambda p: p.update(axes=['a', 'B']),
        ]
        for mutate in mutations:
            with self.subTest(mutate=mutate), self.assertRaises(InvalidProof):
                verify_norm_local(broken(mutate))
        # 对角 d=3、s=1：系数须满足整数像约束（奇次只剩 (1,0)），前提须含 2 与 3。
        base3 = build_local_proof("a^2+3*b^2=f^3")
        for mutate in [
                lambda p: p['branches'][0].update(coeff=[-1, 0]),
                lambda p: p['premises'].update(prime_to=[['f', 3]]),
                lambda p: p.update(divisor=[0, 1]),
                lambda p: p['branches'][0]['images'][1].__setitem__(0, 99),
                lambda p: p['statement'].update(axes=['', 'b']),
                lambda p: p['statement'].update(root=''),
                lambda p: p.update(axes=['', 'B']),
        ]:
            proof = deepcopy(base3)
            mutate(proof)
            with self.subTest(diag3=mutate), self.assertRaises(InvalidProof):
                verify_norm_local(proof)


def ordinary_state(text_coeffs, p, k, root='f', away=None):
    coeffs = text_coeffs
    state = State(parse('x^2+y^2=z^2'), RULES)
    axes = ('a', 'b')
    state.add(Coprime(*axes), 'COP')
    if away is None:
        away = (p,) if p > 1 else (2, 3)
    for q in away:
        state.add(PrimeTo(root, q), 'MOD')
    lhs = []
    if coeffs[0]:
        lhs.append(Term((('a', 2),), coeffs[0]))
    if coeffs[1]:
        lhs.append(Term((('a', 1), ('b', 1)), coeffs[1]))
    if coeffs[2]:
        lhs.append(Term((('b', 2),), coeffs[2]))
    i = state.add(Equation(tuple(lhs), Term(((root, k),), p)), 'EQ')
    return state, i


class NormStateIntegrationTests(unittest.TestCase):
    def test_reachable_from_ordinary_positive_equation(self):
        for coeffs, p, k, expected in [((1, 0, 2), 2, 3, {(0, 1)}),
                                       ((1, 0, 1), 2, 2, {(-1, -1), (-1, 1), (1, -1), (1, 1)}),
                                       ((1, -1, 1), 3, 3, {(1, -1), (1, 2), (2, 1)})]:
            with self.subTest(coeffs=coeffs, k=k):
                state, i = ordinary_state(coeffs, p, k)
                self.assertIn(('NORM', i), proposals(state))
                children = apply(state, ('NORM', i))
                self.assertEqual(set(children), {f'({a},{b})' for a, b in expected})
                _check_norm(state, i, children)  # 独立复核入口（含 Equation 前提）
                for label, child in children.items():
                    rep = next(f for _, f in child.facts(Representation))
                    self.assertEqual(rep.d, {(1, 0, 1): 1, (1, 0, 2): 2, (1, -1, 1): 3}[coeffs])
                    a, b = map(int, label[1:-1].split(','))
                    for u, v in product(range(-2, 3), repeat=2):
                        got = tuple(im.value(u, v) for im in rep.images)
                        self.assertEqual(got, mul(coeffs, (a, b), ppow(coeffs, (u, v), k)))

    def test_scale1_and_diag_reachable_from_ordinary_equation(self):
        cases = [
            ((1, 0, 1), 1, 2, {(-1, 0), (0, -1), (0, 1), (1, 0)}, (2,)),
            ((1, 0, 2), 1, 3, {(1, 0)}, (2,)),
            ((1, -1, 1), 1, 3, {(0, 1), (1, 0), (1, 1)}, (2, 3)),
            ((1, 0, 3), 1, 3, {(1, 0)}, (2, 3)),
            ((1, 0, 3), 1, 2, {(-1, 0), (1, 0)}, (6,)),
            ((1, 0, 3), 3, 3, {(1, 2)}, (2, 3)),
        ]
        for coeffs, s, k, expected, away in cases:
            with self.subTest(coeffs=coeffs, s=s, k=k, away=away):
                state, i = ordinary_state(coeffs, s, k, away=away)
                self.assertIn(('NORM', i), proposals(state))
                children = apply(state, ('NORM', i))
                self.assertEqual(set(children), {f'({a},{b})' for a, b in expected})
                _check_norm(state, i, children)
                for child in children.values():
                    rep = next(f for _, f in child.facts(Representation))
                    self.assertEqual(rep.prime, s)
                    if s == 1:
                        self.assertEqual(rep.divisor, (1, 0))

    def test_scale1_missing_root_premise_rejected(self):
        state, i = ordinary_state((1, 0, 3), 1, 3, away=())
        self.assertNotIn(('NORM', i), proposals(state))
        with self.assertRaises(InvalidProof):
            apply(state, ('NORM', i))

    def test_strict_parameter_regressions(self):
        from descent.binary import distribute
        from descent.forms import X, Y as YY, Multiple
        # scale=0 / 负 / 非整数与 exponent=0：不进入纯幂或枚举循环。
        for form, scale, exp in [(Form((1, -1, 1)), 0, 3), (Form((1, -1, 1)), -3, 3),
                                 (Form((1, 0, 1)), 2.0, 2), (Form((1, 0, 1)), 1, 0)]:
            state = State(parse('x^2+y^2=z^2'), RULES)
            state.add(Coprime('a', 'b'), 'COP')
            state.add(PrimeTo('f', 3), 'MOD')
            i = state.add(Value(('a', 'b'), form, scale, 'f', exp), 'EQ')
            with self.subTest(scale=scale, exp=exp), self.assertRaises(InvalidProof):
                apply(state, ('NORM', i))
        # distribute 的 Multiple 素数取 1（旧 _pure_power 死循环入口）。
        state = State(parse('x^2+y^2=z^2'), RULES)
        state.add(Coprime('a', 'b'), 'COP')
        vi = state.add(Value(('a', 'b'), X**3 + YY**3, 1, 'w', 3), 'EQ')
        mi = state.add(Multiple('w', 1, 'z'), 'MOD')
        with self.assertRaises(InvalidProof):
            distribute(state, vi, mi)

    def test_checker_rejects_deleted_or_tampered_branch(self):
        state, i = ordinary_state((1, 0, 2), 2, 3)
        children = apply(state, ('NORM', i))
        broken = dict(children)
        del broken['(0,1)']
        with self.assertRaises(InvalidProof):
            _check_norm(state, i, broken)
        children = apply(state, ('NORM', i))
        child = children['(0,1)']
        pos = next(j for j, rec in enumerate(child.records)
                   if isinstance(rec.fact, Representation))
        rec = child.records[pos]
        bad_images = (rec.fact.images[0] + Form((1,) + (0,) * rec.fact.images[0].degree),
                      rec.fact.images[1])
        child.records[pos] = Record(replace(rec.fact, images=bad_images), rec.rule, rec.refs)
        with self.assertRaises(InvalidProof):
            _check_norm(state, i, children)

    def test_value_premise_conditions_enforced(self):
        def make(form, p, k=2, coprime=True, away=True):
            state = State(parse('x^2+y^2=z^2'), RULES)
            if coprime:
                state.add(Coprime('a', 'b'), 'COP')
            if away:
                state.add(PrimeTo('f', p), 'MOD')
            i = state.add(Value(('a', 'b'), form, p, 'f', k), 'EQ')
            return state, i

        cases = [
            make(Form((1, 0, 3)), 3),                       # Z[sqrt(-3)] 次序
            make(Form((1, 0, 1)), 5),                       # 非分歧素数
            make(Form((1, 0, 2)), 2, away=False),           # 缺 p∤f 前提
            make(Form((1, 0, 2)), 2, coprime=False),        # 缺互素前提
        ]
        for state, i in cases:
            with self.subTest(i=i), self.assertRaises(InvalidProof):
                apply(state, ('NORM', i))

    def test_compose_accepts_prime_to_multiple_reference(self):
        # a²+3b²=3f²，只知 gcd(f,6)=1：COMPOSE 对 rep.prime=3 需要 gcd(f,3)=1，
        # 6 的倍数依据足够（3|6），不得报缺少 gcd(f,3)。
        from descent.forms import X
        state, i = ordinary_state((1, 0, 3), 3, 2, away=(6,))
        child = apply(state, ('NORM', i))['(1,2)']
        rep_id, rep = next(child.facts(Representation))
        j = child.add(Value(rep.source, X, 3, 'f', 1), 'EQ', rep_id)
        out = apply(child, ('COMPOSE', j, rep_id))['next']
        values = [f for _, f in out.facts(Value)]
        self.assertTrue(any(f.scale == 3 and f.root == 'f' and f.form == rep.images[0]
                            for f in values))

    def test_no_norm_proposal_for_empty_names(self):
        for axes, root in [(('', 'b'), 'f'), (('a', 'b'), '')]:
            state = State(parse('x^2+y^2=z^2'), RULES)
            state.add(Coprime(*axes), 'COP')
            state.add(PrimeTo('f', 3), 'MOD')
            i = state.add(Value(axes, Form((1, 0, 3)), 1, root, 2), 'EQ')
            with self.subTest(axes=axes, root=root):
                self.assertNotIn(('NORM', i), proposals(state))

    def test_compose_after_diag3_scale1_norm(self):
        from descent.forms import X
        state, i = ordinary_state((1, 0, 3), 1, 3, away=(2, 3))
        child = apply(state, ('NORM', i))['(1,0)']
        rep_id, rep = next(child.facts(Representation))
        j = child.add(Value(rep.source, X, 1, rep.axes[0], 1), 'EQ', rep_id)
        out = apply(child, ('COMPOSE', j, rep_id))['next']
        values = [f for _, f in out.facts(Value)]
        self.assertTrue(any(str(f).startswith(str(rep.images[0].text(rep.axes))) for f in values))

    def test_compose_after_d2_norm(self):
        from descent.forms import X
        state, i = ordinary_state((1, 0, 2), 2, 3)
        child = apply(state, ('NORM', i))['(0,1)']
        rep_id, rep = next(child.facts(Representation))
        j = child.add(Value(rep.source, X, 1, rep.axes[0], 1), 'EQ', rep_id)
        out = apply(child, ('COMPOSE', j, rep_id))['next']
        values = [f for _, f in out.facts(Value)]
        self.assertTrue(any(str(f).startswith(str(rep.images[0].text(rep.axes))) for f in values))


class NormReportTests(unittest.TestCase):
    def test_old_flt3_report_keeps_classic_lemma_and_legacy_distribute(self):
        from descent.report import NORM_LEMMA, markdown
        md = markdown(search('x^3+y^3=z^3'))
        self.assertIn(NORM_LEMMA, md)
        self.assertNotIn('单位模式、对角型', md)
        self.assertIn('底数和为正，余因子也为正', md)
        self.assertIn('枚举 $Q(a,b) = 3$ 的整数解，将总负号吸收到奇次幂中，需要检查 3 种系数。', md)

    def _norm_report(self, state, i):
        from descent.facts import Conflict
        from descent.report import _tree
        children = apply(state, ('NORM', i))
        branches = {}
        for label, child in children.items():
            cid = child.add(Conflict('报告测试矛盾'), 'MOD', child.start + 1)
            branches[label] = {'facts': child.trace(), 'action': ['FALSE', cid], 'branches': {}}
        root = {'facts': state.trace(), 'action': ['NORM', i], 'branches': branches}
        lines, modes = [], set()
        _tree(root, {}, lines, 3, state, modes)
        return '\n'.join(lines), modes

    def test_report_diag3_scale1_uses_new_lemma_mode(self):
        state, i = ordinary_state((1, 0, 3), 1, 3, away=(2, 3))
        text, modes = self._norm_report(state, i)
        self.assertEqual(modes, {'new'})
        self.assertIn('Eisenstein 坐标', text)
        self.assertIn('不使用 Z[√-3] 次序的乘法', text)
        self.assertIn(r'\gcd(f,6) = 1', text)
        self.assertIn('整数像约束', text)

    def test_report_scale1_uses_new_lemma_mode(self):
        state, i = ordinary_state((1, 0, 1), 1, 2, away=(2,))
        text, modes = self._norm_report(state, i)
        self.assertEqual(modes, {'new'})
        self.assertIn('单位模式', text)
        self.assertIn(r'\gcd(f,2) = 1', text)

    def test_report_distribution_ops_when_available(self):
        import descent.binary as binary_module
        if not hasattr(binary_module, 'value_from_equation'):
            self.skipTest('VALUE/PDIVIDE 只在 distribution 工作树中（临时副本联合验证）')
        from descent.report import markdown
        rules = RULES - {'SQ', 'PY'}
        result = search('x^3+y^3=z^3', reverse=True, generalize=False, rules=rules)
        self.assertEqual(result['status'], 'proved')
        md = markdown(result)
        self.assertIn('按定义读成齐次式', md)
        self.assertIn('∤', md)
        self.assertIn('伪除恒等式', md)
        self.assertIn('一次因子分配（伪除与赋值）', md)


class OldCertificateTests(unittest.TestCase):
    def test_flt3_certificate_preserved(self):
        goal = 'x^3+y^3=z^3'
        with open('results/flt3.json') as fh:
            cert = json.load(fh)
        self.assertEqual(verify(goal, cert), 10)
        node = next(n for n in nodes(cert['tree']) if n['action'][0] == 'NORM')
        self.assertEqual(set(node['branches']), {'(1,-1)', '(1,2)', '(2,1)'})

    def test_full_certificate_tampering_rejected(self):
        goal = 'x^3+y^3=z^3'
        cert = search(goal)['certificate']
        self.assertEqual(verify(goal, cert), 10)
        broken = deepcopy(cert)
        node = next(n for n in nodes(broken['tree']) if n['action'][0] == 'NORM')
        del node['branches']['(2,1)']
        with self.assertRaises(InvalidProof):
            verify(goal, broken)


if __name__ == '__main__':
    unittest.main()
