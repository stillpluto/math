"""有限计数碰撞（finite_collision）定向测试。

覆盖：linear/square 两族的搜索→qcheck→Lean 源码生成、开关关时
finite_count 不触发、等势/越界/伪碰撞/捕获等负例的独立拒绝、
#8/#9/#10 原题形状不达标的记录。Lean 实编译在有工具链时运行。
"""
import copy
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from descent import qcheck, qfinite_check, qfinite_search
from descent.qformula import compile_context, parse_formula, parse_given, prepare
from descent.qsearch import prove

LINEAR = ("exists a. exists b. a<=n and b<=n and a!=b and k|(b-a)",
          "k>0\nk<=n")
SQUARE = ("exists a. exists b. a<=n and b<=n and a!=b and k|(b*b-a*a)",
          "k>0\nk<=n")
SQUARE_PLUS = ("exists a. exists b. a<=n and b<=n and a!=b "
               "and k|((b*b+b)-(a*a+a))", "k>0\nk<=n")
# 复合模数族：基线见证池不含 k*k 项，关开关同预算 UNKNOWN（独有增益对照）
GAIN_LINEAR = ("exists a. exists b. a<=n and b<=n and a!=b and k*k|(b-a)",
               "k>0\nk*k<=n")
GAIN_CUBE = ("exists a. exists b. a<=n and b<=n and a!=b "
             "and k*k|(b*b*b-a*a*a)", "k>0\nk*k<=n")


def _ctx(goal, given):
    enc, prem, _ = compile_context(goal, given)
    gf = parse_formula(enc)
    giv = parse_given(prem)
    gamma, wrapped, params, _ = prepare(gf, giv)
    return gamma, params, wrapped


def _node(goal, given):
    gamma, params, wrapped = _ctx(goal, given)
    node = qfinite_search.search(gamma, params, wrapped, 'natural')
    return node, gamma, params, wrapped


class FiniteSearchTests(unittest.TestCase):
    def test_two_families_found_and_verified(self):
        for goal, given in (LINEAR, SQUARE, SQUARE_PLUS):
            with self.subTest(goal=goal):
                r = prove(goal, given, 'natural', 10.0, finite_count=True)
                self.assertEqual(r['status'], 'proved', r['stats'].get('reason'))
                self.assertTrue(r['stats']['finite_count']['attempted'])
                self.assertEqual(r['stats']['finite_count']['reason'],
                                 'used_in_final')
                self.assertTrue(r['stats']['finite_count']['used'])
                self.assertIs(
                    qcheck.verify(goal, r['certificate'], given, 'natural',
                                  qrep=False), True)

    def test_compound_modulus_gain_families(self):
        # 同预算对照：关时基线 UNKNOWN，开时 finite_count 找到两族
        for goal, given in (GAIN_LINEAR, GAIN_CUBE):
            with self.subTest(goal=goal):
                off = prove(goal, given, 'natural', 10.0, finite_count=False)
                self.assertEqual(off['status'], 'unknown', off['stats'])
                on = prove(goal, given, 'natural', 10.0, finite_count=True)
                self.assertEqual(on['status'], 'proved', on['stats'])
                self.assertEqual(on['stats']['finite_count']['reason'],
                                 'used_in_final')
                self.assertIs(
                    qcheck.verify(goal, on['certificate'], given, 'natural',
                                  qrep=False), True)

    def test_switch_off_does_not_attempt(self):
        r = prove(LINEAR[0], LINEAR[1], 'natural', 10.0, finite_count=False)
        self.assertEqual(r['stats']['finite_count']['reason'], 'disabled')
        self.assertFalse(r['stats']['finite_count']['attempted'])

    def test_constant_modulus(self):
        goal = "exists a. exists b. a<=n and b<=n and a!=b and 5|(b-a)"
        r = prove(goal, "n>=5", 'natural', 10.0, finite_count=True)
        self.assertEqual(r['status'], 'proved', r['stats'])
        self.assertEqual(r['stats']['finite_count']['family'], 'degree1')

    def test_generic_separation_outside_old_pool(self):
        # 3t 与参数系数映射均由差式分离，不依赖固定映射池
        for goal in ("exists a. exists b. a<=n and b<=n and a!=b and k|(3*b-3*a)",
                     "exists a. exists b. a<=n and b<=n and a!=b and k|(n*b-n*a)"):
            with self.subTest(goal=goal):
                r = prove(goal, "k>0\nk<=n", 'natural', 10.0, finite_count=True)
                self.assertEqual(r['status'], 'proved', r['stats'])
                self.assertIs(qcheck.verify(goal, r['certificate'],
                                             "k>0\nk<=n", 'natural',
                                             qrep=False), True)

    def test_equal_high_modulus_zero_diff(self):
        # U=K 时 U-K 为零多项式：严格差由恒等给出，不误拒
        goal = "exists a. exists b. a<=n and b<=n and a!=b and n|(b*b-a*a)"
        r = prove(goal, "n>0", 'natural', 10.0, finite_count=True)
        self.assertEqual(r['status'], 'proved', r['stats'])

    def test_subgoal_collision_certificate(self):
        # 普通量词子目标（and_intro 左支）调用 finite_collision
        node, _, _, _ = _node(*LINEAR)
        self.assertIsNotNone(node)
        goal = ("forall k. forall n. (k>0 and k<=n) => "
                "((exists a. exists b. a<=n and b<=n and a!=b and k|(b-a)) "
                "and n>=0)")
        tree = {'rule': 'forall_intro', 'eigen': 'k', 'proof': {
            'rule': 'forall_intro', 'eigen': 'n', 'proof': {
                'rule': 'imp_intro', 'proof': {
                    'rule': 'and_intro', 'left': node, 'right': {
                        'rule': 'atom', 'evidence': {
                            'method': 'combination',
                            'terms': [{'domain': 'n', 'coeff': '1'}],
                            'squares': [], 'offset': '0'}}}}}}
        cert = {'goal': goal, 'given': '', 'domain': 'natural',
                'proof': {'kind': 'proved', 'tree': tree}}
        self.assertIs(qcheck.verify(goal, cert, '', 'natural', qrep=False),
                      True)

    def test_autonomous_subgoal_search(self):
        # 真实搜索：合取/蕴含整题由主搜索自主组合，finite 节点在子目标层
        # 被自动尝试命中（非手工拼装证书）；关时同题 UNKNOWN。
        cases = [
            ("forall k. forall n. (k>0 and k*k<=n) => "
             "((exists a. exists b. a<=n and b<=n and a!=b and k*k|(b-a)) "
             "and n>=0)"),
            ("forall k. forall n. (k>0 and k*k<=n) => "
             "exists a. exists b. a<=n and b<=n and a!=b and k*k|(b-a)"),
        ]
        for goal in cases:
            with self.subTest(goal=goal):
                off = prove(goal, '', 'natural', 10.0, finite_count=False)
                self.assertEqual(off['status'], 'unknown', off['stats'])
                on = prove(goal, '', 'natural', 10.0, finite_count=True)
                self.assertEqual(on['status'], 'proved', on['stats'])
                self.assertTrue(on['stats']['finite_count']['used'])
                self.assertIs(qcheck.verify(goal, on['certificate'], '',
                                             'natural', qrep=False), True)

                def has_finite(node, depth=0):
                    if isinstance(node, dict):
                        if node.get('rule') == 'finite_collision':
                            return depth
                        for v in node.values():
                            hit = has_finite(v, depth + 1)
                            if hit is not None:
                                return hit
                    elif isinstance(node, list):
                        for v in node:
                            hit = has_finite(v, depth + 1)
                            if hit is not None:
                                return hit
                    return None

                self.assertIsNotNone(
                    has_finite(on['certificate']['proof']['tree']))

    def test_size_obligation_missing_rejected_by_search(self):
        # 只给 k>0 不给 k<=n：等势/无严格差，不得提议
        gamma, params, wrapped = _ctx(LINEAR[0], "k>0")
        stats = {}
        node = qfinite_search.search(gamma, params, wrapped, 'natural',
                                     stats=stats)
        self.assertIsNone(node)
        self.assertEqual(stats['reason'], 'size_obligation_missing:K<=U')

    def test_equisized_high_rejected_by_search(self):
        # 界为 n-1（域大小 n）而前提只给 k<=n：严格差不成立
        goal = "exists a. exists b. a<=n-1 and b<=n-1 and a!=b and k|(b-a)"
        gamma, params, wrapped = _ctx(goal, "k>0\nk<=n")
        stats = {}
        node = qfinite_search.search(gamma, params, wrapped, 'natural',
                                     stats=stats)
        self.assertIsNone(node)
        self.assertTrue(stats['reason'].startswith('size_obligation_missing'))


class FiniteNegativeTests(unittest.TestCase):
    def _tamper(self, mutate):
        node, gamma, params, wrapped = _node(*LINEAR)
        self.assertIsNotNone(node)
        bad = copy.deepcopy(node)
        mutate(bad)
        with self.assertRaises(ValueError):
            qfinite_check.verify(bad, gamma, params, wrapped, 'natural')

    def test_pseudo_collision_mapping_rejected(self):
        self._tamper(lambda n: n.update(mapping={'aa': '1'}))

    def test_wrong_modulus_rejected(self):
        self._tamper(lambda n: n.update(modulus={'n': '1'}))

    def test_wrong_high_rejected(self):
        self._tamper(lambda n: n.update(high={'n': '1', '': '-1'}))

    def test_capture_mapping_var_rejected(self):
        self._tamper(lambda n: n.update(mapping={'b': '1'}))

    def test_extra_field_rejected(self):
        self._tamper(lambda n: n.update(extra=1))

    def test_wrong_vars_rejected(self):
        self._tamper(lambda n: n.update(vars=['b', 'a']))

    def test_wrong_body_shape_rejected(self):
        # 右结合形状与原题左结合树不符
        self._tamper(lambda n: n.update(
            body_shape=[0, [1, [2, 3]]]))

    def test_bool_leaf_body_shape_rejected(self):
        # False 不得冒充叶序号 0（Python 0==False 陷阱）
        self._tamper(lambda n: n.update(
            body_shape=[[[False, 1], 2], 3]))

    def test_domain_rejected(self):
        node, gamma, params, wrapped = _node(*LINEAR)
        self.assertIsNotNone(node)
        with self.assertRaises(ValueError):
            qfinite_check.verify(node, gamma, params, wrapped, 'integer')


class FiniteLeanSourceTests(unittest.TestCase):
    def test_translate_emits_own_induction_lemma(self):
        from lean_replay.check import translate
        for goal, given in (LINEAR, SQUARE):
            with self.subTest(goal=goal):
                r = prove(goal, given, 'natural', 10.0, finite_count=True)
                src = translate(dict(goal=goal, given=given.split('\n'),
                                     domain='natural',
                                     certificate=r['certificate']))
                self.assertIn('finiteCount_interval_collision', src)
                self.assertIn('finiteCount_length_le', src)
                # 左结合四合取按原树嵌套，而非右结合平铺
                self.assertIn('⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩', src)
                self.assertNotIn('sorry', src)
                self.assertNotIn('Finset.card', src)
                self.assertNotIn('pigeonhole', src.lower())

    @unittest.skipUnless(shutil.which('lean'), '须有 Lean 和 Mathlib')
    def test_lean_verified_two_families(self):
        from lean_replay.check import check
        for goal, given in (LINEAR, SQUARE, GAIN_LINEAR, GAIN_CUBE):
            with self.subTest(goal=goal):
                r = prove(goal, given, 'natural', 10.0, finite_count=True)
                out = check(dict(goal=goal, given=given.split('\n'),
                                 domain='natural',
                                 certificate=r['certificate']), timeout=60)
                self.assertEqual(out['status'], 'verified', out)


class FiniteCliCompatTests(unittest.TestCase):
    """--finite-count 兼容：非量化题保持原路径（不 exit 2），量化题仍透传。"""

    def _candidate(self, *argv):
        root = Path(__file__).resolve().parents[1]
        with tempfile.TemporaryDirectory() as td:
            proof = Path(td) / 'candidate.json'
            proc = subprocess.run(
                [sys.executable, '-m', 'descent', 'candidate', *argv,
                 '--proof', str(proof)],
                cwd=str(root), capture_output=True, text=True, timeout=120)
            cert = json.loads(proof.read_text()) if proof.exists() else None
            return proc, cert

    def test_nonquantified_with_finite_count_keeps_original_path(self):
        for argv in (('x^2>=0', '--finite-count'),
                     ('x^2>=x', '--domain', 'positive', '--finite-count'),
                     ('6|n^3-n', '--domain', 'integer', '--finite-count')):
            with self.subTest(argv=argv):
                proc, cert = self._candidate(*argv)
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                self.assertIsNotNone(cert)

    def test_quantified_with_finite_count_still_uses_action(self):
        proc, cert = self._candidate(
            'exists a. exists b. a<=n and b<=n and a!=b and k*k|(b-a)',
            '--given', 'k>0', '--given', 'k*k<=n',
            '--domain', 'natural', '--finite-count')
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIsNotNone(cert)
        self.assertIn('finite_collision', json.dumps(cert))


class FiniteBenchmarkShapeTests(unittest.TestCase):
    def test_diophantine_8_9_10_shape_gaps_recorded(self):
        from benchmarks.diophantine_benchmark import PROBLEMS
        for pid in (8, 9, 10):
            case = next(c for c in PROBLEMS if c['id'] == pid)
            gamma, params, wrapped = _ctx(case['goal'],
                                          '\n'.join(case['given']))
            stats = {}
            node = qfinite_search.search(gamma, params, wrapped,
                                         case['domain'], stats=stats)
            self.assertIsNone(node, (pid, stats))
            self.assertFalse(stats.get('attempted') and
                             stats.get('reason') == 'found')


if __name__ == '__main__':
    unittest.main()
