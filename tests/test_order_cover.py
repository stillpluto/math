"""order_cover（E1 基础符号全覆盖）的独立对抗测试。

只测已安装审计内核的叶子规则本身（qcheck._Verifier + whitelist/
frozen 登记），不导入任何序分裂搜索模块、不依赖外部工作树路径：
正比例/负比例缩放、翻向、重叠叶、二分与三分正例，以及漏符号、
非比例、零多项式、错误关系、额外字段、错结构与作用域外变量的
拒绝。域（real/integer/natural/positive）不改变覆盖语义。
"""
import copy
import hashlib
import os
import unittest

from descent import frozen, qcheck
from descent.qformula import parse_formula
from descent.whitelist import RULES

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def _cover(text, params=('x',), domain='real'):
    return qcheck._Verifier(domain, None, False).verify_node(
        {'rule': 'order_cover'}, (), tuple(params), parse_formula(text))


def _sha(rel):
    with open(os.path.join(ROOT, rel), 'rb') as fh:
        return hashlib.sha256(fh.read()).hexdigest()


class InstalledKernelTests(unittest.TestCase):
    def test_audit_kernel_hashes(self):
        # 核对原审计文件与含正式 Lean 重放入口的冻结清单。
        self.assertEqual(_sha('descent/qcheck.py'),
                         'aef1816f263da34900aa695a50454160b7bc812de4b8ed4efcc424c31ef64b6d')
        self.assertEqual(_sha('descent/whitelist.py'),
                         '3af1d0af119ae642a62215843f542a7649ec424bc667f3c9f142bea16b1c6814')
        self.assertEqual(_sha('descent/frozen.py'),
                         '13d58ae89bcc3abee017cac8f523fa6e726ecce333d3e2c1783a24c57d3feeff')
        self.assertEqual(RULES['order_cover'][0], 'E1')
        self.assertEqual(RULES['poly_factor_order'][0], 'E1')
        self.assertEqual(RULES['finite_collision'][0], 'E2')
        self.assertEqual(frozen.KERNEL_VERSION, 'nt-kernel/quantified-1.8.5')
        self.assertEqual(frozen.verify_frozen(ROOT), [])


class OrderCoverPositiveTests(unittest.TestCase):
    def test_dichotomy_forms(self):
        for text in ('x>=0 or -x>0', 'x>0 or -x>=0', '-x>=0 or x>0',
                     'x>=0 or -x>=0'):
            with self.subTest(text=text):
                self.assertIs(_cover(text), True)

    def test_trichotomy_forms(self):
        for text in ('x>0 or x=0 or -x>0', '-x>0 or x=0 or x>0',
                     'x-1>0 or x-1=0 or 1-x>0'):
            with self.subTest(text=text):
                self.assertIs(_cover(text), True)

    def test_scaling_and_flipping(self):
        for text in ('2*x>=0 or -3*x>0', '-2*x>0 or 3*x=0 or x>0',
                     '3*x>=0 or -x>0'):
            with self.subTest(text=text):
                self.assertIs(_cover(text), True)

    def test_multi_term_proportional(self):
        self.assertIs(_cover('a-b>=0 or b-a>0', params=('a', 'b')), True)
        self.assertIs(_cover('2*a-2*b>=0 or 3*b-3*a>0',
                             params=('a', 'b')), True)
        self.assertIs(_cover('a+b>0 or a+b=0 or -a-b>0',
                             params=('a', 'b')), True)

    def test_domains_do_not_change_cover(self):
        for domain in ('real', 'integer', 'natural', 'positive'):
            with self.subTest(domain=domain):
                self.assertIs(_cover('x>=0 or -x>0', domain=domain), True)
                self.assertIs(
                    _cover('x>0 or x=0 or -x>0', domain=domain), True)


class OrderCoverNegativeTests(unittest.TestCase):
    def test_missing_sign_rejected(self):
        for text in ('x>0 or -x>0', 'x>=0 or x=0', 'x>0 or x=0',
                     'x=0 or -x>0', 'x>=0 or x>0'):
            with self.subTest(text=text):
                with self.assertRaises(ValueError):
                    _cover(text)

    def test_non_proportional_rejected(self):
        with self.assertRaises(ValueError):
            _cover('x>=0 or -x+y>0', params=('x', 'y'))
        with self.assertRaises(ValueError):
            _cover('x>0 or x=0 or -y>0', params=('x', 'y'))

    def test_zero_and_constant_rejected(self):
        for text in ('0>=0 or x>=0', 'x>=0 or 0>0'):
            with self.subTest(text=text):
                with self.assertRaises(ValueError):
                    _cover(text)

    def test_wrong_relations_rejected(self):
        for text in ('x!=0 or x=0', 'x>=0 or 2|x', 'x>=0 or -x!=0'):
            with self.subTest(text=text):
                with self.assertRaises(ValueError):
                    _cover(text)

    def test_shape_and_extra_fields_rejected(self):
        with self.assertRaises(ValueError):
            _cover('x>0 or x=0 or -x>0 or x>=0')
        with self.assertRaises(ValueError):
            _cover('x>=0')
        with self.assertRaises(ValueError):
            qcheck._Verifier('real', None, False).verify_node(
                {'rule': 'order_cover', 'poly': {}},
                (), ('x',), parse_formula('x>=0 or -x>0'))
        with self.assertRaises(ValueError):
            qcheck._Verifier('real', None, False).verify_node(
                {'rule': 'order_cover'}, (), ('x',), parse_formula('x>=0'))

    def test_out_of_scope_rejected(self):
        with self.assertRaises(ValueError):
            _cover('y>=0 or -y>0', params=('x',))
        with self.assertRaises(ValueError):
            _cover('x>=0 or -x+y>0', params=('x',))

    def test_non_or_goal_rejected(self):
        with self.assertRaises(ValueError):
            qcheck._Verifier('real', None, False).verify_node(
                {'rule': 'order_cover'}, (), ('x',),
                parse_formula('x>=0 and -x>0'))


class OrderCoverForgeryTests(unittest.TestCase):
    def test_tampered_cover_certificate_rejected(self):
        goal = 'exists y. y>=0 and y*y=x*x'
        from descent import qsearch
        r = qsearch.prove(goal, '', 'real', 5.0, discovery=True)
        self.assertEqual(r['status'], 'proved', r['stats'].get('reason'))
        self.assertIs(qcheck.verify(goal, r['certificate'], domain='real',
                                    qrep=False), True)

        def find_cover(node):
            if isinstance(node, dict):
                if node.get('rule') == 'or_elim' \
                        and node.get('premise') == {'rule': 'order_cover'}:
                    return node
                for v in node.values():
                    hit = find_cover(v)
                    if hit is not None:
                        return hit
            elif isinstance(node, list):
                for v in node:
                    hit = find_cover(v)
                    if hit is not None:
                        return hit
            return None

        bad = copy.deepcopy(r['certificate'])
        node = find_cover(bad['proof']['tree'])
        self.assertIsNotNone(node)
        node['premise'] = {'rule': 'order_cover', 'poly': {}}
        with self.assertRaises(ValueError):
            qcheck.verify(goal, bad, domain='real', qrep=False)

        bad2 = copy.deepcopy(r['certificate'])
        node2 = find_cover(bad2['proof']['tree'])
        left, right = node2['left'], node2['right']
        node2['left'], node2['right'] = right, left
        with self.assertRaises(ValueError):
            qcheck.verify(goal, bad2, domain='real', qrep=False)


if __name__ == '__main__':
    unittest.main()
