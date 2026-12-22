"""只测翻译边界。真实编译与证书变异用 python3 -m lean_replay.bench。"""
import unittest

from lean_replay.emit import Rejected, Unsupported, emit


class TranslationTests(unittest.TestCase):
    def check(self, goal, domain='real', given='', **edits):
        cert = dict(goal=goal, domain='real', given=[], proof={'rule': 'identity'})
        cert.update(edits)
        return emit(goal, cert, 'check_goal', domain=domain, given=given)

    def test_domain_is_independent_of_certificate(self):
        for domain in ('natural', 'integer', 'positive'):
            with self.assertRaises(Unsupported):
                self.check('x-1=0', domain=domain)
        with self.assertRaises(Unsupported):
            self.check('x=0', given='x=0')
        with self.assertRaises(Rejected):
            emit('x=0', dict(goal='x=0', given=['x=0'], domain='real',
                             proof={'rule': 'identity'}), 'bad', domain='real', given='')

    def test_unary_sign_and_power(self):
        source = self.check('-x^2=-(x^2)')
        self.assertIn('(-(x_x ^ 2)) = (-(x_x ^ 2))', source)

    def test_no_implicit_coercions(self):
        for goal in ('x/x=1', 'x<=x', 'xy=yx', 'x^(-1)=x', 'x=x\n#eval 1'):
            with self.subTest(goal=goal), self.assertRaises(Unsupported):
                self.check(goal)

    def test_square_data(self):
        for poly, weight in (({'z': '1'}, '1'), ({'x': '1'}, '1/0'),
                             ({'x': '1'}, -1), ({'x': 0.1}, '1')):
            proof = dict(rule='sos', squares=[dict(poly=poly, weight=weight)], multiplier=None)
            with self.assertRaises(Rejected):
                self.check('x^2>=0', proof=proof)
