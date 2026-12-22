import unittest

from descent import gdcheck, gdescent
from descent.facts import InvalidProof


class DescentPolicyTests(unittest.TestCase):
    def test_caller_can_forbid_preset_lemmas(self):
        goal = 'x^4+y^4=z^4'
        cert = gdescent.search(goal)['certificate']
        self.assertIn('PY', cert['rules'])
        self.assertIn('SQ', cert['rules'])
        with self.assertRaises(InvalidProof):
            gdcheck.verify(goal, cert, gdcheck.GENERIC_RULES - {'PY', 'SQ'})
