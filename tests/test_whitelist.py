import time
import unittest

from descent import whitelist
from descent.proofcheck import verify
from descent.proofengine import prove_proposition
from descent.statement import parse_problem
from descent.unified import _try_wamgm


class WhitelistTests(unittest.TestCase):
    def test_every_rule_declares_class_and_dependencies(self):
        for rule, (level, depends) in whitelist.RULES.items():
            with self.subTest(rule=rule):
                self.assertIn(level.split('/')[0][0], ('E',))
                self.assertTrue(depends)

    def test_simple_certificate_rules_are_whitelisted(self):
        result = prove_proposition('a^2+b^2>=2*a*b', '', 'real', time_budget=10)
        self.assertEqual(result['status'], 'proved')
        used = whitelist.rules_used(result['certificate']['proof'])
        self.assertTrue(used)
        self.assertLessEqual(used, set(whitelist.RULES))

    def test_wamgm_is_allowed_tool(self):
        # AGENTS.md 明确允许有限项 AM-GM；wamgm 标为允许的初等工具（E1）
        problem = parse_problem('x^4*y^2+x^2*y^4+1>=3*x^2*y^2', '', 'real')
        node = _try_wamgm(problem.goal.fact.p, {v: 'real' for v in problem.names},
                          time.monotonic() + 10)
        self.assertIsNotNone(node)
        self.assertIn('wamgm', whitelist.rules_used(node))
        self.assertEqual(whitelist.class_of('wamgm'), 'E1')


if __name__ == '__main__':
    unittest.main()
