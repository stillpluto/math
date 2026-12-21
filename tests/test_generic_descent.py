import copy
import json
import unittest
from pathlib import Path

from descent import gdescent
from descent.facts import InvalidProof
from descent.gdcheck import GENERIC_OPS, GENERIC_RULES, verify as gd_verify
from descent.prover import prove


def _actions(node):
    yield node['action'][0]
    for child in node['branches'].values():
        if 'mirror' not in child:
            yield from _actions(child)


class GenericDescentTests(unittest.TestCase):
    def test_small_cases_by_generic_scaling(self):
        # 前两级由通用证明器的 RESIDUE+SCALE_DOWN 解决，方法不是旧递降搜索器。
        for goal in ('x^2!=2*y^2', 'x^2+y^2!=3*z^2'):
            with self.subTest(goal=goal):
                result = prove(goal, domain='positive')
                self.assertEqual(result['status'], 'proved')
                self.assertEqual(result['certificate']['method'], 'SCALE_DOWN')
                self.assertEqual(len(result['attempts']), 1)

    def test_fourth_powers_equal_square(self):
        result = gdescent.search('x^4+y^4=z^2', max_depth=11,
                                 max_states=200_000, time_limit=60)
        self.assertEqual(result['status'], 'proved', result['blockers'])
        cert = json.loads(json.dumps(result['certificate']))
        self.assertLessEqual(set(cert['rules']), GENERIC_RULES)
        self.assertLessEqual(set(_actions(cert['tree'])), GENERIC_OPS | {'MIN', 'FALSE'})
        self.assertEqual(gd_verify('x^4+y^4=z^2', cert), result['depth'])
        self.assertGreater(result['stats']['visited_total'], 0)
        self.assertTrue(set(result['stats']['rule_hits']) <= GENERIC_OPS)

    def test_fourth_powers_equal_fourth_power(self):
        result = gdescent.search('x^4+y^4=z^4', max_depth=11,
                                 max_states=200_000, time_limit=60)
        self.assertEqual(result['status'], 'proved', result['blockers'])
        cert = result['certificate']
        # 自动弱化为右端平方的方程，并对原方程给出映射。
        self.assertTrue(cert['candidate'].endswith('= A^2'), cert['candidate'])
        self.assertEqual(cert['map'], {'A': 'z^2'})
        self.assertEqual(gd_verify('x^4+y^4=z^4', json.loads(json.dumps(cert))),
                         result['depth'])

    def test_budgets_and_forbidden_rules(self):
        self.assertEqual(gdescent.search('x^4+y^4=z^2', max_depth=0)['status'], 'unknown')
        self.assertEqual(gdescent.search('x^4+y^4=z^2', max_states=5)['status'], 'budget')
        cert = gdescent.search('x^4+y^4=z^2', max_depth=11, time_limit=60)['certificate']
        for tamper in (lambda c: c.update(rules=['NORM']),
                       lambda c: c['tree'].update(action=['NORM', 1]),
                       lambda c: c.update(map={'A': 'z^3'})):
            bad = copy.deepcopy(cert)
            tamper(bad)
            with self.assertRaises(InvalidProof):
                gd_verify('x^4+y^4=z^2', bad)

    def test_experiment_does_not_import_old_searcher(self):
        source = Path(gdescent.__file__).read_text(encoding='utf-8')
        imports = [line for line in source.splitlines()
                   if line.startswith(('from ', 'import '))]
        self.assertFalse(any('search' in line or 'binary' in line for line in imports),
                         imports)


if __name__ == '__main__':
    unittest.main()
