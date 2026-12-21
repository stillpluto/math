import copy
import unittest

from descent.proofcheck import InvalidProof, verify
from descent.proofengine import prove_proposition
from tests.phase5_data import CASES


class Phase5Tests(unittest.TestCase):
    def test_case_count(self):
        self.assertGreaterEqual(len(CASES), 40)

    def test_representative_cases(self):
        by_name = {c['name']: c for c in CASES}
        for name in ('id_cube_sum', 'fact_norm_mult_odd', 'fact_deep_hole_lower_bound',
                     'nn_schur3', 'int_divisible6', 'false_amgm_coeff'):
            case = by_name[name]
            with self.subTest(name=name):
                result = prove_proposition(case['goal'], case.get('given', ''),
                                           case['domain'], time_budget=25)
                self.assertEqual(result['status'], case['expect'])
                if result['certificate'] is not None:
                    verify(case['goal'], result['certificate'],
                           case.get('given', ''), case['domain'])

    def test_tampered_certificate_rejected(self):
        result = prove_proposition('a^2+b^2>=2*a*b', '', 'real', time_budget=10)
        self.assertEqual(result['status'], 'proved')
        bad = copy.deepcopy(result['certificate'])
        # 把平方和权重改大，展开等式被破坏
        def tamper(node):
            if node.get('rule') == 'sos' and node.get('squares'):
                node['squares'][0]['weight'] = '99'
                return True
            for child in node.values():
                if isinstance(child, dict) and tamper(child):
                    return True
                if isinstance(child, list):
                    for item in child:
                        if isinstance(item, dict) and 'child' in item and tamper(item['child']):
                            return True
            return False

        self.assertTrue(tamper(bad['proof']))
        with self.assertRaises(InvalidProof):
            verify('a^2+b^2>=2*a*b', bad, '', 'real')


if __name__ == '__main__':
    unittest.main()
