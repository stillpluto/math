import json
import time
import unittest
from pathlib import Path

from descent import whitelist
from descent.proofcheck import InvalidProof, verify
from descent.proofengine import _initial_domains
from descent.statement import parse_problem
from descent.unified import _try_scaling


class AuditTests(unittest.TestCase):
    def test_scaling_certificate_rejected_on_integer_domain(self):
        # 齐次方程在允许零的整数域恒有零解；缩放证书只接受正整数变量。
        problem = parse_problem('x^2+y^2!=3*z^2', '', 'integer')
        node = _try_scaling(problem, problem.goal.fact.p,
                            _initial_domains(problem), time.monotonic() + 10)
        self.assertIsNotNone(node)
        cert = {'goal': problem.goal.source, 'given': [], 'domain': 'integer',
                'proof': node}
        with self.assertRaises(InvalidProof):
            verify('x^2+y^2!=3*z^2', cert, '', 'integer')

    def test_flt4_audit_certificate_rules_whitelisted(self):
        path = Path(__file__).parent.parent / 'results' / 'audit-flt4.json'
        cert = json.loads(path.read_text(encoding='utf-8'))
        used = whitelist.rules_used(cert['proof'])
        self.assertLessEqual(used, set(whitelist.RULES))
        self.assertTrue({'PY', 'SQ', 'MIN'} <= used)

    def test_deduped_case_count(self):
        import phase6_benchmark as bench
        keys = {(c['goal'], c.get('given', ''), c['domain']) for c in bench.ALL_CASES}
        self.assertEqual(len(keys), 62)


if __name__ == '__main__':
    unittest.main()
