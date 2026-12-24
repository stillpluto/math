"""普通（非量词）原题经 unified / proofcheck / CLI 接入 qsearch 算术能力。

直接使用 qsearch.try_arithmetic 与 qformula.arithmetic_context 真函数；
given 既可为字符串也可为列表（换行连接后同义）。
"""
import copy
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

from descent import __main__ as cli
from descent import qsearch
from descent.proofcheck import InvalidProof
from descent.proofcheck import verify as pc_verify
from descent.unified import prove_unified

GOAL = "a>0"
GIVEN = "a*b=c\nb>0\nc>0"
GIVEN_LIST = ["a*b=c", "b>0", "c>0"]
WELL_ORDER_GOAL = "x^2+y^2+1!=4*x*y"


def arith_cert(goal=GOAL, given=GIVEN, domain='integer'):
    result = qsearch.try_arithmetic(goal, given, domain, time_budget=5.0)
    assert result is not None and result['status'] == 'proved', result
    return result['certificate']


class TestUnifiedArithmetic(unittest.TestCase):
    def test_example_integer(self):
        result = prove_unified(GOAL, GIVEN, domain='integer', time_budget=5.0)
        self.assertEqual(result['status'], 'proved', result)
        self.assertEqual(result['stats'].get('tactic'), 'arithmetic')
        self.assertEqual(pc_verify(GOAL, result['certificate'], GIVEN, 'integer'), 1)

    def test_example_positive_and_natural(self):
        for domain in ('positive', 'natural'):
            with self.subTest(domain=domain):
                result = prove_unified(GOAL, GIVEN, domain=domain, time_budget=5.0)
                self.assertEqual(result['status'], 'proved', result)
                self.assertEqual(result['stats'].get('tactic'), 'arithmetic')
                self.assertEqual(
                    pc_verify(GOAL, result['certificate'], GIVEN, domain), 1)

    def test_well_order_positive(self):
        result = prove_unified(WELL_ORDER_GOAL, '', domain='positive', time_budget=5.0)
        self.assertEqual(result['status'], 'proved', result)
        self.assertEqual(result['stats'].get('tactic'), 'arithmetic')
        self.assertEqual(
            pc_verify(WELL_ORDER_GOAL, result['certificate'], '', 'positive'), 1)

    def test_given_list_synonymous(self):
        result = prove_unified(GOAL, GIVEN_LIST, domain='integer', time_budget=5.0)
        self.assertEqual(result['status'], 'proved', result)
        self.assertEqual(result['stats'].get('tactic'), 'arithmetic')
        cert = result['certificate']
        self.assertEqual(pc_verify(GOAL, cert, GIVEN_LIST, 'integer'), 1)
        self.assertEqual(pc_verify(GOAL, cert, GIVEN, 'integer'), 1)

    def test_real_domain_falls_back_old(self):
        result = prove_unified("a>=0", "a>=0", domain='real', time_budget=5.0)
        self.assertEqual(result['status'], 'proved', result)
        self.assertNotEqual(result['stats'].get('tactic'), 'arithmetic')

    def test_custom_option_skips_arithmetic(self):
        result = prove_unified("a>=0", "a>=0", domain='integer',
                               time_budget=5.0, lemma_batch=1)
        self.assertEqual(result['status'], 'proved', result)
        self.assertNotEqual(result['stats'].get('tactic'), 'arithmetic')

    def test_arithmetic_unsupported_falls_back_old(self):
        # 缺 c 的符号时算术不可证，旧路径给出已核验反例而非算术结论
        result = prove_unified(GOAL, "a*b=c\nb>0", domain='integer', time_budget=5.0)
        self.assertEqual(result['status'], 'disproved', result)
        self.assertNotEqual(result['stats'].get('tactic'), 'arithmetic')
        self.assertEqual(
            pc_verify(GOAL, result['certificate'], "a*b=c\nb>0", 'integer'), 1)


class TestProofcheckArithmetic(unittest.TestCase):
    def test_verify_certificate_all_integer_domains(self):
        for domain in ('integer', 'natural', 'positive'):
            with self.subTest(domain=domain):
                cert = arith_cert(domain=domain)
                self.assertEqual(pc_verify(GOAL, cert, GIVEN, domain), 1)
                self.assertEqual(pc_verify(GOAL, cert, GIVEN_LIST, domain), 1)

    def test_verify_well_order_certificate(self):
        cert = arith_cert(WELL_ORDER_GOAL, '', 'positive')
        self.assertEqual(pc_verify(WELL_ORDER_GOAL, cert, '', 'positive'), 1)
        self.assertEqual(pc_verify(WELL_ORDER_GOAL, cert, [], 'positive'), 1)

    def test_tampered_certificate_rejected(self):
        cert = copy.deepcopy(arith_cert())
        cert['proof']['tree'] = {'rule': 'assumption', 'index': 99}
        with self.assertRaises(InvalidProof):
            pc_verify(GOAL, cert, GIVEN, 'integer')

    def test_wrong_domain_rejected(self):
        cert = copy.deepcopy(arith_cert())
        with self.assertRaises(InvalidProof):
            pc_verify(GOAL, cert, GIVEN, 'real')

    def test_quantified_path_retained(self):
        result = qsearch.prove('forall x: x>=0', domain='natural', time_budget=5.0)
        self.assertEqual(result['status'], 'proved', result)
        self.assertEqual(
            pc_verify('forall x: x>=0', result['certificate'], domain='natural'), 1)


class TestCliArithmetic(unittest.TestCase):
    def run_cli(self, argv):
        out = io.StringIO()
        with mock.patch.object(sys, 'argv', ['descent'] + argv), redirect_stdout(out):
            code = cli.main()
        return code, out.getvalue()

    def test_scaled_search_goes_past_two_minutes(self):
        args = cli.parser().parse_args(['prove', 'forall x: x=x', '--domain', 'integer',
                                        '--budget-scale', '72'])
        # 模拟进入首个搜索节点时已耗时 121 秒，旧的隐式 120 秒上限会提前停下。
        with mock.patch.object(qsearch, 'time') as clock:
            clock.monotonic.side_effect = iter([0.0] + [121.0] * 100)
            result = cli.search(args, '')
        self.assertEqual(result['status'], 'proved', result['stats'])
        limits = result['stats']['discovery']['project']
        self.assertEqual((limits['node_budget'], limits['witness_budget'],
                          limits['exists_budget'], limits['quantifier_budget']),
                         (147456, 6912, 3456, 18432))

    def test_scaled_search_rejects_invalid_budget(self):
        with self.assertRaises(ValueError):
            self.run_cli(['candidate', 'forall x: x=x', '--budget-scale', '0'])

    def test_cli_prove_example(self):
        code, out = self.run_cli(
            ['candidate', GOAL, '--given', 'a*b=c', '--given', 'b>0', '--given', 'c>0',
             '--domain', 'integer'])
        self.assertEqual(code, 0, out)
        self.assertIn('证明候选，未经 Lean 核验', out)

    def test_cli_prove_well_order_positive(self):
        code, out = self.run_cli(
            ['candidate', WELL_ORDER_GOAL, '--domain', 'positive'])
        self.assertEqual(code, 0, out)
        self.assertIn('证明候选，未经 Lean 核验', out)

    def test_cli_verify_arithmetic_certificate(self):
        cert = arith_cert()
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'proof.json'
            path.write_text(json.dumps(cert), encoding='utf-8')
            code, out = self.run_cli(
                ['inspect', GOAL, str(path), '--given', 'a*b=c', '--given', 'b>0',
                 '--given', 'c>0', '--domain', 'integer'])
        self.assertEqual(code, 0, out)
        self.assertIn('预检通过', out)

    def test_cli_verify_well_order_certificate(self):
        cert = arith_cert(WELL_ORDER_GOAL, '', 'positive')
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'proof.json'
            path.write_text(json.dumps(cert), encoding='utf-8')
            code, out = self.run_cli(
                ['inspect', WELL_ORDER_GOAL, str(path), '--domain', 'positive'])
        self.assertEqual(code, 0, out)
        self.assertIn('预检通过', out)

    def test_cli_verify_tampered_rejected(self):
        cert = copy.deepcopy(arith_cert())
        cert['proof']['tree'] = {'rule': 'product_order', 'y': {'c': '1'}}
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'proof.json'
            path.write_text(json.dumps(cert), encoding='utf-8')
            with mock.patch.object(
                    sys, 'argv',
                    ['descent', 'inspect', GOAL, str(path), '--given', 'a*b=c',
                     '--given', 'b>0', '--given', 'c>0', '--domain', 'integer']):
                with self.assertRaises(ValueError):
                    cli.main()


if __name__ == '__main__':
    unittest.main()
