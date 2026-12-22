"""等式倍式被旧支持集截断时，核对找回的列及其等式证明。"""
import json
from pathlib import Path
import unittest

from descent.lemma_search import _extra_products, _support
from descent.proofcheck import replay
from descent.statement import parse_problem


class ProductTests(unittest.TestCase):
    def test_missing_products_replay_and_deduplicate(self):
        cases = json.loads(Path(__file__).with_name('phase17_hard.json').read_text())
        item = next(case for case in cases if case['id'] == 'E04')
        problem = parse_problem(item['goal'], item['given'], item['domain'])
        poly = problem.goal.fact.p
        givens = [g.fact.p for g in problem.given]
        _, old = _support(poly, givens)
        recovered = list(_extra_products(poly, givens, old))
        factors = [proof['factor'] for _, proof in recovered]
        self.assertIn({'cccc': '1'}, factors)
        self.assertIn({'eeee': '1'}, factors)
        for multiple, proof in recovered:
            replay(proof, multiple, {}, givens, '=')
        self.assertFalse(list(_extra_products(poly, givens, old + recovered)))

    def test_proportions_must_agree(self):
        eqs = [{'x': 3, 'y': -2}]
        self.assertFalse(list(_extra_products({'ax': 1, 'ay': -1}, eqs, [])))
        multiple, proof = next(_extra_products({'ax': -6, 'ay': 4}, eqs, []))
        self.assertEqual(multiple, {'ax': 3, 'ay': -2})
        replay(proof, multiple, {}, eqs, '=')

    def test_no_higher_degree_or_redundant_equalities(self):
        eq = {'a': 1, 'b': 1, 'ccc': -1}
        poly = {'aaaaaa': 1, 'aaaaab': 1}
        self.assertFalse(list(_extra_products(poly, [eq], [])))
        source = {'a': 1, 'b': 1}
        opposite = {k: -v for k, v in poly.items()}
        self.assertFalse(list(_extra_products(poly, [source, opposite], [])))
