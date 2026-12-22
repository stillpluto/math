"""从完整证明中提取已使用的引理结构。库仅决定搜索顺序，不增加核验规则。"""
from copy import deepcopy
from fractions import Fraction

from .proofcheck import InvalidProof, decode_poly, replay, verify
from .proofengine import _initial_domains
from .statement import parse_problem


def ray(poly):
    """正比例的多项式具有相同的键。"""
    if not poly:
        return ()
    divisor = abs(poly[min(poly)])
    return tuple(sorted((k, Fraction(v) / divisor) for k, v in poly.items()))


def signature(node):
    """保留证明的数值结构。变量、单项式和域将在新目标上重新匹配。"""
    if node.get('multiplier') is not None:
        return None
    if node['rule'] == 'wamgm' and len(node['groups']) == 1 and not node['remainder_poly']:
        weights = tuple(sorted(map(Fraction, node['groups'][0]['weights'])))
        if 2 <= len(weights) <= 5:
            return 'wamgm', weights
    if node['rule'] == 'sos' and len(node['squares']) == 1:
        body = decode_poly(node['squares'][0]['poly'])
        if len(body) == 2:
            a, b = body.values()
            return 'sos', min(a / b, b / a)
    return None


def _extract(problem, proof):
    domains = _initial_domains(problem)
    goal = ray(problem.goal.fact.p)
    lemmas = []
    while proof['rule'] == 'lemma':
        if proof['lemma_op'] == '>=':
            lemmas.append((decode_poly(proof['lemma_poly']), proof['lemma_proof']))
        proof = proof['child']
    if proof['rule'] != 'lemma_combo':
        return
    for (poly, node), coeff in zip(lemmas, proof['ge_coeffs']):
        if not Fraction(coeff) or not poly or ray(poly) == goal:
            continue
        key = signature(node)
        if key is not None:
            # 不继承局部引理、等式前提和非负性以外的推理上下文。
            replay(node, poly, domains, [], '>=')
            yield key


class LemmaBank:
    """显式训练、只读检索。持久化保存原题和自包含证书，加载时重新核验。"""

    def __init__(self, records=()):
        self._records = []
        self._sources = {}
        for record in records:
            self.learn(**record)

    def learn(self, goal, given, domain, certificate):
        verify(goal, certificate, given, domain)
        problem = parse_problem(goal, given, domain)
        if problem.goal.fact.op != '>=' or certificate['proof']['rule'] == 'counterexample':
            raise InvalidProof('只从已证非负命题中提取引理')
        keys = set(_extract(problem, certificate['proof']))
        source = ray(problem.goal.fact.p)
        new = [k for k in keys if source not in self._sources.get(k, {})]
        if new:
            i = len(self._records)
            self._records.append(deepcopy(dict(goal=goal, given=given, domain=domain,
                                               certificate=certificate)))
            for k in sorted(new):
                self._sources.setdefault(k, {})[source] = i
        return len(new)

    def records(self):
        return deepcopy(self._records)

    def lookup(self, poly):
        # 不能把同一题或其正比例重写记为跨题复用。
        excluded = ray(poly)
        return {k: next(i for src, i in sources.items() if src != excluded)
                for k, sources in self._sources.items() if sources.keys() - {excluded}}
