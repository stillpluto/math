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


def _canon_coeffs(values):
    """多项平方的系数规范型: 除以最大绝对值, 按 (绝对值, 系数) 排序,
    全局变号取字典序较小者。置换、缩放、整体变号下不变。"""
    vals = [Fraction(v) for v in values if Fraction(v)]
    if len(vals) < 3:
        return ()
    top = max(abs(v) for v in vals)
    norm = tuple(v / top for v in vals)
    best = None
    for orient in (norm, tuple(-v for v in norm)):
        cand = tuple(sorted(orient, key=lambda v: (abs(v), v)))
        if best is None or cand < best:
            best = cand
    return best


def _square_key(body):
    vals = [Fraction(v) for v in body.values() if Fraction(v)]
    if len(vals) == 2:
        a, b = vals
        return 'sos', min(a / b, b / a)
    if 3 <= len(vals) <= 6:
        return f'sos{len(vals)}', _canon_coeffs(vals)
    return None


def _group_key(group):
    weights = tuple(sorted(Fraction(w) for w in group['weights']))
    if not (2 <= len(weights) <= 8 and all(w > 0 for w in weights)
            and sum(weights) == 1):
        return None
    # 真实贡献 amount*(sum(w_i*mono_i)-target): amount<=0 或各 mono 恒等于
    # target 时贡献为零多项式, 不得当作结构签名。amount/monos 缺失时保留
    # 仅以 weights 定签名的旧入口契约 (真实证书经核验器必含二者)。
    amount = group.get('amount')
    if amount is not None and Fraction(amount) <= 0:
        return None
    monos, target = group.get('monos'), group.get('target')
    if monos is not None and target is not None and monos \
            and all(m == target for m in monos):
        return None
    return 'wamgm', weights


def signatures(node):
    """单个引理证明拆成通用件签名: 每平方一项、每 AM-GM 组一项、
    每电路项折为等价的二项 AM-GM 权重 (1/2,1/2) ((a-b)^2*m=2*该引理)。
    仅无乘子节点; 调用方须先对整个节点独立重放。"""
    if not isinstance(node, dict) or node.get('multiplier') is not None:
        return ()
    rule = node.get('rule')
    keys = []
    if rule == 'sos':
        for square in node.get('squares') or []:
            # 权重为 0 (或负) 的平方对目标的贡献为零 (或非正), 不是有效生成元;
            # weight*body^2 在 weight>0 且 body 非零时才为非零多项式。
            if Fraction(square['weight']) <= 0:
                continue
            key = _square_key(decode_poly(square['poly']))
            if key is not None:
                keys.append(key)
    elif rule == 'wamgm':
        for group in node.get('groups') or []:
            key = _group_key(group)
            if key is not None:
                keys.append(key)
    elif rule == 'circuit':
        for circ in node.get('circuits') or []:
            # amount*(a-b)^2*m: a==b 时差为零、amount<=0 时无正贡献。
            if circ.get('a') is not None and circ.get('b') is not None \
                    and circ.get('a') != circ.get('b') \
                    and Fraction(circ.get('amount', 0)) > 0:
                keys.append(('wamgm', (Fraction(1, 2), Fraction(1, 2))))
    return tuple(keys)


def signature(node):
    """保留证明的数值结构。变量、单项式和域将在新目标上重新匹配。
    二项平方与单组 AM-GM 的旧签名逐字不变; 新增三至六项平方规范型。"""
    if not isinstance(node, dict) or node.get('multiplier') is not None:
        return None
    rule = node.get('rule')
    if rule == 'circuit':
        keys = signatures(node)
        return keys[0] if len(keys) == 1 else None
    if rule == 'wamgm' and len(node.get('groups') or []) == 1 \
            and not node.get('remainder_poly'):
        return _group_key(node['groups'][0])
    if rule == 'sos' and len(node.get('squares') or []) == 1:
        square = node['squares'][0]
        if Fraction(square['weight']) <= 0:
            return None
        return _square_key(decode_poly(square['poly']))
    return None


def _extract(problem, proof):
    domains = _initial_domains(problem)
    goal = ray(problem.goal.fact.p)
    top = proof
    lemmas = []
    while isinstance(proof, dict) and proof.get('rule') == 'lemma':
        if proof.get('lemma_op') == '>=':
            lemmas.append((decode_poly(proof['lemma_poly']), proof['lemma_proof']))
        proof = proof['child']
    if isinstance(proof, dict) and proof.get('rule') == 'lemma_combo':
        for (poly, node), coeff in zip(lemmas, proof['ge_coeffs']):
            if Fraction(coeff) <= 0 or not poly or ray(poly) == goal:
                continue
            # 不继承局部引理、等式前提和非负性以外的推理上下文。
            replay(node, poly, domains, [], '>=')
            yield from signatures(node)
        return
    # 无引理包装的直接证明: 仅当至少两件独立生成元时提取各件签名
    # (每件是真子结构, 不把整题证明本身当引理), 且整节点须能在
    # 剥离等式前提后独立重放。
    if isinstance(top, dict) and top.get('rule') in ('sos', 'wamgm', 'circuit'):
        # 先按签名去重再计数: 零贡献项已由 signatures 排除, 正比例重复
        # 分拆 (同规范型) 只算一个结构来源; 不足两件不同贡献不得提取,
        # 否则整体命题本身会被当作跨题引理。重放失败直接抛出, 不吞异常。
        keys = tuple(dict.fromkeys(signatures(top)))
        if len(keys) >= 2:
            replay(top, problem.goal.fact.p, domains, [], '>=')
            yield from keys


def extracted_keys(problem, proof):
    """已核验全证书的独立可提取签名集合（子结构逐项重放，见 _extract）。"""
    return set(_extract(problem, proof))


class LemmaBank:
    """显式训练、只读检索。持久化保存原题和自包含证书，加载时重新核验。"""

    def __init__(self, records=()):
        self._records = []
        self._sources = {}
        for record in records:
            self.learn(**record)

    def learn_detailed(self, goal, given, domain, certificate):
        """核验并学习，返回 (相对本库的新贡献签名数, 全部提取签名, 来源射线)。

        全部提取签名与来源射线供持久层做原子去重与内容校验，免于重复提取。
        """
        verify(goal, certificate, given, domain)
        problem = parse_problem(goal, given, domain)
        if problem.goal.fact.op != '>=' or certificate['proof']['rule'] == 'counterexample':
            raise InvalidProof('只从已证非负命题中提取引理')
        keys = extracted_keys(problem, certificate['proof'])
        source = ray(problem.goal.fact.p)
        new = [k for k in keys if source not in self._sources.get(k, {})]
        if new:
            i = len(self._records)
            self._records.append(deepcopy(dict(goal=goal, given=given, domain=domain,
                                               certificate=certificate)))
            for k in sorted(new):
                self._sources.setdefault(k, {})[source] = i
        return len(new), keys, source

    def learn(self, goal, given, domain, certificate):
        return self.learn_detailed(goal, given, domain, certificate)[0]

    def records(self):
        return deepcopy(self._records)

    def record_count(self):
        return len(self._records)

    def lookup(self, poly):
        # 不能把同一题或其正比例重写记为跨题复用。
        excluded = ray(poly)
        return {k: next(i for src, i in sources.items() if src != excluded)
                for k, sources in self._sources.items() if sources.keys() - {excluded}}
