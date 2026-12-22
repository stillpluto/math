"""对未闭合的规划树作第二轮搜索。树只供猜想，所有结论从原始输入重证。"""
import time

from . import ntcheck
from .ntkernel import prove_fact
from .plan_witness import find_witness, verify_witness
from .proofcheck import decode_poly
from .proofplan import verify_tree


def _recipe(target):
    """从目标反推已有内核规则所需的前提，不授予新规则。"""
    if target['kind'] == 'gcd_eq':
        value = decode_poly(target['value'])
        if set(value) == {''} and value[''] > 0 and value[''].denominator == 1:
            a, b = target['a'], target['b']
            required = [dict(kind='gcd_dvd', a=a, b=b, bound=target['value'])]
            required += [dict(kind='divides', divisor=target['value'], expr=e) for e in (a, b)]
            return required, 'gcd_eq_of_bound', {'value': int(value[''])}
    if target['kind'] == 'exactly_one_divides' and len(target['exprs']) == 2:
        required = [dict(target, kind=kind) for kind in ('exists_divides', 'not_both_divides')]
        return required, 'exactly_one_of_exists', {}
    return [], None, {}


def _in_scope(fact, domains):
    variables = ntcheck._fact_vars(fact)
    if fact['kind'] == 'exactly_one_divides':
        variables.update(ntcheck._fact_vars(dict(fact, kind='exists_divides')))
    return variables <= set(domains)


def _candidates(tree):
    # 从分支收集的候选可能只在局部成立，绝不能带走分支假设。
    seen = list(tree['givens']) + [tree['target']]
    for kind in ('exists_divides', 'eq_factored', 'gcd_dvd', 'not_both_divides'):
        for node in tree['nodes']:
            if node['status'] == 'proved':
                continue
            for fact in node.get('derived', []):
                if (fact.get('kind') == kind and fact not in seen
                        and _in_scope(fact, tree['domains'])):
                    yield fact
                    seen.append(fact)
                    break
            else:
                continue
            break


def verify_fact(givens, target, domains, cert):
    """核验完整依赖，额外把证明的三项输入与调用者逐项绑定。"""
    if cert['givens'] != givens or cert['domains'] != domains:
        raise ntcheck.InvalidProof('证书前提或变量域与原题不一致')
    if not _in_scope(target, domains) or any(
            s['rule'] in ntcheck._INTRODUCING_RULES for s in cert['steps']):
        raise ntcheck.InvalidProof('暂不复用含新变量的证明')
    index = ntcheck.verify(cert, expected_domains=domains)
    facts = givens + [step['fact'] for step in cert['steps']]
    if facts[index] != target:
        raise ntcheck.InvalidProof('证书结论不匹配')
    return True


def _combine(givens, target, domains, pieces, rule, aux):
    """合并依赖图，给各子证明局部产生的事实重新编号。"""
    steps, refs = [], []
    start = len(givens)
    for cert in pieces:
        offset = len(steps)
        def reindex(index):
            return index if index < start else index + offset
        for step in cert['steps']:
            steps.append(dict(step, premises=[reindex(i) for i in step['premises']]))
        refs.append(reindex(cert['target']))
    steps.append(dict(rule=rule, premises=refs, fact=target, aux=aux))
    cert = dict(givens=givens, domains=domains, steps=steps, target=start + len(steps) - 1)
    verify_fact(givens, target, domains, cert)
    return cert


def refine(givens, target, domains, tree, *, time_budget=6.0):
    """仅处理原题匹配的部分树。未完成的候选与证明分栏返回。"""
    if (tree['givens'] != givens or tree['target'] != target or tree['domains'] != domains
            or tree['status'] != 'partial'):
        raise ValueError('需要与输入匹配的部分树')
    valid, closed, errors = verify_tree(tree)
    if not valid or closed:
        raise ValueError(f'需要结构合法且未闭合的证明树 {errors}')
    deadline = time.monotonic() + time_budget
    result = dict(status='unknown', certificate=None, lemmas=[], unresolved=[],
                  open_nodes=[n['id'] for n in tree['nodes']
                              if not n['children'] and n['status'] != 'proved'])
    witness = find_witness(givens, target, domains, time_budget=min(0.5, time_budget / 4))
    if witness is not None:
        verify_witness(givens, target, domains, witness)
        return dict(result, status='disproved', certificate=witness)

    required, rule, aux = _recipe(target)
    candidates = required or list(_candidates(tree))
    pieces = []
    for i, fact in enumerate(candidates):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            result['unresolved'].extend(candidates[i:])
            break
        found = prove_fact(fact, givens, domains, time_budget=remaining / (len(candidates) - i),
                           mode='C')
        if found['status'] != 'proved':
            result['unresolved'].append(fact)
            continue
        cert = found['certificate']
        if any(s['rule'] in ntcheck._INTRODUCING_RULES for s in cert['steps']):
            result['unresolved'].append(fact)
            continue
        verify_fact(givens, fact, domains, cert)
        pieces.append(cert)
        if fact not in givens:
            result['lemmas'].append(dict(target=fact, certificate=cert))
    if rule and len(pieces) == len(required):
        cert = _combine(givens, target, domains, pieces, rule, aux)
        return dict(result, status='proved', certificate=cert)
    return result
