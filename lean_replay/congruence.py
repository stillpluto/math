"""整数线性同余证书。为每步单独生成只带所引前提的 Lean 引理。"""
import re

from .emit import Rejected, Unsupported, _check_name


def _integer(value):
    if type(value) is int:
        return value
    if isinstance(value, str) and re.fullmatch(r'-?[0-9]+', value):
        return int(value)
    raise Rejected('系数必须是精确整数')


def _linear(poly, domains):
    terms = []
    for var, raw in poly.items():
        coeff = _integer(raw)
        if len(var) > 1:
            raise Unsupported('同余重放仅支持线性多项式')
        if var and var not in domains:
            raise Rejected('表达式有未声明的变量')
        factor = f' * x_{var}' if var else ''
        terms.append(f'({coeff} : ℤ){factor}')
    return '(' + (' + '.join(terms) or '(0 : ℤ)') + ')'


def _statement(fact, domains):
    kind = fact['kind']
    if kind == 'false' and set(fact) == {'kind'}:
        return 'False'
    if kind == 'eq' and set(fact) == {'kind', 'poly'}:
        return f"{_linear(fact['poly'], domains)} = 0"
    if kind == 'congruent' and set(fact) == {'kind', 'expr', 'modulus', 'residue'}:
        m, r = fact['modulus'], fact['residue']
        if type(m) is not int or type(r) is not int or not 0 <= r < m:
            raise Rejected('模数或标准余数无效')
        return f"{_linear(fact['expr'], domains)} % {m} = {r}"
    if kind == 'divides' and set(fact) == {'kind', 'divisor', 'expr'}:
        if set(fact['divisor']) != {''} or _integer(fact['divisor']['']) <= 0:
            raise Unsupported('仅支持正整数常数除数')
        return f"{_integer(fact['divisor'][''])} ∣ {_linear(fact['expr'], domains)}"
    raise Unsupported(f'暂不支持该事实类型或字段 {kind}')


_RULE_AUX = {
    'mod_enum_congruent': {'enum_modulus', 'modulus', 'residue', 'expr', 'variables'},
    'contradiction_mod_enum_empty': {'enum_modulus', 'variables'},
    'congruent_add': set(), 'congruent_sub': set(),
    'congruent_reduce': {'modulus'}, 'divides_of_congruent': set(),
    'divides_weaken': {'divisor'},
}


def _check_values(value):
    # JSON 中 true == 1、1.0 == 1 会绕过普通 dict 的相等性检查。
    if isinstance(value, dict):
        for item in value.values():
            _check_values(item)
    elif isinstance(value, list):
        for item in value:
            _check_values(item)
    elif type(value) not in (str, int):
        raise Rejected('数论证书只接受字符串和整数标量')


def emit_nt(target, certificate, name, *, domains, givens):
    """按所引步骤生成独立证明义务。枚举细节另由 ntcheck 用精确算术重放。"""
    _check_name(name)
    _check_values([givens, domains, target, certificate])
    if (set(certificate) != {'domains', 'givens', 'steps', 'target'}
            or certificate['domains'] != domains or certificate['givens'] != givens):
        raise Rejected('证书变量域或前提不匹配')
    if not domains or any(not re.fullmatch('[a-zA-Z]', v) or d != 'int'
                          for v, d in domains.items()):
        raise Unsupported('同余重放仅支持单字母整数变量')
    variables = ' '.join('x_' + v for v in sorted(domains))
    binders = f'({variables} : ℤ)'
    facts = list(givens)
    goal = _statement(target, domains)
    assumptions = ' '.join(f'(h{i} : {_statement(f, domains)})' for i, f in enumerate(givens))
    lines = ['import Mathlib.Tactic.Ring']
    body = []
    for step in certificate['steps']:
        i = len(facts)
        rule, refs, fact, aux = (step[k] for k in ('rule', 'premises', 'fact', 'aux'))
        if rule not in _RULE_AUX:
            raise Unsupported(f'暂不支持该数论规则 {rule}')
        if (set(step) != {'rule', 'premises', 'fact', 'aux'} or set(aux) != _RULE_AUX[rule]
                or not refs or any(type(j) is not int or not 0 <= j < i for j in refs)):
            raise Rejected('数论证书字段或引用错误')
        if 'enum_modulus' in aux:
            involved = [facts[j] for j in refs] + [fact]
            used = {v for f in involved for term in f.get('expr', f.get('poly', {})) for v in term}
            if (aux['variables'] != sorted(used) or type(aux['enum_modulus']) is not int
                    or any(aux[k] != fact[k] for k in ('modulus', 'residue', 'expr') if k in aux)):
                raise Rejected('枚举范围或结论与证书不一致')
        hypotheses = ' '.join(f'(p{k} : {_statement(facts[j], domains)})'
                              for k, j in enumerate(refs))
        conclusion = _statement(fact, domains)
        lemma = f'{name}_step_{i}'
        lines.append(f'private theorem {lemma} {binders} {hypotheses} : {conclusion} := by omega')
        arguments = ' '.join(f'h{j}' for j in refs)
        body.append(f'  have h{i} : {conclusion} := {lemma} {variables} {arguments}')
        facts.append(fact)
    index = certificate['target']
    if type(index) is not int or not 0 <= index < len(facts) or facts[index] != target:
        raise Rejected('数论证书目标与原始目标不符')
    lines += [f'theorem {name} {binders} {assumptions} : {goal} := by', *body,
              f'  exact h{index}', f'#check {name}', f'#print axioms {name}']
    return '\n'.join(lines) + '\n'
