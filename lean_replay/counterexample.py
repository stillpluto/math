"""把具体赋值作为原命题的否定证明。各个域条件、前提与矛盾均交给 Lean。"""
from .emit import (Rejected, _Parser, _check_name, _fraction,
                   _rat, _render, _tokenize, _variables)


def emit_counterexample(goal, certificate, name, *, domain, given):
    _check_name(name)
    proof = certificate['proof']
    if set(proof) != {'rule', 'values'} or proof['rule'] != 'counterexample':
        raise Rejected('反例必须提供且只提供具体赋值')
    typ = 'ℝ' if domain == 'real' else 'ℤ'
    variables = []

    def statement(text):
        op, lhs, rhs = _Parser(_tokenize(text)).parse_goal()
        _variables(lhs, variables)
        _variables(rhs, variables)
        relation = '=' if op == '=' else '≥'
        return f'({_render(lhs, typ)} {relation} {_render(rhs, typ)})'

    conclusion = statement(goal)
    assumptions = [statement(s) for s in given]
    values = proof['values']
    if not isinstance(values, dict) or set(values) != set(variables):
        raise Rejected('反例变量与原题不符')
    args = []
    for v in variables:
        value = _fraction(values[v], '反例赋值')
        if typ == 'ℤ' and value.denominator != 1:
            raise Rejected('整数域反例须为整数')
        args.append(_rat(value, typ))
    if domain in ('natural', 'positive'):
        order = '≤' if domain == 'natural' else '<'
        assumptions = [f'(0 {order} x_{v})' for v in variables] + assumptions
    proposition = ' → '.join([*assumptions, conclusion])
    if variables:
        names = ' '.join('x_' + v for v in variables)
        proposition = f'∀ ({names} : {typ}), {proposition}'
    args.extend(['(by norm_num)'] * len(assumptions))
    instance = ' '.join(['h', *args])
    return '\n'.join([
        'import Mathlib.Data.Real.Basic',
        'import Mathlib.Tactic.NormNum.Ineq',
        'import Mathlib.Tactic.NormNum.Pow',
        f'theorem {name} : ¬ ({proposition}) := by',
        '  intro h',
        f'  have bad := {instance}',
        '  norm_num at bad',
        f'#check {name}',
        f'#print axioms {name}', '',
    ])
