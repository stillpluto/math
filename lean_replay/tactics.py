"""独立 Lean 文件共享的算术策略、分类覆盖和非负性证明。"""
from pathlib import Path

from .emit import Unsupported

IMPORTS = Path(__file__).with_name('Elementary.lean').read_text(encoding='utf-8')
# 合并成独立源码时复用 Elementary.lean 已包含的导入。
ROOT_LEMMAS = '\n'.join(line for line in Path(__file__).with_name('Roots.lean')
                       .read_text(encoding='utf-8').splitlines() if not line.startswith('import '))


def indent(lines):
    return ['  ' + line for line in lines]


def branch(lines):
    return ['· ' + lines[0], *indent(lines[1:])]


def close(hints=()):
    if hints:
        extra = ', '.join(hints)
        return f'first | elementary_arith | nlinarith [{extra}]'
    return 'elementary_arith'


def residue_cases(variables, modulus):
    """带余除法覆盖所有剩余类，按原假设和目标在 Lean 内重算矛盾。"""
    if not variables:
        return [close()]
    if modulus ** len(variables) > 256:
        raise Unsupported('剩余类分支超过当前 Lean 展开预算')
    lines = []
    for var in variables:
        x = 'x_' + var
        choices = ' ∨ '.join(f'{x} = {modulus} * t + {r}' for r in range(modulus))
        lines += [f'have split_{var} : ∃ t : ℤ, {choices} := ⟨{x} / {modulus}, by omega⟩']
    splits = []
    for var in variables:
        choices = ' | '.join(['rfl'] * modulus)
        splits.append(f'rcases split_{var} with ⟨k_{var}, {choices}⟩')
    lines.append(' <;> '.join(splits + ['ring_nf at *', '(first | omega | norm_num at *)']))
    return lines


def half_line(v, side):
    """有限前缀逐项核对，尾部引入非负变量并以原式核对平移后的恒等式。"""
    shift = side['shift']
    expr = f'-x_{v}' if side['side'] == 'neg' else f'x_{v}'
    steps = []
    if shift:
        steps += [f'by_cases early : {expr} < {shift}']
        disj = ' ∨ '.join(f'x_{v} = {-i if side["side"] == "neg" else i}' for i in range(shift))
        cases = ' | '.join(['rfl'] * shift)
        steps += branch([f'have values : {disj} := by omega',
                         f'rcases values with {cases} <;> norm_num'])
    tail = ' + '.join(f'({c} : ℤ) * t^{i}' for i,c in enumerate(side['tail']) if c) or '0'
    replacement = f'-(t+{shift})' if side['side'] == 'neg' else f't+{shift}'
    steps += [f'let t : ℤ := {expr} - {shift}', 'have ht : 0 ≤ t := by omega',
              f'have replaceVar : x_{v} = {replacement} := by omega',
              'rw [replaceVar]', f'have tail : 0 ≤ {tail} := by positivity',
              'linarith only [tail]']
    return steps


def nonnegative(variables, sides):
    attempts = []
    for v in reversed(variables):
        steps = half_line(v, sides[0])
        if len(sides) == 2:
            steps = [f'by_cases sign : 0 ≤ x_{v}', *branch(steps),
                     *branch(half_line(v, sides[1]))]
        attempts += ['| (', *indent(steps), '  )']
    return ['first', *attempts]
