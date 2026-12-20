"""把常见题目写法转换为同一套可核验的初等命题输入。"""
from __future__ import annotations

import re

from .statement import DOMAINS, Problem, parse_problem


class EntryError(ValueError):
    def __init__(self, message, field, suggest_domain=None):
        super().__init__(message)
        self.field = field
        self.suggest_domain = suggest_domain


_WIDTH = {n: n - 0xFEE0 for n in range(0xFF01, 0xFF5F)}
_WIDTH.update(str.maketrans({'　': ' ', '、': ',', '。': ';', '−': '-', '–': '-',
                            '≥': '>=', '≤': '<=', '≠': '!=', '∣': '|', '×': '*', '·': '*',
                            '÷': '/', '⋅': '*'}))
_COMMANDS = {'ge': '>=', 'geq': '>=', 'geqslant': '>=', 'le': '<=', 'leq': '<=', 'leqslant': '<=',
             'ne': '!=', 'neq': '!=', 'cdot': '*', 'times': '*', 'div': '/', 'mid': '|',
             'Rightarrow': '=>', 'implies': '=>', 'vdash': '⊢'}
_COMPARISONS = {'大于或等于': '>=', '大于等于': '>=', '不小于': '>=', '不少于': '>=', '不低于': '>=',
                '小于或等于': '<=', '小于等于': '<=', '不大于': '<=', '不超过': '<=',
                '不等于': '!=', '大于': '>', '小于': '<', '等于': '='}
_MARKER = re.compile(r'(?:则|那么|所以|因此)?\s*(?:求证|证明)|则|那么|所以|因此|=>|⇒|⟹|->|→|⊢')
_RANGE = {'实数': ('real', ''), '正实数': ('real', '>0'), '非负实数': ('real', '>=0'),
          '负实数': ('real', '<0'), '非正实数': ('real', '<=0'), '整数': ('integer', ''),
          '非负整数': ('natural', ''), '自然数': ('natural', ''), '正整数': ('positive', ''),
          'ℝ': ('real', ''), 'ℤ': ('integer', ''), 'ℕ₀': ('natural', ''), 'ℕ⁺': ('positive', '')}
_DECLARATION = re.compile(r'(?:设\s*|令\s*)?([A-Za-z])\s*(?:均|都)?\s*(?:为|是|∈)\s*('
                          + '|'.join(_RANGE) + r')')


def _text(value, field):
    if not isinstance(value, str) or len(value) > 4096:
        raise EntryError('请输入 4096 字符以内的文本', field)
    value = value.translate(_WIDTH).replace('\r\n', '\n').replace('\r', '\n')
    # 仅去掉成对出现的数学模式标记。其间的换行视为数学公式的空白。
    wrapper = re.compile(r'\$\$([^$]*?)\$\$|\$([^$]*?)\$|\\\((.*?)\\\)|\\\[(.*?)\\\]', re.S)
    value = wrapper.sub(lambda m: next(g for g in m.groups() if g is not None).replace('\n', ' '), value)
    if '$' in value or re.search(r'\\[()\[\]]', value):
        raise EntryError('数学公式的 LaTeX 定界符未配对', field)

    # 推导命令要在分句前识别，其余命令留到关系式转换时处理。
    value = re.sub(r'\\(Rightarrow|implies|vdash)\b', lambda m: _COMMANDS[m[1]], value)
    value = re.sub(r'\\[,!;: ]', ' ', value)
    superscript = '⁰¹²³⁴⁵⁶⁷⁸⁹'
    value = re.sub(f'[{superscript}]+', lambda m: '^' + ''.join(str(superscript.index(c)) for c in m[0]), value)
    return value.strip().rstrip(';').strip()


def _commands(value, field):
    def command(m):
        name = m[1]
        if name in ('frac', 'dfrac', 'tfrac', 'sum'):
            return '\\' + name + ' '
        if name in _COMMANDS:
            return _COMMANDS[name] + ' '
        raise EntryError(f'暂不支持 LaTeX 命令 \\{name}', field)

    # \left 和 \right 仅用于普通圆括号，避免把绝对值等其他结构误解为运算。
    value = re.sub(r'\\left\s*(?=\()|\\right\s*(?=\))', '', value)
    value = re.sub(r'\\([A-Za-z]+)', command, value)
    if re.search(r'\\(?!frac\b|dfrac\b|tfrac\b|sum\b)', value):
        raise EntryError('暂不支持这个 LaTeX 写法', field)
    return value.strip().rstrip(';').strip()


def _split(value, delimiters, field):
    """仅在括号、LaTeX 花括号外分开条件或多行题目。"""
    parts = []
    stack = []
    start = 0
    for i, c in enumerate(value):
        if c in '({':
            stack.append(c)
        elif c in ')}':
            if not stack or stack.pop() != {'}': '{', ')': '('}[c]:
                raise EntryError('请检查括号是否配对', field)
        elif c in delimiters and not stack:
            part = value[start:i].strip()
            if part:
                parts.append(part)
            start = i + 1
    if stack:
        raise EntryError('请检查括号是否配对', field)
    if value[start:].strip():
        parts.append(value[start:].strip())
    return parts


def _separate(text):
    if not text:
        raise EntryError('请输入题目或待证结论', 'text')
    known = bool(re.match(r'^(?:已知|若|如果|假设)\s*', text))
    text = re.sub(r'^(?:已知|若|如果|假设)\s*:?\s*', '', text, count=1)
    markers = list(_MARKER.finditer(text))
    if len(markers) > 1:
        raise EntryError('请使用一个“求证”或推导箭头区分条件和结论', 'text')
    if markers:
        m = markers[0]
        given = text[:m.start()].rstrip(' \t\n,;:')
        goal = text[m.end():].lstrip(' \t\n:')
        if not given and not ('求证' in m[0] or '证明' in m[0]):
            raise EntryError('请在推导符号前输入已知条件', 'text')
    elif ':' in text:
        if text.count(':') != 1:
            raise EntryError('请使用一个冒号区分条件和结论', 'text')
        given, goal = text.split(':')
        given = given.rstrip(' \t\n,;')
        if not given.strip():
            raise EntryError('请在冒号前输入已知条件', 'text')
    else:
        lines = _split(text, '\n', 'text')
        if known or re.match(r'^(?:设|令)\s*', text):
            raise EntryError('请在条件后写“求证”及待证结论', 'text')
        given, goal = '\n'.join(lines[:-1]), lines[-1] if lines else ''
    if not goal.strip():
        raise EntryError('请补充待证结论', 'text')
    if known and not given.strip():
        raise EntryError('请补充已知条件，或直接输入待证结论', 'text')
    return given, goal


def split_text(text: str) -> tuple[str, str]:
    """分开整题的条件和结论，保留尚未识别的表达式。"""
    return _separate(_text(text, 'text'))


def _group(value, pos, opening, closing, field):
    if pos == len(value) or value[pos] != opening:
        raise EntryError(f'请使用 {opening}...{closing} 标明运算范围', field)
    level = 1
    for end in range(pos + 1, len(value)):
        if value[end] == opening:
            level += 1
        elif value[end] == closing:
            level -= 1
            if level == 0:
                return value[pos + 1:end], end + 1
    raise EntryError('请检查括号是否配对', field)


def _skip_space(value, pos):
    while pos < len(value) and value[pos].isspace():
        pos += 1
    return pos


def _latex(value, field):
    # 从最内层分式开始替换，保留运算优先级。
    while matches := list(re.finditer(r'\\(?:[dt]?frac)\b', value)):
        m = matches[-1]
        a, end = _group(value, _skip_space(value, m.end()), '{', '}', field)
        b, end = _group(value, _skip_space(value, end), '{', '}', field)
        value = value[:m.start()] + f'(({a})/({b}))' + value[end:]
        if len(value) > 4096:
            raise EntryError('表达式太长，请简化输入', field)

    value = re.sub(r'\^\s*\{\s*(\d+)\s*\}', r'^\1', value)
    while matches := list(re.finditer(r'\\sum\b', value)):
        m = matches[-1]
        bounds = re.match(r'\s*_\s*\{\s*([A-Za-z])\s*=\s*([01])\s*\}\s*\^\s*(?:\{\s*([A-Za-z])\s*\}|([A-Za-z]))',
                          value[m.end():])
        if not bounds:
            raise EntryError('求和请写成 \\sum_{k=1}^{n} k^2 或 sum(k,1,n,k^2)', field)
        start = _skip_space(value, m.end() + bounds.end())
        if start < len(value) and value[start] in '({':
            opening = value[start]
            body, end = _group(value, start, opening, ')' if opening == '(' else '}', field)
            # 紧跟乘积会造成求和范围歧义。
            tail = value[end:].lstrip()
            if tail and re.match(r'[A-Za-z0-9(*/^]', tail):
                raise EntryError('请用括号标明整个求和项，例如 \\sum_{k=1}^{n}(k*(k+1))', field)
        else:
            relation = re.search(r'<=|>=|!=|[=<>|,;)]', value[start:])
            end = start + relation.start() if relation else len(value)
            body = value[start:end].strip()
            if not body or not re.fullmatch(r'[A-Za-z0-9.^* \t]+', body):
                raise EntryError('请用括号标明求和项，例如 \\sum_{k=1}^{n}(k^2+1)', field)
        index, lower, upper1, upper2 = bounds.groups()
        value = value[:m.start()] + f'sum({index},{lower},{upper1 or upper2},{body})' + value[end:]
    if '{' in value or '}' in value:
        raise EntryError('仅支持整数指数、分式及有限和中的 LaTeX 花括号', field)
    return value


def _relation(value, field):
    value = re.sub('|'.join(_COMPARISONS), lambda m: _COMPARISONS[m[0]], value)
    if re.search(r'[A-Za-z0-9][A-Za-z]\s*(?:的\s*)?(?:平方|立方|(?:\d+|[零一二三四五六七八九十])\s*次方)', value):
        raise EntryError('请用括号标明乘积的乘方，例如 (ab)^2 或 a*b^2', field)
    value = re.sub(r'([A-Za-z0-9)])\s*(?:的\s*)?(平方|立方)',
                   lambda m: m[1] + ('^2' if m[2] == '平方' else '^3'), value)
    numerals = dict(zip('零一二三四五六七八九十', range(11)))
    value = re.sub(r'([A-Za-z0-9)])\s*(?:的\s*)?(\d+|[零一二三四五六七八九十])\s*次方',
                   lambda m: m[1] + '^' + str(numerals[m[2]] if m[2] in numerals else m[2]), value)
    value = _latex(_commands(value, field), field)
    if '整除' in value:
        reverse = re.fullmatch(r'(.+?)\s*(?:能|可以|可)?被\s*(.+?)\s*整除', value)
        if reverse:
            value = reverse[2] + ' | ' + reverse[1]
        elif value.count('整除') == 1:
            value = value.replace('整除', ' | ')
    if re.search(r'[\u3400-\u9fff]', value):
        raise EntryError('这段中文暂无法识别，请写成变量和关系式（例如 a>=b）', field)
    if re.search(r'\b(?:sin|cos|tan|cot|log|ln|sqrt|exp|abs)', value):
        raise EntryError('暂不支持此函数，请使用多项式或有限和', field)
    return value.strip()


def normalise_relation(value: str, *, field='text') -> str:
    """规范关系式符号和受支持的 LaTeX，不进行多项式解析。"""
    return _relation(_text(value, field), field)


def _conditions(value, field):
    value = re.sub(r'^(?:已知|若|如果|假设)\s*:?\s*', '', value, count=1)
    value = re.sub(r'并且|且', ',', value)
    conditions, declarations, pending = [], [], []
    for part in _split(value, ',;\n', field):
        m = _DECLARATION.fullmatch(part)
        if m:
            scope, constraint = _RANGE[m[2]]
            names = pending + [m[1]]
            declarations.extend((name, scope) for name in names)
            if constraint:
                conditions.extend(name + constraint for name in names)
            pending = []
        elif m := re.fullmatch(r'(?:设\s*|令\s*)?([A-Za-z])', part):
            pending.append(m[1])
        else:
            if pending:
                raise EntryError('请补充变量的范围或比较关系', field)
            conditions.append(_relation(part, field))
    if pending:
        raise EntryError('请补充变量的范围或比较关系', field)
    return conditions, declarations


def parse_entry(*, domain='real', text=None, given='', goal='') -> Problem:
    """接受整题或条件/结论双栏输入，返回原解析器的 Problem。"""
    if not isinstance(domain, str) or domain not in DOMAINS:
        raise EntryError('请选择实数、整数、非负整数或正整数', 'domain')
    given_field, goal_field = 'given', 'goal'
    if text is not None:
        given_field = goal_field = 'text'
        given, goal = split_text(text)
    else:
        if isinstance(given, (list, tuple)) and all(isinstance(part, str) for part in given):
            given = '\n'.join(given)
        given = _text(given, given_field)
        goal = re.sub(r'^(?:求证|证明)\s*:?\s*', '', _text(goal, goal_field), count=1)
    conditions, declarations = _conditions(given, given_field)
    goal = _relation(goal, goal_field)
    if not goal:
        raise EntryError('请补充待证结论', goal_field)

    selected = domain
    if declarations:
        scopes = {scope for _, scope in declarations}
        if len(scopes) != 1:
            raise EntryError('暂不支持混合变量范围，请统一变量的范围', given_field)
        domain = next(iter(scopes))
    try:
        problem = parse_problem(goal, conditions, domain)
    except ValueError as error:
        message = str(error)
        field = given_field if message.startswith(('第 ', '已知条件', '最多可输入')) else goal_field
        suggest_domain = None
        if not declarations:
            if '整除关系需要选择' in message:
                suggest_domain = 'natural' if any('sum(' in s for s in (*conditions, goal)) else 'integer'
            elif '有限和的上限需取' in message and domain in ('real', 'integer'):
                suggest_domain = 'natural'
        raise EntryError(message, field, suggest_domain) from None
    if declarations and selected != domain and set(problem.names) - {name for name, _ in declarations}:
        raise EntryError('请补充其余变量的范围，或选择与声明一致的变量范围', given_field)
    return problem
