"""平面三角形的作图、角匹配与相似比。边长等式交给通用多项式内核。"""
from __future__ import annotations

import re
from dataclasses import dataclass, replace
from itertools import combinations, permutations
from string import ascii_uppercase

from . import entry
from .entry import EntryError
from .facts import require
from .statement import Fact, Problem, _normalize, add, mono, mul, parse_problem

RULES = frozenset({'ALTITUDE', 'SIMILAR'})
_MARK = re.compile(r'三角形|直角|垂直|[△Δ∠⊥]|角\s*[A-Z]|\\(?:triangle|angle|perp)\b')


def _edge(x, y):
    return ''.join(sorted((x, y)))


@dataclass
class Triangle(Problem):
    vertices: str
    right: str | None
    foot: str
    edges: dict[str, str]

    def header(self):
        data = super().header()
        conditions = ['△' + self.vertices]
        if self.right:
            conditions.append(f'∠{self.right} = 90°')
        return {**data, 'schema': 'triangle/1', 'given': conditions + data['given']}

    def display(self, text):
        return text.translate(str.maketrans({symbol: side for side, symbol in self.edges.items()}))

    def side(self, x, y):
        return mono(self.edges[_edge(x, y)])

    def diagram(self, steps):
        return {'vertices': self.vertices, 'right': self.right,
                'foot': self.foot if any(s['op'] == 'ALTITUDE' for s in steps) else None,
                'matches': [s['triangles'] for s in steps if s['op'] == 'SIMILAR']}


def _symbols(text):
    text = re.sub(r'\^\s*(?:\{\s*\\circ\s*\}|\\circ)|度', '°', text)
    for prefix, sign in [(r'\triangle', '△'), (r'\angle', '∠'), (r'\perp', '⊥')]:
        text = text.replace(prefix, sign)
    return _normalize(text).replace('Δ', '△').replace('。', ';').rstrip(';')


def _parse_shape(given, goal, field):
    given = re.sub(r'^(?:已知|若|设|在)\s*[:：]?\s*', '', given.strip())
    given = re.sub(r'\s*(?:中|并且|且)\s*', ',', given)
    given = re.sub(r'((?:三角形|△)\s*[A-Z]{3})\s*(?=∠|角|[A-Z])', r'\1,', given)
    vertices, right, declared_right, others = '', None, False, []
    angle_points = set()
    for raw in re.split('[,;\n]', given):
        part = re.sub(r'\s+', '', raw)
        if not part:
            continue
        tri = re.fullmatch(r'(?:在)?(直角)?(?:三角形|△)([A-Z]{3})', part)
        named = re.fullmatch(r'(?:△)?([A-Z]{3})(?:是|为)(直角)?三角形', part)
        if tri or named:
            if vertices:
                raise EntryError('一次请输入一个三角形', field)
            vertices = tri[2] if tri else named[1]
            declared_right = bool(tri[1] if tri else named[2])
            continue
        angle = re.fullmatch(r'(?:∠|角)?([A-Z](?:[A-Z]{2})?)(?:=|为|是|等于)(?:90°?|直角)', part)
        perp = re.fullmatch(r'([A-Z]{2})(?:⊥|垂直于?)([A-Z]{2})', part)
        if angle:
            marks = angle[1]
            if len(set(marks)) != len(marks):
                raise EntryError('角的顶点和两端必须不同', field)
            point = marks[len(marks)//2]
            angle_points.update(marks)
        elif perp:
            common = set(perp[1]) & set(perp[2])
            if len(common) != 1 or len(set(perp[1]+perp[2])) != 3:
                raise EntryError('垂直的两边需要恰好一个公共端点，例如 AC⊥BC', field)
            point, = common
            angle_points.update(perp[1]+perp[2])
        elif '∠' in part or '角' in part:
            raise EntryError('目前支持直角，例如 ∠C=90° 或 AC⊥BC', field)
        else:
            others.append(raw)
            continue
        if right and right != point:
            raise EntryError('同一三角形不能有两个直角', field)
        right = point
    if not vertices and right:
        points = angle_points if len(angle_points) == 3 else angle_points | set(re.findall('[A-Z]', goal))
        vertices = ''.join(sorted(points))
    if len(vertices) != 3 or len(set(vertices)) != 3 or not angle_points <= set(vertices):
        raise EntryError('请用三个不同的大写字母标明三角形，角的顶点应在其中', field)
    if declared_right and not right:
        raise EntryError('请标明直角顶点，例如 ∠C=90°', field)
    return vertices, right, others


def parse_triangle(*, domain='real', text=None, given='', goal=''):
    if domain != 'real':
        raise EntryError('几何中的边长按实数处理', 'domain', 'real')
    given_field, goal_field = 'given', 'goal'
    if text is not None:
        given_field = goal_field = 'text'
        given, goal = entry.split_text(_symbols(text))
    if len(given) > 2048:
        raise EntryError('三角形的已知条件过长', given_field)
    given, goal = _symbols(given), _symbols(goal)
    vertices, right, others = _parse_shape(given, goal, given_field)
    foot = next(x for x in ascii_uppercase if x not in vertices)
    # 每条无向线段只占一个多项式变量。辅助点未作出前不允许出现在原题中。
    edges = {_edge(x, y): key for (x, y), key in zip(combinations(vertices + foot, 2), 'pqrstu')}

    def relation(raw, field):
        # 几何语境中，一个线段名是一个整体；预览统一展开对边小写记号。
        raw = re.sub(r'([A-Z]{2})\s*(?:的\s*)?平方', r'\1^2', raw)
        raw = re.sub(r'(?<=[²³0-9A-Z)])\s*加上?\s*', '+', raw)
        s = _normalize(entry.normalise_relation(raw, field=field))
        for vertex in vertices:
            opposite = _edge(*(x for x in vertices if x != vertex))
            s = re.sub(rf'(?<![a-z]){vertex.lower()}(?![a-z])', opposite, s)
        if not s or len(s) > 256 or re.search('[a-z]', s):
            raise EntryError('请用两个顶点表示边长，例如 AC² + BC² = AB²', field)

        def side(m):
            x, y = m[0]
            if x == y or x not in vertices or y not in vertices:
                raise EntryError(f'线段 {m[0]} 不属于 △{vertices}', field)
            return edges[_edge(x, y)]

        algebra = re.sub(r'[A-Z]{2}', side, s)
        if re.search('[A-Z]', algebra):
            raise EntryError('每条线段需要两个大写字母，例如 AB', field)
        try:
            statement = parse_problem(algebra).goal
        except ValueError as error:
            raise EntryError(str(error), field) from None
        return replace(statement, source=s)

    if len(others) > 16:
        raise EntryError('最多可添加 16 条边长条件', given_field)
    conditions = [relation(s, given_field) for s in others]
    names = tuple(symbol for edge, symbol in edges.items() if foot not in edge)
    return Triangle(conditions, relation(goal, goal_field), 'real', names, {}, vertices, right, foot, edges)


def parse_math(goal, given='', domain='real'):
    """命令行和核验使用同一个明确标记的几何入口；普通字母乘积保持原义。"""
    if isinstance(given, (list, tuple)) and all(isinstance(s, str) for s in given):
        given = '\n'.join(given)
    if isinstance(given, str) and isinstance(goal, str) and _MARK.search(given + ' ' + goal):
        return parse_triangle(given=given, goal=goal, domain=domain)
    return parse_problem(goal, given, domain)


def parse_draft(data):
    """网页整题与分栏模式共用的解析入口，返回可重放的规范题目。"""
    if not isinstance(data, dict):
        raise EntryError('请输入一道题', 'text')
    if 'text' in data:
        fields = {'text': data['text']}
    else:
        fields = {'given': data.get('given', ''), 'goal': data.get('goal', '')}
    for key, value in fields.items():
        if not isinstance(value, str) or len(value) > 4096:
            raise EntryError('请输入 4096 字符以内的文本', key)
    parse = parse_triangle if _MARK.search(' '.join(fields.values())) else entry.parse_entry
    return parse(domain=data.get('domain', 'real'), **fields)


def _acute(problem, x):
    # 非退化三角形内角和为 180°，已有一个直角时，余下两角都是锐角。
    return problem.right is not None and x in problem.vertices and x != problem.right


def _base(problem, vertex):
    return tuple(x for x in problem.vertices if x != vertex)


def _angle(problem, tri, i):
    """同射线的角用同一个键表示，已证直角统一表示为 R。"""
    vertex = tri[i]
    x, y = tri[(i+1) % 3], tri[(i+2) % 3]
    foot = problem.foot
    if vertex == foot or vertex == problem.right and foot not in tri:
        return 'R'
    ends = _base(problem, problem.right)
    if vertex in ends and foot in (x, y):
        other = next(t for t in ends if t != vertex)
        x, y = (other if t == foot else t for t in (x, y))
    return vertex + _edge(x, y)


def _triangles(problem):
    for points in combinations(problem.vertices + problem.foot, 3):
        # 投影点和底边两端共线，另三组三点均不共线。
        if problem.right in points:
            yield ''.join(points)


def _equal_angles(problem, a, b):
    return [i for i in range(3) if _angle(problem, a, i) == _angle(problem, b, i)]


def proposals(problem, pool, depth, op):
    if op == 'ALTITUDE' and depth == 1:
        for vertex in problem.vertices:
            if all(_acute(problem, x) for x in _base(problem, vertex)):
                yield {'op': op, 'refs': [], 'vertex': vertex, 'foot': problem.foot}
    if op != 'SIMILAR':
        return
    for ref, line in enumerate(pool, 1):
        if line.step['op'] != 'ALTITUDE' or line.depth != depth-1:
            continue
        for a, other in combinations(_triangles(problem), 2):
            for order in permutations(other):
                b = ''.join(order)
                if len(_equal_angles(problem, a, b)) >= 2:
                    for i, j in combinations(range(3), 2):
                        yield {'op': op, 'refs': [ref], 'triangles': [a, b], 'sides': [i, j]}


def derive(problem, step, parents):
    """重新检查垂足位置、三角形非退化性、两个对应角和所取的对应边。"""
    require(isinstance(problem, Triangle), '几何规则需要三角形条件')
    if step['op'] == 'ALTITUDE':
        vertex, foot = step['vertex'], step['foot']
        require(not parents and vertex in tuple(problem.vertices) and foot == problem.foot, '垂线的顶点或垂足无效')
        x, y = _base(problem, vertex)
        require(_acute(problem, x) and _acute(problem, y), '不能确定垂足在边的内部')
        p = add(add(problem.side(x, foot), problem.side(y, foot)), problem.side(x, y), -1)
        detail = (f'在 $△{problem.vertices}$ 中，${x}$、${y}$ 处的两个角之和为 $90°$，都是锐角。'
                  f'从 ${vertex}$ 作 ${vertex}{foot} ⊥ {x}{y}$，垂足 ${foot}$ 在边 ${x}{y}$ 内部。'
                  f'因此 ${x}{foot} + {foot}{y} = {x}{y}$。')
        return Fact(p, '='), detail

    require(len(parents) == 1 and parents[0].step['op'] == 'ALTITUDE', '相似关系缺少有效作图依据')
    a, b = step['triangles']
    triangles = [tuple(sorted(t)) for t in _triangles(problem)]
    require(all(isinstance(t, str) and tuple(sorted(t)) in triangles for t in (a, b))
            and set(a) != set(b), '对应三角形不存在或三点共线')
    angles = _equal_angles(problem, a, b)
    require(len(angles) >= 2, '对应角不满足两角相等')
    i, j = step['sides']
    require(type(i) is type(j) is int and 0 <= i < j < 3, '对应边编号错误')

    def opposite(tri, index):
        return _edge(tri[(index+1) % 3], tri[(index+2) % 3])

    def angle(tri, index):
        return '∠' + tri[index-1] + tri[index] + tri[(index+1) % 3]

    x, y, u, v = opposite(a, i), opposite(a, j), opposite(b, i), opposite(b, j)
    p = add(mul(problem.side(*x), problem.side(*v)), mul(problem.side(*y), problem.side(*u)), -1)
    matches = '，'.join(f'${angle(a, k)} = {angle(b, k)}$' for k in angles[:2])
    detail = (f'{matches}，故 $△{a} ∼ △{b}$。'
              f'由对应边成比例 ${x}/{u} = {y}/{v}$，交叉相乘得 ${x}*{v} = {y}*{u}$。')
    return Fact(p, '='), detail
