"""从已经核验的证明树排版。证明文字不作为任何推理步骤的输入。"""
import re
from collections import defaultdict

from .algebra import Equation, parse, var
from .facts import Common, Parity, State, saturate
from .forms import Value, Multiple, Representation, factor, norm, X, Y
from .rules import apply


def math(text):
    text = text.replace('*', r'\cdot ').replace('gcd(', r'\gcd(').replace('<=', r'\le')
    text = re.sub(r'\^(\d{2,})', r'^{\1}', text)
    return '$' + text + '$'


def fact(text):
    if ' 为' in text:
        name, kind = text.split(' 为')
        return math(name) + ' 为' + kind
    return math(text)


def _tree(node, earlier, lines, level, state):
    records = earlier | {row['id']: row for row in node['facts']}
    action, branches = node['action'], node['branches']
    op, i, *args = action
    premise = records[i]['fact']
    next_states = apply(state, action) if branches else {}

    def paragraph(text):
        lines.extend([text, ''])

    def join(rows):
        return '、'.join(fact(row['fact']) for row in rows)

    def deductions(refs):
        groups = defaultdict(list)
        for ref in refs:
            row = records[ref]
            if row['by'] in ('COP', 'MOD'):
                groups[row['by'], tuple(row['from'])].append(row)
        for (by, sources), rows in groups.items():
            reason = join(records[j] for j in sources)
            method = '对等式取模 4，' if by == 'MOD' else ''
            paragraph(f'由 {reason}，{method}可得 {join(rows)}。')

    if op == 'MIN':
        path = args[0]
        chain = path[0][0] + ''.join(f' {sign} {right}' for _, sign, right, _ in path)
        solution = state.at(i).witnesses(state.goal)
        order = math('(' + ', '.join(solution) + ')')
        bases = math('(' + ', '.join(map(str, solution.values())) + ')')
        reason = ''
        for left, relation, right, ref in path:
            if relation == '<' and ref:
                source = state.records[ref - 1].fact
                if (isinstance(source, Equation) and source.rhs.atom
                        and source.rhs.atom[1] > 1 and right == source.rhs.atom[0]):
                    reason = f'由 {math(str(source))} 和正数的同次幂严格递增，'
        paragraph(f'按 {order} 的顺序，新解为 {bases}。{reason}可得 {math(chain)}，与最小性矛盾。')
    elif op == 'FALSE':
        refs = [records[ref] for ref in records[i]['from']]
        deductions(ref for ref in records[i]['from'] if isinstance(state.records[ref-1].fact, Parity))
        paragraph('已知 ' + join(refs) + '。但' + premise + '，矛盾。')
    elif op == 'NORM':
        value = state.at(i, Value)
        t, p = value.form.coeffs[1], value.scale
        axes = ','.join(value.axes)
        form = norm(t, X, Y).text(('u', 'v'))
        parameter = next(iter(next_states.values()))
        rep = parameter.at(parameter.start+1, Representation)
        u, v = rep.axes
        r, s = rep.divisor
        paragraph('#' * level + ' 整数对的幂')
        paragraph(f'令 {math("Q(u,v) = " + form)}，使用文末定义的整数对乘法。'
                  f'取 {math(f"({r},{s})")}，它的范数为 {p}。'
                  f'枚举模 {p} 的坐标可验，只要 {p} 整除 {math("Q(" + axes + ")")}，'
                  f'这个整数对就整除 {math(f"({axes})")}。')
        paragraph(f'由 {math(premise)}、两坐标互素和 {math(f"gcd({value.root},{p}) = 1")}，'
                  f'用整数对引理可得 '
                  + math(f'({axes}) = (a,b)*({u},{v})^{value.exponent}') + '。'
                  f'其中 {math(f"Q({u},{v}) = {value.root}")}，'
                  f'{math(f"gcd({u},{v}) = 1")}。')
        signs = '将总负号吸收到奇次幂中，' if value.exponent % 2 else ''
        paragraph(f'枚举 {math(f"Q(a,b) = {p}")} 的整数解，{signs}需要检查 '
                  f'{len(branches)} 种系数。')
        for label, child in sorted(branches.items(), key=lambda pair: _size(pair[1])):
            paragraph('#' * (level+1) + ' ' + math('(a,b) = ' + label))
            paragraph('展开整数对的幂得到 ' + math(child['facts'][0]['fact']) + '。')
            _tree(child, records, lines, level+2, next_states[label])
    elif op in ('GCD', 'PARITY'):
        eq = state.at(i)
        pair = eq.gcd_pair if op == 'GCD' else [term.atom[0] for term in eq.lhs]
        title = ' 和 '.join(map(math, pair)) + (' 的最大公因数' if op == 'GCD' else ' 的奇偶性')
        paragraph('对 ' + math(premise) + '，按 ' + title + '分情况。')
        # 短分支先展示，交换对称的分支排在其依据之后。
        for key, child in sorted(branches.items(), key=lambda pair: _size(pair[1])):
            if 'mirror' in child:
                paragraph('另一种奇偶顺序可交换两个底数，分类前的条件、方程和下降量都保持不变。')
                continue
            label = join(r for r in child['facts'] if r['by'] in ('CASE', 'GCD'))
            paragraph('#' * level + ' ' + label)
            _tree(child, records, lines, level + 1, next_states[key])
    else:
        child = branches['next']
        rows = child['facts']
        after = next_states['next']
        if op == 'ORIENT':
            p, = args
            (x, k), (y, _), (z, _) = state.at(i).powers
            m = p*p
            values = sorted({pow(a, k, m) for a in range(m)})
            pair = next(v for ref, v in after.facts(Value) if ref > after.start)
            a, b = pair.axes
            w = pair.root
            paragraph(f'由 {math(premise)} 和互素性，三数两两互素。'
                      f'{k} 次幂模 {m} 的剩余类为 ' + '、'.join(map(str, values)) +
                      f'。逐一检查和式，三数中恰有一个被 {p} 整除。')
            paragraph(f'令 {math(w)} 为这个数。若它分别是 {math(z)}、{math(x)}、{math(y)}，'
                      f'就依次取 {math(f"({a},{b})")} 为 {math(f"({x},{y})")}、'
                      f'{math(f"({z},-{y})")}、{math(f"({z},-{x})")}。奇次幂可带符号移项，故 '
                      f'{math(str(pair))}，{math(f"gcd({a},{b}) = 1")}，'
                      f'{math(f"0 < {w} <= {z}")}。')
        elif op == 'DISTRIBUTE':
            value = state.at(i, Value)
            p = state.at(args[0], Multiple).prime
            _, (line,), q = factor(value.form)
            a, b = line.coeffs
            product = f'({line.text(value.axes)})({q.text(value.axes)}) = {value.root}^{value.exponent}'
            paragraph('分解为 ' + math(product) + '。奇次幂严格递增，因此底数和为正，余因子也为正。'
                      f'若有公共素因子，则模这个素数时，两坐标是 {math(f"({b},{-a})")} 的非零倍数。'
                      '因此该素数整除余因子在这点的值 '
                      f'{abs(q.value(b,-a))}。')
            paragraph(f'因 {p} 整除 {math(value.root)}，逐一检查模 {p*p} 的相容剩余类，'
                      f'余因子恰含一个因子 {p}。其他素因子只在一侧出现。'
                      f'比较两侧的素因子指数，得到 {join(rows[:3])}，从而 {fact(rows[3]["fact"])}。')
        elif op == 'COMPOSE':
            paragraph(f'代入 {math(premise)} 得 {fact(rows[0]["fact"])}。')
        elif op == 'ABS':
            value = state.at(i, Value)
            _, factors, _ = factor(value.form)
            terms = [f.text(value.axes) for f in factors]
            expression = '*'.join(f'({term})' if ' ' in term else term for term in terms)
            absolute = [r['fact'] for r in rows if r['by'] in ('FACTOR', 'EQ')]
            paragraph('约去常数并分解，得到 ' + math(f'|{expression}| = {value.root}^{value.exponent}') +
                      '。各因子都非零。任意两项的系数行列式为正负 1，'
                      '所以它们的公因子也整除两个互素坐标。')
            relation = '三个一次式中一项是另两项的和或差，故最大值等于其余两个之和。' if len(absolute) > 1 else ''
            paragraph('把这些因子的绝对值从小到大排列。' + relation + '于是有 ' +
                      '、'.join(map(math, absolute)) + '，各因子两两互素。')
        elif op == 'POWER':
            k = state.at(i).rhs.atom[1]
            paragraph(f'由 {math(premise)}，每个素因子的指数都被 {k} 整除，且只出现在一个因子中。'
                      '于是 ' + join(r for r in rows if r['by'] in ('POWER', 'POW')) + '。')
        elif op == 'PY':
            results = [r for r in rows if r['by'] == 'PY']
            refs = results[0]['from'][1:]
            deductions(refs)
            guards = join(records[ref] for ref in refs)
            paragraph(f'由于 {guards}，对 {math(premise)} 使用本原勾股参数化，得到 '
                      + join(results) + '。')
        elif op == 'SUB':
            definition = math(records[args[0]]['fact'])
            paragraph(f'把 {definition} 代入 {math(premise)}，得到 {fact(rows[0]["fact"])}。')
        elif op == 'CONJ':
            difference, total = state.at(i), state.at(args[0])
            terms = list(total.lhs)
            terms.remove(difference.rhs)
            v, = terms
            terms = list(difference.lhs)
            terms.remove(v)
            s, = terms
            minus = math(f'{s} = {difference.rhs} - {v}')
            plus = math(f'{total.rhs} = {difference.rhs} + {v}')
            paragraph(f'将两式写成 {minus} 和 {plus}。相乘并用平方差公式，得到 '
                      f'{fact(rows[0]["fact"])}。')
        elif op == 'CANCEL':
            paragraph(f'由 {math(premise)} 和同次幂整除性质，令 {fact(rows[0]["fact"])}。'
                      f'约去常数平方，得到 {fact(rows[1]["fact"])}。')
        elif op == 'SQ':
            roots = [r for r in rows if r['by'] == 'SQ']
            deductions(roots[0]['from'][1:])
            paragraph(f'在 {math(premise)} 中，左边的因子两两互素。'
                      f'每个素因子只出现在一项中，指数必须是偶数。因此 {join(roots)}。')
        elif op == 'SCALE':
            eq, common = state.at(i), state.at(args[0], Common)
            degree = dict(eq.powers)[common.a]
            divisor = math(str(var(common.d, degree)))
            shared = ' 和 '.join(math(str(var(x, degree))) for x in eq.gcd_pair)
            third = next(t for t in eq.terms if t.atom[0] not in eq.gcd_pair)
            paragraph(f'{divisor} 整除 {shared}，所以也整除 {math(str(third))}。'
                      '由同次幂整除性质，可以写成 ' +
                      join(r for r in rows if r['by'] in ('DIV', 'POW')) +
                      f'。代回约去 {divisor}，得到 {fact(rows[3]["fact"])}。')
        _tree(child, records, lines, level, after)


def _size(node):
    if 'mirror' in node:
        return float('inf')
    return 1 + sum(_size(child) for child in node['branches'].values() if 'mirror' not in child)


def totals(result):
    return {k: sum(row[k] for row in result['attempts'])
            for k in ('visited', 'tried', 'backtracks', 'cache', 'blocked')}


def markdown(result):
    cert = result['certificate']
    name, image = next(iter(cert['map'].items()))
    goal, candidate = math(cert['goal']), math(cert['candidate'])
    lines = [
        f'# {goal} 无正整数解', '',
        (f'记 {math(name + " = " + image)}。' if '^' not in image else
         f'假如原方程有解，令 {math(name + " = " + image)}，就得到 {candidate} 的解。'
         '因此只需证明后一个方程没有正整数解。'), '',
        '## 无穷递降', '',
        f'假设 {candidate} 有正整数解，取其中 {math(name)} 最小的一组。'
        f'此时不对 {math(name)} 附加其他条件。各分支里的新字母只在本分支内有效。'
        + ('整数对的坐标允许有负号，其他新变量均取正整数。' if _uses(cert['tree'], 'ORIENT')
           else '所有新变量均取正整数。'), ''
    ]
    state = saturate(State(parse(cert['candidate']), set(cert['rules']), parse(cert['goal']).names))
    _tree(cert['tree'], {}, lines, 3, state)
    lines.extend(['## 结论', '', f'所有情形都导致矛盾。因此 {candidate} 无正整数解，原方程 {goal} 也无正整数解。', ''])
    if _uses(cert['tree'], 'NORM'):
        lines.extend([NORM_LEMMA, ''])
    lines.extend(['## 搜索记录', ''])
    counts = totals(result)
    lines.extend([f'核验通过。最长分支为 {result["depth"]} 步。'
                  f'共访问 {counts["visited"]} 次状态，回溯 {counts["backtracks"]} 次。'
                  '同一状态在不同深度上限下访问会重复计数。', ''])
    targets = result['candidates']
    lines.extend(['| 深度上限 | ' + ' | '.join(map(math, targets)) + ' |',
                  '| ---: ' * (len(targets)+1) + '|'])
    table = defaultdict(dict)
    for row in result['attempts']:
        table[row['limit']][row['target']] = str(row['visited'])
    for limit, cells in table.items():
        lines.append(f'| {limit} | ' + ' | '.join(cells.get(t, '—') for t in targets) + ' |')
    lines.extend(['', '表中数值为状态访问次数。横线表示已找到证明或该目标已无待加深的路径。', ''])
    return '\n'.join(lines)


def _uses(node, rule):
    return 'action' in node and (node['action'][0] == rule or
                                 any(_uses(child, rule) for child in node['branches'].values()))


NORM_LEMMA = r"""## 整数对引理

设 $Q(u,v)=u^2+tuv+v^2$，其中 $t$ 为 $-1,0,1$ 之一。用以下乘法和共轭运算，普通整数 $n$ 对应 $(n,0)$。

$$
(a,b)(c,d)=(ac-bd,ad+bc+tbd),\qquad \overline{(a,b)}=(a+tb,-b).
$$

展开可验乘法满足交换律和结合律，$U\bar U=Q(U)$，且 $Q(UV)=Q(U)Q(V)$。对非零的除数 $V$，把 $U\bar V/Q(V)$ 的两个坐标分别四舍五入，误差对的 $Q$ 至多为 $3/4$。因此余数的 $Q$ 严格小于 $Q(V)$。反复相除即可求最大公因子，反向代入可将它写成原两对的线性组合。

设整数对 $P$ 的坐标互素，$Q(P)=p f^k$，其中 $p$ 是素数，$f,k$ 是正整数，$p$ 不整除 $f$，且 $4-t^2$ 是 $p$ 的正整数次幂。还要求已找到 $Q(D)=p$ 且整除 $P$ 的整数对 $D$。核验时枚举模 $p$ 的所有满足 $Q(P)\equiv 0\pmod p$ 的坐标，检查 $P\bar D$ 两坐标均被 $p$ 整除。

写 $P=DU$，则 $Q(U)=f^k$，且 $U=(r,s)$ 的坐标仍互素。若 $V$ 同时整除 $U,\bar U$，则它整除二者的差 $s(-t,2)$。所以 $Q(V)$ 同时整除 $f^k$ 和 $s^2(4-t^2)$。因为 $\gcd(r,s)=1$，可得 $\gcd(Q(U),s)=1$，故 $Q(V)=1$。这样的整数对有乘法逆元，称为单位。

令 $G=\gcd(U,f)$。互素的两个整数对取正整数次幂仍互素，可将它们等于 1 的线性组合升到 $2k-1$ 次方再展开验证。因此忽略单位因子时，

$$
G^k=\gcd(U^k,f^k)=\gcd(U^k,U\bar U)=U.
$$

把单位并入 $D$，就有 $P=(a,b)G^k$，其中 $Q(a,b)=p$、$Q(G)=f$。若某整数大于 1 且整除 $G$ 的两个坐标，它也会整除 $P$ 的两个坐标，故 $G$ 两坐标互素。由 $2Q(a,b)\ge a^2+b^2$ 可知系数可穷举。

关于 $t=-1$ 时的范数和带余除法，另见 [Clark 大学代数讲义，第 86 页](https://mathcs.clarku.edu/~djoyce/ma225/algebra.pdf#page=96)。"""
