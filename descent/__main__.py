"""python3 -m descent prove / search / verify / serve"""
import argparse
import json
from pathlib import Path
import sys

from . import DEFAULT_DEPTH
from .check import verify
from .facts import RULES
from .gdcheck import GENERIC_RULES
from .logic import ALL_RULES, verify as verify_statement
from .statement import DOMAINS


def parser():
    cli = argparse.ArgumentParser(description='初等数学证明搜索器')
    commands = cli.add_subparsers(dest='command', required=True)
    prove = commands.add_parser('prove', help='由给定条件搜索证明或反例')
    prove.add_argument('--library', type=Path, help='本次可引用的 JSON 证明目录，默认 results')
    prove.add_argument('--experimental-qrep', action='store_true',
                       help='量化命题实验：允许预设表示法路线及其代换，不计入自主发现')
    find = commands.add_parser('search', help='旧入口，证明正整数幂和方程无解')
    check = commands.add_parser('verify', help='指定原题，独立重放证明文件')
    web = commands.add_parser('serve', help='启动本地证明搜索网页')
    web.add_argument('--port', type=int, default=0, help='本机端口，默认自动选择可用端口')
    web.add_argument('--open', action='store_true', help='启动后用浏览器打开网页')
    for cmd in (prove, find, check):
        cmd.add_argument('goal', help='用引号包围的待证结论或原方程')
        allowed = RULES if cmd is find else ALL_RULES
        cmd.add_argument('--disable', action='append', default=[], choices=sorted(allowed),
                         help='禁用一条规则，可重复')
    for cmd in (prove, check):
        cmd.add_argument('--given', action='append', default=[], help='一条或多条已知条件，可重复')
        cmd.add_argument('--domain', choices=DOMAINS, help='通用命题的变量范围，默认 real')
    for cmd in (prove, find):
        cmd.add_argument('--depth', type=int, default=DEFAULT_DEPTH, help='最大分支深度，默认 %(default)s')
        cmd.add_argument('--original-only', action='store_true', help='递降时不生成更强的目标')
        cmd.add_argument('--reverse', action='store_true', help='反转候选动作的尝试顺序')
        cmd.add_argument('--proof', type=Path, help='保存可重放的 JSON 证据')
        cmd.add_argument('--markdown', type=Path, help='保存可读报告')
    check.add_argument('proof', type=Path, help='JSON 证明文件')
    return cli


def _descent_rules(args):
    """CLI --disable 到递降内核规则集的映射。

    量化/算术入口的递降子证明只用通用白名单 (GENERIC_RULES)：
    禁用 PY/SQ 即从该集合中扣除，得到其子集而非构造模式规则集
    (构造集额外引入 ROOTS，只供 gdescent 构造搜索使用，
    qsearch 路由并不产生 ROOTS 步骤)。
    """
    return GENERIC_RULES - set(args.disable)


def _arithmetic_cli_eligible(args):
    """定制选项（disable/定理库/深度/反转/递降限定）非默认时不抢占旧证明器。"""
    return (not (set(args.disable) - {'PY', 'SQ'})
            and args.library is None
            and not args.reverse
            and not args.original_only
            and args.depth == DEFAULT_DEPTH)


def main():
    args = parser().parse_args()
    if args.command == 'serve':
        from .server import serve
        serve(args.port, open_browser=args.open)
        return 0
    if args.command in ('prove', 'verify'):
        from .qformula import arithmetic_context, quantified_context
        context = quantified_context(args.goal, args.given)
        if context is not None:
            return quantified(args, context)
        if args.command == 'prove' and args.experimental_qrep:
            raise ValueError('--experimental-qrep 只适用于量化命题')
        arith_given = '\n'.join(args.given)
        if arithmetic_context(args.goal, arith_given, args.domain or 'real'):
            if args.command == 'verify':
                out = arithmetic(args, arith_given)
                if out is not None:
                    return out
            elif _arithmetic_cli_eligible(args):
                out = arithmetic(args, arith_given)
                if out is not None:
                    return out
    rules = ALL_RULES.difference(args.disable)
    if args.command == 'verify':
        data = json.loads(args.proof.read_text(encoding='utf-8'))
        if isinstance(data, dict) and data.get('schema') in ('elementary/1', 'triangle/1'):
            depth = verify_statement(args.goal, data, given=args.given,
                                     domain=args.domain or 'real', rules=rules)
            outcome = '反例成立' if data['method'] == 'WITNESS' else '命题成立'
            print(f'核验通过。{outcome}，最长分支 {depth} 步。')
            return 0
        if args.domain or args.given:
            raise ValueError('旧版递降记录不接受额外条件和变量范围')
        depth = verify(args.goal, data, rules=rules & RULES)
        print(f'核验通过。{data["goal"]} 无正整数解，最长分支 {depth} 步。')
        return 0

    from .report import markdown, totals
    from .search import search

    if args.proof and args.markdown and args.proof.resolve() == args.markdown.resolve():
        raise ValueError('证明和 Markdown 需要使用不同的文件名')
    options = dict(max_depth=args.depth, generalize=not args.original_only, reverse=args.reverse)
    if args.command == 'prove':
        from .prover import prove
        if args.library is not None:
            if not args.library.is_dir():
                raise ValueError('定理库需要指定已有的目录')
            options['library_dir'] = args.library
        result = prove(args.goal, given=args.given, domain=args.domain or 'real', rules=rules, **options)
        if result['status'] == 'unknown':
            print('本次搜索未能证明或否证该命题。')
            for reason, count in result['blockers'].most_common(3):
                print(f'受阻 {count} 次，{reason}')
            return 1
        print('已核验反例。' if result['status'] == 'disproved' else '已证明并核验。')
        save(args, result['certificate'], result['markdown'])
        return 0
    result = search(args.goal, rules=rules & RULES, **options)
    print('候选方程为 ' + '、'.join(result['candidates']))
    counts = totals(result)
    print(f'状态访问 {counts["visited"]} 次，尝试动作 {counts["tried"]} 次，'
          f'回溯 {counts["backtracks"]} 次。')
    if result['status'] != 'proved':
        if result.get('exhausted'):
            limit = result['attempts'][-1]['limit']
            print(f'深度 {limit} 已无待加深的路径，当前规则未找到证明。不能据此断定有解。')
        else:
            print(f'深度上限 {args.depth} 内未找到证明。不能据此断定有解。')
        if args.disable:
            print('禁用的规则有 ' + '、'.join(args.disable))
        for reason, count in result['blockers'].most_common(3):
            print(f'受阻 {count} 次，{reason}')
        return 1
    cert = result['certificate']
    print(f'已证明并核验 {cert["goal"]} 无正整数解。'
          f'采用 {cert["candidate"]}，最长分支 {result["depth"]} 步。')
    save(args, cert, markdown(result))
    return 0


def arithmetic(args, given):
    """普通算术原题走 qcheck 独立入口（经 proofcheck 门控）。

    prove 成功核验返回 0；不适用/失败/证书不可核验返回 None 由 main 回退旧路径。
    verify 仅在证书为 qcheck 形状时接管，否则返回 None 回退旧核验。
    """
    domain = args.domain or 'real'
    if args.command == 'verify':
        cert = json.loads(args.proof.read_text(encoding='utf-8'))
        if not (isinstance(cert, dict)
                and set(cert) == {'goal', 'given', 'domain', 'proof'}
                and isinstance(cert.get('proof'), dict)
                and cert['proof'].get('kind') in ('proved', 'counterexample', 'roots')):
            return None
        if set(args.disable) - {'PY', 'SQ'}:
            raise ValueError('算术入口固定使用自然演绎与精确算术，不支持裁剪旧证明器的其他规则')
        from .proofcheck import verify as check_arithmetic
        check_arithmetic(args.goal, cert, given, domain,
                         descent_rules=_descent_rules(args))
        print('核验通过。' + ('反例成立。' if cert['proof']['kind'] == 'counterexample' else '命题成立。'))
        return 0
    if args.proof and args.markdown and args.proof.resolve() == args.markdown.resolve():
        raise ValueError('证明和 Markdown 需要使用不同的文件名')
    from .qsearch import try_arithmetic
    result = try_arithmetic(args.goal, given, domain, time_budget=1.0)
    if result is None:
        return None
    cert = result['certificate']
    from .proofcheck import InvalidProof, verify as check_arithmetic
    try:
        check_arithmetic(args.goal, cert, given, domain,
                         descent_rules=_descent_rules(args))
    except InvalidProof:
        return None
    return _report_formula(args, given, domain, result)


def quantified(args, given):
    """量化证书走独立入口，不能被解释为普通多项式或旧递降记录。"""
    from .qcheck import verify as check
    if set(args.disable) - {'PY', 'SQ'}:
        raise ValueError('量化入口固定使用自然演绎与精确算术，不支持裁剪旧证明器的其他规则')
    domain = args.domain or 'real'
    if args.command == 'verify':
        cert = json.loads(args.proof.read_text(encoding='utf-8'))
        check(args.goal, cert, given, domain,
              descent_rules=_descent_rules(args))
        print('核验通过。' + ('反例成立。' if cert['proof']['kind'] == 'counterexample' else '命题成立。'))
        return 0
    from .qsearch import prove
    if args.library or args.reverse or args.original_only or args.depth != DEFAULT_DEPTH:
        raise ValueError('量化搜索尚不支持旧入口的定理库、反转、递降与深度选项')
    if args.proof and args.markdown and args.proof.resolve() == args.markdown.resolve():
        raise ValueError('证明和 Markdown 需要使用不同的文件名')
    result = prove(args.goal, given, domain, descent_rules=_descent_rules(args),
                   qrep=args.experimental_qrep)
    if result['status'] == 'unknown':
        print('UNKNOWN，' + result['stats']['reason'])
        return 1
    return _report_formula(args, given, domain, result)


def _report_formula(args, given, domain, result):
    cert = result['certificate']
    verdict = '已证明并核验' if result['status'] == 'proved' else '已核验反例'
    if result.get('stats', {}).get('proof_source') in ('experimental_qrep', 'experimental_qspec'):
        verdict += '（预设表示法实验，不计入自主发现）'
    print(verdict + '。')
    if args.proof or args.markdown:
        report = f"# {verdict}\n\n变量取{DOMAINS[domain]}。\n\n"
        if given:
            report += f"已知条件\n\n```text\n{given}\n```\n\n"
        report += f"命题 `{args.goal}`\n"
        if args.markdown:
            tree = json.dumps(cert['proof'], ensure_ascii=False, indent=2)
            report += f"\n核验记录\n\n```json\n{tree}\n```\n"
        save(args, cert, report)
    return 0


def save(args, cert, report):
    if args.proof:
        args.proof.write_text(json.dumps(cert, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
        print(f'核验记录已写入 {args.proof}')
    if args.markdown:
        args.markdown.write_text(report, encoding='utf-8')
        print(f'可读报告已写入 {args.markdown}')
    else:
        print(report)


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (ValueError, OSError) as error:
        print(f'错误：{error}', file=sys.stderr)
        sys.exit(2)
