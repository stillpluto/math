"""正式证明与重放交给 Lean 4。Python 候选可单独导出和预检。"""
import argparse
import json
from pathlib import Path
import sys

from . import DOMAINS


def parser():
    cli = argparse.ArgumentParser(description='初等数学证明搜索器')
    commands = cli.add_subparsers(dest='command', required=True)
    for name, help_text in (
        ('prove', '搜索并用 Lean 4 核验证明或反例'),
        ('verify', '按独立提供的原题用 Lean 4 重放 JSON 证书'),
        ('candidate', '只导出 Python 搜索候选，不作正式判定'),
        ('inspect', '只预检 Python 候选，不作正式判定'),
    ):
        cmd = commands.add_parser(name, help=help_text, description=help_text)
        cmd.add_argument('goal', help='原始结论')
        cmd.add_argument('--given', action='append', default=[], help='一个前提，可重复')
        cmd.add_argument('--domain', choices=DOMAINS, default='real')
        cmd.add_argument('--discover', action='store_true',
                         help='使用参数量化/多项式语法的发现实验，禁用预设表示法')
        if name in ('prove', 'candidate'):
            cmd.add_argument('--budget-scale', type=int, default=1, metavar='N',
                             help='量化或 --discover 搜索的时间与次数预算倍数（默认 1）')
            cmd.add_argument('--experimental-poly-factor', action='store_true',
                             help='启用 F 多元分解/配凑动作（消融开关，默认关）')
            cmd.add_argument('--experimental-poly-order', action='store_true',
                             help='启用 O 严格乘积序组合动作（消融开关，默认关）')
            cmd.add_argument('--experimental-lemmas', action='store_true',
                             help='在 --discover 未解时试用并独立证明一条较小引理')
            cmd.add_argument('--experience', type=Path,
                             help='加载搜索参数，须同时开启 --discover 和 --experimental-lemmas')
            cmd.add_argument('--finite-count', action='store_true',
                             help='启用有限计数碰撞搜索（自然数域量化命题，默认关）')
            cmd.add_argument('--proof', type=Path, help='保存 JSON 证书')
            cmd.add_argument('--markdown', type=Path, help='保存 Markdown 报告')
        else:
            cmd.add_argument('proof', type=Path, help='待重放的 JSON 文件')
        if name in ('prove', 'verify'):
            cmd.add_argument('--lean', type=Path, help='核验通过后导出 Lean 源码，路径须不存在')
        else:
            cmd.add_argument('--disable', action='append', choices=('PY', 'SQ'), default=[],
                             help='限制候选递降规则，可重复')
        if name == 'candidate':
            cmd.add_argument('--experimental-qrep', action='store_true', help='启用预设表示法实验')
    return cli


def search(args, given):
    from .gdcheck import CONSTRUCTIVE_RULES, GENERIC_RULES
    from .qformula import arithmetic_context, quantified_context
    from .qsearch import prove, scaled_budgets
    from .unified import prove_unified

    disabled = set(getattr(args, 'disable', ()))
    rules = GENERIC_RULES - disabled if disabled else CONSTRUCTIVE_RULES
    preset = getattr(args, 'experimental_qrep', False)
    if args.discover and preset:
        raise ValueError('--discover 不能与 --experimental-qrep 同时使用')
    scale = args.budget_scale
    poly_factor = getattr(args, 'experimental_poly_factor', False)
    poly_order = getattr(args, 'experimental_poly_order', False)
    finite_count = getattr(args, 'finite_count', False)
    lemmas = getattr(args, 'experimental_lemmas', False)
    if lemmas and not args.discover:
        raise ValueError('--experimental-lemmas 需要 --discover')
    experience = None
    if getattr(args, 'experience', None) is not None:
        if not lemmas or not args.discover:
            raise ValueError('--experience 要求同时开启 --discover 和 --experimental-lemmas')
        from .qexperience import Experience
        experience = Experience.load(args.experience)
    if args.discover or quantified_context(args.goal, given) is not None:
        return prove(args.goal, given, args.domain, descent_rules=rules,
                     discovery=args.discover, qrep=preset,
                     poly_factor=poly_factor, poly_order=poly_order,
                     finite_count=finite_count, lemma_discovery=lemmas, experience=experience,
                     **scaled_budgets(scale))
    if preset:
        raise ValueError('--experimental-qrep 只适用于量化命题')
    # --finite-count 在非量化（普通算术/递降）题上不适用：保持原路径，
    # 不强制切换量化入口、不改变调度；量化入口上方已透传同一开关。
    if disabled and arithmetic_context(args.goal, given, args.domain):
        # 自定义禁用项会让 unified 略过算术预检，直接走带白名单的公式入口。
        return prove(args.goal, given, args.domain, descent_rules=rules,
                     poly_factor=poly_factor, poly_order=poly_order,
                     finite_count=finite_count, **scaled_budgets(scale))
    if scale != 1:
        raise ValueError('--budget-scale 只适用于量化或 --discover 搜索')
    return prove_unified(args.goal, given, args.domain, descent_rules=rules,
                         poly_factor=poly_factor, poly_order=poly_order)


def inspect_candidate(args, given, cert):
    from .gdcheck import CONSTRUCTIVE_RULES, GENERIC_RULES

    # 只选择核验白名单。旧候选的 PY/SQ 与构造证书的 ROOTS 不能混用。
    def constructive(data):
        if isinstance(data, list):
            return any(map(constructive, data))
        if not isinstance(data, dict):
            return False
        declared = data.get('rules')
        return (isinstance(declared, list) and 'ROOTS' in declared) or any(map(constructive, data.values()))

    rules = CONSTRUCTIVE_RULES if constructive(cert) else GENERIC_RULES - set(args.disable)
    if args.discover:
        from .qcheck import verify
        verify(args.goal, cert, given, args.domain, descent_rules=rules, qrep=False)
    else:
        from .proofcheck import verify
        verify(args.goal, cert, given, args.domain, descent_rules=rules)
    proof = cert['proof']
    negative = proof.get('kind', proof.get('rule')) == 'counterexample'
    print('Python 预检通过。' + ('反例候选' if negative else '证明候选') + '，未经 Lean 核验。')


def save(args, cert, title, detail):
    data = json.dumps(cert, ensure_ascii=False, indent=2) + '\n'
    if args.proof:
        args.proof.write_text(data, encoding='utf-8')
    if args.markdown:
        text = f'# {title}\n\n变量取{DOMAINS[args.domain]}。\n\n'
        text += '\n'.join([*args.given, args.goal]) + '\n\n'
        if detail:
            text += detail + '\n\n'
        args.markdown.write_text(text + f'```json\n{data}```\n', encoding='utf-8')
    if not args.proof and not args.markdown:
        print(data, end='')


def main():
    args = parser().parse_args()
    paths = [p.resolve() for p in (args.proof, getattr(args, 'experience', None),
                                   getattr(args, 'markdown', None), getattr(args, 'lean', None)) if p]
    if len(paths) != len(set(paths)):
        raise ValueError('经验、JSON、Markdown 和 Lean 文件须使用不同路径')
    given = '\n'.join(args.given)
    detail = None
    if args.command in ('prove', 'candidate'):
        result = search(args, given)
        if result['status'] == 'unknown':
            reason = result['stats'].get('reason') or '本次未找到完整候选'
            if args.discover and reason.startswith('拒绝：'):
                raise ValueError(reason)
            print('UNKNOWN，' + reason)
            return 1
        cert = result['certificate']
        if args.command == 'candidate':
            title = '反例候选' if result['status'] == 'disproved' else '证明候选'
            title += '，未经 Lean 核验'
            if result['stats'].get('proof_source') in ('experimental_qrep', 'experimental_qspec'):
                title += '（预设表示法实验，不计入自主发现）'
            if args.discover:
                from .qformula import compile_context
                _, _, names = compile_context(args.goal, given)
                detail = _discovery_line(result, {v for k, v in names.items() if len(k) == 1})
            print(title)
            if detail:
                print(detail)
            save(args, cert, title, detail)
            return 0
    else:
        cert = json.loads(args.proof.read_text(encoding='utf-8'))
        if args.command == 'inspect':
            inspect_candidate(args, given, cert)
            return 0

    from lean_replay.check import check
    if args.discover and not (isinstance(cert, dict) and isinstance(cert.get('proof'), dict)
                              and 'kind' in cert['proof']):
        raise ValueError('发现实验只接受自然演绎证书')
    outcome = check(dict(goal=args.goal, given=args.given, domain=args.domain,
                         certificate=cert), out=args.lean)
    status = outcome['status']
    if status != 'verified':
        reason = outcome.get('reason', 'Lean 核验超时')
        if status in ('unsupported', 'timeout'):
            print(f'UNKNOWN，{status}，{reason}')
            return 1
        raise ValueError(f'Lean 核验未通过（{status}）{reason}')
    title = outcome['verdict'] + '，Lean 4 核验通过。'
    title += '反例成立。' if outcome['verdict'] == 'DISPROVED' else '命题成立。'
    if args.command == 'prove':
        save(args, cert, title, detail)
    print(title)
    return 0


_BRANCHES = {
    'dichotomy': (('ge', '>=0'), ('lt', '<0')),
    'trichotomy': (('pos', '>0'), ('zero', '=0'), ('neg', '<0')),
}
_JOINT_SOURCES = {'product_sign', 'eq_multiple', 'forall_instance'}


def _discovery_line(result, displayable):
    """把真正进入终局证书的发现记录写成人能读的中间事实。

    只看 stats.discovery.final_used：分类记录写按哪个多项式分类及各支
    取的见证，联合记录写实际用到的中间关系（至多三条）。直证、原前提、
    只探索未使用的记录和字段不全的记录都不显示，空零多项式关系不算
    中间关系，分支的零见证照常显示；记录标明与前提直接矛盾的不可达
    分支只说明矛盾，不展示任一见证值。显示字母不是原题的单字母变量名时
    注明按证书记号。
    """
    disc = (result.get('stats') or {}).get('discovery') or {}
    if not isinstance(disc, dict) or disc.get('enabled') is not True \
            or disc.get('status') != 'used_in_final' \
            or not isinstance(disc.get('final_used'), list):
        return None
    from .qformula import poly_from_json
    from .statement import show
    letters = set()

    def text(data):
        # 返回渲染文本、其中字母与多项式本身；字母只在真正展示时才收集。
        p = poly_from_json(data)
        return show(p), {ch for k in p for ch in k}, p

    parts = []
    for entry in disc['final_used']:
        if not isinstance(entry, dict):
            continue
        if entry.get('kind') == 'branch':
            used = entry.get('used')
            specs = _BRANCHES.get(used.get('mode')) if isinstance(used, dict) else None
            if not specs or not isinstance(used.get('witnesses'), dict):
                continue
            contras = used.get('contradictions')
            try:
                cond, shown_letters, cond_poly = text(used.get('condition'))
                if not cond_poly:
                    continue
                clauses = []
                for label, suffix in specs:
                    clash = contras.get(label) if isinstance(contras, dict) else None
                    if isinstance(clash, dict) and 'branch' in clash:
                        # 不可达支没有有效见证，不展示任一取的值。
                        clauses.append(f"{cond}{suffix} 时与前提矛盾")
                        continue
                    # 合法零见证照常展示为 0。
                    value, value_letters, _ = text(used['witnesses'][label])
                    clauses.append(f"{cond}{suffix} 时取 {value}")
                    shown_letters |= value_letters
            except (KeyError, TypeError, ValueError):
                continue
            letters |= shown_letters
            parts.append('\n'.join(clauses))
        elif entry.get('kind') == 'atom' and entry.get('direct') is not True \
                and entry.get('reason') == 'joint_combination':
            rels = []
            for u in entry.get('used') or []:
                if not isinstance(u, dict) or u.get('source') not in _JOINT_SOURCES \
                        or u.get('op') not in ('=', '>=', '>', '<=', '<', '!='):
                    continue
                try:
                    rendered, poly_letters, p = text(u.get('poly'))
                except (TypeError, ValueError):
                    continue
                if not p:
                    continue
                rel = f"{rendered}{u['op']}0"
                if rel not in [shown for shown, _ in rels]:
                    rels.append((rel, poly_letters))
            if rels:
                shown = rels[:3]
                for _, poly_letters in shown:
                    letters |= poly_letters
                parts.append('中间关系 ' + '、'.join(rel for rel, _ in shown)
                             + ('等' if len(rels) > 3 else ''))
    if not parts:
        return None
    line = '\n'.join(parts)
    if letters - set(displayable):
        line = '按证书记号，' + line
    return line


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (ValueError, OSError) as error:
        print(f'错误：{error}', file=sys.stderr)
        sys.exit(2)
