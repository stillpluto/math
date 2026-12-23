"""用 Lean 4 核验完整候选。python3 -m lean_replay.check request.json --out proof.lean"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

from .counterexample import emit_counterexample
from .congruence import emit_nt
from .eliminate import _param_given, emit_eliminate
from .emit import Rejected, Unsupported, emit
from .integer import emit_integer


def translate(request, name='checked_candidate'):
    """独立翻译调用者的原题。证书只提供证明数据，翻译成功不代表通过。"""
    cert = request['certificate']
    if not isinstance(cert, dict):
        raise Rejected('缺少完整证书')
    if set(request) == {'target', 'givens', 'domains', 'certificate'}:
        # 数论枚举还要核对辅助字段，Lean 对每一步另证所引前提蕴含结论。
        from descent import ntcheck
        domains, givens = request['domains'], request['givens']
        src = emit_nt(request['target'], cert, name, domains=domains, givens=givens)
        ntcheck.verify(cert, expected_domains=domains)
        return src
    if set(request) != {'goal', 'given', 'domain', 'certificate'}:
        raise Rejected('须独立提供原题、前提、域与证书')
    goal, given, domain = request['goal'], request['given'], request['domain']
    if set(cert) != {'goal', 'given', 'domain', 'proof'} or not isinstance(cert['proof'], dict):
        raise Rejected('证书结构无效')
    if domain not in ('real', 'integer', 'natural', 'positive') or not isinstance(goal, str):
        raise Rejected('原题或变量域无效')
    premises = _param_given(given)
    if 'kind' in cert['proof']:
        if (cert['goal'], cert['given'], cert['domain']) != (goal, '\n'.join(premises), domain):
            raise Rejected('证书与原题、前提或变量域不一致')
        from .deduction import emit_deduction
        return emit_deduction(goal, cert, name, domain=domain, given=premises)
    if (cert['goal'], cert['given']) != (goal, premises):
        # 与普通题的输入约定一致，只规整调用者的记号和分隔符。
        from descent.statement import _normalize, _conditions
        goal, premises = _normalize(goal), list(_conditions(premises))
    if (cert['goal'], cert['given'], cert['domain']) != (goal, premises, domain):
        raise Rejected('证书与原题、前提或变量域不一致')
    rule = cert['proof']['rule']
    if rule == 'counterexample':
        backend = emit_counterexample
    elif rule == 'eliminate':
        backend = emit_eliminate
    elif domain == 'real':
        backend = emit
    else:
        backend = emit_integer
    try:
        return backend(goal, cert, name, domain=domain, given=premises)
    except Unsupported:
        from .algebra import emit_algebra
        return emit_algebra(goal, cert, name, domain=domain, given=premises)


def run_lean(source, timeout):
    """已有独立 Lean 环境时直接使用，否则由项目 Lake 提供固定依赖。"""
    command = ['lean', '--stdin']
    if not os.environ.get('LEAN_PATH'):
        command = ['lake', 'env', *command]
    return subprocess.run(command, cwd=Path(__file__).resolve().parent,
                          input=source, capture_output=True, text=True, timeout=timeout)


def check(request, *, timeout=30, out=None):
    """状态只描述本次候选核验。失败不能推出原命题为假。"""
    try:
        source = translate(request)
    except Unsupported as exc:
        return dict(status='unsupported', reason=str(exc))
    except (ValueError, TypeError, KeyError, IndexError, AttributeError, ArithmeticError, RecursionError) as exc:
        return dict(status='rejected', stage='translation', reason=str(exc))
    try:
        proc = run_lean(source, timeout)
    except subprocess.TimeoutExpired:
        return dict(status='timeout')
    except OSError as exc:
        return dict(status='environment_error', reason=str(exc))
    log = proc.stdout + proc.stderr
    if proc.returncode:
        if (('error: ' in log and 'lake' in log) or 'unknown module' in log
                or 'object file' in log or 'unknown package' in log
                or 'no such file' in log.lower() or proc.returncode < 0):
            return dict(status='environment_error', reason=log)
        return dict(status='rejected', stage='lean', reason=log)
    axioms = re.search(r"^'checked_candidate' depends on axioms: \[([^\]]*)\]$", log, re.M)
    if axioms:
        used = axioms[1].split(', ')
    elif "'checked_candidate' does not depend on any axioms" in log:
        used = []
    else:
        return dict(status='rejected', stage='audit', reason=log)
    if ('sorry' in log or not re.search(r'^checked_candidate[ (]', log, re.M)
            or not set(used) <= {'propext', 'Classical.choice', 'Quot.sound'}):
        return dict(status='rejected', stage='audit', reason=log)
    if out is not None:
        try:
            with Path(out).open('x', encoding='utf-8') as dest:
                dest.write(source)
        except OSError as exc:
            return dict(status='environment_error', reason=str(exc))
    proof = request['certificate'].get('proof', {})
    negative = proof.get('kind', proof.get('rule')) == 'counterexample'
    return dict(status='verified', verdict='DISPROVED' if negative else 'PROVED',
                axioms=used, log=log)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('request', type=Path)
    parser.add_argument('--out', type=Path, help='可选，保存生成的 Lean 文件，路径须不存在')
    parser.add_argument('--timeout', type=float, default=30)
    args = parser.parse_args()
    try:
        request = json.loads(args.request.read_text())
    except OSError as exc:
        result = dict(status='environment_error', reason=str(exc))
    except ValueError as exc:
        result = dict(status='rejected', stage='json', reason=str(exc))
    else:
        result = check(request, timeout=args.timeout, out=args.out)
    print(json.dumps(result, ensure_ascii=False, indent=2))
    raise SystemExit(0 if result['status'] == 'verified' else 1)
