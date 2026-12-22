"""只对完整候选做双核验。python3 -m lean_replay.check request.json --out proof.lean"""
import argparse
import json
from pathlib import Path
import re
import subprocess

from descent import ntcheck, proofcheck
from .congruence import emit_nt
from .eliminate import emit_eliminate
from .emit import Rejected, Unsupported, emit
from .integer import emit_integer


def translate(request, name='checked_candidate'):
    """同时要求 Python 核验通过、原题独立翻译成功；返回尚待编译的源码。"""
    cert = request['certificate']
    if not isinstance(cert, dict):
        raise Rejected('缺少完整证书')
    if set(request) == {'target', 'givens', 'domains', 'certificate'}:
        domains, givens = request['domains'], request['givens']
        src = emit_nt(request['target'], cert, name, domains=domains, givens=givens)
        ntcheck.verify(cert, expected_domains=domains)
        return src
    if set(request) != {'goal', 'given', 'domain', 'certificate'}:
        raise Rejected('须独立提供原题、前提、域与证书')
    goal, given, domain = request['goal'], request['given'], request['domain']
    if cert['proof']['rule'] == 'eliminate':
        backend = emit_eliminate
    elif domain == 'real':
        backend = emit
    else:
        backend = emit_integer
    proofcheck.verify(goal, cert, given, domain)
    return backend(goal, cert, name, domain=domain, given=given)


def check(request, *, timeout=30, out=None):
    """状态只描述本次候选核验。失败不能推出原命题为假。"""
    try:
        source = translate(request)
    except Unsupported as exc:
        return dict(status='unsupported', reason=str(exc))
    except (ValueError, TypeError, KeyError, IndexError, AttributeError, ArithmeticError) as exc:
        return dict(status='rejected', stage='translation_or_python', reason=str(exc))
    try:
        if out is not None:
            with Path(out).open('x') as dest:
                dest.write(source)
        proc = subprocess.run(['lean', '--stdin'], input=source, capture_output=True,
                              text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(status='timeout')
    except OSError as exc:
        return dict(status='environment_error', reason=str(exc))
    log = proc.stdout + proc.stderr
    if proc.returncode:
        if ('unknown module' in log or 'object file' in log or 'unknown package' in log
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
    return dict(status='verified', axioms=used, log=log)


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
