"""从项目原题搜索 JSON 证书，独立生成 Lean 文件并逐组编译。"""
import argparse
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import resource
import subprocess
import sys
import time

from descent.unified import prove_unified
from lean_replay.emit import Rejected, emit
from tests.phase5_data import CASES


def examples():
    for case in CASES:
        if case['domain'] == 'real' and not case.get('given') and case['expect'] == 'proved':
            yield case['name'], case['goal']
    yield 'plain_square', 'x^2>=0'  # tests/test_prover.py


def search(goal):
    result = prove_unified(goal, '', 'real', time_budget=5, level='A')
    if result['status'] != 'proved':
        raise RuntimeError(f'Python 未找到完整证明 {goal}')
    return json.loads(json.dumps(result['certificate']))


def compile_lean(folder, label, source, names, negative=False):
    path = folder / (label + '.lean')
    path.write_text(source)
    start = time.monotonic()
    try:
        proc = subprocess.run(['lean', str(path)], stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, timeout=60)
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(f'Lean 超时 {path}') from exc
    elapsed = time.monotonic() - start
    (folder / (label + '.log')).write_text(proc.stdout)
    if negative:
        errors = [line for line in proc.stdout.splitlines() if 'error:' in line]
        equality_line = next(i for i, line in enumerate(source.splitlines(), 1)
                             if 'have h_eq :' in line)
        if (proc.returncode != 1 or len(errors) != 1 or 'unsolved goals' not in errors[0]
                or f'.lean:{equality_line}:' not in errors[0] or '⊢ ' not in proc.stdout):
            raise RuntimeError(f'未观察到预期的代数核验失败，请检查 {path} 及日志')
    else:
        if proc.returncode or 'sorry' in proc.stdout or 'warning:' in proc.stdout:
            raise RuntimeError(f'编译失败或出现警告，请检查 {path} 及日志')
        for name in names:
            if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in proc.stdout:
                raise RuntimeError(f'{name} 公理列表异常，请检查 {path} 及日志')
    print(f'{label}  {elapsed:.3f}s', flush=True)


def run(folder, small):
    folder.mkdir(parents=True, exist_ok=False)
    cases = list(examples())
    if small:
        cases = [(n, g) for n, g in cases if n in ('id_square', 'nn_amgm2')]
    sources = []
    records = {}
    bad_proofs = []
    mismatches = 0
    for name, goal in cases:
        cert = search(goal)
        records[name] = cert
        sources.append(emit(goal, cert, name, domain="real", given=""))
        if cert['proof']['rule'] == 'identity':
            try:
                emit(goal + '+1', cert, name, domain='real', given='')
            except Rejected:
                mismatches += 1
            else:
                raise AssertionError(f'{name} 未拒绝命题错配')
        else:
            wrong = deepcopy(cert)
            square = wrong['proof']['squares'][0]
            square['weight'] = str(Fraction(square['weight']) + 1)
            bad_proofs.append((name, emit(goal, wrong, name, domain='real', given='')))
    (folder / 'certificates.json').write_text(json.dumps(records, indent=2))
    # 同一批文件只在开头保留一次 import，各定理名唯一。
    body = '\n'.join(line for src in sources for line in src.splitlines()
                     if not line.startswith('import '))
    imports = sorted({line for src in sources for line in src.splitlines()
                      if line.startswith('import ')})
    source = '\n'.join(imports) + '\n' + body + '\n'
    compile_lean(folder, 'batch', source, records)
    if small:
        compile_lean(folder, 'repeat', source, records)
    for name, source in bad_proofs:
        compile_lean(folder, 'wrong_' + name, source, [name], negative=True)
    count = 2 if small else 20
    if len(records) != count or mismatches + len(bad_proofs) != count:
        raise AssertionError('样例数量变化，请复核')
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f'通过 {count}，命题错配拒绝 {mismatches}，Lean 拒绝错误平方和 {len(bad_proofs)}')
    print(f'子进程最大 RSS {peak / (2**20 if sys.platform == "darwin" else 1024):.1f} MiB')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('out', type=Path, help='新建的输出目录')
    parser.add_argument('--small', action='store_true', help='只跑两个正例及对应变异')
    args = parser.parse_args()
    run(args.out, args.small)
