#!/usr/bin/env python3
"""第2/5/6题未解原因只读分解诊断（不改被测代码）。

对 math-diounify 冻结工作树用其 benchmarks/diophantine_benchmark.py
的原题转写：先测完整原题，再按顶层合取自然拆分测子目标。每项
在新子进程以 discovery=True、qrep=False、time_budget=10 秒运行；
已判定项再在另一个新进程以 qcheck.verify(qrep=False) 重放。
拆分只在可自由变量全称前缀之下的顶层 ∧ 处，保留原 domain/given/
量词作用域；Exists 体内部的合取（如第2题联合见证 d,m,n 的合取
与析取）不拆，不把联合见证改成独立见证。人为分解仅作诊断，
不构成完整证明；第5题 formal_complete=False，仅单步语义。

用法（在 math-diosplit 树）：
  python3 results/diogaps/run_diogaps.py [--repo /Users/pluto/math-diounify] [--overwrite]
输出：data.json、certs/、logs/（本脚本所在 results/diogaps/ 下）。
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import time
import traceback
from pathlib import Path

TIME_BUDGET_S = 10.0
WORKER_GUARD_S = 40.0
REPLAY_GUARD_S = 40.0
IDS = (2, 5, 6)


def split_top_and(text):
    """按括号深度 0 的 ∧ 切分顶层合取，并断言可无损重组原文。

    只切最外层 ∧：前缀全称量词之下的双向蕴含（第2题）、三个原子
    支（第5题）、三个分支（第6题）各成子目标；括号内的 ∧（尤其
    Exists 体中的联合见证合取）原样保留在子目标内部。
    """
    parts, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
            if depth < 0:
                raise ValueError('括号不平衡')
        elif ch == '∧' and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    if depth != 0:
        raise ValueError('括号不平衡')
    parts.append(text[start:])
    parts = [p.strip() for p in parts]
    # 原文 ∧ 两侧带空格：忽略全部空白后比较重组结果即可无损验证。
    norm = lambda s: ''.join(s.split())  # noqa: E731
    if norm('∧'.join(parts)) != norm(text):
        raise ValueError('顶层切分重组与原文不一致，拒绝继续')
    return parts


def load_benchmark(repo):
    path = repo / 'benchmarks' / 'diophantine_benchmark.py'
    spec = importlib.util.spec_from_file_location('diophantine_benchmark', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def wrapped_prefix(repo, goal, given_text):
    """复刻 prove 的 prepare：求被隐式全称化的变量原名及顺序。"""
    sys.path.insert(0, str(repo))
    try:
        from descent.qformula import compile_context, parse_formula, parse_given, prepare
        enc, prem, mapping = compile_context(goal, given_text)
        goal_f = parse_formula(enc)
        given_fs = parse_given(prem)
        _gamma, _wrapped, _params, wrapped_vars = prepare(goal_f, given_fs)
    finally:
        sys.path.remove(str(repo))
    rev = {v: k for k, v in mapping.items()}
    names = []
    for v in wrapped_vars:
        if v not in rev:
            raise ValueError(f'全称变量 {v!r} 无原名映射，拒绝猜测前缀')
        names.append(rev[v])
    return names


def decompose(repo, prob):
    """返回 (全称前缀文本, [子目标 goal 文本])；保留原 given/domain。"""
    given_text = '\n'.join(prob['given'])
    names = wrapped_prefix(repo, prob['goal'], given_text)
    prefix = ''.join(f'forall {n}: ' for n in names)
    comps = split_top_and(prob['goal'])
    subs = [prefix + c for c in comps]
    return prefix, subs


def worker_main(payload):
    """子进程worker：以被测仓库的 descent 运行一次 prove。"""
    sys.path.insert(0, payload['repo'])
    import descent.qsearch as qsearch  # noqa: WPS433 (冻结仓库代码)
    start = time.monotonic()
    try:
        r = qsearch.prove(payload['goal'], payload['given'], payload['domain'],
                          TIME_BUDGET_S, discovery=True, qrep=False)
        cert = r.get('certificate')
        if cert is not None:
            Path(payload['cert_path']).parent.mkdir(parents=True, exist_ok=True)
            Path(payload['cert_path']).write_text(
                json.dumps(cert, ensure_ascii=False) + '\n', encoding='utf-8')
        st = r.get('stats') or {}
        disc = st.get('discovery') or {}
        out = {
            'status': r.get('status'),
            'elapsed_worker_s': round(time.monotonic() - start, 3),
            'reason': st.get('reason'),
            'nodes': st.get('nodes'),
            'candidates': st.get('candidates'),
            'exists_nodes': st.get('exists_nodes'),
            'budget_reasons': st.get('reasons'),
            'stats_time_s': st.get('time'),
            'discovery_status': disc.get('status'),
            'discovery_atom_actions': disc.get('atom_actions'),
            'discovery_branch_actions': disc.get('branch_actions'),
            'discovery_branch_callbacks': disc.get('branch_callbacks'),
            'discovery_local_witnesses_added': disc.get('local_witnesses_added'),
            'discovery_and_reuse_actions': disc.get('and_reuse_actions'),
            'discovery_gated': disc.get('gated'),
            'discovery_errors': disc.get('errors'),
            'conflict_reason': (st.get('conflict') or {}).get('reason'),
            'recurrence_reason': (st.get('recurrence') or {}).get('reason'),
            'invariants_reason': (st.get('invariants') or {}).get('reason'),
            'refute_reason': (st.get('refute') or {}).get('reason'),
            'cert_written': cert is not None,
        }
    except Exception:  # worker异常如实回传，不冒充 UNKNOWN
        out = {'status': 'error', 'elapsed_worker_s': round(time.monotonic() - start, 3),
               'traceback': traceback.format_exc()[-3000:]}
    print('RESULT ' + json.dumps(out, ensure_ascii=False))


def run_proc(cmd, cwd, env, payload_text, guard_s):
    start = time.monotonic()
    try:
        r = subprocess.run(cmd, cwd=str(cwd), env=env, input=payload_text,
                           capture_output=True, text=True, encoding='utf-8',
                           errors='replace', timeout=guard_s)
        return {'elapsed_s': round(time.monotonic() - start, 3),
                'exit_code': r.returncode, 'stdout': r.stdout or '',
                'stderr': r.stderr or '', 'timed_out': False}
    except subprocess.TimeoutExpired as e:
        def _t(v):
            return v.decode('utf-8', 'replace') if isinstance(v, bytes) else (v or '')
        return {'elapsed_s': round(time.monotonic() - start, 3), 'exit_code': None,
                'stdout': _t(e.stdout), 'stderr': _t(e.stderr), 'timed_out': True}


def sha256_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main(argv=None):
    ap = argparse.ArgumentParser(description='第2/5/6题顶层合取分解只读诊断')
    ap.add_argument('--repo', default=os.environ.get('DIO_REPO', '/Users/pluto/math-diounify'))
    ap.add_argument('--out', default=None)
    ap.add_argument('--overwrite', action='store_true')
    args = ap.parse_args(argv)
    repo = Path(args.repo).expanduser().resolve()
    out = Path(args.out).resolve() if args.out else Path(__file__).resolve().parent
    data_path = out / 'data.json'
    if data_path.exists() and not args.overwrite:
        print(f'ERROR: {data_path} 已存在，拒绝覆盖（加 --overwrite 重跑）', file=sys.stderr)
        return 2
    bench_mod = load_benchmark(repo)
    bench_path = repo / 'benchmarks' / 'diophantine.json'
    bench_sha = sha256_file(bench_path)
    if bench_sha != bench_mod.EXPECTED_BENCH_SHA256:
        print(f'ERROR: 题库散列漂移 actual={bench_sha}', file=sys.stderr)
        return 2
    probs = {p['id']: p for p in bench_mod.PROBLEMS if p['id'] in IDS}
    if sorted(probs) != list(IDS):
        print(f'ERROR: 基准缺少题号 {IDS}: {sorted(probs)}', file=sys.stderr)
        return 2
    env = dict(os.environ)
    env.update({'PYTHONHASHSEED': '0', 'PYTHONDONTWRITEBYTECODE': '1',
                'PYTHONPATH': str(repo)})
    head = subprocess.run(['git', '-C', str(repo), 'rev-parse', 'HEAD'],
                          capture_output=True, text=True).stdout.strip()
    status_lines = subprocess.run(['git', '-C', str(repo), 'status', '--porcelain'],
                                  capture_output=True, text=True).stdout.splitlines()
    tree_hash, _files = bench_mod.worktree_hashes(repo)
    data = {
        'kind': 'diogaps_top_level_conjunction_diagnosis',
        'warning': '人为顶层合取分解仅作未解原因诊断，不是完整证明、不是针对该题的证明路线，不计入原题成功；全称前缀与各子目标分开测试。',
        'repo': str(repo), 'repo_head': head, 'repo_branch_status': status_lines,
        'repo_worktree_hash': tree_hash,
        'benchmark_file': str(repo / 'benchmarks' / 'diophantine_benchmark.py'),
        'benchmark_script_sha256': sha256_file(repo / 'benchmarks' / 'diophantine_benchmark.py'),
        'bench_sha256': bench_sha, 'bench_sha256_expected': bench_mod.EXPECTED_BENCH_SHA256,
        'time_budget_s_per_item': TIME_BUDGET_S, 'discovery': True, 'qrep': False,
        'started_at_unix': int(time.time()),
        'items': [],
    }
    (out / 'certs').mkdir(parents=True, exist_ok=True)
    (out / 'logs').mkdir(parents=True, exist_ok=True)
    script = str(Path(__file__).resolve())

    def flush():
        data_path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n',
                             encoding='utf-8')

    for qid in IDS:
        prob = probs[qid]
        given_text = '\n'.join(prob['given'])
        prefix, subs = decompose(repo, prob)
        entries = [('full', prob['goal'])]
        entries += [(f'sub{i + 1}', s) for i, s in enumerate(subs)]
        for label, goal in entries:
            tag = f'q{qid:02d}_{label}'
            cert_path = out / 'certs' / f'{tag}.json'
            if cert_path.exists():
                cert_path.unlink()
            payload = {'repo': str(repo), 'goal': goal, 'given': given_text,
                       'domain': prob['domain'], 'cert_path': str(cert_path)}
            print(f'[{tag}] start prefix={prefix!r} goal={goal}', flush=True)
            wr = run_proc([sys.executable, '-B', script, '--worker'], repo, env,
                          json.dumps(payload), WORKER_GUARD_S)
            (out / 'logs' / f'{tag}.worker.stdout.txt').write_text(wr['stdout'], encoding='utf-8')
            (out / 'logs' / f'{tag}.worker.stderr.txt').write_text(wr['stderr'], encoding='utf-8')
            result = None
            for line in wr['stdout'].splitlines():
                if line.startswith('RESULT '):
                    try:
                        result = json.loads(line[len('RESULT '):])
                    except ValueError:
                        result = None
            item = {
                'id': qid, 'label': label, 'kind': 'full' if label == 'full' else 'subgoal',
                'domain': prob['domain'], 'given': list(prob['given']),
                'forall_prefix': prefix, 'goal': goal,
                'formal_complete_expression': prob['formal_complete'],
                'note': prob['note'],
                'worker_exit_code': wr['exit_code'], 'worker_timed_out': wr['timed_out'],
                'worker_elapsed_s': wr['elapsed_s'],
                'result': result,
                'certificate': None, 'replay': None,
            }
            if wr['timed_out']:
                item['conclusion'] = 'TIMEOUT'
            elif result is None:
                item['conclusion'] = 'ERROR_NO_RESULT'
            else:
                item['conclusion'] = result.get('status')
            # 已判定（proved/disproved）才写证书并在新进程重放；绑定须同题同域同前提。
            if item['conclusion'] in ('proved', 'disproved') and cert_path.is_file():
                cert = json.loads(cert_path.read_text(encoding='utf-8'))
                binding = {
                    'goal_matches': cert.get('goal') == goal,
                    'domain_matches': cert.get('domain') == prob['domain'],
                    'given_matches': (cert.get('given') == given_text
                                      or (cert.get('given') or '').splitlines()
                                      == list(prob['given'])),
                    'cert_sha256': sha256_file(cert_path),
                }
                item['certificate'] = {'path': f'certs/{tag}.json', 'binding': binding}
                replay_payload = {'goal': goal, 'given': given_text,
                                  'domain': prob['domain'],
                                  'certificate_path': str(cert_path)}
                rr = run_proc([sys.executable, '-B', '-c', bench_mod.QREP_FALSE_WORKER],
                              repo, env, json.dumps(replay_payload), REPLAY_GUARD_S)
                (out / 'logs' / f'{tag}.replay.stdout.txt').write_text(rr['stdout'], encoding='utf-8')
                (out / 'logs' / f'{tag}.replay.stderr.txt').write_text(rr['stderr'], encoding='utf-8')
                ok = False
                for line in rr['stdout'].splitlines():
                    if line.strip().startswith('{'):
                        try:
                            ok = json.loads(line).get('ok') is True
                        except ValueError:
                            ok = False
                item['replay'] = {
                    'exit_code': rr['exit_code'], 'timed_out': rr['timed_out'],
                    'elapsed_s': rr['elapsed_s'], 'ok_qcheck_qrep_false': ok,
                    'stdout_tail': (rr['stdout'] or '')[-500:],
                    'stderr_tail': (rr['stderr'] or '')[-500:],
                    'binding_matches': all(binding[k] for k in
                                           ('goal_matches', 'domain_matches', 'given_matches')),
                }
                item['replay']['verified'] = bool(
                    ok and item['replay']['binding_matches'] and not rr['timed_out'])
            data['items'].append(item)
            flush()
            print(f'[{tag}] done conclusion={item["conclusion"]} '
                  f'replay={None if item["replay"] is None else item["replay"]["verified"]}',
                  flush=True)
    data['finished_at_unix'] = int(time.time())
    tally = {}
    for it in data['items']:
        tally[it['conclusion']] = tally.get(it['conclusion'], 0) + 1
    data['tally'] = tally
    flush()
    print(json.dumps({'tally': tally}, ensure_ascii=False))
    return 0


if __name__ == '__main__':
    if '--worker' in sys.argv:
        worker_main(json.loads(sys.stdin.read()))
    else:
        sys.exit(main())
