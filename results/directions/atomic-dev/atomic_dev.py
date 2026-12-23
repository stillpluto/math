"""atomic 实验接线开发脚本 v2（独立汇总，不覆盖 pilot 与既有 summary）。

八臂统一入口：time_budget=5.0、原 node 计数（默认 2048）、qrep=False。
  trunk          主干普通入口（discovery/logic 关，atomic off）
  previous_real  真实 1.8 核：临时目录 git archive(HEAD=main) + #1 双补丁
                 干净还原后以子进程运行（discovery 开、logic 开、
                 feedback 关、无 atomic 参数），证书由 1.8 核重放
  exp-off        1.9 实验树同构型 + atomic off（与 previous_real 分开比对）
  direct/literal/fixed/permuted/guided  exp-off 构型 + 对应 atomic_mode
归因逐项追踪全部终局 atomic 节点（证书参与）与有效独占增益（previous_real
未解 + 存在 attribution=divergent 且两支实际依赖假设的终局节点）；
不可确认者标 uncertain。每例记录候选池/触达计数。
输出 atomic-summary2.json（同目录）；默认拒绝覆盖，须 --force。
运行：python3 -B results/directions/atomic-dev/atomic_dev.py
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from descent import qcheck, qsearch  # noqa: E402
from descent.qformula import (ForAll, compile_context, formula_to_json,  # noqa: E402
                              parse_formula, parse_given, prepare)

TIME_BUDGET = 5.0
PATCHES = [
    Path('/Users/pluto/math-discovery/results/directions/repro/'
         'discovery-v1.patch'),
    Path('/Users/pluto/math-discovery/results/directions/repro/'
         'logic-v1.patch'),
]
EXPECTED_9 = {
    '__main__.py': 'e4d23d280325ee31df9da51d90928633a05279c045782411181d8648dccbd169',
    'qsearch.py': 'cf444369fccd69146353cc86f66ef25d45cabf3ad499fe3973ec213f9dc06b78',
    'qcheck.py': 'e46373a81e74fc69245c7215ed80147b292c40d9561dc983dfafdce41fcaffb8',
    'whitelist.py': 'a43253040ef7acbead0a28476a883facbc8747bfa0688dc5181a6e9ab35cb447',
    'frozen.py': '271cb16c85045001847fd255a897645b60b6d94534c0319ec739d0e7c0fd8e48',
    'qcombine.py': 'be0b86f562303b4fae700e87c4f3e2ea0abb54bb2c9a4abe57d5edf79deb75a1',
    'qdirection.py': 'a9ec93bbae637584f6ee628401b602c41ad359bf54780f56918fa3a2aae870b7',
    'qbranch.py': '407180986b9957221e056096ab7967df0847f3216ddecb31dd5da3c43b123fc3',
    'qlogic.py': 'a41ca1ba502542af2d6bf2b300dfa3aa3e6301e8b822c152da81cb6788dd9426',
}
CASES = [
    dict(id='canon-d2', goal='(2|x) or !(2|x)', given=''),
    dict(id='canon-d12', goal='(12|x) or !(12|x)', given=''),
    dict(id='branches-nontrivial',
         goal='((2|x) and (2|x*x)) or (!(2|x) and !(2|x*x))', given=''),
    dict(id='nested-needs-two-covers',
         goal='((2|x) and (3|y)) or ((2|x) and !(3|y)) or (!(2|x) and (y>=0))',
         given='y>=0'),
    dict(id='mixed-order-residue',
         goal='((x>=0) and (2|x)) or ((x>=0) and !(2|x)) or '
              '((-x>0) and (2|x)) or ((-x>0) and !(2|x))', given=''),
    dict(id='derivedish',
         goal='((2|(x*x)) and (3|y)) or ((2|(x*x)) and !(3|y)) or '
              '(!(2|(x*x)) and (x>=0))', given='x>=0'),
    dict(id='knownside-neg-d7', goal='(7|x) or !(7|x)', given='7|(x+2)'),
    dict(id='swapped-direction', goal='!(2|x) or (2|x)', given=''),
    dict(id='false-two-moduli', goal='(2|x) or (3|x)', given=''),
]
BASE = dict(discovery=True, logic=True, logic_cases=True,
            logic_feedback=False)
ARMS = [
    ('trunk', dict(discovery=False, logic=False, atomic_mode='off')),
    ('exp-off', dict(BASE, atomic_mode='off')),
    ('direct', dict(BASE, atomic_mode='direct')),
    ('literal', dict(BASE, atomic_mode='literal')),
    ('fixed', dict(BASE, atomic_mode='fixed')),
    ('permuted', dict(BASE, atomic_mode='permuted')),
    ('guided', dict(BASE, atomic_mode='guided')),
]
ARM_ORDER = ['trunk', 'previous_real', 'exp-off', 'direct', 'literal',
             'fixed', 'permuted', 'guided']

RUNNER = '''
import json, sys, time
root, out_path, cases_path = sys.argv[1], sys.argv[2], sys.argv[3]
sys.path.insert(0, root)
from descent import qcheck, qsearch
cases = json.load(open(cases_path))
out = []
for c in cases:
    t = time.monotonic()
    r = qsearch.prove(c["goal"], c["given"], "integer", 5.0,
                      discovery=True, logic=True, logic_cases=True,
                      logic_feedback=False, qrep=False)
    v = None
    if r["certificate"]:
        try:
            v = qcheck.verify(c["goal"], r["certificate"], c["given"],
                              "integer", qrep=False)
        except Exception:
            v = False
    out.append({"id": c["id"], "status": r["status"], "verified": v,
                "nodes": r["stats"].get("nodes"),
                "seconds": round(time.monotonic() - t, 3)})
json.dump(out, open(out_path, "w"))
'''


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def build_previous(cases):
    """临时 archive(HEAD) + 双补丁干净还原，子进程运行真实 previous 臂。"""
    receipt = {'available': False, 'patch_sha256': {}, 'tree_sha256': {},
               'match_expected_9': False, 'error': None}
    for p in PATCHES:
        receipt['patch_sha256'][str(p)] = (
            sha256_file(p) if p.exists() else None)
    if any(v is None for v in receipt['patch_sha256'].values()):
        receipt['error'] = 'patch missing'
        return {}, receipt
    tmp = Path(tempfile.mkdtemp(prefix='atomic-prev-'))
    try:
        root = tmp / 'tree'
        root.mkdir()
        tar = tmp / 'base.tar'
        subprocess.run(['git', '-C', str(ROOT), 'archive', 'HEAD',
                        '-o', str(tar)], check=True, capture_output=True)
        subprocess.run(['tar', '-xf', str(tar), '-C', str(root)],
                       check=True, capture_output=True)
        for p in PATCHES:
            with open(p, 'rb') as fh:
                subprocess.run(['patch', '-p1'], stdin=fh, cwd=root,
                               check=True, capture_output=True)
        for name, expected in EXPECTED_9.items():
            actual = sha256_file(root / 'descent' / name)
            receipt['tree_sha256'][name] = actual
        receipt['match_expected_9'] = all(
            receipt['tree_sha256'][n] == e for n, e in EXPECTED_9.items())
        runner = tmp / 'runner.py'
        runner.write_text(RUNNER)
        cases_path = tmp / 'cases.json'
        cases_path.write_text(json.dumps(
            [{'id': c['id'], 'goal': c['goal'], 'given': c['given']}
             for c in cases]))
        out_path = tmp / 'prev.json'
        subprocess.run([sys.executable, '-B', str(runner), str(root),
                        str(out_path), str(cases_path)], cwd=root,
                       check=True, capture_output=True, timeout=600)
        rows = {r['id']: r for r in json.loads(out_path.read_text())}
        receipt['available'] = True
        return rows, receipt
    except Exception as exc:  # noqa: BLE001 - 如实记录不可用，不冒充 previous
        receipt['error'] = '%s: %s' % (type(exc).__name__, exc)
        return {}, receipt
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def original_jsons(case):
    encoded, premises, _ = compile_context(case['goal'], case['given'])
    gamma0, wrapped, _params, _wv = prepare(parse_formula(encoded),
                                            parse_given(premises))
    body = wrapped
    while isinstance(body, ForAll):
        body = body.body
    return ([formula_to_json(g) for g in gamma0], formula_to_json(body))


def _canonical_pair(gamma_list, goal_json):
    """gamma+goal 变量重命名规范形（全称特征变量与原变量视为同一）。"""
    mapping = {}

    def ren(ch):
        if ch not in mapping:
            mapping[ch] = chr(ord('A') + len(mapping))
        return mapping[ch]

    def walk(node):
        if isinstance(node, dict):
            if node.get('kind') == 'atom':
                return {'kind': 'atom',
                        'poly': {''.join(ren(c) for c in k): v
                                 for k, v in node['poly'].items()},
                        'op': node['op'], 'modulus': node['modulus']}
            if 'var' in node and isinstance(node['var'], str) \
                    and len(node['var']) == 1:
                node = dict(node, var=ren(node['var']))
            return {k: walk(v) for k, v in node.items()}
        if isinstance(node, list):
            return [walk(x) for x in node]
        return node

    canon_gamma = walk(list(gamma_list))
    canon_goal = walk(goal_json)
    return json.dumps([canon_gamma, canon_goal], sort_keys=True)


def run_arm(case, kw):
    start = time.monotonic()
    result = qsearch.prove(case['goal'], case['given'], 'integer',
                           TIME_BUDGET, qrep=False, **kw)
    seconds = time.monotonic() - start
    cert = result.get('certificate')
    verified, error = None, None
    if cert is not None:
        try:
            verified = qcheck.verify(case['goal'], cert, case['given'],
                                     'integer', qrep=False)
        except Exception as exc:  # noqa: BLE001
            verified, error = False, '%s: %s' % (type(exc).__name__, exc)
    stats = result.get('stats') or {}
    atomic = stats.get('atomic') or {}
    records = atomic.get('records') or []
    attempted = sum(len(r.get('attempted') or []) for r in records)
    pool_sizes = [r.get('pool_size') for r in records
                  if r.get('pool_size') is not None]
    gamma0_json, body_json = original_jsons(case)
    original_canon = _canonical_pair(gamma0_json, body_json)
    final_nodes = []
    for rec in atomic.get('final_used') or []:
        used = rec.get('used') or {}
        branches = {}
        for label, b in (used.get('branches') or {}).items():
            branches[label] = {
                'rule': b.get('rule'),
                'depends_on_hypothesis': b.get('depends_on_hypothesis'),
                'contradiction': b.get('contradiction')}
        final_nodes.append({
            'action': rec.get('action'), 'mode': used.get('mode'),
            'source': used.get('source'), 'detail': used.get('detail'),
            'atom': used.get('atom'),
            'attribution': used.get('attribution'),
            'branches': branches,
            'goal_is_original': (_canonical_pair(rec.get('gamma') or [],
                                                rec.get('goal'))
                                == original_canon),
        })

    def _diag(key):
        vals = [(r.get('diagnostics') or {}).get(key) for r in records]
        vals = [v for v in vals if v is not None]
        return max(vals) if vals else None

    return {
        'status': result.get('status'),
        'verified_qrep_false': verified,
        'verify_error': error,
        'seconds': round(seconds, 3),
        'nodes': stats.get('nodes'),
        'atomic_status': atomic.get('status'),
        'atomic_case_actions': atomic.get('case_actions'),
        'atomic_branch_callbacks': atomic.get('branch_callbacks'),
        'atomic_records': [{'reason': r.get('reason'),
                            'attempted': len(r.get('attempted') or []),
                            'paid_callbacks': r.get('paid_callbacks'),
                            'pool_size': r.get('pool_size')}
                           for r in records],
        'candidates_attempted_total': attempted,
        'pool_size_max': max(pool_sizes) if pool_sizes else None,
        'literal_total_max': _diag('literal_total'),
        'literal_known_excluded_max': _diag('literal_known_excluded'),
        'atomic_final_nodes': final_nodes,
        'cert_sha256': (hashlib.sha256(json.dumps(
            cert, sort_keys=True, ensure_ascii=False).encode()).hexdigest()
            if cert is not None else None),
    }


def node_effective(node):
    """有效分类节点：归因 divergent 且两支实际依赖假设（或矛盾依赖）。"""
    if (node.get('attribution') or {}).get('class') != 'divergent':
        return False
    br = node.get('branches') or {}

    def ok(b):
        return bool(b) and bool(b.get('depends_on_hypothesis')
                                or b.get('contradiction'))
    return ok(br.get('positive')) and ok(br.get('negative'))


def classify(case_arms):
    prev = case_arms.get('previous_real') or {}
    prev_proved = (prev.get('status') == 'proved'
                   and prev.get('verified_qrep_false') is True)
    out = {}
    for name, arm in case_arms.items():
        if arm['status'] == 'disproved' and arm['verified_qrep_false'] is True:
            out[name] = 'refuted'
        elif arm['status'] == 'proved' and arm['verified_qrep_false'] is True:
            if prev_proved:
                out[name] = 'already_previous_real'
            else:
                nodes = arm.get('atomic_final_nodes') or []
                direct_eff = any(n.get('action') == 'direct'
                                 and node_effective(n) for n in nodes)
                any_eff = any(node_effective(n) for n in nodes)
                if direct_eff:
                    out[name] = 'atomic_direct_effective'
                elif any_eff:
                    out[name] = 'atomic_effective_gain'
                elif nodes:
                    out[name] = 'proved_atomic_uncertain'
                else:
                    out[name] = 'proved_without_atomic'
        else:
            out[name] = 'unknown'
    return out


def main():
    out_path = Path(__file__).resolve().parent / 'atomic-summary2.json'
    if out_path.exists() and '--force' not in sys.argv:
        print('refuse to overwrite existing %s (use --force)' % out_path,
              file=sys.stderr)
        return 2
    prev_rows, receipt = build_previous(CASES)
    out_cases, arm_counts = [], {}
    for case in CASES:
        entry = {'id': case['id'], 'goal': case['goal'],
                 'given': case['given'], 'domain': 'integer', 'arms': {}}
        prow = prev_rows.get(case['id'])
        if prow is not None:
            entry['arms']['previous_real'] = {
                'status': prow['status'],
                'verified_qrep_false': prow['verified'],
                'verify_error': None,
                'seconds': prow['seconds'], 'nodes': prow['nodes'],
                'atomic_status': 'disabled',
                'atomic_case_actions': 0, 'atomic_branch_callbacks': 0,
                'atomic_records': [], 'candidates_attempted_total': 0,
                'pool_size_max': None, 'literal_total_max': None,
                'literal_known_excluded_max': None,
                'atomic_final_nodes': [],
                'cert_sha256': None,
            }
        else:
            entry['arms']['previous_real'] = {
                'status': 'unavailable', 'verified_qrep_false': None,
                'verify_error': receipt.get('error'),
                'seconds': None, 'nodes': None, 'atomic_status': 'disabled',
                'atomic_case_actions': 0, 'atomic_branch_callbacks': 0,
                'atomic_records': [], 'candidates_attempted_total': 0,
                'pool_size_max': None, 'literal_total_max': None,
                'literal_known_excluded_max': None,
                'atomic_final_nodes': [], 'cert_sha256': None}
        for arm_name, kw in ARMS:
            entry['arms'][arm_name] = run_arm(case, kw)
        entry['arms'] = {k: entry['arms'][k] for k in ARM_ORDER
                         if k in entry['arms']}
        entry['classification'] = classify(entry['arms'])
        out_cases.append(entry)
        print('%s prev_real=%s direct=%s literal=%s fixed=%s perm=%s guided=%s' % (
            case['id'], entry['arms']['previous_real']['status'],
            entry['arms']['direct']['status'],
            entry['arms']['literal']['status'],
            entry['arms']['fixed']['status'],
            entry['arms']['permuted']['status'],
            entry['arms']['guided']['status']))
    for entry in out_cases:
        for arm_name, arm in entry['arms'].items():
            arm_counts.setdefault(arm_name, {})
            key = arm['status']
            arm_counts[arm_name][key] = arm_counts[arm_name].get(key, 0) + 1
    gains = {e['id']: {k: v for k, v in e['classification'].items()
                       if 'effective' in v} for e in out_cases}
    payload = {
        'schema': 'atomic-dev-summary/v2',
        'kernel_sha256': {rel: sha256_file(ROOT / rel) for rel in (
            'descent/qcheck.py', 'descent/whitelist.py', 'descent/frozen.py')},
        'previous_receipt': receipt,
        'assumptions': {
            'time_budget_per_arm': TIME_BUDGET,
            'node_budget': 'prove() 默认 2048（原计数）',
            'qrep': False,
            'arms': {name: kw for name, kw in ARMS},
            'previous_real': '临时 archive(HEAD) + 双补丁还原的真实 1.8 核子进程',
            'note': 'exp-off 与 previous_real 参数同构但内核不同（1.9 off vs 1.8），分开比对；'
                    'guided 评分 analyze 枚举不计 prover.nodes（沿既有口径），时间计入总截止。',
        },
        'cases': out_cases,
        'arm_counts': arm_counts,
        'atomic_effective_gains': gains,
    }
    out_path.write_text(json.dumps(payload, ensure_ascii=False, indent=1) + '\n')
    print(json.dumps({'arm_counts': arm_counts, 'gains': gains},
                     ensure_ascii=False, sort_keys=True))
    print('wrote', out_path)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
