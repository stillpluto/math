"""离散原子分类可行性探针（自拟小命题，无逐题路线、无新增受信规则）。

三臂基线（统一 time_budget/node_budget，qrep=False）：
  default   —— qsearch 默认（discovery/logic 关）
  discovery —— discovery 开、logic 关（首版发现）
  logic     —— discovery+logic(feedback) 开

通用探测（只在 pilot 内）：从原题结论与当前 gamma 中按原语收集小常量
(2..12) 整除原子 A（统一语法 Atom('|', 整系数多项式)），在实例化作用域
（prepare 全称层剥离后）逐候选尝试：
  1. 分支证明 gamma+(A) 与 gamma+(Not A) ⊢ 原目标（plain _Prover，
     失败再逻辑层 _Prover），结果一律经 qcheck._Verifier 在扩展上下文重放；
  2. 每侧证明 gamma ⊢ A / gamma ⊢ Not A，以及直接覆盖搜索 gamma ⊢ A∨¬A；
  3. 仅用既有规则组装：cut（侧证明+对应分支）或 or_elim（覆盖证明+两支），
     组装节点经 _Verifier 与最终 qcheck.verify(..., qrep=False) 原题重放。
不输入任何见证或整条证明路线；候选只来自原题与 gamma 的原子收集。
篡改探针：伪造 residue_cover、篡改 order_cover/residue_fact 后重放须被拒。

输出 pilot.json（与 pilot.py 同目录）；默认拒绝覆盖既有 pilot.json，
须显式 --force。运行：python3 -B results/directions/atomic-dev/pilot.py
"""
from __future__ import annotations

import copy
import hashlib
import json
import sys
import time
from fractions import Fraction
from pathlib import Path
from string import ascii_letters

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from descent import qcheck, qsearch  # noqa: E402
from descent.qformula import (  # noqa: E402
    And, Atom, Exists, ForAll, Imp, Not, Or, all_vars, atom, formula_to_json,
    parse_formula, parse_given, poly_to_json, poly_vars, prepare, subst,
)
from descent.statement import mono, scale  # noqa: E402

TIME_BUDGET = 3.0
NODE_BUDGET = 2048
PLAIN_SLICE = 1.5
LOGIC_SLICE = 1.5
MOD_MIN, MOD_MAX = 2, 12
RESTORED = ('__main__.py', 'qsearch.py', 'qcheck.py', 'whitelist.py',
            'frozen.py', 'qcombine.py', 'qdirection.py', 'qbranch.py',
            'qlogic.py')

CASES = [
    dict(id='ctrl-order-cover', category='control_direct_cover',
         goal='x>=0 or -x>=0', given=''),
    dict(id='ctrl-atom-direct', category='control_direct_closure',
         goal='2|(x+x)', given=''),
    dict(id='direct-pos-unique', category='direct_closure_known_positive',
         goal='2|x*x', given='2|x'),
    dict(id='direct-neg-shifted', category='direct_closure_known_negative',
         goal='!(2|x)', given='2|(x+1)'),
    dict(id='known-side-pos-or', category='known_one_side_positive',
         goal='(2|x) or (3|y)', given='2|x'),
    dict(id='known-side-neg-d7', category='known_one_side_negative_unique_residue',
         goal='(7|x) or !(7|x)', given='7|(x+2)'),
    dict(id='unique-poly-d4', category='unique_residue_poly_positive',
         goal='(4|(x*x-1)) or !(4|(x*x-1))', given='2|(x+1)'),
    dict(id='direct-neg-poly-d3', category='direct_closure_negative_poly',
         goal='!(3|(x*x))', given='3|(x+1)'),
    dict(id='canon-d2', category='both_realizable_canonical',
         goal='(2|x) or !(2|x)', given=''),
    dict(id='canon-d12', category='both_realizable_canonical',
         goal='(12|x) or !(12|x)', given=''),
    dict(id='branches-nontrivial', category='both_realizable_nontrivial_branches',
         goal='((2|x) and (2|x*x)) or (!(2|x) and !(2|x*x))', given=''),
    dict(id='nested-needs-two-covers', category='nested_split_needed',
         goal='((2|x) and (3|y)) or ((2|x) and !(3|y)) or (!(2|x) and (y>=0))',
         given='y>=0'),
    dict(id='mixed-order-residue', category='mixed_order_and_residue',
         goal='((x>=0) and (2|x)) or ((x>=0) and !(2|x)) or '
              '((-x>0) and (2|x)) or ((-x>0) and !(2|x))', given=''),
    dict(id='false-two-moduli', category='false_goal',
         goal='(2|x) or (3|x)', given=''),
    dict(id='false-mixed', category='false_goal',
         goal='((2|x) and (x>=0)) or (!(2|x) and (-x>0))', given=''),
]


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def cert_sha(cert):
    blob = json.dumps(cert, sort_keys=True, ensure_ascii=False).encode()
    return hashlib.sha256(blob).hexdigest()


def verify_cert(goal, cert, given, domain):
    if cert is None:
        return None, None
    try:
        return qcheck.verify(goal, cert, given, domain, qrep=False), None
    except Exception as exc:  # noqa: BLE001 - 记录拒绝原因，不冒充结论
        return False, '%s: %s' % (type(exc).__name__, exc)


def run_arm(case, name, kw):
    domain = case.get('domain', 'integer')
    start = time.monotonic()
    result = qsearch.prove(case['goal'], case['given'], domain, TIME_BUDGET,
                           node_budget=NODE_BUDGET, qrep=False, **kw)
    seconds = time.monotonic() - start
    verified, verify_error = verify_cert(case['goal'], result.get('certificate'),
                                         case['given'], domain)
    stats = result.get('stats') or {}
    logic = stats.get('logic') or {}
    disc = stats.get('discovery') or {}
    cert = result.get('certificate')
    return {
        'status': result.get('status'),
        'verified_qrep_false': verified,
        'verify_error': verify_error,
        'seconds': round(seconds, 3),
        'nodes': stats.get('nodes'),
        'candidates': stats.get('candidates'),
        'reason': str(stats.get('reason') or '')[:200],
        'cert_sha256': cert_sha(cert) if cert is not None else None,
        'logic_status': logic.get('status'),
        'logic_direct_covers': logic.get('final_direct_covers'),
        'logic_case_contributions': logic.get('final_case_contributions'),
        'logic_local_used': logic.get('final_local_used'),
        'logic_case_actions': logic.get('case_actions'),
        'logic_local_actions': logic.get('local_actions'),
        'logic_branch_callbacks': logic.get('branch_callbacks'),
        'discovery_status': disc.get('status'),
        'discovery_atom_actions': disc.get('atom_actions'),
        'discovery_branch_actions': disc.get('branch_actions'),
    }, cert


def instantiate(goal_text, given_text):
    """prepare 后剥离全称层并以新鲜特征变量实例化，返回分支作用域。"""
    goal_f = parse_formula(goal_text)
    given_fs = parse_given(given_text)
    gamma, wrapped, params, _wvars = prepare(goal_f, given_fs)
    layers, body = [], wrapped
    while isinstance(body, ForAll):
        layers.append(body.var)
        body = body.body
    used = set(params) | set(all_vars(wrapped))
    for g in gamma:
        used |= set(all_vars(g))
    eigens, cur = [], body
    for var in layers:
        eigen = next(c for c in ascii_letters if c not in used)
        used.add(eigen)
        eigens.append(eigen)
        cur = subst(cur, var, mono(eigen))
    params2 = tuple(params) + tuple(eigens)
    return gamma, wrapped, tuple(params), layers, eigens, cur, params2


def collect_div_atoms(formula, params2, out):
    if isinstance(formula, Atom):
        if (formula.op == '|' and MOD_MIN <= formula.modulus <= MOD_MAX
                and poly_vars(formula.p)
                and set(poly_vars(formula.p)) <= set(params2)
                and all(v.denominator == 1 for v in formula.p.values())
                and formula not in out):
            out.append(formula)
    elif isinstance(formula, Not):
        collect_div_atoms(formula.sub, params2, out)
    elif isinstance(formula, (And, Or, Imp)):
        collect_div_atoms(formula.left, params2, out)
        collect_div_atoms(formula.right, params2, out)
    elif isinstance(formula, (ForAll, Exists)):
        collect_div_atoms(formula.body, params2, out)


def search_one(gamma, params, goal, domain, kind):
    slice_s = PLAIN_SLICE if kind == 'plain' else LOGIC_SLICE
    kw = dict(discovery=False, logic=False) if kind == 'plain' else dict(
        discovery=True, logic=True, logic_feedback=True)
    start = time.monotonic()
    info = {'prover': kind, 'found': False, 'rule': None, 'seconds': 0.0,
            'error': None, 'self_verify': None}
    prov = qsearch._Prover(domain, time.monotonic() + slice_s, **kw)
    try:
        node = next(prov.search(tuple(gamma), tuple(params), goal, 0,
                                frozenset()), None)
    except Exception as exc:  # noqa: BLE001 - 预算/超时等记为未找到
        info['error'] = '%s: %s' % (type(exc).__name__, exc)
        info['seconds'] = round(time.monotonic() - start, 3)
        return None, info
    info['seconds'] = round(time.monotonic() - start, 3)
    if node is None:
        return None, info
    try:
        qcheck._Verifier(domain, None, False).verify_node(
            node, tuple(gamma), tuple(params), goal)
        info['self_verify'] = True
    except Exception as exc:  # noqa: BLE001
        info['self_verify'] = False
        info['error'] = 'self_verify: %s' % exc
        return None, info
    info['found'] = True
    info['rule'] = node.get('rule') if isinstance(node, dict) else None
    return node, info


def try_search(gamma, params, goal, domain):
    attempts = []
    for kind in ('plain', 'logic'):
        node, info = search_one(gamma, params, goal, domain, kind)
        attempts.append(info)
        if node is not None:
            return node, attempts
    return None, attempts


def verify_at(node, gamma, params, goal, domain):
    try:
        qcheck._Verifier(domain, None, False).verify_node(
            node, tuple(gamma), tuple(params), goal)
        return True, None
    except Exception as exc:  # noqa: BLE001
        return False, '%s: %s' % (type(exc).__name__, exc)


def order_cover_premise_check(gamma, params2, goal2, domain):
    found = []

    def walk(f):
        if found:
            return
        if isinstance(f, Atom):
            if f.op in ('>=', '>', '=') and f.modulus == 0 and f.p:
                found.append(f)
        elif isinstance(f, Not):
            walk(f.sub)
        elif isinstance(f, (And, Or, Imp)):
            walk(f.left)
            walk(f.right)
        elif isinstance(f, (ForAll, Exists)):
            walk(f.body)

    walk(goal2)
    if not found:
        return {'checked': False, 'ok': None, 'poly': None}
    p = found[0].p
    cover = Or(atom(p, '>='), atom(scale(p, -1), '>'))
    ok, error = verify_at({'rule': 'order_cover'}, gamma, params2, cover, domain)
    return {'checked': True, 'ok': ok, 'error': error, 'poly': poly_to_json(p),
            'cover': formula_to_json(cover)}


GAP_COVER_MISSING = (
    '在现有受信规则下缺口为有限余数覆盖凭据：order_cover 仅接受无模数序/等式'
    '原子（模原子被 verifier 拒绝）；residue_fact 只证余数唯一时的单个正向'
    '整除原子；residue_clash 只在 gamma 与该原子不相容时证 False。两侧均'
    '可实现且已证分支可闭合时，仍无凭据导出 (d|P)∨¬(d|P) 供 or_elim。'
    '最小语义缺口即类比 order_cover 的有限余数覆盖规则（verifier 内按有限'
    '模独立重算），本实验不新增任何规则，不主张不可导。')

GAP_BRANCH = (
    '在现有搜索下缺口为分支内证明未闭合：gamma+(A) 或 gamma+(¬A) 扩展后'
    'plain/logic 两层 _Prover 仍未找到原目标证明并经重放（见各候选分支'
    '记录）。单层 A 分类不足以闭合，可能还需嵌套余数分类或混合形状支持；'
    '现有逻辑层形状门要求叶全为无模数序原子，含整除/否定叶的目标不进入'
    'order 分类。本实验不主张不可导，只记录当前可复现边界。')


def probe_case(case, arm_status):
    domain = case.get('domain', 'integer')
    start = time.monotonic()
    gamma, _wrapped, _params, layers, eigens, goal2, params2 = instantiate(
        case['goal'], case['given'])
    record = {
        'classification': None,
        'gap': None,
        'order_cover_premise': order_cover_premise_check(gamma, params2, goal2, domain),
        'candidates': [],
        'assembled_full_verified': None,
        'assembled_cert_sha256': None,
    }
    if arm_status == 'disproved':
        record['classification'] = 'not_applicable_disproved'
        record['gap'] = '三臂反例已由 qcheck.verify(qrep=False) 重放；通用探测不适用。'
        record['seconds'] = round(time.monotonic() - start, 3)
        return record

    candidates = []
    collect_div_atoms(goal2, params2, candidates)
    for g in gamma:
        collect_div_atoms(g, params2, candidates)
    record['n_wrapped_layers'] = len(layers)

    best_any_branch = False
    best_both = False
    assembled = None
    for atom_a in candidates:
        not_a = Not(atom_a)
        branch_a, att_ba = try_search(tuple(gamma) + (atom_a,), params2, goal2, domain)
        branch_na, att_bna = try_search(tuple(gamma) + (not_a,), params2, goal2, domain)
        cand = {
            'atom': formula_to_json(atom_a),
            'modulus': atom_a.modulus,
            'poly': poly_to_json(atom_a.p),
            'branch_positive': att_ba,
            'branch_negative': att_bna,
            'side_positive': None,
            'side_negative': None,
            'cover_search': None,
            'assemblies': [],
        }
        both = branch_a is not None and branch_na is not None
        best_both = best_both or both
        best_any_branch = best_any_branch or (branch_a is not None or branch_na is not None)

        side_a = side_na = None
        if branch_a is not None:
            side_a, att_sa = try_search(gamma, params2, atom_a, domain)
            cand['side_positive'] = att_sa
        if branch_na is not None:
            side_na, att_sna = try_search(gamma, params2, not_a, domain)
            cand['side_negative'] = att_sna

        def record_assembly(kind, node):
            ok, error = verify_at(node, gamma, params2, goal2, domain)
            cand['assemblies'].append(
                {'kind': kind, 'verified_at_instance': ok, 'error': error})
            return ok

        if side_a is not None and branch_a is not None:
            node = {'rule': 'cut', 'formula': formula_to_json(atom_a),
                    'proof': side_a, 'then': branch_a}
            if record_assembly('cut_positive', node):
                assembled = node
        if assembled is None and side_na is not None and branch_na is not None:
            node = {'rule': 'cut', 'formula': formula_to_json(not_a),
                    'proof': side_na, 'then': branch_na}
            if record_assembly('cut_negative', node):
                assembled = node
        if assembled is None and both:
            cover_node, att_cov = try_search(gamma, params2, Or(atom_a, not_a), domain)
            cand['cover_search'] = att_cov
            cover = None
            if cover_node is not None:
                cover = cover_node
                cand['cover_source'] = 'direct_search'
            elif side_a is not None:
                cover = {'rule': 'or_intro_left', 'proof': side_a}
                cand['cover_source'] = 'side_positive'
            elif side_na is not None:
                cover = {'rule': 'or_intro_right', 'proof': side_na}
                cand['cover_source'] = 'side_negative'
            if cover is not None:
                node = {'rule': 'or_elim', 'formula': formula_to_json(Or(atom_a, not_a)),
                        'premise': cover, 'left': branch_a, 'right': branch_na}
                if record_assembly('or_elim_cover', node):
                    assembled = node
        record['candidates'].append(cand)
        if assembled is not None:
            break

    if assembled is not None:
        tree = assembled
        for eigen in reversed(eigens):
            tree = {'rule': 'forall_intro', 'eigen': eigen, 'proof': tree}
        cert = {'goal': case['goal'], 'given': case['given'], 'domain': domain,
                'proof': {'kind': 'proved', 'tree': tree}}
        verified, error = verify_cert(case['goal'], cert, case['given'], domain)
        record['assembled_full_verified'] = verified
        record['assembled_verify_error'] = error
        record['assembled_cert_sha256'] = cert_sha(cert)
        record['classification'] = (
            'assembled_proved' if verified is True else 'assembly_full_verify_failed')
        record['gap'] = ('无缺口：现有规则（cut/or_elim/或侧）组装并经原题 qcheck 重放。'
                         if verified is True else '组装节点实例层通过但原题重放失败，见错误。')
    elif not candidates:
        record['classification'] = 'no_divisibility_candidate'
        record['gap'] = '目标与 gamma 中无 2..12 小常量整除原子可供分类；通用探测无候选。'
    elif best_both:
        record['classification'] = 'branches_close_cover_missing'
        record['gap'] = GAP_COVER_MISSING
        if record['order_cover_premise'].get('ok'):
            record['gap'] += ('注：本例另有 order_cover 前提可单独重放（序覆盖凭据'
                              '存在），但不覆盖整除原子。')
    elif best_any_branch:
        record['classification'] = 'branch_not_closed'
        record['gap'] = GAP_BRANCH
    else:
        record['classification'] = 'branch_not_closed'
        record['gap'] = GAP_BRANCH
    record['seconds'] = round(time.monotonic() - start, 3)
    return record


def find_rule(node, rule, out):
    if isinstance(node, dict):
        if node.get('rule') == rule:
            out.append(node)
        for value in node.values():
            find_rule(value, rule, out)
    elif isinstance(node, list):
        for value in node:
            find_rule(value, rule, out)


def tamper_checks(case_by_id, certs):
    checks = []

    def attempt(check_id, target, mutation, goal, given, domain, bad_cert):
        verified, error = verify_cert(goal, bad_cert, given, domain)
        checks.append({'id': check_id, 'target': target, 'mutation': mutation,
                       'rejected': verified is False, 'error': error})

    # T1：伪造 residue_cover（分支本身用 assumption+or_intro 闭合）
    case = case_by_id['canon-d2']
    body = parse_formula(case['goal'])
    atom_x = atom({'x': Fraction(1)}, '|', 2)
    tree = {'rule': 'forall_intro', 'eigen': 'x', 'proof': {
        'rule': 'or_elim', 'formula': formula_to_json(body),
        'premise': {'rule': 'residue_cover'},
        'left': {'rule': 'or_intro_left',
                 'proof': {'rule': 'assumption', 'index': 0}},
        'right': {'rule': 'or_intro_right',
                  'proof': {'rule': 'assumption', 'index': 0}}}}
    attempt('forge-residue-cover', 'canon-d2/logic-arm-or-manual',
            'or_elim premise 伪造为未知规则 residue_cover',
            case['goal'], case['given'], 'integer',
            {'goal': case['goal'], 'given': case['given'], 'domain': 'integer',
             'proof': {'kind': 'proved', 'tree': tree}})

    # T2：order_cover 节点额外字段
    ctrl = case_by_id['ctrl-order-cover']
    for arm_name, cert in certs.get('ctrl-order-cover', []):
        hits = []
        find_rule(cert.get('proof', {}), 'order_cover', hits)
        if hits:
            bad = copy.deepcopy(cert)
            bad_hits = []
            find_rule(bad.get('proof', {}), 'order_cover', bad_hits)
            bad_hits[0]['poly'] = {}
            attempt('tamper-order-cover(extra-field)', 'ctrl-order-cover/' + arm_name,
                    'order_cover 节点增加 poly 字段',
                    ctrl['goal'], ctrl['given'], 'integer', bad)
            break
    else:
        checks.append({'id': 'tamper-order-cover(extra-field)',
                       'target': 'ctrl-order-cover', 'mutation': 'n/a',
                       'rejected': None, 'error': 'no order_cover cert found'})

    # T3：residue_fact 余数篡改
    done = False
    for case_id, entries in certs.items():
        if done:
            break
        for arm_name, cert in entries:
            hits = []
            find_rule(cert.get('proof', {}), 'residue_fact', hits)
            if hits:
                case = case_by_id[case_id]
                bad = copy.deepcopy(cert)
                bad_hits = []
                find_rule(bad.get('proof', {}), 'residue_fact', bad_hits)
                bad_hits[0]['residue'] = (bad_hits[0]['residue'] + 1) % bad_hits[0]['modulus']
                attempt('tamper-residue-fact(residue)', '%s/%s' % (case_id, arm_name),
                        'residue_fact.residue +1 mod modulus',
                        case['goal'], case['given'], case.get('domain', 'integer'), bad)
                done = True
                break
    if not done:
        checks.append({'id': 'tamper-residue-fact(residue)', 'target': 'any',
                       'mutation': 'n/a', 'rejected': None,
                       'error': 'no residue_fact cert found'})
    return checks


def main():
    out_path = Path(__file__).resolve().parent / 'pilot.json'
    if out_path.exists() and '--force' not in sys.argv:
        print('refuse to overwrite existing %s (use --force)' % out_path,
              file=sys.stderr)
        return 2
    shas = {}
    for name in RESTORED:
        shas[name] = sha256_file(ROOT / 'descent' / name)
    arms_spec = [
        ('default', dict(discovery=False, logic=False)),
        ('discovery', dict(discovery=True, logic=False)),
        ('logic', dict(discovery=True, logic=True, logic_feedback=True)),
    ]
    case_by_id = {c['id']: c for c in CASES}
    certs = {}
    out_cases = []
    for case in CASES:
        entry = {'id': case['id'], 'category': case['category'],
                 'goal': case['goal'], 'given': case['given'],
                 'domain': case.get('domain', 'integer'), 'arms': {}}
        entry_certs = []
        arm_status = 'unknown'
        for arm_name, kw in arms_spec:
            arm_record, cert = run_arm(case, arm_name, kw)
            entry['arms'][arm_name] = arm_record
            if cert is not None:
                entry_certs.append((arm_name, cert))
            if arm_record['status'] == 'proved' and arm_record['verified_qrep_false'] is True:
                arm_status = 'proved'
            elif (arm_record['status'] == 'disproved'
                  and arm_record['verified_qrep_false'] is True
                  and arm_status != 'proved'):
                arm_status = 'disproved'
        certs[case['id']] = entry_certs
        entry['pilot'] = probe_case(case, arm_status)
        out_cases.append(entry)
        print('%s arm=%s/%s/%s pilot=%s' % (
            case['id'],
            entry['arms']['default']['status'],
            entry['arms']['discovery']['status'],
            entry['arms']['logic']['status'],
            entry['pilot']['classification']))

    tamper = tamper_checks(case_by_id, certs)
    summary = {'cases': len(out_cases), 'arms': {}, 'pilot_classifications': {},
               'tamper_rejected': sum(1 for t in tamper if t['rejected'] is True),
               'tamper_total': len(tamper)}
    for arm_name, _kw in arms_spec:
        counts = {}
        for entry in out_cases:
            status = entry['arms'][arm_name]['status']
            counts[status] = counts.get(status, 0) + 1
        summary['arms'][arm_name] = counts
    for entry in out_cases:
        cls = entry['pilot']['classification']
        summary['pilot_classifications'][cls] = (
            summary['pilot_classifications'].get(cls, 0) + 1)

    payload = {
        'schema': 'atomic-pilot/v1',
        'restored_sha256': shas,
        'assumptions': {
            'time_budget_per_arm': TIME_BUDGET,
            'node_budget_per_arm': NODE_BUDGET,
            'qrep': False,
            'probe_plain_slice_seconds': PLAIN_SLICE,
            'probe_logic_slice_seconds': LOGIC_SLICE,
            'modulus_range': [MOD_MIN, MOD_MAX],
            'arms': ['default(discovery=F,logic=F)',
                     'discovery(discovery=T,logic=F)',
                     'logic(discovery=T,logic=T,feedback=T)'],
            'note': 'prove() 其余默认（recurrence/invariants=True）三臂一致；'
                    'discovery/logic 内部时间切片为既有实现上限。',
        },
        'cases': out_cases,
        'tamper': tamper,
        'summary': summary,
    }
    out_path.write_text(json.dumps(payload, ensure_ascii=False, indent=1) + '\n')
    print(json.dumps(summary, ensure_ascii=False, sort_keys=True))
    print('wrote', out_path)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
