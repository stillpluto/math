"""第18阶段神经排序离线配对诊断：在同一候选池上比较两种顺序及两种取用范围。

每题生成两个池，互不混合统计：
- transfer：原迁移池（mode='transfer'，无残差）；
- transfer+residual+discover：mode='hybrid' 且 discover 阶段启用残差。

固定池由已有 lemma_search.search 在轨迹模式下生成，生成期临时令
内部组合恒失败以免首个成功提前截断入池；恢复后在同一池上分别尝试
原顺序全池、原顺序前24、模型前24、模型全池。组合用原 _combine（精确锥
求解），成功节点再以原题独立重放核验（proofcheck.verify）。打分计时与
组合计时分开。覆盖率分母只计该池存在全池参考证书的题（参考证书取原顺序
全池优先、次模型全池的已核验证书），不把任一证书当作必要条件；
另报告 pool_size>topk 的条件子集。统计口径：超时只按每臂实际 deadline
(start+combine_budget) 判定——组合返回 None 且已到期记 timeout；返回
None 且未到期只记 unresolved（未决），不记 failed、不推断无解。
每臂保存 solve_cone 诊断（cone_diag.reason）：missing_monomial 与
phase1_optimum_positive_artificial 表示现有列下精确不可配平，
pivot_limit/deadline/other 则只是本次预算内未决。topk 固定 24；
任何异常直接向上抛出，不吞、不使用部分分数列表。

用法：
  python3 phase18_rank.py /path/out.json \
      --cases tests/phase17_holdout.json --cases tests/phase17_hard.json \
      --bank results/phase15-bank.json --model results/phase17-net.json
  小样：加 --limit 3。输出独占写入，拒绝覆盖。
"""
import argparse
import hashlib
import json
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

from descent.lemma_bank import LemmaBank
from descent.lemma_net import load_model
from descent.proofcheck import decode_poly, verify
from descent.proofengine import _initial_domains
from descent.statement import parse_problem
import descent.lemma_search as lemma_search

POOL_BUDGET = 0.8
COMBINE_BUDGET = 0.8
TOPK = 24
CONE_INFEASIBLE = frozenset(
    ('missing_monomial', 'phase1_optimum_positive_artificial'))
POOLS = (
    # (池名, search mode, lemma_residual)
    ('transfer', 'transfer', False),
    ('transfer+residual+discover', 'hybrid', True),
)
ARMS = ('original_full', 'original_top24', 'model_top24', 'model_full')


def stable_order(scores):
    """高分优先的稳定排序下标；同分保持入池先后。"""
    return sorted(range(len(scores)), key=lambda i: scores[i], reverse=True)


def coverage(ref_ids, ranked_ids, topk=TOPK):
    """参考贡献集在某排序前 topk 的逐项召回与全覆盖（纯函数）。"""
    ref = list(ref_ids)
    top = set(ranked_ids[:topk])
    hits = sum(1 for c in ref if c in top)
    return {
        'ref_size': len(ref),
        'hits': hits,
        'recall': (hits / len(ref)) if ref else None,
        'full_coverage': bool(ref) and hits == len(ref),
    }


def select_reference(arms):
    """参考证书贡献集：原顺序全池已核验优先，其次模型全池；无则 (None, [])。"""
    for name in ('original_full', 'model_full'):
        arm = arms.get(name) or {}
        if arm.get('verified') and arm.get('contribution_ids'):
            return name, sorted(arm['contribution_ids'])
    return None, []


def classify(arms, ref_name, cov_orig, cov_model):
    """由臂结果与覆盖率派生互斥性弱的过程标志（可多选）。"""
    flags = []
    def ok(name):
        return bool((arms.get(name) or {}).get('verified'))
    if ref_name is None:
        flags.append('no_full_pool_verified_cert')
    elif ok('model_top24'):
        flags.append('model_top24_verified')
    elif cov_model and cov_model.get('full_coverage'):
        flags.append('top24_contains_ref_but_combine_not_verified')
    elif cov_model:
        flags.append('model_top24_misses_ref_items')
    if ok('model_top24') and not ok('original_top24'):
        flags.append('top24_ranking_gain')
    if ok('original_top24') and not ok('model_top24'):
        flags.append('top24_ranking_loss')
    if ok('model_full') and not ok('original_full'):
        flags.append('full_ordering_gain')
    if ok('original_full') and not ok('model_full'):
        flags.append('full_ordering_regression')
    if any((arms.get(n) or {}).get('status') == 'timeout' for n in ARMS):
        flags.append('has_arm_timeout')
    return flags


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as src:
        for chunk in iter(lambda: src.read(65536), b''):
            digest.update(chunk)
    return digest.hexdigest()


def generate_pool(problem, bank, mode, residual, budget=POOL_BUDGET):
    """用原搜索生成同构池：轨迹取全部候选，生成期组合恒失败防提前截断。"""
    trace = []
    start = time.monotonic()
    original = lemma_search._combine
    lemma_search._combine = lambda *a, **k: None
    try:
        lemma_search.search(problem, bank, deadline=start + budget, mode=mode,
                            lemma_residual=residual, lemma_trace=trace)
    finally:
        lemma_search._combine = original
    elapsed = time.monotonic() - start
    cands = sorted((e for e in trace if e.get('event') == 'candidate'),
                   key=lambda e: e['candidate_id'])
    finished = next((e.get('result') for e in reversed(trace)
                     if e.get('event') == 'finished'), None)
    view = [(decode_poly(e['poly']), e['proof'], e['bank_record_index'])
            for e in cands]
    ids = [e['candidate_id'] for e in cands]
    return {'view': view, 'ids': ids, 'seconds': round(elapsed, 5),
            'finished': finished}


def attempt_arm(query, problem, givens, products, pool_view, pool_ids,
                selected, budget=COMBINE_BUDGET):
    """在固定池子视图上精确组合；成功后以原题独立重放核验（异常直抛）。"""
    if not pool_view:
        return {'status': 'not_attempted', 'combined': False, 'verified': False,
                'combine_seconds': 0.0, 'contribution_ids': None, 'error': None,
                'cone_diag': None}
    view = [pool_view[i] for i in selected]
    ids = [pool_ids[i] for i in selected]
    start = time.monotonic()
    deadline = start + budget
    cone_diag = {}
    found = lemma_search._combine(problem.goal.fact.p, _initial_domains(problem),
                                  givens, products, view, deadline,
                                  cone_diag=cone_diag)
    now = time.monotonic()
    elapsed = now - start
    if not found:
        # 只按实际 deadline 判定：已到期记 timeout，未到期返回 None 只记未决；
        # 能否配平由 cone_diag.reason 区分（见 CONE_INFEASIBLE）。
        status = 'timeout' if now >= deadline else 'unresolved'
        return {'status': status, 'combined': False, 'verified': False,
                'combine_seconds': round(elapsed, 5),
                'contribution_ids': None, 'error': None, 'cone_diag': cone_diag}
    node, _refs = found
    contrib = lemma_search._contributions(node, view, ids)
    pos = sorted(cid for cid, coeff in contrib if Fraction(coeff) > 0)
    cert = {'goal': problem.goal.source, 'given': problem.header()['given'],
            'domain': problem.domain, 'proof': node}
    verify(query['goal'], cert, query.get('given', ''), query.get('domain', 'real'))
    return {'status': 'verified', 'combined': True, 'verified': True,
            'combine_seconds': round(elapsed, 5),
            'contribution_ids': pos, 'error': None, 'cone_diag': cone_diag}


def diagnose_pool(query, bank, ranker, mode, residual, topk=TOPK):
    """一题一池：生成固定池、统一打分、四臂组合、覆盖率与标志。"""
    rec = {'pool_size': 0, 'generation_seconds': None, 'generation_finished': None,
           'scoring_seconds': None,
           'arms': {}, 'reference_arm': None, 'reference_ids': [],
           'coverage_original_topk': None, 'coverage_model_topk': None,
           'ref_ranks': None, 'flags': []}
    problem = parse_problem(query['goal'], query.get('given', ''),
                            query.get('domain', 'real'))
    if problem.sums or not problem.goal.fact.p or problem.goal.fact.op != '>=':
        for arm in ARMS:
            rec['arms'][arm] = {'status': 'not_attempted', 'combined': False,
                                'verified': False, 'combine_seconds': 0.0,
                                'contribution_ids': None, 'error': None,
                                'cone_diag': None}
        rec['flags'] = ['no_full_pool_verified_cert']
        return rec
    pool = generate_pool(problem, bank, mode, residual)
    view, ids = pool['view'], pool['ids']
    rec['pool_size'] = len(view)
    rec['generation_seconds'] = pool['seconds']
    rec['generation_finished'] = pool['finished']
    givens = [s.fact.p for s in problem.given if s.fact.op == '=']
    _support, products = lemma_search._support(problem.goal.fact.p, givens)
    # 统一打分（只算一次），计时与组合分离；异常直抛，绝不使用部分分数
    start = time.monotonic()
    scores = [ranker(problem.goal.fact.p, p, proof) for p, proof, _src in view]
    rec['scoring_seconds'] = round(time.monotonic() - start, 5)
    orig_order = list(range(len(view)))
    ranked = stable_order(scores)
    selections = {'original_full': orig_order,
                  'original_top24': orig_order[:topk],
                  'model_top24': ranked[:topk],
                  'model_full': ranked}
    for arm in ARMS:
        rec['arms'][arm] = attempt_arm(query, problem, givens, products,
                                       view, ids, selections[arm])
    ref_arm, ref_ids = select_reference(rec['arms'])
    rec['reference_arm'] = ref_arm
    rec['reference_ids'] = ref_ids
    if ref_ids:
        orig_ids = [ids[i] for i in orig_order]
        model_ids = [ids[i] for i in ranked]
        rec['coverage_original_topk'] = coverage(ref_ids, orig_ids, topk)
        rec['coverage_model_topk'] = coverage(ref_ids, model_ids, topk)
        rec['ref_ranks'] = {
            'original': {str(c): orig_ids.index(c) for c in ref_ids},
            'model': {str(c): model_ids.index(c) for c in ref_ids},
        }
    rec['flags'] = classify(rec['arms'], ref_arm,
                            rec['coverage_original_topk'],
                            rec['coverage_model_topk'])
    return rec


def _pool_summary(records):
    """单池汇总：条件覆盖分母只含存在参考证书的题，另含 pool>topk 子集。"""
    arms = {}
    for arm in ARMS:
        rows = [r['arms'].get(arm) or {} for r in records]
        times = [r['combine_seconds'] for r in rows
                 if isinstance(r.get('combine_seconds'), (int, float))]
        arms[arm] = {
            'status': dict(Counter(r.get('status') for r in rows)),
            'verified': sum(bool(r.get('verified')) for r in rows),
            'cone_diag_reasons': dict(Counter(
                (r.get('cone_diag') or {}).get('reason', 'none') for r in rows)),
            'combine_seconds_total': round(sum(times), 5) if times else None,
            'combine_seconds_mean': (round(sum(times) / len(times), 5)
                                     if times else None),
        }

    def cov_block(subset, key):
        have = [r for r in subset if r.get(key)]
        full = sum(1 for r in have if r[key].get('full_coverage'))
        hits = sum(r[key].get('hits', 0) for r in have)
        total = sum(r[key].get('ref_size', 0) for r in have)
        recalls = [r[key]['recall'] for r in have
                   if isinstance(r[key].get('recall'), (int, float))]
        return {'denominator': len(have), 'full_coverage': full,
                'full_coverage_rate': (round(full / len(have), 5) if have else None),
                'micro_recall': (round(hits / total, 5) if total else None),
                'macro_recall': (round(sum(recalls) / len(recalls), 5)
                                 if recalls else None)}
    with_ref = [r for r in records if r.get('reference_ids')]
    big = [r for r in with_ref if r.get('pool_size', 0) > TOPK]
    paired = {}
    for a, b in (('original_full', 'model_top24'), ('original_full', 'model_full'),
                 ('original_top24', 'model_top24')):
        gained = lost = 0
        for r in records:
            av = bool((r['arms'].get(a) or {}).get('verified'))
            bv = bool((r['arms'].get(b) or {}).get('verified'))
            gained += int(bv and not av)
            lost += int(av and not bv)
        paired[f'{b}_vs_{a}'] = {'gained': gained, 'lost': lost,
                                 'net': gained - lost}
    score_times = [r['scoring_seconds'] for r in records
                   if isinstance(r.get('scoring_seconds'), (int, float))]
    gen_times = [r['generation_seconds'] for r in records
                 if isinstance(r.get('generation_seconds'), (int, float))]
    return {
        'n': len(records),
        'pool_size_mean': (round(sum(r.get('pool_size', 0) for r in records)
                                 / len(records), 3) if records else None),
        'generation_seconds_total': round(sum(gen_times), 5) if gen_times else None,
        'scoring_seconds_total': round(sum(score_times), 5) if score_times else None,
        'scoring_seconds_mean': (round(sum(score_times) / len(score_times), 5)
                                 if score_times else None),
        'full_pool_cone_infeasible': {
            arm: sum(1 for r in records
                     if ((r['arms'].get(arm) or {}).get('cone_diag') or {}).get('reason')
                     in CONE_INFEASIBLE)
            for arm in ('original_full', 'model_full')},
        'arms': arms,
        'paired_verified': paired,
        'flags': dict(Counter(f for r in records for f in r.get('flags', []))),
        'coverage_original_topk': cov_block(with_ref, 'coverage_original_topk'),
        'coverage_model_topk': cov_block(with_ref, 'coverage_model_topk'),
        'coverage_original_topk_pool_gt_topk': cov_block(big, 'coverage_original_topk'),
        'coverage_model_topk_pool_gt_topk': cov_block(big, 'coverage_model_topk'),
        'with_reference_cert': len(with_ref),
        'without_reference_cert': len(records) - len(with_ref),
    }


def summarize(rows):
    """按池分别汇总（两池分母永不混合）并给出全量行数。"""
    out = {'n': len(rows)}
    for pool_name, _mode, _res in POOLS:
        out[pool_name] = _pool_summary(
            [row['pools'][pool_name] for row in rows if pool_name in row.get('pools', {})])
    return out


def save(path, value):
    with path.open('x') as out:
        json.dump(value, out, ensure_ascii=False, separators=(',', ':'))
        out.write('\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    parser.add_argument('--cases', type=Path, action='append', required=True,
                        help='可重复：多题集按给定顺序合并')
    parser.add_argument('--bank', type=Path, default=Path('results/phase15-bank.json'))
    parser.add_argument('--model', type=Path, default=Path('results/phase17-net.json'))
    parser.add_argument('--limit', type=int)
    args = parser.parse_args()
    if args.path.exists():
        parser.error(f'输出已存在，拒绝覆盖: {args.path}')
    cases = []
    for path in args.cases:
        for case in json.loads(path.read_text()):
            case = dict(case)
            case['_source'] = path.name
            cases.append(case)
    if args.limit is not None:
        cases = cases[:args.limit]
    bank = LemmaBank(json.loads(args.bank.read_text()))
    ranker = load_model(args.model)
    rows = []
    for i, case in enumerate(cases):
        query = {k: case[k] for k in ('goal', 'given', 'domain') if k in case}
        pools = {}
        for pool_name, mode, residual in POOLS:
            pools[pool_name] = diagnose_pool(query, bank, ranker, mode, residual)
        rows.append({'id': case.get('id'), 'source': case['_source'],
                     'query': query, 'pools': pools})
        print(f"[{i + 1}/{len(cases)}] {case.get('id')} " + ' '.join(
            f"{p}={pools[p]['pool_size']}/{pools[p]['reference_arm']}"
            for p in pools), flush=True)
    payload = {
        'inputs': {
            'cases': {str(p): sha256(p) for p in args.cases},
            'bank_sha256': sha256(args.bank),
            'model_sha256': sha256(args.model),
        },
        'config': {'pool_budget': POOL_BUDGET, 'combine_budget': COMBINE_BUDGET,
                   'topk': TOPK,
                   'pools': [p for p, _m, _r in POOLS], 'arms': list(ARMS),
                   'timeout_rule': '组合返回 None 且 now>=start+combine_budget 记 timeout；未到期返回 None 只记 unresolved（未决）',
                   'cone_diag_rule': 'missing_monomial/phase1_optimum_positive_artificial=现有列精确不可配平；pivot_limit/deadline/other=预算内未决'},
        'notes': '覆盖率分母只计对应池存在全池参考证书的题，两池不混合；unresolved/timeout 不计已核验，参考证书非必要条件。topk固定24。',
        'rows': rows,
        'summary': summarize(rows),
    }
    save(args.path, payload)
    print(json.dumps(payload['summary'], indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
