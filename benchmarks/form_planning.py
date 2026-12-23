"""符号化表示规划基准：多路径/嵌入路线、整题与子结论分离、消融反测。

用法（仓库根目录）：
  PYTHONHASHSEED=0 python3 -B -m benchmarks.form_planning \
      --out results/four/plan-benchmark.json

每例经 descent.qrep_search.discover 多路径规划，再由独立的
descent.qrep_check.verify 逐张复验。summary 严格分开：
``full_*`` 只计整题（all_rep_nat）案例，``sub_*`` 只计子结论请求，
不得把子请求闭合报成整题闭合。消融例删除单个原子节点、替换
通用界为具体实例、篡改原式/映射、降格子结论走 verify_goal，
逐一确认核验器拒绝。

失败是模板族内缺通用事实的信息性负结果，不作不存在结论，
不向主入口签发 PROVED。闭合图原件写 plan-1111-full.json（直接
路线）与 plan-11111-embed.json（嵌入路线）供独立重放。
"""
from __future__ import annotations

import argparse
import copy
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from descent import qbalance_check as bal_check
from descent.qformula import compile_context, parse_formula
from descent.qrep_check import verify, verify_goal
from descent.qrep_search import discover

_LETTERS = 'abcdefgh'


def _goal(ws):
    terms = '+'.join(f'{a}^2' if w == 1 else f'{w}*{a}^2'
                     for a, w in zip(_LETTERS, ws))
    return f"forall n exists {' '.join(_LETTERS[:len(ws)])}. {terms}=n"


def _run_case(label, ws, request='all_rep_nat', goal=None, **kw):
    stats = {}
    t0 = time.monotonic()
    cert = discover(ws, goal=goal, request=request, stats=stats, **kw)
    elapsed = round(time.monotonic() - t0, 4)
    verified = verify(ws, cert) if cert is not None else False
    is_full = request == 'all_rep_nat'
    return {
        'label': label,
        'kind': 'full' if is_full else 'sub',
        'weights': list(ws),
        'request': request,
        'closed': cert is not None and verified,
        'verified': verified,
        'elapsed_s': elapsed,
        'nodes': len(cert['nodes']) if cert else 0,
        'rules': [nd['rule'] for nd in cert['nodes']] if cert else [],
        'embed_mappings': [nd['mapping'] for nd in cert['nodes']
                           if nd['rule'].startswith('embed')] if cert else [],
        'reason': stats.get('reason') if cert is None else None,
        'capabilities': (sorted(kw['capabilities'])
                         if kw.get('capabilities') is not None else None),
    }, cert


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default='results/four/plan-benchmark.json')
    args = ap.parse_args(argv)
    cases, certs = [], {}

    def add(label, ws, **kw):
        row, cert = _run_case(label, ws, **kw)
        cases.append(row)
        certs[label] = cert
        return cert

    cheap = {'compose_max_nodes': 20000}
    # 整题案例
    add('full-1111', [1, 1, 1, 1], goal=_goal([1, 1, 1, 1]))
    add('full-11111-embed', [1] * 5, goal=_goal([1] * 5), **cheap)
    add('full-11111-noembed', [1] * 5, goal=_goal([1] * 5),
        capabilities={'compose', 'collision', 'balance', 'direct',
                      'trivial', 'zero', 'range_lemma'}, **cheap)
    add('full-21111-embed', [2, 1, 1, 1, 1], goal=_goal([2, 1, 1, 1, 1]),
        **cheap)
    add('full-11', [1, 1], goal=_goal([1, 1]), **cheap)
    add('full-111', [1, 1, 1], goal=_goal([1, 1, 1]), **cheap)
    add('full-12', [1, 2], goal=_goal([1, 2]), **cheap)
    add('full-2222', [2, 2, 2, 2], goal=_goal([2, 2, 2, 2]), **cheap)
    # 子结论案例（分别验证/复用，不作整题）
    for req in ('compose', 'collision_all', 'balance_bound', 'mul_closed',
                'div_quotient', 'strict_descent', 'prime_rep_int',
                'rep_const_1'):
        add(f'sub-{req}-1111', [1, 1, 1, 1], request=req)
    add('sub-prime-11111-embedprime', [1] * 5, request='prime_rep_int',
        **cheap)
    add('sub-rep_const_2-22-direct', [2, 2], request='rep_const_2',
        capabilities={'direct'})
    add('sub-balance-1112', [1, 1, 1, 2], request='balance_bound')
    add('sub-compose-111', [1, 1, 1], request='compose', **cheap)
    add('sub-collision-11', [1, 1], request='collision_all')
    add('sub-prime-1111-norange', [1, 1, 1, 1], request='prime_rep_int',
        capabilities={'compose', 'collision', 'balance', 'embed', 'direct',
                      'trivial', 'zero'})

    ablations = []
    base = certs.get('full-1111')
    if base is not None:
        for rule in ('compose_fact', 'mul_closed', 'div_quotient',
                     'balance_fact', 'k_not_dvd_prime', 'strict_descent',
                     'collision_fact', 'prime_rep', 'all_rep_int',
                     'sign_return'):
            bad = copy.deepcopy(base)
            bad['nodes'] = [nd for nd in bad['nodes'] if nd['rule'] != rule]
            ablations.append({'label': f'remove-{rule}',
                              'rejected': not verify([1, 1, 1, 1], bad)})
        inst = bal_check.instance_certificate([1, 1, 1, 1], [3, 3, 2, 2], 2, n=13)
        bad = copy.deepcopy(base)
        nd = next(x for x in bad['nodes'] if x['rule'] == 'balance_fact')
        nd['cert'] = inst
        ablations.append({'label': 'balance-instance-as-bound',
                          'rejected': not verify([1, 1, 1, 1], bad)})
        bad = copy.deepcopy(base)
        ast = bad['statement']['goal_ast']
        while ast['kind'] in ('forall', 'exists'):
            ast = ast['body']
        ast['poly']['aa'] = '2'
        ablations.append({'label': 'statement-coefficient-tamper',
                          'rejected': not verify([1, 1, 1, 1], bad)})
        ablations.append({'label': 'cross-weights',
                          'rejected': not verify([1, 1], base)})
        enc, _, _ = compile_context(_goal([1, 1, 1, 1]), '')
        f_ext = parse_formula(enc)
        ablations.append({'label': 'verify_goal-wrong-external',
                          'rejected': not verify_goal(
                              parse_formula(compile_context(
                                  _goal([1, 1, 1]), '')[0]),
                              [], 'natural', base)})
        sub = certs.get('sub-prime_rep_int-1111')
        if sub is not None:
            ablations.append({'label': 'verify_goal-subcert-downgrade',
                              'rejected': not verify_goal(
                                  f_ext, [], 'natural', sub)})

    full = [c for c in cases if c['kind'] == 'full']
    sub = [c for c in cases if c['kind'] == 'sub']
    out = {
        'schema': 'form_planning/2',
        'cases': cases,
        'ablations': ablations,
        'summary': {
            'full_closed': sum(1 for c in full if c['closed']),
            'full_failed': sum(1 for c in full if not c['closed']),
            'sub_closed': sum(1 for c in sub if c['closed']),
            'sub_failed': sum(1 for c in sub if not c['closed']),
            'ablations_rejected': sum(1 for a in ablations if a['rejected']),
            'ablations_total': len(ablations),
        },
        'note': ('full_* 只计整题 all_rep_nat；sub_* 只计子结论请求，'
                 '两者分开报告。闭合仅指符号化图经独立核验重放；'
                 '失败是模板族内缺叶，不作不存在结论，不签发 PROVED。'),
    }
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, ensure_ascii=False, indent=1) + '\n',
                        encoding='utf-8')
    for label, key in (('full-1111', 'plan-1111-full.json'),
                       ('full-11111-embed', 'plan-11111-embed.json')):
        if certs.get(label) is not None:
            (out_path.parent / key).write_text(
                json.dumps(certs[label], ensure_ascii=False, indent=1) + '\n',
                encoding='utf-8')
    s = out['summary']
    print(f"full_closed={s['full_closed']} full_failed={s['full_failed']} "
          f"sub_closed={s['sub_closed']} sub_failed={s['sub_failed']} "
          f"ablations_rejected={s['ablations_rejected']}/{s['ablations_total']} "
          f"-> {out_path}")
    for c in cases:
        print(f"  [{c['kind']}] {c['label']}: closed={c['closed']} "
              f"embed={c['embed_mappings']} reason={c['reason']}")
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
