"""方向抽象开发证据 runner（不依赖任何临时文件）。

用法（仓库根目录）:
    python3 -B results/directions/abstract-dev/run_abstract_dev.py

对每个自拟展开式以同一 5s、同一默认计数预算比较 off / naive / guided，
另含 R=0 内部控制与人工手搭表达力检查（严格分列，不计自主发现）。
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))

from descent import qabstract, qcheck, qsearch  # noqa: E402
from descent.qformula import ForAll, compile_context, parse_formula  # noqa: E402
from descent.qnonneg_search import discover as qnonneg_discover  # noqa: E402
from fractions import Fraction  # noqa: E402

CASES = [
    ('C01_nat', 'forall a,b: a^4 + 2*a^2*b - 2*a*b + 2*b^2 - b>=0', 'natural'),
    ('C02_int', 'forall a,b: a^2*b^2 - 2*a*b^2 + a^2 - 5*a*b + 2*b^2 + 3*b + 2>=0', 'integer'),
    ('C03_nat_deg6', 'forall a,b,c: a^6 + 3*a^4*b^2 + 3*a^2*b^4 + b^6 + 3*a^4*c + 6*a^2*b^2*c + 3*b^4*c - 2*a^4 - 4*a^2*b^2 + 3*a^2*c^2 - 2*b^4 + 3*b^2*c^2 - 4*a^2*c - 4*b^2*c + c^3 + a^2 + 3*b^2 - 4*b*c + c>=0', 'natural'),
    ('C03_as_int', 'forall a,b,c: a^6 + 3*a^4*b^2 + 3*a^2*b^4 + b^6 + 3*a^4*c + 6*a^2*b^2*c + 3*b^4*c - 2*a^4 - 4*a^2*b^2 + 3*a^2*c^2 - 2*b^4 + 3*b^2*c^2 - 4*a^2*c - 4*b^2*c + c^3 + a^2 + 3*b^2 - 4*b*c + c>=0', 'integer'),
    ('C04_int', 'forall a,b: b^4 - 2*a*b^2 + a^2 - 3*b^2 + 3*a + 2>=0', 'integer'),
    ('C04_as_real', 'forall a,b: b^4 - 2*a*b^2 + a^2 - 3*b^2 + 3*a + 2>=0', 'real'),
    ('C05_sos_control', 'forall a,b,c: 2*a^2 - 2*a*b + 2*b^2 - 2*b*c + c^2 + 2*b>=0', 'natural'),
    ('C06_univariate', 'forall a: a^2 - 3*a + 2>=0', 'integer'),
    ('C07_monomials', 'forall a,b: a^3*b^2 + a*b^4 + b^2>=0', 'natural'),
    ('C08_false', 'forall a,b: a^2 - 2*a*b + b^2 - 1>=0', 'integer'),
    ('C10_positive', 'forall a,b: a^4 + 2*a^2*b - 2*a*b + 2*b^2 - b>=0', 'positive'),
    ('X01_coeff2U', 'forall a,b: 4*a^2 + 4*a*b + b^2 - 2*a - b>=0', 'natural'),
    ('X02_fourtermU', 'forall a,b: a^4 + 2*a^2*b^2 + b^4 + 2*a^3 + 2*a^2*b + 2*a*b^2 + 2*b^3 - 2*a^2 + 2*a*b - 2*b^2 - 3*a - 3*b + 2>=0', 'integer'),
    ('X03_Fdeg4', 'forall a,b: a^8 + 4*a^6*b - 2*a^6 + 6*a^4*b^2 - 6*a^4*b + 4*a^2*b^3 + a^4 - 6*a^2*b^2 + b^4 + 2*a^2*b - 2*b^3 + a^2 - 2*a*b + 2*b^2>=0', 'natural'),
    ('G4_fourvar', 'forall a,b,c,d: a^4 + 2*a^2*b + 2*a^2*c - 2*a*d + b^2 + 2*b*c + c^2 + d^2 - b - c>=0', 'natural'),
]


def _pool_info(goal, dom, used_U, used_F):
    """物化同一并集（仅开发 runner）：报告规模与被用单位在两序中的排名。"""
    if not used_U or not used_F:
        return None
    params, body = _parse(goal)
    P = body.p
    keys = {}
    for guidance, label in ((True, 'guided'), (False, 'naive')):
        keys[label] = [qabstract.unit_key(u['U'], u['d'])
                       for u in qabstract.iter_units(P, tuple(params), dom, guidance)]
    assert set(keys['guided']) == set(keys['naive'])
    tkey = qabstract.unit_key({k: Fraction(v) for k, v in used_U.items()}, len(used_F) - 1)
    return {'union_size': len(keys['guided']),
            'rank_guided_order': keys['guided'].index(tkey) + 1 if tkey in keys['guided'] else None,
            'rank_naive_order': keys['naive'].index(tkey) + 1 if tkey in keys['naive'] else None}


def _row(cid, dom, label, **kw):
    goal = kw.pop('goal')
    t0 = time.monotonic()
    r = qsearch.prove(goal, domain=dom, time_budget=5.0, **kw)
    ab = r['stats'].get('abstractions', {})
    rec = {'id': cid, 'domain': dom, 'mode': label, 'status': r['status'],
           'time_s': round(time.monotonic() - t0, 3),
           'solves': ab.get('solves'), 'lemma_solves': ab.get('lemma_solves'),
           'candidates': ab.get('candidates'), 'effective': ab.get('effective'),
           'used': ab.get('used'), 'used_U': ab.get('used_U'),
           'used_F': ab.get('used_F'), 'used_kind': ab.get('used_kind'),
           'pool_guided_yielded': ab.get('pool_guided_yielded'),
           'pool_naive_yielded': ab.get('pool_naive_yielded'),
           'used_rank': (ab.get('used_source') or {}).get('rank'),
           'truncated': ab.get('truncated'), 'ab_reason': ab.get('reason')}
    if label == 'guided_order' and ab.get('used'):
        rec['pool'] = _pool_info(goal, dom, ab.get('used_U'), ab.get('used_F'))
    print(rec, flush=True)
    return rec


def _parse(goal):
    enc, _, _ = compile_context(goal, '')
    f = parse_formula(enc)
    params = []
    while isinstance(f, ForAll):
        params.append(f.var); f = f.body
    return params, f


def main():
    out = {'cases': [], 'r0_control': {}, 'manual': {}, 'controls': {}}
    for cid, goal, dom in CASES:
        for label, kw in (('off', {}),
                          ('naive_order', {'abstractions': True, 'abstraction_guidance': False}),
                          ('guided_order', {'abstractions': True, 'abstraction_guidance': True})):
            out['cases'].append(_row(cid, dom, label, goal=goal, **kw))
    # 归因/预算控制（整题级）
    dual = ('forall a,b: (a^4 + 2*a^2*b - 2*a*b + 2*b^2 - b>=0) and '
            '(b^4 - 2*a*b^2 + a^2 - 3*b^2 + 3*a + 2>=0)')
    r = qsearch.prove(dual, domain='integer', time_budget=5.0, abstractions=True)
    ab = r['stats']['abstractions']
    out['controls']['dual_subgoals'] = {'status': r['status'], 'used': ab['used'],
                                        'used_list_U_F': [(u['U'], u['F_coeffs']) for u in ab['used_list']],
                                        'solves': ab['solves']}
    neg = 'forall a,b: (a^4 + 2*a^2*b - 2*a*b + 2*b^2 - b>=0) and (-1>=0)'
    r = qsearch.prove(neg, domain='natural', time_budget=5.0, abstractions=True)
    ab = r['stats']['abstractions']
    out['controls']['failed_branch'] = {'status': r['status'], 'used': ab['used'],
                                        'used_list': ab['used_list'], 'effective': ab['effective'],
                                        'solves': ab['solves']}
    c01 = CASES[0][1]
    r = qsearch.prove(c01, domain='natural', time_budget=5.0, abstractions=True, node_budget=4)
    out['controls']['tiny_node_budget'] = {'status': r['status'],
                                           'solves': r['stats']['abstractions']['solves'],
                                           'reason': r['stats']['abstractions']['reason']}
    t0 = time.monotonic()
    r = qsearch.prove(c01, domain='natural', time_budget=0.01, abstractions=True)
    out['controls']['deadline_0p01'] = {'status': r['status'], 'wall_s': round(time.monotonic() - t0, 3),
                                       'solves': r['stats']['abstractions']['solves']}

    # R=0 限定内部控制（隔离残差组合贡献）
    for cid, goal, dom in (CASES[0], CASES[4]):
        params, body = _parse(goal)
        for rmax in (0, 2):
            st = {}
            cand = qabstract.discover((), tuple(params), body, dom,
                                      time.monotonic() + 10, residual_max=rmax, stats=st)
            out['r0_control'][f'{cid}_rmax{rmax}'] = {
                'found': cand is not None,
                'kind': cand['kind'] if cand else None,
                'solves': st.get('solves'), 'reason': st.get('reason')}

    # 人工表达力检查（手给 U/F 或手给 SOS atom 证据；不调用 discover）
    # (a) X01 手给 U=2a+b, F=t^2-t
    goal, dom = CASES[11][1], 'natural'
    params, body = _parse(goal)
    cert_poly = qnonneg_discover([0, -1, 1], dom, deadline=time.monotonic() + 5, stats={})
    node = qabstract.build_certificate(
        (), tuple(params), body, {'a': Fraction(2), 'b': Fraction(1)}, [0, -1, 1], [],
        {'rule': cert_poly['kind'], 'cert': cert_poly}, 't', dom)
    for v in reversed(params):
        node = {'rule': 'forall_intro', 'eigen': v, 'proof': node}
    cert = {'goal': goal, 'given': '', 'domain': dom,
            'proof': {'kind': 'proved', 'tree': node}}
    out['manual']['X01_hand_U_2a_b'] = {
        'verified': bool(qcheck.verify(goal, cert, '', dom, qrep=False)),
        'note': 'hand-supplied U/F; autonomous guided_order rank1, naive_order rank215'}
    # (b) C05 手给普通 SOS atom 证据（三平方+域项）
    goal, dom = CASES[6][1], 'natural'
    params, _body = _parse(goal)
    from descent.qformula import poly_to_json
    atom_node = {'rule': 'atom', 'evidence': {
        'method': 'combination',
        'terms': [{'domain': 'b', 'coeff': '2'}],
        'squares': [{'poly': poly_to_json({'a': Fraction(1), 'b': Fraction(-1)}), 'coeff': '1'},
                    {'poly': poly_to_json({'b': Fraction(1), 'c': Fraction(-1)}), 'coeff': '1'},
                    {'poly': poly_to_json({'a': Fraction(1)}), 'coeff': '1'}],
        'offset': '0'}}
    node = atom_node
    for v in reversed(params):
        node = {'rule': 'forall_intro', 'eigen': v, 'proof': node}
    cert = {'goal': goal, 'given': '', 'domain': dom,
            'proof': {'kind': 'proved', 'tree': node}}
    out['manual']['C05_hand_sos_atom'] = {
        'verified': bool(qcheck.verify(goal, cert, '', dom, qrep=False)),
        'note': 'hand-supplied ordinary SOS; baseline combination and abstraction search both fail to find it autonomously'}

    path = Path(__file__).with_name('dev_results.json')
    path.write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding='utf-8')
    print('wrote', path)


if __name__ == '__main__':
    main()
