"""盲测前校准对照：平方基本池一致性 + 固定整组见证臂。

运行：python3 -B results/directions/construct-dev/run_calibration.py
输出同目录 summary-calibration.json，并断言所有 proved 都经
qcheck.verify(qrep=False) 对原题独立重放。无网络、无题库、
无历史证书读取；用例均为本原型自拟的跨结构小例子。
旧 summary.json / summary-before-rework.json 保留不改写。
"""
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[3]))

from descent import qcheck, qconstruct
from descent.qsearch import prove

CASES = [
    # (name, goal, given, domain)
    ("outside_pool_single", "∃y. y>=a+2*b & y<=a+2*b", '', 'real'),
    ("given_pool_witness", "∃y. 2*y>=a+b & y<=b & y>=a", "b>=a", 'real'),
    ("multi_stepwise_pool", "∃u∃v. u>=a & u<=a & v>=a & v<=a", '', 'real'),
    ("add_square_evidence",
     "∃y. a*b*y>=a*a*b-a*a*b*b & y>=a & y<=a", '', 'real'),
    ("many4_identity", "∃y. y>=a+b+c+d & y<=a+b+c+d", '', 'real'),
    ("many5_identity", "∃y. y>=a+b+c+d+e & y<=a+b+c+d+e", '', 'real'),
    ("near_limit_5cond_4param",
     "∃y. y>=a+b+c+d & y<=a+b+c+d & 2*y>=2*a+2*b+2*c+2*d "
     "& 2*y<=2*a+2*b+2*c+2*d & 3*y>=3*a+3*b+3*c+3*d", '', 'real'),
]

ARMS = {
    "off": {},
    "ablation": {"constructive": True, "constructive_joint": False},
    "local": {"constructive": True, "constructive_products": False},
    "on": {"constructive": True},
}


def main():
    # 直接池序证据（不经 prove 内部改名）：基本池两臂一致且居首
    pool_rows = []
    for params in (('a', 'b', 'c', 'd'), ('a', 'b', 'c', 'd', 'e')):
        basic = [lbl for lbl, _b, _a in
                 qconstruct._square_bases(params, set(), False)]
        with_adds = qconstruct._square_bases(params, set(), True)
        pool_rows.append({
            "params": ''.join(params),
            "basic_only": basic,
            "basic_in_products_arm":
                [lbl for lbl, _b, is_add in with_adds if not is_add],
            "selected_adds": [lbl for lbl, _b, is_add in with_adds if is_add],
            "basic_consistent":
                basic == [lbl for lbl, _b, is_add in with_adds if not is_add],
        })
        assert pool_rows[-1]["basic_consistent"], params

    rows = []
    by_case = {}
    for name, goal, given, domain in CASES:
        for arm, kw in ARMS.items():
            r = prove(goal, given=given, domain=domain, time_budget=5.0, **kw)
            verified = False
            if r['status'] == 'proved':
                verified = qcheck.verify(goal, r['certificate'], given=given,
                                         domain=domain, qrep=False) is True
                assert verified, (name, arm)
            c = r['stats']['constructive']
            assert c['cone_calls'] <= qconstruct.MAX_TOTAL_CONE_CALLS
            assert c['pivots'] <= qconstruct.MAX_TOTAL_PIVOTS
            if c['attempts']:
                assert c['columns'] <= qconstruct.MAX_COLUMNS, (name, arm)
                assert c['rows'] <= qconstruct.MAX_ROWS, (name, arm)
            row = {
                "case": name, "arm": arm, "status": r['status'],
                "verified_qrep_false": verified,
                "candidates": r['stats']['candidates'],
                "time_s": round(r['stats']['time'], 4),
                "attempts": c['attempts'], "cone_calls": c['cone_calls'],
                "pivots": c['pivots'], "columns": c['columns'],
                "rows": c['rows'], "basis": c['basis'],
                "reasons": c['reasons'], "in_pool": c['in_pool'],
                "mode": c['mode'], "sources": c['sources'],
                "proved_by_constructive": c['proved'],
                "final_verified": c['final_verified'],
                "used_witnesses": c['used_witnesses'],
                "square_basic_labels": c['square_basic_labels'],
                "square_basic_count": c['square_basic_count'],
                "square_add_labels": c['square_add_labels'],
                "square_add_considered": c['square_add_considered'],
                "square_add_skipped_capacity":
                    c['square_add_skipped_capacity'],
                "fixed_tuples_reached": c['fixed_tuples_reached'],
                "path_tries": c['path_tries'],
                "prefilter_rejects": c['prefilter_rejects'],
            }
            rows.append(row)
            by_case[(name, arm)] = row
            print(f"{name:24s} {arm:9s} {r['status']:8s} "
                  f"verified={verified} attempts={c['attempts']} "
                  f"cone={c['cone_calls']} cols={c['columns']} "
                  f"basic={c['square_basic_count']} "
                  f"skip={c['square_add_skipped_capacity']} "
                  f"reached={c['fixed_tuples_reached']} "
                  f"in_pool={c['in_pool']} reasons={c['reasons']}")

    # 同题平方池一致（同一问题 local/on/ablation 末次尝试；ablation
    # 无锥尝试时其字段为空，不参与此断言）
    same_pool = []
    for name, _g, _gv, _d in CASES:
        on = by_case[(name, "on")]
        loc = by_case[(name, "local")]
        abl = by_case[(name, "ablation")]
        entry = {
            "case": name,
            "basic_local_eq_on": loc["square_basic_labels"] == on["square_basic_labels"],
            "basic_ablation_eq_on": (abl["square_basic_labels"] == on["square_basic_labels"])
            if abl["attempts"] else None,
            "add_ablation_eq_on": (abl["square_add_labels"] == on["square_add_labels"])
            if abl["attempts"] else None,
            "skipped_local": loc["square_add_skipped_capacity"],
            "skipped_on": on["square_add_skipped_capacity"],
            "skipped_ablation": abl["square_add_skipped_capacity"],
        }
        if on["attempts"]:
            assert entry["basic_local_eq_on"], name
        if abl["attempts"]:
            assert entry["basic_ablation_eq_on"], name
            assert entry["add_ablation_eq_on"], name
        same_pool.append(entry)

    out = pathlib.Path(__file__).with_name("summary-calibration.json")
    payload = {"square_pools_direct": pool_rows, "same_pool_by_case": same_pool,
               "arms": rows}
    out.write_text(json.dumps(payload, ensure_ascii=False, indent=1) + "\n")
    print("wrote", out)


if __name__ == '__main__':
    main()
