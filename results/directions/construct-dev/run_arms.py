"""constructive 四臂对照（off / ablation / local / on），自拟跨结构用例。

运行：python3 -B results/directions/construct-dev/run_arms.py
输出同目录 summary.json，并断言所有 proved 都经 qcheck.verify(qrep=False)
对原题独立重放。无网络、无题库、无历史证书读取。
历史对照保留在 summary-before-rework.json（整改前口径：products_used、
旧严格强制、多量 in_pool 猜测），与本表不可直接混读，见报告。
"""
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[3]))

from descent import qcheck
from descent.qsearch import prove

CASES = [
    ("outside_pool_single", "∃y. y>=a+2*b & y<=a+2*b", '', 'real'),
    ("outside_pool_multi",
     "∃u∃v. u+v>=a+3*b & u+v<=a+3*b & u>=a+2*b & u<=a+2*b & v>=b & v<=b",
     '', 'real'),
    ("add_square_evidence",
     "∃y. a*b*y>=a*a*b-a*a*b*b & y>=a & y<=a", '', 'real'),
    ("given_pool_witness", "∃y. 2*y>=a+b & y<=b & y>=a", "b>=a", 'real'),
    ("cross_nonidentity_given",
     "∃y. 2*y>=a+5*b & y<=3*b & y>=a+2*b", "b>=a", 'real'),
    ("strict_multi_homogeneous",
     "∃y. y>a & y<a+1 & 2*y>2*a+1 & 2*y<2*a+2", '', 'real'),
    ("negative_fractional_integer", "∃y. 2*y>=a+b & 2*y<=a+b", '', 'integer'),
]

ARMS = {
    "off": {},
    "ablation": {"constructive": True, "constructive_joint": False,
                 "constructive_products": True},
    "local": {"constructive": True, "constructive_joint": True,
              "constructive_products": False},
    "on": {"constructive": True, "constructive_joint": True,
           "constructive_products": True},
}


def main():
    rows = []
    for name, goal, given, domain in CASES:
        for arm, kw in ARMS.items():
            r = prove(goal, given=given, domain=domain, time_budget=4.0, **kw)
            verified = False
            if r['status'] == 'proved':
                verified = qcheck.verify(goal, r['certificate'], given=given,
                                          domain=domain, qrep=False) is True
                assert verified, (name, arm)
            c = r['stats']['constructive']
            row = {
                "case": name, "arm": arm, "status": r['status'],
                "verified_qrep_false": verified,
                "candidates": r['stats']['candidates'],
                "time_s": round(r['stats']['time'], 4),
                "constructive_attempts": c['attempts'],
                "cone_calls": c['cone_calls'], "pivots": c['pivots'],
                "columns": c['columns'], "rows": c['rows'],
                "reasons": c['reasons'], "in_pool": c['in_pool'],
                "sources": c['sources'],
                "proved_by_constructive": c['proved'],
                "intersected_successes": c['intersected_successes'],
                "discarded_successes": c['discarded_successes'],
                "final_verified": c['final_verified'],
                "evidence_kind": c['evidence_kind'],
                "add_square_columns_used": c['add_square_columns_used'],
                "path_tries": c['path_tries'],
                "prefilter_rejects": c['prefilter_rejects'],
            }
            rows.append(row)
            print(f"{name:28s} {arm:9s} {r['status']:8s} "
                  f"verified={verified} attempts={c['attempts']} "
                  f"cone={c['cone_calls']} pivots={c['pivots']} "
                  f"in_pool={c['in_pool']} reasons={c['reasons']}")
    out = pathlib.Path(__file__).with_name("summary.json")
    out.write_text(json.dumps(rows, ensure_ascii=False, indent=1) + "\n")
    print("wrote", out)


if __name__ == '__main__':
    main()
