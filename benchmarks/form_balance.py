"""通用余数界（qbalance）基准：对多种权重与实例独立重算并统计。

用法（仓库根目录）：
  python3 -B -m benchmarks.form_balance [--out results/four/balance.json]

内容（全部由程序枚举/重算，不硬编码结论性数值）：
  * 每组权重：discover 的证书 kind 与独立 verify 结果；
    sum<=4 应得 qbalance_bound 通用界证书，sum>4 至多得具体实例证书；
    并在有限枚举范围（k<=6、对称剩余向量 w=r、候选上限 20000）内
    搜索'前提满足但无缩小'的真反例（find_counterexample），
    找不到只记录范围，不作全称结论。
  * 冻结实例表：端到端重放 evaluate_instance/discover/verify，
    覆盖 A<4、A=4 的 k 奇严格与 k 偶某分量严格、A=4 全半临界等号、
    u=0、A>4 直接余数成功、A>4 带权反例与前提失败。
  * 全半有限同余：k=2m（m=1..4）、4 个分量各取 m*(奇数)、提升
    t∈{-1,0,1}^4 时逐一验算 Q(w) ≡ 0 (mod k^2) 且 k|n（A=4）。
  * 篡改：对一张实例证书做字段级篡改，统计被拒数量。

退出码：内部一致性（discover 证书必经 verify、期望状态吻合、篡改
必被拒）全部满足为 0，否则 2，问题列入报告 problems。
"""
from __future__ import annotations

import argparse
import copy
import json
import sys
import time
from itertools import product
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
if str(REPO) not in sys.path:
    sys.path.insert(0, str(REPO))

from descent.qbalance_check import verify  # noqa: E402
from descent.qbalance_search import (  # noqa: E402
    discover, evaluate_instance, find_counterexample)

WEIGHT_SETS = [
    [1], [4], [1, 1, 1], [2, 1, 1], [1, 1, 1, 1], [3, 1],
    [1, 1, 1, 1, 1], [2, 1, 1, 1], [5], [1, 2, 3], [1, 1, 1, 1, 1, 1], [3, 3],
]

# (label, weights, w, k, n或None, 期望 evaluate 状态)
INSTANCES = [
    ("a4_k_odd_strict", [1, 1, 1, 1], [6, 2, -6, 12], 5, None, "descent"),
    ("a4_k_even_some_lt_half", [1, 1, 1, 1], [7, 1, -4, 6], 6, None, "descent"),
    ("a_lt4_sum3", [1, 1, 1], [2, -2, 4], 4, None, "descent"),
    ("weighted_a4", [2, 1, 1], [4, 1, 3], 3, None, "descent"),
    ("a5_direct_residues", [1, 1, 1, 1, 1], [6, 2, -1, 2, 0], 5, None, "descent"),
    ("weighted_a6_direct", [1, 2, 3], [2, 2, 6], 5, None, "descent"),
    ("a4_all_half_equality", [1, 1, 1, 1], [2, 2, 2, 2], 4, None,
     "premise_k_dvd_n"),
    ("u_zero", [1, 1, 1, 1], [3, 6, 0, -3], 3, None,
     "u_zero_no_positive_kprime"),
    ("a5_counterexample", [1, 1, 1, 1, 1], [2, 2, 2, 2, 2], 4, None,
     "no_descent_q_u_gt_k2"),
    ("weighted_a5_counterexample", [2, 1, 1, 1], [2, 2, 2, 2], 4, None,
     "no_descent_q_u_gt_k2"),
    ("dim1_a5_counterexample", [5], [2], 4, None, "no_descent_q_u_gt_k2"),
    ("premise_qw_not_divisible", [1, 1, 1, 1], [1, 0, 0, 0], 5, None,
     "premise_Qw_not_divisible_by_k"),
    ("premise_n_mismatch", [1, 1, 1, 1], [6, 2, -6, 12], 5, 43,
     "premise_n_mismatch"),
]


def _q(weights, x):
    return sum(a * v * v for a, v in zip(weights, x))


def run():
    started = time.monotonic()
    problems = []

    weight_rows = []
    for weights in WEIGHT_SETS:
        cert = discover(weights)
        verified = verify(weights, cert) if cert is not None else None
        if cert is not None and verified is not True:
            problems.append(f"discover certificate failed verify: {weights}")
        if sum(weights) <= 4 and (cert is None or cert.get("kind") != "qbalance_bound"):
            problems.append(f"expected qbalance_bound for sum<=4: {weights}")
        if sum(weights) > 4 and cert is not None and \
                cert.get("kind") != "qbalance_instance":
            problems.append(f"sum>4 must not yield bound certificate: {weights}")
        counter = find_counterexample(weights, max_k=6, max_candidates=20000)
        weight_rows.append({
            "weights": weights,
            "sum_weights": sum(weights),
            "discover_kind": cert["kind"] if cert else None,
            "discover_verified": verified,
            "counterexample_in_range": counter,
            "counterexample_search": (counter or {}).get(
                "search", {"max_k": 6, "max_candidates": 20000,
                           "result": "none_found_within_budget"}),
        })

    instance_rows = []
    for label, weights, w, k, n, expected in INSTANCES:
        diag = evaluate_instance(weights, w, k, n)
        cert = discover(weights, w=w, k=k, n=n)
        verified = verify(weights, cert) if cert is not None else None
        if diag["status"] != expected:
            problems.append(f"{label}: status {diag['status']} != {expected}")
        if (diag["status"] == "descent") != (cert is not None):
            problems.append(f"{label}: discover/diag descent mismatch")
        if cert is not None and verified is not True:
            problems.append(f"{label}: certificate failed verify")
        row = {
            "label": label, "weights": weights, "w": w, "k": k, "n_given": n,
            "status": diag["status"], "expected_status": expected,
            "u": diag["u"], "q_w": diag["q_w"], "q_u": diag["q_u"],
            "n": diag["n"], "k_prime_candidate": diag["k_prime_candidate"],
            "all_half": diag["all_half"],
            "q_w_mod_k_sq": (diag["q_w"] % (k * k)) if diag["q_w"] is not None else None,
            "certificate_kind": cert["kind"] if cert else None,
            "certificate_verified": verified,
            "reason": diag["reason"],
        }
        instance_rows.append(row)

    half_rows = []
    for k in (2, 4, 6, 8):
        m = k // 2
        checked = congruent = k_dvd_n = 0
        for t in product((-1, 0, 1), repeat=4):
            w = [m * (2 * ti + 1) for ti in t]
            q_w = _q([1, 1, 1, 1], w)
            checked += 1
            if q_w % (k * k) == 0:
                congruent += 1
            if q_w % k == 0 and (q_w // k) % k == 0:
                k_dvd_n += 1
        half_rows.append({"k": k, "m": m, "checked": checked,
                          "q_w_0_mod_k_sq": congruent, "k_dvd_n": k_dvd_n})
        if congruent != checked or k_dvd_n != checked:
            problems.append(f"all-half congruence enumeration mismatch k={k}")

    base = discover([1, 1, 1, 1], w=[6, 2, -6, 12], k=5)
    tamper_names = ["k_prime+1", "n+1", "k+1", "w[0]+1", "u[0]+k",
                    "bound.four_q_u+1", "bound.mode", "bound.all_half_to_0",
                    "bound.four_q_u_float", "extra_field", "missing_k_prime"]
    tampered = []
    for name in tamper_names:
        bad = copy.deepcopy(base)
        if name == "k_prime+1":
            bad["k_prime"] += 1
        elif name == "n+1":
            bad["n"] += 1
        elif name == "k+1":
            bad["k"] += 1
        elif name == "w[0]+1":
            bad["w"][0] += 1
        elif name == "u[0]+k":
            bad["u"][0] += bad["k"]
        elif name == "bound.four_q_u+1":
            bad["bound"]["four_q_u"] += 1
        elif name == "bound.mode":
            bad["bound"]["equality_excluded_by"] = "sum_weights_lt_4"
        elif name == "bound.all_half_to_0":
            bad["bound"]["all_half"] = 0  # 0==False，靠严格类型比较拒绝
        elif name == "bound.four_q_u_float":
            bad["bound"]["four_q_u"] = float(bad["bound"]["four_q_u"])
        elif name == "extra_field":
            bad["extra"] = 1
        elif name == "missing_k_prime":
            del bad["k_prime"]
        rejected = verify([1, 1, 1, 1], bad) is False
        tampered.append({"mutation": name, "rejected": rejected})
        if not rejected:
            problems.append(f"tamper not rejected: {name}")

    status_counts = {}
    for row in instance_rows:
        status_counts[row["status"]] = status_counts.get(row["status"], 0) + 1
    report = {
        "module": "descent.qbalance_search / descent.qbalance_check",
        "lemma": "Q(w)=k*n, k>1, k∤n -> exists u==w (mod k) with "
                 "Q(u)=k*k', 0<k'<k, via symmetric least residues; "
                 "generic bound sufficient iff sum(weights)<=4 "
                 "(A=4 all-half equality excluded by k^2|Q(w) -> k|n)",
        "elapsed_s": round(time.monotonic() - started, 3),
        "weight_sets": weight_rows,
        "instances": instance_rows,
        "instance_status_counts": status_counts,
        "all_half_enumeration": half_rows,
        "tamper": tampered,
        "tamper_rejected": sum(1 for t in tampered if t["rejected"]),
        "problems": problems,
        "ok": not problems,
    }
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description="qbalance 通用余数界基准")
    parser.add_argument("--out", default="results/four/balance.json",
                        help="报告 JSON 路径（相对仓库根目录或绝对路径）")
    args = parser.parse_args(argv)
    report = run()
    out = Path(args.out)
    if not out.is_absolute():
        out = REPO / out
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n",
                   encoding="utf-8")
    print(f"ok={report['ok']} elapsed_s={report['elapsed_s']} "
          f"status_counts={report['instance_status_counts']} "
          f"tamper_rejected={report['tamper_rejected']}/{len(report['tamper'])} "
          f"problems={len(report['problems'])} -> {out}")
    return 0 if report["ok"] else 2


if __name__ == "__main__":
    sys.exit(main())
