"""消失约束自拟对照实验：默认 / 静态对照 / 仅删列 / 仅缩维 / 全开 / prove_unified。

全部用例为本脚本自拟的多来源小例（真/假/未知、改名、顺序、缩放、
前提、无样本、严格性边界）；不读取任何题库、案例或历史证明。
每个 proved 证书都当场用 qcheck.verify(qrep=False) 重放。
"""
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))

from descent import qcheck
from descent.qsearch import prove
from descent.unified import prove_unified

CASES = [
    # (名, goal, given, domain, 预期类别)
    ("one_var", "x^2 + 4 >= 4*x", "", "real", "true"),
    ("three_var", "x^2 + y^2 + z^2 >= x*y + y*z + z*x", "", "real", "true"),
    ("quartic", "x^4 + y^4 >= 2*x^2*y^2", "", "real", "true"),
    ("premise", "x^2 + 4 >= 4*x", "x >= 0", "real", "true"),
    ("natural", "x^2 + y^2 >= 2*x*y", "", "natural", "true"),
    ("scaled_renamed", "2*a^2 + 2*b^2 >= 4*a*b", "", "real", "true"),
    ("permuted", "y^2 + x^2 >= 2*y*x", "", "real", "true"),
    ("no_zero_sample", "x^2 + y^2 + 1 >= 2*x*y", "", "real", "true"),
    ("false_sq", "x^2 + y^2 <= 2*x*y", "", "real", "false"),
    ("false_one_var", "x^2 + 4 <= 4*x", "", "real", "false"),
    ("boundary_unknown", "x^4 + y^4 + 1 >= x^3*y + x*y^3", "", "real",
     "unknown_or_true"),
]

VN_KEYS = ("attempted", "reason", "attempts", "sample_evals",
           "feasible_points", "zero_points", "negative_points",
           "base_dim", "eval_rank", "reduced_dim", "gram_params_full",
           "gram_params_reduced", "truncation_reason", "eliminated",
           "evidence_nonzero", "basis_enabled", "prune_enabled",
           "sample_skipped", "offset_merged_into_gram", "time")


BUDGET = 5.0  # 全部模式（含统一入口）同一真实时间预算


def run_one(mode, goal, given, domain):
    start = time.monotonic()
    if mode == "unified":
        result = prove_unified(goal, given, domain, time_budget=BUDGET)
    elif mode == "off":
        result = prove(goal, given, domain, time_budget=BUDGET)
    elif mode == "ctl":  # 两项皆关：同工具静态对照，不采样
        result = prove(goal, given, domain, time_budget=BUDGET,
                       vanish=True, vanish_constraints=False,
                       vanish_prune=False)
    elif mode == "local":  # 仅删非负列
        result = prove(goal, given, domain, time_budget=BUDGET,
                       vanish=True, vanish_constraints=False,
                       vanish_prune=True)
    elif mode == "basis":  # 仅平方底子空间缩维
        result = prove(goal, given, domain, time_budget=BUDGET,
                       vanish=True, vanish_constraints=True,
                       vanish_prune=False)
    else:  # on：两者皆开
        result = prove(goal, given, domain, time_budget=BUDGET, vanish=True)
    elapsed = time.monotonic() - start
    verified = None
    if result["status"] == "proved":
        cert = result["certificate"]
        if isinstance(cert.get("proof"), dict) and "tree" in cert["proof"]:
            verified = qcheck.verify(goal, cert, given, domain,
                                     qrep=False) is True
        else:  # prove_unified 主干的 proofcheck 格式证书
            from descent.proofcheck import verify as pc_verify
            pc_verify(goal, cert, given, domain)
            verified = True
    vn = result["stats"].get("vanish", {}) if isinstance(
        result.get("stats"), dict) else {}
    return {"status": result["status"],
            "proof_source": result["stats"].get("proof_source"),
            "elapsed_s": round(elapsed, 3), "verified": verified,
            "vanish": {k: vn.get(k) for k in VN_KEYS}}


def main():
    rows = []
    for name, goal, given, domain, kind in CASES:
        row = {"case": name, "goal": goal, "given": given,
               "domain": domain, "kind": kind, "runs": {}}
        for mode in ("off", "ctl", "local", "basis", "van", "unified"):
            try:
                row["runs"][mode] = run_one(mode, goal, given, domain)
            except Exception as err:  # 实验脚本记录异常类型，不冒充结论
                row["runs"][mode] = {"status": "error",
                                     "error": type(err).__name__}
        rows.append(row)
        print(name, {m: r["status"] for m, r in row["runs"].items()},
              "van_verified=", row["runs"]["van"].get("verified"))
    out = {"cases": rows, "budget_s": BUDGET}
    name = sys.argv[1] if len(sys.argv) > 1 else "results-v2.json"
    if name in ("results.json", "results-v1.json"):
        raise SystemExit("拒绝覆盖历史输出: " + name)
    path = Path(__file__).with_name(name)
    path.write_text(json.dumps(out, ensure_ascii=False, indent=1, default=str))
    print("wrote", path)


if __name__ == "__main__":
    main()
