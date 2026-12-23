"""双线性平方和组合的形式搜索基准（轻量可重放）。

从原题（MAIN_PROBLEMS 第 10 题：a^2+b^2+c^2+d^2 = n）程序化提取
二次型权重 [1,1,1,1]，再对原题形式及若干不同二/三/四元正定
加权型（加权、换序对照、未找到例）与一元/五/六元对照调用
descent.qcompose_search.discover；每个找到的证书都用独立的
descent.qcompose_check.verify 重算，并记录单项篡改（B 项 +1、
lambda[0] +1、权重反序）是否被拒绝。

结果状态口径：
- found：discover 返回且 verify 为真；
- exhausted：在搜索模块文档的完备方程组（(A)(B)(C) 与全部
  lambda 分支，默认无 coeff_bound 时含整数系数的必要界）下穷尽；
- budget_exceeded：预算耗尽，不作不存在断言；
- lambda_necessary_impossible：由 sum_i w_i*lambda_i^2=1 严格排除。

用法（仓库根目录）：
  python3 -B -m benchmarks.form_composition [--out <json路径>]
默认输出 results/four/composition.json。
"""
from __future__ import annotations

import argparse
import copy
import json
import re
import sys
import time
from pathlib import Path

from benchmarks.witness_benchmark import MAIN_PROBLEMS
from descent.qcompose_check import verify
from descent.qcompose_search import discover

_REPO = Path(__file__).resolve().parent.parent

_TERM_RE = re.compile(r"^(?:(\d+)\*)?([A-Za-z])\^2$")


def extract_main10_weights():
    """从第10题原式程序化提取 (goal, vars, weights)，提取失败抛 ValueError。"""
    case = next(c for c in MAIN_PROBLEMS if c.get("id") == 10)
    goal = case["goal"]
    body = goal.rsplit(":", 1)[-1].strip()
    lhs, sep, rhs = body.partition("=")
    if not sep or not re.fullmatch(r"[A-Za-z]", rhs.strip()):
        raise ValueError("第10题原式右端不是单个参数变量: %r" % goal)
    variables, weights = [], []
    for term in lhs.split("+"):
        m = _TERM_RE.match(term.strip())
        if not m:
            raise ValueError("第10题原式左端不是平方项之和: %r" % term)
        coeff = int(m.group(1)) if m.group(1) else 1
        var = m.group(2)
        if var in variables:
            raise ValueError("第10题原式变量重复: %r" % goal)
        variables.append(var)
        weights.append(coeff)
    if rhs.strip() in variables or not variables:
        raise ValueError("第10题原式提取结果不合法: %r" % goal)
    return goal, case.get("domain"), variables, weights


def _tamper_record(weights, cert):
    record = {}
    d = copy.deepcopy(cert)
    d["B"][0][0][0] += 1
    record["B_entry_plus1_rejected"] = not verify(weights, d)
    d = copy.deepcopy(cert)
    d["lambda"][0] += 1
    record["lambda_plus1_rejected"] = not verify(weights, d)
    if list(reversed(weights)) != list(weights):
        d = copy.deepcopy(cert)
        d["weights"] = list(reversed(d["weights"]))
        record["weights_reversed_rejected"] = not verify(weights, d)
    else:
        record["weights_reversed_rejected"] = None  # 反序与原权重相同，非篡改
    return record


def run_cases():
    goal, domain, variables, main_weights = extract_main10_weights()
    cases = [
        ("main-10-extracted", main_weights, {}, "原题 a^2+b^2+c^2+d^2 的形式"),
        ("one-dim", [1], {}, "一元平凡情形"),
        ("one-dim-no-unit", [5], {}, "无权重 1：lambda 必要条件排除"),
        ("two-dim", [1, 1], {}, "二元平方和"),
        ("two-dim-weighted", [1, 4], {}, "二元加权"),
        ("two-dim-weighted-swapped", [4, 1], {}, "二元加权换序对照"),
        ("two-dim-weighted-2", [1, 2], {}, "二元加权"),
        ("two-dim-no-unit", [2, 5], {}, "无权重 1：lambda 必要条件排除"),
        ("three-dim", [1, 1, 1], {}, "三元平方和（预期穷尽未找到）"),
        ("three-dim-weighted", [1, 4, 9], {}, "三元加权"),
        ("four-dim-weighted", [1, 4, 4, 4], {}, "四元加权"),
        ("four-dim-weighted-swapped", [4, 4, 4, 1], {}, "四元加权换序对照"),
        ("five-dim", [1, 1, 1, 1, 1], {"max_nodes": 40000, "time_limit": 5.0},
         "五元对照（小预算，未找到不作不存在断言）"),
        ("six-dim", [1, 1, 1, 1, 1, 1], {"max_nodes": 40000, "time_limit": 5.0},
         "六元对照（小预算，未找到不作不存在断言）"),
    ]
    out_cases = []
    for label, weights, budgets, note in cases:
        stats = {}
        t0 = time.monotonic()
        cert = discover(list(weights), stats=stats, **budgets)
        elapsed = round(time.monotonic() - t0, 6)
        entry = {
            "label": label,
            "weights": list(weights),
            "note": note,
            "budgets": budgets,
            "outcome": "found" if cert is not None else "not_found",
            "search_status": stats.get("status"),
            "nodes": stats.get("nodes"),
            "elapsed_s": elapsed,
            "verified": None,
            "certificate": None,
            "tamper": None,
        }
        if cert is not None:
            entry["verified"] = verify(list(weights), cert)
            entry["certificate"] = cert
            entry["tamper"] = _tamper_record(list(weights), cert)
        out_cases.append(entry)
        print("%-28s w=%-22s %-9s status=%-28s nodes=%s elapsed=%.3fs" % (
            label, weights, entry["outcome"], entry["search_status"],
            entry["nodes"], elapsed), flush=True)
    found = sum(1 for c in out_cases if c["outcome"] == "found")
    return {
        "schema": "four-composition/1",
        "method": {
            "main10_extraction": "parsed from MAIN_PROBLEMS id=10 goal; not hard-coded into the search",
            "search": "descent.qcompose_search.discover (coefficient equations (A)(B)(C), lambda branches from sum w_i*lambda_i^2=1)",
            "verify": "descent.qcompose_check.verify re-expands both identities coefficient-wise",
            "status_interpretation": {
                "found": "certificate returned and independently verified",
                "exhausted": "complete backtracking over the (A)(B)(C) system and all lambda branches (with derived integer bounds; no coeff_bound by default) found nothing",
                "budget_exceeded": "budget exhausted only; not a non-existence claim",
                "lambda_necessary_impossible": "strictly excluded by sum_i w_i*lambda_i^2=1",
            },
            "scope": "local bilinear composition identities only; not a proof of the four-square theorem itself",
        },
        "main10": {"goal": goal, "domain": domain,
                   "variables": variables, "weights": main_weights},
        "cases": out_cases,
        "summary": {"total": len(out_cases), "found": found,
                    "not_found": len(out_cases) - found},
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", default=None,
                    help="输出 JSON 路径（默认 results/four/composition.json）")
    args = ap.parse_args(argv)
    out_path = Path(args.out) if args.out else _REPO / "results" / "four" / "composition.json"
    try:
        evidence = run_cases()
    except Exception as exc:
        print("ERROR: %s" % exc, file=sys.stderr)
        return 2
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(
        json.dumps(evidence, ensure_ascii=False, sort_keys=True, indent=2) + "\n",
        encoding="utf-8")
    s = evidence["summary"]
    print("found=%d/%d not_found=%d written %s" % (
        s["found"], s["total"], s["not_found"], out_path), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
