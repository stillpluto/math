"""有限覆盖诊断基准脚本（不进入求解器）。

读取两份已由 benchmarks.guarded_lifts 生成的归档（单项消融与
多分量版）：先逐份调用其 verify_archive 按原始题目独立重验并确认
第10题条目与 MAIN_PROBLEMS 原式一致，再按归档证书中的实际
(K, r, 条件) 分支单元，用两两平方和桶生成前驱旧四元组（允许
分量任意重排），统计两个有限奇数范围的覆盖。输出精简
coverage.json：只含计数、缺口、首处缺口前驱与诊断口径，不含
证书副本与目录路径。有限诊断不作全称覆盖主张。

用法（仓库根目录）：
  python3 -B -m benchmarks.guarded_coverage \
      --single <单项消融归档.json> --multi <多分量归档.json> \
      --out <coverage.json>
"""
from __future__ import annotations

import argparse
import contextlib
import io
import json
import sys
from itertools import permutations
from math import isqrt
from pathlib import Path

from benchmarks.guarded_lifts import verify_archive
from benchmarks.witness_benchmark import MAIN_PROBLEMS


def _main10_spec():
    case = next(c for c in MAIN_PROBLEMS if c.get("id") == 10)
    return {"goal": case["goal"], "given": list(case["given"]),
            "domain": case["domain"]}


def load_units(path):
    """读取归档第10题条目，核对原式并按 (K, r, 条件) 去重分支单元。"""
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(data, dict) \
            or data.get("schema") not in ("guarded-lifts/1", "guarded-lifts/2"):
        raise ValueError("归档 schema 非法: %s" % Path(path).name)
    entry = next((p for p in data.get("problems") or []
                  if isinstance(p, dict) and p.get("case_id") == "main-10"), None)
    if entry is None or entry.get("problem") != _main10_spec():
        raise ValueError("归档条目不是第10题原式: %s" % Path(path).name)
    by_key = {}
    for branch in entry.get("guarded_branches") or []:
        cert = branch["certificate"]
        condition = cert["condition"]["poly"]
        key = (cert["k"], cert["r"], tuple(sorted(condition.items())))
        by_key.setdefault(key, {
            "k": cert["k"], "r": cert["r"], "condition": condition,
            "condition_display": branch["condition_display"],
            "witnesses": list(cert["witnesses"]),
        })
    units = sorted(by_key.values(),
                   key=lambda u: (u["k"], u["r"], u["condition_display"]))
    return data, entry, units


def _support_size(cert):
    pert = cert.get("perturbation") or {}
    if isinstance(pert.get("support"), list):
        return len(pert["support"])
    return 1 if "index" in pert else 0


def _input_summary(path, data, entry, units):
    stats = entry.get("stats") or {}
    return {
        "file": Path(path).name,
        "schema": data.get("schema"),
        "branches": len(entry.get("guarded_branches") or []),
        "units": len(units),
        "support_sizes_present": sorted({
            _support_size(b["certificate"])
            for b in entry.get("guarded_branches") or []}),
        "stats": {
            "status": stats.get("status"),
            "translation_evaluated": stats.get(
                "translation_evaluated", stats.get("guarded_evaluated")),
            "support_emitted_by_size": stats.get("support_emitted_by_size"),
            "deadline_exceeded": stats.get("deadline_exceeded"),
            "elapsed_s": stats.get("elapsed_s"),
        },
    }


def unordered_solutions(target):
    """两两平方和桶生成全部非序四元组（分量非负、平方和精确相等）。"""
    bound = isqrt(target)
    pairs_by_sum = {}
    for x in range(bound + 1):
        for y in range(bound + 1):
            pairs_by_sum.setdefault(x * x + y * y, []).append((x, y))
    found = set()
    for sum1, pairs1 in pairs_by_sum.items():
        pairs2 = pairs_by_sum.get(target - sum1)
        if not pairs2:
            continue
        for x, y in pairs1:
            for z, w in pairs2:
                found.add(tuple(sorted((x, y, z, w))))
    return sorted(found)


def _evaluate(poly, witness_names, values):
    env = dict(zip(witness_names, values))
    total = 0
    for mono, coeff_text in poly.items():
        term = int(coeff_text)
        for ch in mono:
            term *= env[ch]
        total += term
    return total


def build_evidence(single_path, multi_path):
    """先完整重验两份归档，再生成精简覆盖证据字典。"""
    for path in (single_path, multi_path):
        with contextlib.redirect_stdout(io.StringIO()):
            rc = verify_archive(str(path))
        if rc != 0:
            raise ValueError("归档重验失败: %s" % Path(path).name)
    loaded = {}
    for label, path in (("single", single_path), ("multi", multi_path)):
        loaded[label] = load_units(path)
    versions = {label: loaded[label][2] for label in loaded}
    witness_names = versions["single"][0]["witnesses"] \
        if versions["single"] else versions["multi"][0]["witnesses"]
    if len(witness_names) != 4:
        raise ValueError("诊断仅适用于四分量条目")

    unordered_cache, permutation_cache, satisfying_cache = {}, {}, {}

    def unordered(target):
        if target not in unordered_cache:
            unordered_cache[target] = unordered_solutions(target)
        return unordered_cache[target]

    def satisfying(version, unit_index, target):
        key = (version, unit_index, target)
        if key not in satisfying_cache:
            unit = versions[version][unit_index]
            unordered_hits, ordered_count = [], 0
            for tup in unordered(target):
                if tup not in permutation_cache:
                    permutation_cache[tup] = sorted(set(permutations(tup)))
                hits = sum(1 for p in permutation_cache[tup]
                           if _evaluate(unit["condition"], witness_names, p) == 0)
                if hits:
                    unordered_hits.append(tup)
                    ordered_count += hits
            satisfying_cache[key] = (unordered_hits, ordered_count)
        return satisfying_cache[key]

    def applicable(unit, m):
        return m >= unit["r"] and (m - unit["r"]) % unit["k"] == 0

    ranges_out, first_gaps = [], []
    for label, maximum in (("1..100", 100), ("1..500", 500)):
        per_version, uncovered_by_version = {}, {}
        for version, units in versions.items():
            covered = uncovered = 0
            uncovered_list = []
            for m in range(1, maximum + 1, 2):
                hit = any(applicable(u, m)
                          and satisfying(version, i, (m - u["r"]) // u["k"])[0]
                          for i, u in enumerate(units))
                if hit:
                    covered += 1
                else:
                    uncovered += 1
                    uncovered_list.append(m)
            uncovered_by_version[version] = uncovered_list
            per_version[version] = {
                "total_odd": covered + uncovered,
                "covered": covered,
                "uncovered": uncovered_list,
            }
            if uncovered_list:
                m0 = uncovered_list[0]
                reps = unordered(m0)
                predecessors = {}
                for i, unit in enumerate(units):
                    if not applicable(unit, m0):
                        continue
                    n = (m0 - unit["r"]) // unit["k"]
                    pred = predecessors.setdefault((unit["k"], unit["r"], n), {
                        "k": unit["k"], "r": unit["r"], "n": n,
                        "old_unordered_solutions": [list(t) for t in unordered(n)],
                        "branch_results": [],
                    })
                    unordered_hits, ordered_count = satisfying(version, i, n)
                    pred["branch_results"].append({
                        "condition_display": unit["condition_display"],
                        "unordered_satisfying": len(unordered_hits),
                        "ordered_satisfying": ordered_count,
                    })
                first_gaps.append({
                    "range": label, "version": version, "M": m0,
                    "direct_representation": list(reps[0]) if reps else None,
                    "predecessors": [predecessors[k] for k in sorted(predecessors)],
                })
            else:
                first_gaps.append({
                    "range": label, "version": version, "M": None,
                    "direct_representation": None, "predecessors": [],
                })
        old_unc = set(uncovered_by_version["single"])
        new_unc = set(uncovered_by_version["multi"])
        ranges_out.append({
            "range": label,
            "single": per_version["single"],
            "multi": per_version["multi"],
            "newly_covered": sorted(old_unc - new_unc),
            "regressions": sorted(new_unc - old_unc),
        })

    return {
        "diagnostic": "finite odd coverage of archived guarded units for main-10",
        "problem": {"case_id": "main-10", **_main10_spec()},
        "inputs": {
            label: _input_summary(path, *loaded[label])
            for label, path in (("single", single_path), ("multi", multi_path))
        },
        "method": {
            "ranges": ["1..100 (odd)", "1..500 (odd)"],
            "enumeration": "pairwise square-sum buckets cached per predecessor; arbitrary permutations of old components allowed",
            "boundary": "finite diagnostic on archived units only; not a universal coverage claim",
        },
        "ranges": ranges_out,
        "first_gaps": first_gaps,
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--single", required=True, help="单项消融归档 JSON")
    ap.add_argument("--multi", required=True, help="多分量版归档 JSON")
    ap.add_argument("--out", required=True, help="精简 coverage.json 输出路径")
    args = ap.parse_args(argv)
    try:
        evidence = build_evidence(args.single, args.multi)
    except Exception as exc:
        print("ERROR: %s" % exc, file=sys.stderr)
        return 2
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(
        json.dumps(evidence, ensure_ascii=False, sort_keys=True, indent=2) + "\n",
        encoding="utf-8")
    for item in evidence["ranges"]:
        print("%s single covered=%d/%d uncovered=%s multi covered=%d/%d uncovered=%s" % (
            item["range"],
            item["single"]["covered"], item["single"]["total_odd"],
            item["single"]["uncovered"],
            item["multi"]["covered"], item["multi"]["total_odd"],
            item["multi"]["uncovered"]), flush=True)
    print("written %s" % out_path.name, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
