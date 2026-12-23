#!/usr/bin/env python3
"""组合版公开对照记录复核脚本（#153）。

只做记录复核，不运行任何求解器、不计时：先按 SHA-256 核实指定临时
还原树中的 10 个受测源码文件与冻结值逐字一致（不符拒绝），再用显式
给定的公开题单与冻结汇总状态，结合已记录的一次运行逐位状态，重算
与主干/首版/纯调度/冲突独立版的集合差异计数。输出为全新文件路径，
已存在时拒绝覆盖。脚本不含任何具体题目的编号或分支逻辑，只按
题单顺序使用位置下标。

示例（在仓库根执行；还原树与复核命令见同目录 REPORT.md）：
  python3 -B results/directions/portfolio-regression/reproduce.py \
      --tree "$TMP/restore" --input-root "$REPO" \
      --benchmark "$REPO/benchmarks/dir_sealed_k.json" \
      --recorded results/directions/portfolio-regression/summary.json \
      --out "$TMP/recheck.json"
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

# 基提交与三差异顺序（discovery-v1 -> schedule-v1 -> portfolio-v1）
BASE_COMMIT = "8e7ebda59e489cab8f50604bdd6e88010f3e5e87"
PATCHES = [
    "results/directions/repro/discovery-v1.patch",
    "results/directions/repro/schedule-v1.patch",
    "results/directions/repro/portfolio-v1.patch",
]
EXPECTED_PATCH_SHA256 = {
    "results/directions/repro/discovery-v1.patch":
        "1302128a2e94c56812e754afe7eba35c82bb68dc7b0e45c3e3b0cc8c7b47f71a",
    "results/directions/repro/schedule-v1.patch":
        "ff9a4d72378cab34d137a0ac55fd250f5d45d9b1edbca5989796aee4803184cd",
    "results/directions/repro/portfolio-v1.patch":
        "dae0a6e8a36c18229cf5353d5d2f4b6402f5c37c0dc627cadec869578eac4002",
}
# 还原后受测树 10 文件冻结散列（main + 上述三补丁依次应用后的结果）
EXPECTED_SHA256 = {
    "descent/__main__.py": "e4d23d280325ee31df9da51d90928633a05279c045782411181d8648dccbd169",
    "descent/qsearch.py": "329d64160bc797d905072fe20ceb887e09070925baa54875654b47adaafef422",
    "descent/qcheck.py": "e46373a81e74fc69245c7215ed80147b292c40d9561dc983dfafdce41fcaffb8",
    "descent/whitelist.py": "a43253040ef7acbead0a28476a883facbc8747bfa0688dc5181a6e9ab35cb447",
    "descent/frozen.py": "271cb16c85045001847fd255a897645b60b6d94534c0319ec739d0e7c0fd8e48",
    "descent/qcombine.py": "be0b86f562303b4fae700e87c4f3e2ea0abb54bb2c9a4abe57d5edf79deb75a1",
    "descent/qdirection.py": "a9ec93bbae637584f6ee628401b602c41ad359bf54780f56918fa3a2aae870b7",
    "descent/qbranch.py": "407180986b9957221e056096ab7967df0847f3216ddecb31dd5da3c43b123fc3",
    "descent/qproject.py": "0c4215ff8dd4c1715e9611c5a633008d857d9a567cf40ec9d55237ac1c5fd978",
    "descent/qconflict.py": "495ae52a25d77c7a28dc5066ed8ffd09c230f7281c355e23b5176c206012a4e5",
}
EXPECTED_BENCHMARK_SHA256 = (
    "b7e03eff0556ada2ed951a5582ef46bdc3d242120f7daab1fd614584b632fec4")

# 冻结对照汇总（相对 input-root；均为既有公开记录，只读状态字段）
TRIAL_SUMMARIES = {
    "default_trunk": "results/directions/trials/k/default/summary.json",
    "discovery_v1": "results/directions/trials/k/discovery/summary.json",
    "conflict_on_independent": "results/directions/trials/k/conflict_on/summary.json",
}
SCHEDULE_SUMMARY = "results/directions/schedule-regression/summary.json"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_tree(root: Path) -> dict:
    actual, ok = {}, True
    for rel, expected in EXPECTED_SHA256.items():
        p = root / rel
        got = sha256_file(p) if p.is_file() else None
        actual[rel] = got
        ok = ok and got == expected
    if not ok:
        raise SystemExit("SHA mismatch under %s:\n%s" % (root, "\n".join(
            "  %s: got=%s expected=%s" % (rel, actual[rel], EXPECTED_SHA256[rel])
            for rel in EXPECTED_SHA256 if actual[rel] != EXPECTED_SHA256[rel])))
    return actual


def verify_patches(input_root: Path) -> None:
    for rel in PATCHES:
        got = sha256_file(input_root / rel)
        if got != EXPECTED_PATCH_SHA256[rel]:
            raise SystemExit(f"patch SHA mismatch: {rel} got={got}")


def ensure_fresh_out(out: Path) -> None:
    if out.exists():
        raise SystemExit(f"output refuses overwrite (exists): {out}")


def trial_statuses(path: Path) -> dict:
    """冻结汇总 -> {位置下标未知前的编号键: 状态}，只取状态字段。"""
    d = json.loads(path.read_text(encoding="utf-8"))
    out = {}
    for items in (d.get("runs") or {}).values():
        for it in items:
            out[it["case_id"]] = str(it.get("status", "")).lower()
    return out


def counts_of(status_by_index) -> dict:
    c = collections.Counter(status_by_index)
    return {"proved": c.get("proved", 0), "disproved": c.get("disproved", 0),
            "unknown": c.get("unknown", 0), "error": c.get("error", 0)}


def load_recorded(path: Path) -> dict:
    d = json.loads(path.read_text(encoding="utf-8"))
    if "recorded_new_run" in d:  # 已生成的 summary.json 自身
        return d["recorded_new_run"]
    return d


def main() -> int:
    ap = argparse.ArgumentParser(description="组合版公开对照记录复核（不运行求解器）")
    ap.add_argument("--tree", required=True, type=Path, help="已按三补丁还原的临时受测树")
    ap.add_argument("--input-root", required=True, type=Path, help="本仓库根（补丁与冻结汇总所在）")
    ap.add_argument("--benchmark", required=True, type=Path, help="显式公开题单路径")
    ap.add_argument("--recorded", required=True, type=Path,
                    help="已记录运行状态文件，或本目录既有 summary.json")
    ap.add_argument("--out", required=True, type=Path, help="全新输出路径（已存在拒绝覆盖）")
    args = ap.parse_args()

    ensure_fresh_out(args.out)
    tree_hashes = verify_tree(args.tree)
    verify_patches(args.input_root)
    bench_sha = sha256_file(args.benchmark)
    if bench_sha != EXPECTED_BENCHMARK_SHA256:
        raise SystemExit(f"benchmark SHA mismatch: got={bench_sha}")
    items = json.loads(args.benchmark.read_text(encoding="utf-8"))
    idx_of = {it["case_id"]: i for i, it in enumerate(items)}

    def by_index(st_map):
        return {idx_of[c]: s for c, s in st_map.items() if c in idx_of}

    controls = {name: by_index(trial_statuses(args.input_root / rel))
                for name, rel in TRIAL_SUMMARIES.items()}
    sched = json.loads((args.input_root / SCHEDULE_SUMMARY).read_text(encoding="utf-8"))
    cmpk = sched["comparisons"]["vs_trials_k"]

    def proved_set(name, extra_ids):
        s = {i for i, st in controls[name].items() if st == "proved"}
        return s | {idx_of[c] for c in extra_ids if c in idx_of}

    sched_proved_a = proved_set("default_trunk", cmpk["default"]["schedule_only_proved"])
    sched_proved_b = proved_set("discovery_v1", cmpk["discovery"]["schedule_only_proved"])
    schedule_k_counts = sched["arms"]["on"]["by_set"]["K"]

    rec = load_recorded(args.recorded)
    status_by_index = [str(s).lower() for s in rec["status_by_index"]]
    verify_ok = rec.get("verify_ok_by_index") or [None] * len(status_by_index)
    if len(status_by_index) != len(items) or len(verify_ok) != len(items):
        raise SystemExit("recorded status length does not match benchmark")
    verified = {i: s for i, s in enumerate(status_by_index)
                if s in ("proved", "disproved") and verify_ok[i] is True}

    def diff(name, cmap):
        new_r, ctrl_r = set(verified), {i for i, s in cmap.items() if s in ("proved", "disproved")}
        return {
            "control_counts": counts_of([cmap.get(i, "unknown") for i in range(len(items))]),
            "gain_proved": sorted(i for i in new_r - ctrl_r if verified[i] == "proved"),
            "gain_disproved": sorted(i for i in new_r - ctrl_r if verified[i] == "disproved"),
            "loss_resolved": sorted(ctrl_r - new_r),
            "wrong_direction": sorted(i for i in new_r & ctrl_r if verified[i] != cmap[i]),
        }

    comparisons = {name: diff(name, cmap) for name, cmap in controls.items()}
    new_proved = {i for i, s in verified.items() if s == "proved"}
    comparisons["schedule_on"] = {
        "control_arm_K_counts": schedule_k_counts,
        "proved_reconstruction_consistent": sched_proved_a == sched_proved_b,
        "proved_gain": sorted(new_proved - sched_proved_a),
        "proved_loss": sorted(sched_proved_a - new_proved),
        "note": "schedule comparisons list proved diffs only; its single disproved case identity is not reconstructed here",
    }

    out = {
        "schema": "portfolio-regression-record/1",
        "base_commit": BASE_COMMIT,
        "patch_application_order": PATCHES,
        "patch_sha256_verified": {rel: EXPECTED_PATCH_SHA256[rel] for rel in PATCHES},
        "tree_sha256_verified": tree_hashes,
        "public_benchmark_sha256": bench_sha,
        "recorded_new_run": {
            "run_parameters": rec.get("run_parameters"),
            "status_by_index": status_by_index,
            "verify_ok_by_index": verify_ok,
            "counts_raw": counts_of(status_by_index),
            "counts_verified": counts_of([verified[i] for i in sorted(verified)]),
            "verify_pass_among_nonunknown": (
                f"{sum(1 for i, s in enumerate(status_by_index) if s in ('proved', 'disproved') and verify_ok[i] is True)}"
                f"/{sum(1 for s in status_by_index if s in ('proved', 'disproved'))}"),
            "cli": rec.get("cli"),
        },
        "frozen_controls": {
            name: counts_of([cmap.get(i, "unknown") for i in range(len(items))])
            for name, cmap in controls.items()
        } | {"schedule_on_arm_K": schedule_k_counts},
        "comparisons_by_benchmark_index": comparisons,
        "scope_note": (
            "Public K group only. The proved/disproved/unknown counts are from "
            "one single recorded run of the integrated tree, not a union of "
            "frozen prototype result sets. No extrapolation to new groups."),
    }
    ensure_fresh_out(args.out)
    args.out.write_text(json.dumps(out, indent=1, sort_keys=True, ensure_ascii=False) + "\n",
                        encoding="utf-8")
    rc = out["recorded_new_run"]["counts_raw"]
    print(f"tree SHA verified ({len(tree_hashes)} files); patches verified (3)")
    print(f"recorded run: proved={rc['proved']} disproved={rc['disproved']} unknown={rc['unknown']}")
    print(f"wrote {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
