"""第10题旧表/扩展新表交叉复算入口（集成专用，不签发整题结论）。

同一口径对两张 guarded-lifts 归档依次做：
1) 完整 verify_archive（新表含扩展搜索的全部已保留分支）；
2) 从自然数零解出发的真实递归复算（benchmarks.guarded_reach，
   bound 默认 500；全量见证只在内存中汇总紧凑计数，不写入本归档，
   需要时在仓库外用 guarded_reach --out 复算并 --verify 父链）；
3) 把归档条目转换成 guarded-gap-table/1 步表（build_old_table：
   全部有条件分支 F 拆 (A,c) + 去重 r=0 基变换），用
   descent.qguard_gap_search.search_v_descent 生成 v_descent_gap
   证书，再以 descent.qguard_gap_check.verify 独立重放；
4) 对证书保证族的首元素（T=t_min, j=0）做定向单步有限枚举：
   逐活动步枚举全部非负前驱表示，(* ) 与直接输出平方和双路计数。

交叉绑定：以 guarded_reach.extract_units 提取的单元与步表逐项对账
（基变换按完整 (K,A,c) 比对、同倍率不同 A 不合并；有条件步按
(K,r,A,c) 多重集比对），任一不一致整入口拒绝输出。证书中的首元素
只是“有保证缺口族的起点”，不是已证明的最小缺口（族外更小整数
是否缺口本入口不断言）。

用法（仓库根目录；建议 timeout 600，bound=500 全程约 1 分钟）：
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_comparison \
      --old results/invariants/guarded_lifts.json \
      --new results/four/feedback_lifts.json --bound 500 \
      --out results/four/comparison.json
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_comparison \
      --verify results/four/comparison.json
"""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import io
import json
import sys
import time
from collections import Counter
from math import isqrt
from pathlib import Path

from benchmarks import guarded_reach as gr
from benchmarks.guarded_gap import _affine_rows, build_old_table
from descent.qguard_gap_check import canonical_sha256, parse_table, verify
from descent.qguard_gap_search import search_v_descent

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = "guarded-comparison/1"


def _load_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def _file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _rel(path):
    p = Path(path)
    try:
        return str(p.resolve().relative_to(ROOT))
    except ValueError:
        return p.name


def _steps_counter(steps):
    cnt = Counter((s["K"], s["r"]) for s in steps)
    return [[k, r, cnt[(k, r)]] for (k, r) in sorted(cnt)]


def _binding_check(data, table):
    """guarded_reach 提取单元 vs 步表逐项多重集对账（防按倍率合并）。"""
    ctx, bases, guarded = gr.extract_units(data, "main-10")
    wits = ctx.wits_int
    reach_bases = []
    for b in bases:
        A, c = _affine_rows(b["F_json"], wits)
        reach_bases.append((b["k"], 0, json.dumps(A), json.dumps(c)))
    reach_guarded = []
    for gu in guarded:
        A, c = _affine_rows(gu["F_json"], wits)
        reach_guarded.append((gu["k"], gu["r"], json.dumps(A), json.dumps(c)))
    gap_bases = [(s["K"], s["r"], json.dumps(s["A"]), json.dumps(s["c"]))
                 for s in table["steps"] if s["r"] == 0]
    gap_guarded = [(s["K"], s["r"], json.dumps(s["A"]), json.dumps(s["c"]))
                   for s in table["steps"] if s["r"] > 0]
    if Counter(reach_bases) != Counter(gap_bases):
        raise ValueError("基变换对账不一致：reach 与步表 (K,A,c) 多重集不同")
    if Counter(reach_guarded) != Counter(gap_guarded):
        raise ValueError("有条件步对账不一致：reach 与步表 (K,r,A,c) 多重集不同")
    distinct_a = {}
    for k, _r, A, _c in gap_bases:
        distinct_a.setdefault(k, set()).add(A)
    return {
        "reach_base_units": len(bases),
        "reach_guarded_units": len(guarded),
        "gap_base_steps": len(gap_bases),
        "gap_guarded_steps": len(gap_guarded),
        "base_distinct_A_by_K": {str(k): len(v) for k, v in sorted(distinct_a.items())},
        "bases_match": True,
        "guarded_match": True,
    }


def _reps4(n):
    """有序非负四元组 (a,b,c,d)，a^2+b^2+c^2+d^2=n（剪枝枚举）。"""
    out = []
    for a in range(isqrt(n) + 1):
        for b in range(isqrt(n - a * a) + 1):
            for c in range(isqrt(n - a * a - b * b) + 1):
                rem = n - a * a - b * b - c * c
                d = isqrt(rem)
                if d * d == rem:
                    out.append((a, b, c, d))
    return out


def _targeted_single_step(table, M):
    """对单个目标 M 有限枚举：任一步+任一旧表示能否产生 M。"""
    parsed = parse_table(table)
    if list(parsed["coeffs"]) != [1, 1, 1, 1]:
        raise ValueError("定向枚举仅实现四平方和（系数全 1）")
    cache = {}
    inactive = active_steps = pairs = star = direct = 0
    for s in parsed["steps"]:
        K, r = s["K"], s["r"]
        if (M - r) % K:
            inactive += 1
            continue
        active_steps += 1
        n = (M - r) // K
        if n not in cache:
            cache[n] = _reps4(n)
        u, delta, A, c = s["u"], s["delta"], s["A"], s["c"]
        for w in cache[n]:
            pairs += 1
            if 2 * sum(u[i] * w[i] for i in range(4)) == delta:
                star += 1
            out = [sum(A[i][j] * w[j] for j in range(4)) + c[i] for i in range(4)]
            if sum(x * x for x in out) == M:
                direct += 1
    return {
        "target": M,
        "inactive_steps": inactive,
        "active_steps": active_steps,
        "predecessor_reps_by_n": {str(n): len(v) for n, v in sorted(cache.items())},
        "step_rep_pairs_checked": pairs,
        "star_satisfying_pairs": star,
        "direct_output_hits": direct,
        "conclusion": ("single_step_unreachable" if star == 0 and direct == 0
                       else "REACHABLE_BY_ONE_STEP"),
    }


def _table_section(label, archive_path, bound, timings):
    t0 = time.time()
    data = _load_json(archive_path)
    table = build_old_table(str(archive_path))  # 内含 verify_archive 重验
    timings[label + "_build_table_s"] = round(time.time() - t0, 3)

    t0 = time.time()
    binding = _binding_check(data, table)
    timings[label + "_binding_s"] = round(time.time() - t0, 3)

    t0 = time.time()
    cert, diag = search_v_descent(table)
    if cert is None:
        raise ValueError("%s 表 v_descent_gap 证书不可用: %r" % (label, diag))
    replay = verify(table, cert)
    if replay["status"] != "verified":
        raise ValueError("%s 表 v 证书重放失败: %s" % (label, replay.get("reason")))
    timings[label + "_gap_s"] = round(time.time() - t0, 3)

    detail = dict(replay.get("detail") or {})
    active_count = len(detail.pop("active_steps", []))
    t_min = detail["t_min"]
    family_start = 1 + 4 ** t_min * detail["odd_lcm"] * detail["unit_residue"]
    targeted = _targeted_single_step(table, family_start)

    t0 = time.time()
    gr._require_verified_source(str(archive_path))
    evidence = gr.build_evidence(data, case_id="main-10", bound=bound,
                                  source_verified_by_upstream=True)
    timings[label + "_reach_s"] = round(time.time() - t0, 3)

    bases = [s for s in table["steps"] if s["r"] == 0]
    return {
        "archive": {
            "path": _rel(archive_path),
            "file_sha256": _file_sha256(archive_path),
            "canonical_sha256": gr._canonical_sha256(data),
            "schema": data.get("schema"),
            "problem_count": len(data.get("problems") or []),
        },
        "table": {
            "schema": table["schema"],
            "table_sha256": canonical_sha256(table),
            "step_count": len(table["steps"]),
            "steps_by_K_r": _steps_counter(table["steps"]),
            "base_steps": bases,
        },
        "binding_check": binding,
        "v_certificate": cert,
        "v_replay": {"status": replay["status"], "conclusion": replay.get("conclusion"),
                     "detail": detail, "active_step_count": active_count},
        "gap_family": {
            "formula": detail.get("statement"),
            "t_min": t_min,
            "odd_lcm": detail["odd_lcm"],
            "unit_residue": detail["unit_residue"],
            "family_start": family_start,
            "note": "family_start 仅为证书保证族在 T=t_min、j=0 的首元素，"
                    "不是已证明的最小缺口；族外更小整数是否缺口未由本证书断言",
        },
        "targeted_single_step": targeted,
        "reach": {
            "bound": bound,
            "summary": evidence["summary"],
            "source": evidence["source"],
        },
    }, table


def build_comparison(old_path, new_path, bound):
    timings = {}
    old_section, _old_table = _table_section("old", old_path, bound, timings)
    new_section, _new_table = _table_section("new", new_path, bound, timings)
    return {
        "schema": SCHEMA,
        "scope": ("相对给定两表：有限 bound 内零解递归可达计数（诊断）与"
                  "v_descent_gap 最后一步无穷缺口族证书；不主张原命题真伪，"
                  "新表到 bound 全达不排除 bound 外/族内缺口"),
        "bound": bound,
        "old": old_section,
        "new": new_section,
        "timings": timings,
        "reproduction": [
            "PYTHONHASHSEED=0 timeout 600 python3 -B -m benchmarks.guarded_comparison"
            " --old results/invariants/guarded_lifts.json"
            " --new results/four/feedback_lifts.json --bound %d"
            " --out results/four/comparison.json" % bound,
            "PYTHONHASHSEED=0 timeout 600 python3 -B -m benchmarks.guarded_comparison"
            " --verify results/four/comparison.json",
            "全量见证（仓库外）：PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_reach"
            " --source results/four/feedback_lifts.json --bound %d"
            " --out <repo-outside>/reach_new_%d.json" % (bound, bound),
        ],
    }


def _strip_elapsed(obj):
    if isinstance(obj, dict):
        return {k: _strip_elapsed(v) for k, v in obj.items()
                if k not in ("elapsed_s", "timings")}
    if isinstance(obj, list):
        return [_strip_elapsed(v) for v in obj]
    return obj


def verify_comparison(stored):
    """按存储记录的输入路径全量重建并逐字段严格比较（计时除外）。"""
    if not isinstance(stored, dict) or stored.get("schema") != SCHEMA:
        raise ValueError("comparison schema 非法或缺失")

    def _resolve(section):
        rel = section["archive"]["path"]
        path = ROOT / rel
        if not path.exists():
            raise ValueError("记录的输入归档不存在: %s" % rel)
        if _file_sha256(path) != section["archive"]["file_sha256"]:
            raise ValueError("输入归档 sha256 与记录不一致: %s" % rel)
        return path

    old_path = _resolve(stored["old"])
    new_path = _resolve(stored["new"])
    rebuilt = build_comparison(str(old_path), str(new_path), stored["bound"])
    if _strip_elapsed(rebuilt) != _strip_elapsed(stored):
        raise ValueError("存储 comparison 与由输入归档重建不一致")
    return True


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--old", default=str(ROOT / "results/invariants/guarded_lifts.json"))
    ap.add_argument("--new", default=str(ROOT / "results/four/feedback_lifts.json"))
    ap.add_argument("--bound", type=int, default=500)
    ap.add_argument("--out", default=None, help="输出 JSON（拒绝覆盖）")
    ap.add_argument("--verify", dest="verify_path", default=None)
    args = ap.parse_args(argv)
    if args.verify_path and args.out:
        ap.error("--verify 不能与 --out 同时使用")
    try:
        if args.verify_path:
            with contextlib.redirect_stdout(io.StringIO()):
                verify_comparison(_load_json(args.verify_path))
            print("verify-ok: 输入绑定、缺口证书、定向枚举与有限递归计数全量重建一致")
            return 0
        if not args.out:
            ap.error("--out 必填（或使用 --verify）")
        out_path = Path(args.out).expanduser()
        if out_path.exists():
            print("ERROR: 输出已存在，拒绝覆盖: %s" % out_path, file=sys.stderr)
            return 2
        result = build_comparison(args.old, args.new, args.bound)
    except Exception as exc:
        print("ERROR: %s" % exc, file=sys.stderr)
        return 2
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("x", encoding="utf-8") as handle:
        handle.write(json.dumps(result, ensure_ascii=False, sort_keys=True,
                                 separators=(",", ":")) + "\n")
    for label in ("old", "new"):
        sec = result[label]
        summ = sec["reach"]["summary"]
        odd, even = summ["by_parity"]["odd"], summ["by_parity"]["even"]
        print("[%s] steps=%d reach500: odd %d/%d even %d/%d family_start=%d targeted=%s"
              % (label, sec["table"]["step_count"],
                 odd["recursive_reachable_count"], odd["total"],
                 even["recursive_reachable_count"], even["total"],
                 sec["gap_family"]["family_start"],
                 sec["targeted_single_step"]["conclusion"]), flush=True)
    print("written %s" % out_path, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
