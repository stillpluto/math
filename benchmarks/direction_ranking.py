"""方向排序机制诊断（独立、非盲；只测量，不求解、不改受测源）。

问题：第一轮组合收益是否依赖自动选路排序，而非仅动作池本身。方法：
在诊断子进程内临时包装冻结树 ``descent.qdirection.generate`` 的返回值，
对每个节点同一候选多重集与同一成本信息（info）只做重排，四变体共用
``time_budget=5.0, directions=True, directions_compose=True, qrep=False``
与库默认计数预算、``PYTHONHASHSEED=0``，每（题，变体）一个新搜索子进程，
声称解出经独立子进程 ``qcheck.verify(qrep=False)`` 重放并绑定原题。

变体：original（原序）/ no_residual（仅生成内预残差结构分排序，即
score/exact/signed/div 与结构键，不用 residual 标记）/ neutral（按
source/op/规范多项式键/证明 JSON 的目标无关稳定序）/ reverse（原序逆序）。
生成阶段的过滤与门槛、direct_candidates、残差求解成本在四变体中不变：
本诊断不宣称关闭全部启发式（见 ranking.json 的 limitations）。重排等价性
在包装器内断言（对象 id 与规范键的 Counter、info 深拷贝相等）。

用法（仓库根目录）：
  python3 -B benchmarks/direction_ranking.py \
    --out results/directions/diagnostics/ranking.json
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import importlib.util
import json
import re
import sys
import time
from collections import Counter
from pathlib import Path

THIS_FILE = Path(__file__).resolve()
REPO = THIS_FILE.parent.parent
TARGET = Path("/Users/pluto/math-directions")
TIME_BUDGET_S = 5.0
PROCESS_TIMEOUT_S = TIME_BUDGET_S + 15.0
VARIANTS = ("original", "no_residual", "neutral", "reverse")
BATCHES = (
    ("A", Path("/Users/pluto/math-dirblind/benchmarks/dir_sealed_a.json"),
     "96e599cc98e53e941de7a8e892792f5a2759ed5863ad4dfc36baf3fde5ce357c"),
    ("B", Path("/Users/pluto/math-dirtransfer/benchmarks/dir_sealed_b.json"),
     "8f444a1ccd8dcac1b05e692607e0dbb7bc9f9ba351db53ef742d3ccf98a6ae65"),
    ("development", REPO / "benchmarks/dir_development.json",
     "01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9"),
)
FROZEN_FILES = {
    "descent/qsearch.py": "2fdd472eec5295843716f36cc5c273f5d678afd6a3fda05c98e80cb57cbff135",
    "descent/qdirection.py": "a2e43ca98246e959bd24e70dd9ea0b5beb8803edfe271c3cbc06dac24571d92b",
}
_KEYWORDS = {"forall", "exists", "implies", "and", "or", "not", "false", "true"}
_FUNCTIONS = {"gcd", "is_prime"}
_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_db = None


def _benchmark():
    global _db
    if _db is None:
        path = THIS_FILE.parent / "direction_benchmark.py"
        spec = importlib.util.spec_from_file_location("_ranking_direction_benchmark", path)
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
        _db = mod
    return _db


def _sha_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _cert_sha(cert):
    canon = json.dumps(cert, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


# ---------------- 子进程：包装 generate 并重排 ----------------

def _poly_key(poly):
    return tuple(sorted((str(k), str(v)) for k, v in poly.items()))


def _cand_key(cand):
    return json.dumps([cand.get("op"), [[k, str(v)] for k, v in sorted(cand.get("poly", {}).items())],
                       cand.get("source"), cand.get("proof"), cand.get("fact") and str(cand.get("reason"))],
                      ensure_ascii=False, sort_keys=True, default=str)


def _reorder(cands, variant):
    if variant == "original":
        return list(cands)
    if variant == "reverse":
        return list(reversed(cands))
    if variant == "no_residual":
        # 复刻 generate 内残差重排前的结构排序键（reason 去残差后缀），不用 residual。
        return sorted(cands, key=lambda c: (
            -c["score"], -c["exact"], -c["signed"], -c["div"],
            max((len(k) for k in c["poly"]), default=0), len(c["poly"]),
            _poly_key(c["poly"]), c["source"],
            c["reason"].removesuffix("+residual_closed")))
    if variant == "neutral":
        # 目标无关稳定序：不读 score/exact/signed/div/residual 与目标关系。
        return sorted(cands, key=lambda c: (
            c["source"], c["op"], _poly_key(c["poly"]),
            json.dumps(c["proof"], ensure_ascii=False, sort_keys=True, default=str)))
    raise ValueError("variant_bad:%s" % variant)


def search_worker():
    db = _benchmark()
    try:
        target_root = db._target_imports()
        req = json.loads(sys.stdin.readline())
        if not isinstance(req, dict) or set(req) != {"goal", "given", "domain", "variant"}:
            raise ValueError("worker_payload_must_be_exactly_goal_given_domain_variant")
        if req["variant"] not in VARIANTS or not isinstance(req["goal"], str) \
                or not isinstance(req["domain"], str) or not isinstance(req["given"], list) \
                or not all(isinstance(g, str) for g in req["given"]):
            raise ValueError("worker_payload_bad")
        import descent.qdirection as qd
        import descent.qsearch as qs
        db._check_loaded_descent(target_root)
        agg = {"calls": 0, "candidates": 0, "linear_solves": 0, "by_source": {},
               "truncated_calls": 0, "orders_changed_calls": 0, "permutations_checked": 0}
        orig_generate = qd.generate
        variant = req["variant"]

        def wrapped(gamma, params, goal, domain, deadline=None, sources=None):
            cands, info = orig_generate(gamma, params, goal, domain,
                                        deadline=deadline, sources=sources)
            before = list(cands)
            info_before = copy.deepcopy(info)
            reordered = _reorder(before, variant)
            assert Counter(map(id, before)) == Counter(map(id, reordered)), "reorder_not_permutation_ids"
            assert Counter(map(_cand_key, before)) == Counter(map(_cand_key, reordered)), "reorder_not_same_multiset"
            assert info == info_before, "generate_info_changed_by_wrapper"
            agg["calls"] += 1
            agg["candidates"] += len(before)
            agg["linear_solves"] += int(info.get("linear_solves", 0) or 0)
            agg["truncated_calls"] += 1 if info.get("truncated") else 0
            agg["permutations_checked"] += 1
            for src, n in (info.get("by_source") or {}).items():
                agg["by_source"][src] = agg["by_source"].get(src, 0) + int(n or 0)
            if [id(c) for c in reordered] != [id(c) for c in before]:
                agg["orders_changed_calls"] += 1
            return reordered, info

        qd.generate = wrapped
        try:
            result = qs.prove(req["goal"], "\n".join(req["given"]), req["domain"],
                              time_budget=TIME_BUDGET_S, directions=True,
                              directions_compose=True, qrep=False)
        finally:
            qd.generate = orig_generate
        origins = db._check_loaded_descent(target_root)
        if not isinstance(result, dict) or result.get("status") not in ("proved", "disproved", "unknown"):
            raise ValueError("worker_bad_result_status")
        stats = result.get("stats") if isinstance(result.get("stats"), dict) else {}
        d = stats.get("directions") or {}
        summary_stats = {
            "time_s": stats.get("time"), "nodes": stats.get("nodes"),
            "candidates": stats.get("candidates"), "reason": str(stats.get("reason", ""))[:200],
            "directions": {k: d.get(k) for k in (
                "attempted", "reason", "proposed", "checked", "passed", "ticks",
                "cuts_tried", "backtracks", "direct_checked", "direct_passed",
                "used_count", "max_depth", "elapsed_s")},
        }
        print(json.dumps({"status": result.get("status"), "certificate": result.get("certificate"),
                          "stats_summary": summary_stats,
                          "directions": db._compact_directions_value(d),
                          "generate_agg": agg, "imports": origins,
                          "target_root": target_root}, ensure_ascii=False))
    except Exception as exc:
        print(json.dumps({"status": "error",
                          "error": ("%s: %s" % (type(exc).__name__, exc))[:500]}, ensure_ascii=False))
    return 0


# ---------------- 主进程：逐题运行、独立重放、汇总 ----------------

def renamed_problem(problem):
    """通用双射改名：按首次出现序把变量标识符映到未占用的新单字母（逆序分配）。"""
    texts = [problem["goal"]] + list(problem["given"])
    seen, order = set(), []
    for text in texts:
        for m in _IDENT.finditer(text):
            word = m.group()
            if word.lower() in _KEYWORDS or (word.lower() in _FUNCTIONS and text[m.end():m.end() + 8].lstrip().startswith("(")):
                continue
            if word not in seen:
                seen.add(word)
                order.append(word)
    used = {w for w in order if len(w) == 1}
    fresh = [c for c in "zyxwvutsrqponmlkjihgfedcba" if c not in used]
    if len(fresh) < len(order):
        raise ValueError("rename_pool_exhausted")
    mapping = dict(zip(order, fresh))  # 首现变量得最靠后的新名，扰动字典序站位

    def repl(m):
        return mapping.get(m.group(), m.group())

    renamed = {"goal": _IDENT.sub(repl, texts[0]),
               "given": [_IDENT.sub(repl, t) for t in texts[1:]],
               "domain": problem["domain"]}
    return renamed, mapping


def run_one(db, problem, variant, renamed=False):
    payload = {"goal": problem["goal"], "given": list(problem["given"]),
               "domain": problem["domain"], "variant": variant}
    cmd = [sys.executable, "-B", str(THIS_FILE), "--search-worker"]
    res = db.run_process(cmd, cwd=TARGET, worktree=TARGET,
                         input_text=json.dumps(payload, ensure_ascii=False) + "\n",
                         timeout_s=PROCESS_TIMEOUT_S)
    rec = {"variant": variant, "renamed": bool(renamed), "elapsed_s": res["elapsed_s"],
           "status": None, "substatus": "", "cert_sha256": None, "cut_appearances": None}
    if res["timed_out"]:
        rec.update(status="TIMEOUT", substatus="search_worker_timeout", run=db.compact(res, with_stdout=False))
        return rec
    if res["exit_code"] != 0:
        rec.update(status="ERROR", substatus="search_worker_exit_%s" % res["exit_code"],
                   run=db.compact(res, with_stdout=False))
        return rec
    result = db._last_json_line(res["stdout"])
    status, substatus, cert = db.classify_worker_result(result)
    rec["stats_summary"] = (result or {}).get("stats_summary") or {}
    rec["generate_agg"] = (result or {}).get("generate_agg")
    rec["directions"] = (result or {}).get("directions")
    if not db._imports_ok((result or {}).get("imports"), TARGET):
        rec.update(status="ERROR", substatus="import_origin_outside_target_or_missing")
        return rec
    stats_time = rec["stats_summary"].get("time_s")
    if res["elapsed_s"] > TIME_BUDGET_S + 2.0 or (isinstance(stats_time, (int, float))
                                                  and not isinstance(stats_time, bool)
                                                  and stats_time > TIME_BUDGET_S + 0.25):
        rec.update(status="TIMEOUT", substatus="overtime_elapsed=%.3f_stats_time=%s" % (res["elapsed_s"], stats_time))
        return rec
    if status != "CLAIMED":
        rec.update(status=status, substatus=substatus)
        return rec
    rec["cert_sha256"] = _cert_sha(cert)
    rec["certificate"] = cert
    err = db.binding_error(problem, cert, substatus)
    if err is not None:
        rec.update(status="VERIFY_FAILED", substatus="binding:%s" % err)
        return rec
    outcome, vresult, _seg = db._run_verify_worker(problem, cert, substatus, TARGET)
    if outcome == "verified":
        rec.update(status="PROVED" if substatus == "proved" else "DISPROVED",
                   substatus="qcheck_verify_qrepFalse_independent_subprocess")
        rec["cut_appearances"] = len(db.find_cuts(cert))
    elif outcome == "rejected":
        rec.update(status="VERIFY_FAILED", substatus="qcheck_rejected:%s" % str((vresult or {}).get("reason", ""))[:300])
    else:
        rec.update(status="VERIFY_FAILED", substatus="verify_%s" % outcome)
    return rec


def _solved(status):
    return status in ("PROVED", "DISPROVED")


def _case_compare(records):
    by_variant = {r["variant"]: r for r in records}
    base = by_variant.get("original") or {}
    out = {"statuses": {v: (by_variant.get(v) or {}).get("status") for v in VARIANTS},
           "cert_sha256": {v: (by_variant.get(v) or {}).get("cert_sha256") for v in VARIANTS},
           "vs_original": {}}
    for v in VARIANTS[1:]:
        cur = by_variant.get(v) or {}
        both = _solved(base.get("status")) and _solved(cur.get("status"))
        out["vs_original"][v] = {
            "gained": bool(not _solved(base.get("status")) and _solved(cur.get("status"))),
            "lost": bool(_solved(base.get("status")) and not _solved(cur.get("status"))),
            "both_solved_cert_same": bool(both and base.get("cert_sha256") == cur.get("cert_sha256")),
            "both_solved_cert_diff": bool(both and base.get("cert_sha256") != cur.get("cert_sha256")),
        }
    solved_certs = {r.get("cert_sha256") for r in records if _solved(r.get("status"))}
    out["differs"] = len(set(out["statuses"].values())) > 1 or len(solved_certs) > 1
    return out


def summarize_batch(records):
    by_case = {}
    for r in records:
        by_case.setdefault(r["case_id"], []).append(r)
    counts, vs, totals = {}, {}, {}
    for v in VARIANTS:
        vr = [r for r in records if r["variant"] == v]
        counts[v] = dict(Counter(r["status"] for r in vr))
        totals[v] = {
            "generate_calls": sum((r.get("generate_agg") or {}).get("calls", 0) or 0 for r in vr),
            "generate_candidates": sum((r.get("generate_agg") or {}).get("candidates", 0) or 0 for r in vr),
            "linear_solves": sum((r.get("generate_agg") or {}).get("linear_solves", 0) or 0 for r in vr),
            "orders_changed_calls": sum((r.get("generate_agg") or {}).get("orders_changed_calls", 0) or 0 for r in vr),
            "cuts_tried": sum(((r.get("stats_summary") or {}).get("directions") or {}).get("cuts_tried", 0) or 0 for r in vr),
            "nodes": sum((r.get("stats_summary") or {}).get("nodes", 0) or 0 for r in vr),
            "elapsed_s_sum": round(sum(r.get("elapsed_s", 0) or 0 for r in vr), 3),
        }
    for v in VARIANTS[1:]:
        vs[v] = {"gained": [], "lost": [], "cert_diff_both_solved": [], "cert_same_both_solved": []}
        for cid, crs in by_case.items():
            c = _case_compare(crs)["vs_original"][v]
            if c["gained"]:
                vs[v]["gained"].append(cid)
            if c["lost"]:
                vs[v]["lost"].append(cid)
            if c["both_solved_cert_diff"]:
                vs[v]["cert_diff_both_solved"].append(cid)
            if c["both_solved_cert_same"]:
                vs[v]["cert_same_both_solved"].append(cid)
    sensitive = [cid for cid, crs in by_case.items() if _case_compare(crs)["differs"]]
    return {"counts_by_variant": counts, "totals_by_variant": totals,
            "vs_original": vs, "ranking_sensitive_case_ids": sensitive,
            "n_cases": len(by_case)}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", default="results/directions/diagnostics/ranking.json")
    ap.add_argument("--search-worker", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args(argv)
    if args.search_worker:
        return search_worker()
    db = _benchmark()
    started = time.monotonic()
    # 散列门：题单与冻结实现不符则不跑任何搜索。
    frozen_now = {rel: _sha_file(TARGET / rel) for rel in FROZEN_FILES}
    if frozen_now != FROZEN_FILES:
        print(json.dumps({"status": "FROZEN_CODE_MISMATCH", "got": frozen_now}, ensure_ascii=False), file=sys.stderr)
        return 2
    loaded = {}
    for name, path, expect in BATCHES:
        if not path.is_file() or _sha_file(path) != expect:
            print(json.dumps({"status": "INPUT_SHA_MISMATCH", "batch": name,
                              "got": _sha_file(path) if path.is_file() else None, "expect": expect},
                             ensure_ascii=False), file=sys.stderr)
            return 2
        entries, file_sha = db.load_cases(str(path))
        loaded[name] = (entries, file_sha)
    out = Path(args.out).expanduser()
    if not out.is_absolute():
        out = (REPO / out).resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    data = {
        "schema": "direction-ranking-diagnostic/1",
        "diagnostic_not_blind": True,
        "protocol": {
            "entry": "descent.qsearch.prove(goal,given,domain,time_budget=5.0,directions=True,"
                     "directions_compose=True,qrep=False) with library default count budgets (none passed)",
            "verify_entry": "descent.qcheck.verify(...,qrep=False) in independent subprocess (direction_benchmark._run_verify_worker)",
            "time_budget_s": TIME_BUDGET_S, "python_hashseed": "0",
            "variants": {"original": "generate order unchanged",
                         "no_residual": "pre-residual structural score order (-score,-exact,-signed,-div,degree,len,poly_key,source,reason-minus-residual_suffix); residual flag unused",
                         "neutral": "goal-independent stable order (source,op,poly_key,proof_json); no goal-relation score read",
                         "reverse": "exact reverse of original order"},
            "wrapper": "diagnostic subprocess only: descent.qdirection.generate rebound to a wrapper that asserts same id/canonical multiset and unchanged info, then reorders the returned list; frozen source untouched",
            "selection": "one fresh search subprocess per (case,variant); serial; no best-of; search input excludes case_id",
        },
        "limitations": [
            "A/B/development are public regression sets now; this is a non-blind mechanism diagnostic, not a blind score.",
            "The pool is produced by the frozen generate: its relevance filter (_acceptable low_relevance gate uses goal scores) and all source generation before the wrapper are unchanged in every variant, so this does not switch off all heuristics.",
            "direct_candidates and residual linear-solve costs inside generate are identical in mechanism across variants (same generate call); only the returned list order changes.",
            "Wall-clock differences alone are not counted as gains; only independently re-verified status changes count. Timing is recorded as noise/context.",
            "Reordering affects which candidates fall inside the frozen per-node check/try caps downstream; that is the mechanism under test.",
        ],
        "inputs": [{"batch": name, "path": str(path), "file_sha256": _sha_file(path),
                    "problems_sha256": db.problems_sha256(loaded[name][0]),
                    "n_entries": len(loaded[name][0])} for name, path, _e in BATCHES],
        "target": {"path": str(TARGET), "frozen_files_sha256": frozen_now,
                   "descent_snapshot": db.descent_snapshot(TARGET),
                   "head": db._git_head(TARGET)},
        "code": {**db.code_snapshot(), "ranking_sha256_at_start": _sha_file(THIS_FILE)},
        "batches": {name: {"records": []} for name, _p, _e in BATCHES},
        "renamed_sensitivity": {},
        "total_elapsed_s": None,
    }

    def flush():
        for name, _p, _e in BATCHES:
            recs = data["batches"][name]["records"]
            plain = [r for r in recs if not r.get("renamed")]
            if plain:
                data["batches"][name]["summary"] = summarize_batch(plain)
        data["total_elapsed_s"] = round(time.monotonic() - started, 3)
        out.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    for name, _path, _expect in BATCHES:
        entries, _sha = loaded[name]
        for entry in entries:
            if entry["problem"] is None:
                for v in VARIANTS:
                    data["batches"][name]["records"].append(
                        {"case_id": entry["case_id"], "variant": v, "renamed": False,
                         "status": "INVALID_CASE", "substatus": entry["invalid_reason"] or "invalid"})
                continue
            problem = entry["problem"]
            for v in VARIANTS:
                print("[%s] %s %s start" % (name, entry["case_id"], v), file=sys.stderr, flush=True)
                rec = run_one(db, problem, v)
                rec["case_id"] = entry["case_id"]
                data["batches"][name]["records"].append(rec)
                print("[%s] %s %s -> %s (%.3fs)" % (name, entry["case_id"], v, rec["status"], rec.get("elapsed_s") or 0.0),
                      file=sys.stderr, flush=True)
                flush()
    # 改名敏感性：仅对原题四变体间状态或证书有真实差异的题，整批四变体改名复跑。
    for name, _path, _expect in BATCHES:
        entries, _sha = loaded[name]
        by_id = {e["case_id"]: e for e in entries if e["problem"] is not None}
        recs = data["batches"][name]["records"]
        by_case = {}
        for r in recs:
            by_case.setdefault(r["case_id"], []).append(r)
        for cid, crs in by_case.items():
            if cid not in by_id or not _case_compare(crs)["differs"]:
                continue
            renamed, mapping = renamed_problem(by_id[cid]["problem"])
            section = {"variable_mapping": mapping, "records": []}
            for v in VARIANTS:
                print("[%s] %s renamed %s start" % (name, cid, v), file=sys.stderr, flush=True)
                rec = run_one(db, renamed, v, renamed=True)
                rec["case_id"] = cid
                section["records"].append(rec)
                print("[%s] %s renamed %s -> %s (%.3fs)" % (name, cid, v, rec["status"], rec.get("elapsed_s") or 0.0),
                      file=sys.stderr, flush=True)
                data["renamed_sensitivity"].setdefault(name, {})[cid] = section
                flush()
            section["compare"] = _case_compare(section["records"])
            flush()
    frozen_end = {rel: _sha_file(TARGET / rel) for rel in FROZEN_FILES}
    data["target"]["frozen_files_sha256_at_end"] = frozen_end
    data["frozen_code_unchanged"] = frozen_end == FROZEN_FILES
    flush()
    print(json.dumps({"status": "done", "out": str(out),
                      "summaries": {n: data["batches"][n].get("summary") for n in data["batches"]},
                      "renamed_cases": {n: sorted(data["renamed_sensitivity"].get(n, {})) for n in data["batches"]}},
                     ensure_ascii=False))
    return 0 if data["frozen_code_unchanged"] else 2


if __name__ == "__main__":
    sys.exit(main())
