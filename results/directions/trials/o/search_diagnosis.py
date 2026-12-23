"""O 组差集真实搜索诊断（诊断层，不是正式测量，不升级正式分数）。

对冻结记录中已解状态在八个入口间不一致的案例，逐入口以原始
5 秒预算、同策略参数、每题全新子进程独立搜索：原题至少两跑、
无捕获双射改名变体一跑、所有原子两边同乘正整数的等价变体一跑。
搜索者从变体原题自行发现证书，新证书在对应目标树以新子进程
对该变体独立重放（量化组 qcheck qrep=False；统一入口组
proofcheck，kind 形另加 qcheck）。普通统一入口每次全新子进程、
不传缓存/引理库。冻结的 TIMEOUT 记录保留在案：诊断可真实尝试
该入口的原题与变体，进程上限与正式工具同规则，超时只记为
诊断 TIMEOUT，不改写冻结记录，也不把诊断尝试冒充正式结果。
全部运行严格串行、不择优；结果先逐条写入临时状态文件，
中断后以同一状态文件续跑不重做已完成项。最终 JSON 拒绝覆盖。

复现：
  python3 -B results/directions/trials/o/search_diagnosis.py --self-test
  python3 -B results/directions/trials/o/search_diagnosis.py \
      --input-root /Users/pluto/math-dirjudge \
      --out /private/tmp/<tmp>/search_diagnosis.json \
      --state-path /private/tmp/<tmp>/search_state.jsonl
无任何单题逻辑：案例与入口由冻结摘要推导，变体由通用变换生成。
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from pathlib import Path

SEALED_INPUT_SHA = "ba7aefd3fa6b96c519a024907ec4b0203b673530bb6b1758bf00e81553cd503e"
BENCH_SHA = "3a282509e4728a94136fdc15b778c88b51252fcbb945536b0f3b583be3e3f7c7"
REFPROG_SHA = "884515c8440298c4aefc08b1a01829479145da75bc8c4fbb93d7f57a0182b7e1"
FOUR_SHA = "d3697f9cbf37a0d736a626f319098ad283e3a46f1161ad30823efdfb37314344"
PROBLEMS_SHA = "f4bbd22013d129ab8110466e673b49585766d048518778eff2f4c4a761591a1b"
GROUP_SUMMARY_SHA = {
    "ablation": "25b7fea1425f217cc30eb16c275d2f99ea0816159ffb5666d6bc3fe01cde6bdd",
    "basis": "6d2bf075a55953d2547945779d0a477aae0872f3c637d2eeb5acf7668dd7bf77",
    "default": "98207d7f4b5edbe1a6a5f02f9187e4f2e666a3d9aa2caf818836284dd5349f11",
    "local": "13faff955b73b0a2c42b5494f94ddfb3aecf52f1b396d2caa87d635fc0707033",
    "off": "577b2b6eddb2af51f3b2eaab28d275712b238f5f193524e2bb3fca3a62877be0",
    "on": "119b5f2bcee0c502a04bafe1f3b664083551fb04edbc407c05a03e1f3cd49db4",
    "previous": "778857209e035b5c06901545eb8a011c61f72f6fbdff685c0174a5b9ff43d06f",
}
REFERENCE_SUMMARY_SHA = "5e4e84d5c2ff38331a1d502e1b9adc42bbd308d034526905d638381cf2508cba"
EXPECTED_GROUP = {
    "default": {"mode": "default", "component": "vanish", "param": "not_passed"},
    "previous": {"mode": "on", "component": "discovery",
                 "param": {"discovery": True, "discovery_compose": True}},
    "off": {"mode": "off", "component": "vanish", "param": {"vanish": False}},
    "ablation": {"mode": "ablation", "component": "vanish",
                 "param": {"vanish": True, "vanish_constraints": False, "vanish_prune": False}},
    "local": {"mode": "local", "component": "vanish",
              "param": {"vanish": True, "vanish_constraints": False, "vanish_prune": True}},
    "basis": {"mode": "basis", "component": "vanish",
              "param": {"vanish": True, "vanish_constraints": True, "vanish_prune": False}},
    "on": {"mode": "on", "component": "vanish",
           "param": {"vanish": True, "vanish_constraints": True, "vanish_prune": True}},
}
ENTRANCE_ORDER = ["default", "off", "ablation", "local", "basis", "on", "previous", "reference"]
VARIANT_ORDER = ["original_run1", "original_run2", "rename", "scaled"]
TIME_BUDGET_S = 5.0
IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
OPS = (">=", "<=", "!=", "==", ">", "<", "=")


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def require_hash(path, expected, label):
    p = Path(path)
    if not p.is_file():
        raise ValueError("approved_file_missing:%s:%s" % (label, p))
    got = sha256_file(p)
    if got != expected:
        raise ValueError("sha_mismatch:%s expected=%s got=%s" % (label, expected, got))
    return got


def validate_out_path(out):
    p = Path(out)
    if p.exists():
        raise ValueError("output_exists_refuse_overwrite:%s" % p)
    if not p.parent.is_dir():
        raise ValueError("output_parent_missing:%s" % p.parent)
    return p


def validate_input_root(root):
    p = Path(root)
    if not p.is_dir():
        raise ValueError("input_root_not_dir:%s" % p)
    return p.resolve()


def expected_param_check(group, prereg):
    exp = EXPECTED_GROUP.get(group)
    if exp is None:
        raise ValueError("unknown_group:%s" % group)
    if not isinstance(prereg, dict) or prereg.get("mode") != exp["mode"] \
            or prereg.get("component") != exp["component"] \
            or prereg.get("component_param") != exp["param"] \
            or prereg.get("time_budget_s") != 5.0:
        raise ValueError("group_prereg_mismatch:%s" % group)
    return True


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def git_head(worktree):
    r = subprocess.run(["git", "-C", str(worktree), "rev-parse", "HEAD"],
                       capture_output=True, text=True, timeout=10)
    return r.stdout.strip() if r.returncode == 0 else None


# ---------------- 通用变体（无单题逻辑） ----------------

def vars_in_appearance_order(problem):
    seen, out = set(), []
    for token in IDENT_RE.findall(problem["goal"] + "\n" + "\n".join(problem["given"])):
        if token not in seen:
            seen.add(token)
            out.append(token)
    return out


def rename_variant(problem):
    """无捕获双射改名：新鲜名单字节名（原变量集外），按变量首次出现序
    的逆序分配，故不保序；多字符变量用 rN 新鲜名逆序分配。"""
    vars_ = vars_in_appearance_order(problem)
    if not vars_:
        raise ValueError("rename_no_variables_noop")
    if all(len(v) == 1 for v in vars_):
        fresh = [c for c in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
                 if c not in vars_][:len(vars_)]
        if len(fresh) < len(vars_):
            raise ValueError("rename_no_fresh_name")
        mapping = {v: fresh[len(vars_) - 1 - i] for i, v in enumerate(vars_)}
    else:
        mapping = {v: "r%d" % (len(vars_) - 1 - i) for i, v in enumerate(vars_)}
    def tr(text):
        return IDENT_RE.sub(lambda m: mapping.get(m.group(0), m.group(0)), text)
    return {"goal": tr(problem["goal"]),
            "given": [tr(g) for g in problem["given"]],
            "domain": problem["domain"]}, mapping


def split_comparison(expr):
    best = None
    for op in OPS:
        i = expr.find(op)
        if i >= 0 and (best is None or i < best[0] or (i == best[0] and len(op) > len(best[1]))):
            best = (i, op)
    if best is None:
        raise ValueError("comparison_op_not_found:%r" % expr)
    i, op = best
    return expr[:i], op, expr[i + len(op):]


def scaled_variant(problem, factor=Fraction(2)):
    """等价改写：目标与每个 given 原子的两边同乘同一正整数因子。"""
    if factor <= 0 or factor == 1:
        raise ValueError("scale_factor_must_be_positive_nontrivial")
    fs = str(factor.numerator) if factor.denominator == 1 else "(%s/%s)" % (factor.numerator, factor.denominator)

    def scale_atom(text):
        lhs, op, rhs = split_comparison(text)
        return "%s*(%s)%s%s*(%s)" % (fs, lhs, op, fs, rhs)

    return {"goal": scale_atom(problem["goal"]),
            "given": [scale_atom(g) for g in problem["given"]],
            "domain": problem["domain"]}


def cert_canonical_sha(cert):
    blob = json.dumps(cert, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


# ---------------- 各入口一次真实搜索（新进程） ----------------

def _stats_time_qsearch(stats):
    v = stats.get("time") if isinstance(stats, dict) else None
    return float(v) if isinstance(v, (int, float)) and not isinstance(v, bool) else None


def search_qsearch(bench, entrance, problem, worktree, mode, component):
    problem_full = {"goal": problem["goal"], "given": list(problem["given"]),
                    "domain": problem["domain"]}
    control = bench.make_control(mode, TIME_BUDGET_S, None, component=component)
    payload = bench.search_payload(problem_full, control)
    cmd = [sys.executable, "-B", str(bench.__file__), "--search-worker"]
    res = bench.run_process(cmd, cwd=worktree, worktree=worktree,
                            input_text=json.dumps(payload, ensure_ascii=False) + "\n",
                            timeout_s=TIME_BUDGET_S + 15.0)
    out = {"elapsed_s": res["elapsed_s"], "exit_code": res["exit_code"],
           "timed_out_process": res["timed_out"], "stats_time_s": None,
           "claimed": None, "cert_sha256_canonical": None, "reason": None, "verified": None}
    if res["timed_out"]:
        out.update(status="TIMEOUT", reason="search_worker_process_timeout")
        return out
    if res["exit_code"] != 0:
        out.update(status="ERROR", reason="search_worker_exit_%s" % res["exit_code"])
        return out
    result = bench._last_json_line(res["stdout"])
    if not isinstance(result, dict):
        out.update(status="ERROR", reason="search_worker_bad_output")
        return out
    status, substatus, cert = bench.classify_worker_result(result)
    stats = result.get("stats") or {}
    out["stats_time_s"] = _stats_time_qsearch(stats)
    out["reason"] = str(stats.get("reason") or substatus or "")[:300]
    if res["elapsed_s"] > TIME_BUDGET_S + 2.0 or (
            out["stats_time_s"] is not None and out["stats_time_s"] > TIME_BUDGET_S + 0.25):
        out.update(status="TIMEOUT",
                   reason="overtime wall_s=%.3f stats_time_s=%s" % (res["elapsed_s"], out["stats_time_s"]))
        return out
    if status != "CLAIMED" and isinstance(result, dict) and result.get("status") != "error" \
            and not bench._imports_ok(result.get("imports"), worktree):
        out.update(status="ERROR", reason="import_origin_outside_target")
        return out
    if status != "CLAIMED":
        out.update(status=status)
        return out
    if not bench._imports_ok(result.get("imports"), worktree):
        out.update(status="ERROR", reason="import_origin_outside_target")
        return out
    claimed = result.get("status")
    out["claimed"] = claimed
    out["cert_sha256_canonical"] = cert_canonical_sha(cert) if isinstance(cert, dict) else None
    outcome, _vres, _vseg = bench._run_verify_worker(problem_full, cert, claimed, worktree)
    out["verified"] = outcome
    if outcome == "verified":
        out.update(status="PROVED" if claimed == "proved" else "DISPROVED")
    else:
        out.update(status="VERIFY_FAILED", reason="verify_%s" % outcome)
    return out


def search_reference(refmod, problem, worktree):
    problem_full = {"goal": problem["goal"], "given": list(problem["given"]),
                    "domain": problem["domain"]}
    payload = refmod.search_payload(problem_full)
    cmd = [sys.executable, "-B", str(refmod.__file__), "--search-worker"]
    res = refmod.run_process(cmd, cwd=worktree, worktree=worktree,
                             input_text=json.dumps(payload, ensure_ascii=False) + "\n",
                             timeout_s=refmod.SEARCH_PROCESS_TIMEOUT_S)
    out = {"elapsed_s": res["elapsed_s"], "exit_code": res["exit_code"],
           "timed_out_process": res["timed_out"], "stats_time_s": None,
           "claimed": None, "cert_sha256_canonical": None, "reason": None, "verified": None}
    if res["timed_out"]:
        out.update(status="TIMEOUT", reason="search_worker_process_timeout")
        return out
    if res["exit_code"] != 0:
        out.update(status="ERROR", reason="search_worker_exit_%s" % res["exit_code"])
        return out
    result = refmod._last_json_line(res["stdout"])
    if not isinstance(result, dict):
        out.update(status="ERROR", reason="search_worker_bad_output")
        return out
    status, substatus, cert, claimed0 = refmod.classify_worker_result(result)
    stats = result.get("stats") or {}
    out["stats_time_s"] = refmod._stats_time_s(stats)
    out["reason"] = str(substatus or (stats.get("reason") if isinstance(stats, dict) else ""))[:300]
    if status != "ERROR" and refmod._is_overtime(res["elapsed_s"], out["stats_time_s"]):
        out.update(status="TIMEOUT",
                   reason="overtime wall_s=%.3f stats_time_s=%s" % (res["elapsed_s"], out["stats_time_s"]))
        return out
    if status != "ERROR" and not refmod._imports_ok(result.get("imports"), worktree):
        out.update(status="ERROR", reason="import_origin_outside_target")
        return out
    if status != "CLAIMED":
        out.update(status=status)
        return out
    claimed = result.get("status")
    out["claimed"] = claimed
    out["cert_sha256_canonical"] = cert_canonical_sha(cert) if isinstance(cert, dict) else None
    outcome, _vres, _vseg = refmod._run_verify_worker(problem_full, cert, claimed, worktree)
    out["verified"] = outcome
    if outcome == "verified":
        out.update(status="PROVED" if claimed == "proved" else "DISPROVED")
    else:
        out.update(status="VERIFY_FAILED", reason="verify_%s" % outcome)
    return out


# ---------------- 状态/断点 ----------------

def scope_fingerprint(cases, entrances):
    blob = json.dumps({"cases": cases, "entrances": entrances,
                       "sealed": SEALED_INPUT_SHA, "bench": BENCH_SHA,
                       "ref": REFPROG_SHA, "variants": VARIANT_ORDER},
                      sort_keys=True).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


def load_state(state_path, fingerprint):
    path = Path(state_path)
    done = {}
    if not path.exists():
        path.write_text(json.dumps({"state_header": fingerprint}, sort_keys=True) + "\n", encoding="utf-8")
        return done
    lines = path.read_text(encoding="utf-8").splitlines()
    if not lines:
        raise ValueError("state_file_empty:%s" % path)
    try:
        header = json.loads(lines[0])
    except Exception as exc:
        raise ValueError("state_header_corrupt:%s" % exc)
    if header.get("state_header") != fingerprint:
        raise ValueError("state_header_mismatch_refuse_resume_with_other_scope")
    valid_lines = [lines[0]]
    for line in lines[1:]:
        if not line.strip():
            continue
        try:
            rec = json.loads(line)
        except Exception:
            break  # 末尾写入中断的半行：丢弃并在续跑前重写文件
        key = (rec["case_id"], rec["entrance"], rec["variant"])
        if key in done:
            raise ValueError("state_duplicate_record:%r" % (key,))
        done[key] = rec
        valid_lines.append(line)
    if len(valid_lines) != len(lines):
        path.write_text("\n".join(valid_lines) + "\n", encoding="utf-8")
    return done


def append_state(state_path, record):
    with open(state_path, "a", encoding="utf-8") as fh:
        fh.write(json.dumps(record, ensure_ascii=False, sort_keys=True) + "\n")
        fh.flush()
        os.fsync(fh.fileno())


# ---------------- 自检 ----------------

def self_test():
    results = []

    def expect_reject(name, fn):
        try:
            fn()
        except Exception as e:
            results.append({"name": name, "outcome": "rejected_as_expected", "detail": str(e)[:200]})
            return
        results.append({"name": name, "outcome": "FAIL_not_rejected", "detail": ""})

    def expect_ok(name, fn, check=None):
        try:
            val = fn()
            ok = True if check is None else bool(check(val))
            results.append({"name": name, "outcome": "ok" if ok else "FAIL_check", "detail": str(val)[:200]})
        except Exception as e:
            results.append({"name": name, "outcome": "FAIL_exception", "detail": str(e)[:200]})

    with tempfile.TemporaryDirectory(prefix="o-search-selftest-") as td:
        p = Path(td) / "f.json"
        p.write_text("{}\n", encoding="utf-8")
        expect_reject("sha_mismatch_rejected", lambda: require_hash(p, "0" * 64, "selftest"))
        expect_reject("output_exists_rejected", lambda: validate_out_path(p))
        expect_reject("missing_input_root_rejected", lambda: validate_input_root(Path(td) / "nope"))
        expect_reject("scale_factor_one_rejected",
                      lambda: scaled_variant({"goal": "x>=0", "given": [], "domain": "real"}, Fraction(1)))
        expect_reject("rename_no_variables_rejected",
                      lambda: rename_variant({"goal": "1>=0", "given": [], "domain": "real"}))
        expect_reject("scaled_noncomparison_rejected",
                      lambda: scaled_variant({"goal": "x", "given": [], "domain": "real"}))
        state = Path(td) / "state.jsonl"
        load_state(state, "fp-one")
        expect_reject("state_scope_mismatch_rejected", lambda: load_state(state, "fp-other"))
    prob = {"goal": "a*b>=a+b-1", "given": ["a>=0", "b>=0"], "domain": "real"}
    expect_ok("rename_bijective_capture_avoiding_reverse",
              lambda: rename_variant(prob),
              lambda v: set(v[1].values()) == {"c", "d"} and not (set(v[1].values()) & {"a", "b"})
              and v[1]["a"] > v[1]["b"])
    expect_ok("scaled_all_atoms",
              lambda: scaled_variant(prob),
              lambda v: v["goal"].startswith("2*(") and all(g.startswith("2*(") for g in v["given"]))
    expect_ok("rename_then_scaled_compose",
              lambda: scaled_variant(rename_variant(prob)[0]),
              lambda v: v["goal"].startswith("2*("))
    passed = all(r["outcome"] in ("ok", "rejected_as_expected") for r in results)
    print(json.dumps({"self_test": "PASS" if passed else "FAIL", "results": results},
                     ensure_ascii=False, indent=2))
    return 0 if passed else 2


# ---------------- 主流程 ----------------

def solved(status):
    return status in ("PROVED", "DISPROVED")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--input-root", default=None)
    ap.add_argument("--out", default=None)
    ap.add_argument("--state-path", default=None,
                    help="断点状态 JSONL（系统临时目录）；缺省为 out 同目录 .state.jsonl")
    ap.add_argument("--sealed-input", default="/Users/pluto/math-direstimates/benchmarks/dir_sealed_o.json")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)
    if args.self_test:
        return self_test()
    if not args.input_root or not args.out:
        ap.error("--input-root 与 --out 必填（或 --self-test）")
    try:
        root = validate_input_root(args.input_root)
        out_path = validate_out_path(args.out)
        state_path = Path(args.state_path) if args.state_path else Path(str(out_path) + ".state.jsonl")
        if state_path.exists() and not state_path.is_file():
            raise ValueError("state_path_not_file:%s" % state_path)
        if not state_path.parent.is_dir():
            raise ValueError("state_parent_missing:%s" % state_path.parent)
        bench_path = root / "benchmarks/direction_benchmark.py"
        refprog_path = root / "benchmarks/direction_reference.py"
        require_hash(bench_path, BENCH_SHA, "direction_benchmark")
        require_hash(refprog_path, REFPROG_SHA, "direction_reference")
        require_hash(root / "benchmarks/four_transfer.py", FOUR_SHA, "four_transfer")
        require_hash(args.sealed_input, SEALED_INPUT_SHA, "sealed_input")
        for g, exp in GROUP_SUMMARY_SHA.items():
            require_hash(root / "results/directions/trials/o" / g / "summary.json", exp, "summary:" + g)
        require_hash(root / "results/directions/reference/o/summary.json", REFERENCE_SUMMARY_SHA, "reference_summary")
        bench = load_module("_o_search_benchmark", bench_path)
        refmod = load_module("_o_search_reference", refprog_path)

        def jload(p):
            return json.loads(Path(p).read_text(encoding="utf-8"))

        summaries = {g: jload(root / "results/directions/trials/o" / g / "summary.json")
                     for g in GROUP_SUMMARY_SHA}
        ref_summary = jload(root / "results/directions/reference/o/summary.json")
        entries, file_sha = bench.load_cases(args.sealed_input)
        if file_sha != SEALED_INPUT_SHA or bench.problems_sha256(entries) != PROBLEMS_SHA:
            raise ValueError("sealed_input_problems_sha_drift")
        sealed_problems = {}
        for e in entries:
            if e["problem"] is None:
                raise ValueError("invalid_case:%s" % e["case_id"])
            sealed_problems[e["case_id"]] = {"goal": e["problem"]["goal"],
                                             "given": list(e["problem"]["given"]),
                                             "domain": e["problem"]["domain"]}
        # 入口定义与冻结状态（不读键）
        entrances = {}
        frozen = {}
        snap_cache = {}
        for g in GROUP_SUMMARY_SHA:
            s = summaries[g]
            expected_param_check(g, s["preregistration"])
            if s["code"] != {"benchmark_sha256": BENCH_SHA, "four_transfer_sha256": FOUR_SHA}:
                raise ValueError("code_hashes_bad:%s" % g)
            tgt = s["target"]
            if tgt["path"] not in snap_cache:
                snap_cache[tgt["path"]] = bench.descent_snapshot(tgt["path"])
            if snap_cache[tgt["path"]] != tgt["descent_snapshot"] or tgt["head"] != git_head(tgt["path"]):
                raise ValueError("source_snapshot_bad:%s" % g)
            mode_key = list(s["runs"])[0]
            records = s["runs"][mode_key]
            if len(records) != 36 or {r["case_id"] for r in records} != set(sealed_problems):
                raise ValueError("case_set_bad:%s" % g)
            for r in records:
                if r["problem"] != sealed_problems[r["case_id"]]:
                    raise ValueError("problem_binding_bad:%s:%s" % (g, r["case_id"]))
            entrances[g] = {"kind": "qsearch", "worktree": tgt["path"],
                            "mode": s["preregistration"]["mode"],
                            "component": s["preregistration"]["component"],
                            "component_param": s["preregistration"]["component_param"]}
            frozen[g] = {r["case_id"]: r["status"] for r in records}
        rt = ref_summary["target"]
        if bench.descent_snapshot(rt["path"]) != rt["descent_snapshot"] or rt["head"] != git_head(rt["path"]):
            raise ValueError("reference_snapshot_bad")
        if ref_summary["code"] != {"direction_reference_sha256": REFPROG_SHA, "four_transfer_sha256": FOUR_SHA}:
            raise ValueError("reference_code_bad")
        ref_records = {r["case_id"]: r for r in ref_summary["records"]}
        if len(ref_records) != 36 or set(ref_records) != set(sealed_problems):
            raise ValueError("reference_case_set_bad")
        for cid, r in ref_records.items():
            if r["problem"] != sealed_problems[cid]:
                raise ValueError("reference_problem_binding_bad:%s" % cid)
        entrances["reference"] = {"kind": "unified", "worktree": rt["path"]}
        frozen["reference"] = {cid: r["status"] for cid, r in ref_records.items()}
        frozen_timeout_ids = sorted(c for c, st in frozen["reference"].items() if st == "TIMEOUT")

        diff_cases = sorted(c for c in sealed_problems
                            if len({solved(frozen[g][c]) for g in ENTRANCE_ORDER}) > 1)
        fingerprint = scope_fingerprint(diff_cases, ENTRANCE_ORDER)
        done = load_state(state_path, fingerprint)

        def variant_problem(cid, variant):
            base = sealed_problems[cid]
            if variant.startswith("original"):
                return dict(base), None
            if variant == "rename":
                return rename_variant(base)
            if variant == "scaled":
                return scaled_variant(base), "factor2_all_atoms"
            raise ValueError("unknown_variant:%s" % variant)

        missing = [(c, g, v) for c in diff_cases for g in ENTRANCE_ORDER for v in VARIANT_ORDER
                   if (c, g, v) not in done]
        print(json.dumps({"diff_cases": diff_cases, "entrances": ENTRANCE_ORDER,
                          "total_runs": len(diff_cases) * len(ENTRANCE_ORDER) * len(VARIANT_ORDER),
                          "already_done": len(done), "remaining": len(missing)}, ensure_ascii=False))
        for cid, gname, variant in missing:
            ent = entrances[gname]
            vprob, vinfo = variant_problem(cid, variant)
            print("[search-diagnosis] %s %s %s" % (cid, gname, variant), file=sys.stderr, flush=True)
            if ent["kind"] == "qsearch":
                res = search_qsearch(bench, gname, vprob, ent["worktree"], ent["mode"], ent["component"])
            else:
                res = search_reference(refmod, vprob, ent["worktree"])
            record = {"case_id": cid, "entrance": gname, "variant": variant,
                      "variant_problem": vprob, "variant_info": vinfo, **res}
            append_state(state_path, record)
            done[(cid, gname, variant)] = record

        records = [done[(c, g, v)] for c in diff_cases for g in ENTRANCE_ORDER for v in VARIANT_ORDER]
        per_combo = []
        discrepancies = []
        for cid in diff_cases:
            for gname in ENTRANCE_ORDER:
                by_variant = {v: done[(cid, gname, v)]["status"] for v in VARIANT_ORDER}
                fstatus = frozen[gname][cid]
                orig = [by_variant["original_run1"], by_variant["original_run2"]]
                if solved(fstatus):
                    reproduces = all(s == fstatus for s in orig)
                else:
                    reproduces = all(not solved(s) for s in orig)
                row = {"case_id": cid, "entrance": gname, "frozen_status": fstatus,
                       "diagnostic_statuses": by_variant,
                       "original_twice_reproduces_frozen": bool(reproduces),
                       "rename_solved": solved(by_variant["rename"]),
                       "scaled_solved": solved(by_variant["scaled"])}
                per_combo.append(row)
                if not reproduces:
                    discrepancies.append({"case_id": cid, "entrance": gname,
                                          "frozen_status": fstatus,
                                          "diagnostic_originals": orig})
        counts = Counter(r["status"] for r in records)
        diagnosis = {
            "schema": "direction-o-search-diagnosis/1",
            "layer": "diagnostic_only_not_formal_measurement",
            "protocol": {
                "sealed_input_sha256": SEALED_INPUT_SHA, "problems_sha256": PROBLEMS_SHA,
                "benchmark_sha256": BENCH_SHA, "reference_sha256": REFPROG_SHA,
                "four_transfer_sha256": FOUR_SHA, "time_budget_s_each": TIME_BUDGET_S,
                "qrep": False, "serial": True, "new_process_per_search": True,
                "unified_cache_passed": False, "best_of_selection": False,
                "key_read": False},
            "scope": {
                "diff_cases_derived_from_frozen_solved_status": diff_cases,
                "entrances": ENTRANCE_ORDER,
                "variants": VARIANT_ORDER,
                "rename": "capture-avoiding bijective fresh names, reversed assignment by first-appearance order",
                "scaled": "every goal/given atom both sides multiplied by 2",
                "frozen_reference_timeout_ids_preserved": frozen_timeout_ids,
                "frozen_reference_timeout_note": "diagnostic attempts below really run the unified entry on original/variants under the same process/overtime rules and record TIMEOUT when exceeded; they never overwrite or reinterpret the frozen TIMEOUT records"},
            "entrances": entrances,
            "frozen_statuses": {g: frozen[g] for g in ENTRANCE_ORDER},
            "records": records,
            "summary_per_case_entrance": per_combo,
            "discrepancies_original_twice_vs_frozen": discrepancies,
            "aggregate": {
                "total_runs": len(records),
                "status_counts": dict(counts),
                "combos_total": len(per_combo),
                "combos_original_twice_reproduce_frozen": sum(1 for r in per_combo if r["original_twice_reproduces_frozen"]),
                "by_entrance": {g: {"reproduces": sum(1 for r in per_combo if r["entrance"] == g and r["original_twice_reproduces_frozen"]),
                                     "total": sum(1 for r in per_combo if r["entrance"] == g)}
                                 for g in ENTRANCE_ORDER}},
            "notes": [
                "诊断层结果不升级正式分数；冻结单次测量分数以 score.json 为准。",
                "原题每入口两跑、改名一跑、等值缩放一跑全部如实列入 records，含失败/超时，不择优。",
                "新证书均已在对应目标树新进程对所搜变体独立重放，verified 字段逐条记录。",
                "普通统一入口每次全新搜索子进程，未传入缓存或引理库。"],
        }
        out_path.write_text(json.dumps(diagnosis, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
                            encoding="utf-8")
        print(json.dumps({"out": str(out_path), "total_runs": len(records),
                          "discrepancies": len(discrepancies)}, ensure_ascii=False))
        return 0
    except Exception as exc:
        print("SEARCH_DIAGNOSIS_FAILED: %s: %s" % (type(exc).__name__, exc), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
