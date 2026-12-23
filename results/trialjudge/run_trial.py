"""trialjudge 可复现测量入口（assignment #4，仅预注册+烟测阶段交付）。

正式模式：逐臂逐题串行首跑 6 臂（顺序见 preregistration.json），沿用公开 N
预算（time_budget=5s、qrep=False、整数预算不传走各树默认值），题单为 JSON
数组 [{id, goal, given, domain}]。不接受任何键参数；全部臂落盘后写
freeze.json，再在 main 树逐证书新进程 qcheck.verify(qrep=False) 重放。

烟测模式（--smoke）：只跑自拟 smoke_cases.json 的 main_default 臂。
六臂烟测（--smoke-all，assignment #13）：自拟 smoke6_cases.json 跑全部
6 臂（树/投影参数由命令行给入，走与正式模式完全相同的预检与重放）。

退出码：0=全部臂已落盘并完成 main 重放（臂内 ERROR/TIMEOUT 等坏状态已
记录单列，不重试）；2=预检不符/散列不符/代码漂移/缺 summary，已中止。
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent  # trialjudge 工作树根（main 基线 b3f6d42 检出）
PREREG = HERE / "preregistration.json"
SMOKE_CASES = HERE / "smoke_cases.json"
SMOKE6_CASES = HERE / "smoke6_cases.json"
JUDGE_MEASURER = ROOT / "benchmarks" / "direction_benchmark.py"
MAIN_HEAD_EXPECT = "b3f6d42522c5a1ea47a26be982ff0892b20707b5"
FORMAL_N = 18
VERIFY_TIMEOUT_S = 30.0
TARGET_ENV = "DIRECTION_BENCHMARK_TARGET_ROOT"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git_out(tree: Path, *args: str) -> str:
    r = subprocess.run(["git", "-C", str(tree), *args],
                       capture_output=True, text=True, timeout=20)
    return r.stdout.strip() if r.returncode == 0 else ""


def load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def env_for(tree: Path) -> dict:
    env = dict(os.environ)
    env.pop("PYTHONPATH", None)
    env.pop(TARGET_ENV, None)
    env.pop("FOUR_TRANSFER_TARGET_ROOT", None)
    env["PYTHONHASHSEED"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONPATH"] = str(Path(tree).resolve())
    env[TARGET_ENV] = str(Path(tree).resolve())
    return env


def target_preflight(tree: Path) -> dict:
    """在目标树子进程内读取 prove() 签名默认值与生效整数预算常量。"""
    code = (
        "import inspect, json, descent.qsearch as q\n"
        "sig = inspect.signature(q.prove)\n"
        "p = sig.parameters\n"
        "print(json.dumps({\n"
        " 'node_budget': p['node_budget'].default,\n"
        " 'witness_budget': p['witness_budget'].default,\n"
        " 'exists_arg_default': p['exists_budget'].default,\n"
        " 'quantifier_arg_default': p['quantifier_budget'].default,\n"
        " 'time_budget_default': p['time_budget'].default,\n"
        " 'qrep_default': p['qrep'].default,\n"
        " 'exists_effective': getattr(q, '_DEFAULT_EXIST_CANDIDATES', None),\n"
        " 'quantifier_effective': getattr(q, '_DEFAULT_QUANTIFIER_NODES', None),\n"
        " 'params': sorted(p.keys()),\n"
        "}))\n"
    )
    r = subprocess.run([sys.executable, "-B", "-c", code], cwd=str(tree),
                       env=env_for(tree), capture_output=True, text=True,
                       timeout=60)
    if r.returncode != 0:
        raise RuntimeError("preflight_fail:%s:%s" % (tree, r.stderr[-500:]))
    line = [ln for ln in r.stdout.splitlines() if ln.strip()][-1]
    sig = json.loads(line)
    sig.update({
        "tree": str(Path(tree).resolve()),
        "head": git_out(tree, "rev-parse", "HEAD") or None,
        "status_sha256": hashlib.sha256(
            git_out(tree, "status", "--porcelain").encode()).hexdigest(),
        "status_porcelain": git_out(tree, "status", "--porcelain"),
    })
    return sig


def check_effective(sig: dict, expected: dict, label: str, problems: list) -> None:
    got = {
        "node_budget": sig.get("node_budget"),
        "witness_budget": sig.get("witness_budget"),
        "exists_budget": sig.get("exists_effective"),
        "quantifier_budget": sig.get("quantifier_effective"),
    }
    for key, want in expected.items():
        if got.get(key) != want:
            problems.append("effective_budget_mismatch:%s:%s want=%r got=%r"
                            % (label, key, want, got.get(key)))
    if sig.get("qrep_default") is not False:
        problems.append("qrep_default_not_false:%s" % label)


def run_arm(out_root: Path, arm: dict, measurer: Path, cases: Path,
            expect_sha: str, time_budget: float) -> dict:
    arm_out = out_root / arm["arm"]
    cmd = [sys.executable, "-B", str(measurer),
           "--cases", str(cases), "--expect-input-sha256", expect_sha,
           "--worktree", str(Path(arm["tree"]).resolve()),
           "--out", str(arm_out), "--time-budget", str(time_budget),
           "--component", arm["component"], "--mode", arm["mode"]]
    print("[trialjudge] arm %s: %s" % (arm["arm"], " ".join(cmd)),
          file=sys.stderr, flush=True)
    r = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True,
                       timeout=3600)
    (out_root / ("%s.stdout.txt" % arm["arm"])).write_text(
        r.stdout or "", encoding="utf-8")
    (out_root / ("%s.stderr.txt" % arm["arm"])).write_text(
        r.stderr or "", encoding="utf-8")
    summary = arm_out / "summary.json"
    entry = {"arm": arm["arm"], "cmd": cmd, "exit_code": r.returncode,
             "summary_path": str(summary),
             "summary_sha256": sha256_file(summary) if summary.is_file() else None,
             "counts": None, "problems": []}
    if not summary.is_file():
        entry["problems"].append("summary_missing")
        return entry
    data = json.loads(summary.read_text(encoding="utf-8"))
    entry["counts"] = data.get("counts")
    entry["problems"] = data.get("problems") or []
    entry["target_head"] = (data.get("target") or {}).get("head")
    entry["descent_combined_sha256"] = (
        (data.get("target") or {}).get("descent_snapshot") or {}).get(
            "combined_sha256")
    return entry


def resolve_cert(arm_out: Path, record: dict) -> Path | None:
    cert = record.get("certificate") or {}
    if not cert:
        return None  # 无证书记录（如 UNKNOWN）绝不兜底错配同臂其他题证书
    rel = cert.get("path")
    if rel:
        for cand in (arm_out / rel, Path(rel)):
            if Path(cand).is_file():
                return Path(cand)
    # 兜底：certs 目录内按 case 文件名找（测量器固定命名 <case>.proof.json）
    hits = sorted(arm_out.glob("certs/**/*.proof.json"))
    safe = "".join(c if c.isalnum() or c in "-_" else "_"
                   for c in str(record.get("case_id", "")))[:80]
    for h in hits:
        if h.name == safe + ".proof.json":
            return h
    return None


def claim_of(record: dict) -> str | None:
    if record.get("claimed") in ("proved", "disproved"):
        return record["claimed"]
    kind = (record.get("certificate") or {}).get("kind")
    return {"prove": "proved", "proved": "proved",
            "counterexample": "disproved",
            "disproved": "disproved"}.get(kind)


def replay_main(out_root: Path, arms: list[dict], main_tree: Path,
                judge_measurer: Path) -> list[dict]:
    """冻结后在 main 树逐证书新进程 qcheck.verify(qrep=False) 重放。"""
    results = []
    for arm in arms:
        arm_out = out_root / arm["arm"]
        summary = json.loads((arm_out / "summary.json").read_text(
            encoding="utf-8"))
        mode = arm["mode"]
        for record in (summary.get("runs") or {}).get(mode, []):
            cert_path = resolve_cert(arm_out, record)
            if cert_path is None:
                continue
            claimed = claim_of(record)
            base = {"arm": arm["arm"], "case_id": record.get("case_id"),
                    "cert_path": str(cert_path.relative_to(out_root)),
                    "cert_sha256": sha256_file(cert_path),
                    "claimed": claimed,
                    "target_tree_status": record.get("status")}
            if claimed is None or record.get("problem") is None:
                base.update(main_verify_status="SKIPPED",
                            reason="claimed_or_problem_missing")
                results.append(base)
                continue
            problem = record["problem"]
            cert = json.loads(cert_path.read_text(encoding="utf-8"))
            payload = {"goal": problem["goal"], "given": list(problem["given"]),
                       "domain": problem["domain"], "cert": cert,
                       "claimed": claimed}
            cmd = [sys.executable, "-B", str(judge_measurer), "--verify-worker"]
            t0 = time.monotonic()
            try:
                r = subprocess.run(
                    cmd, cwd=str(main_tree), env=env_for(main_tree),
                    input=json.dumps(payload, ensure_ascii=False) + "\n",
                    capture_output=True, text=True, timeout=VERIFY_TIMEOUT_S)
                elapsed = round(time.monotonic() - t0, 3)
                out_line = None
                for ln in (r.stdout or "").splitlines():
                    try:
                        out_line = json.loads(ln)
                    except Exception:
                        continue
                if r.returncode != 0 or not isinstance(out_line, dict):
                    base.update(main_verify_status="ERROR",
                                reason="worker_exit_%s" % r.returncode,
                                elapsed_s=elapsed)
                elif out_line.get("status") == "verified":
                    imports = out_line.get("imports") or {}
                    root = str(Path(main_tree).resolve())
                    ok = bool(imports) and all(
                        str(Path(p).resolve()).startswith(root + os.sep)
                        or str(Path(p).resolve()) == root
                        for p in imports.values())
                    base.update(
                        main_verify_status="verified" if ok else "import_outside_main",
                        reason="" if ok else "imports_outside_main",
                        imports=imports, elapsed_s=elapsed)
                else:
                    base.update(main_verify_status="rejected",
                                reason=str(out_line.get("reason")
                                           or out_line.get("error") or "")[:300],
                                elapsed_s=elapsed)
            except subprocess.TimeoutExpired:
                base.update(main_verify_status="timeout",
                            reason="verify_timeout_gt_%ss" % VERIFY_TIMEOUT_S)
            results.append(base)
    return results


def write_freeze(out_root: Path, arms: list[dict], manifest: dict) -> dict:
    files = {}
    for arm in arms:
        arm_out = out_root / arm["arm"]
        for p in sorted(arm_out.rglob("*")):
            if p.is_file():
                files[str(p.relative_to(out_root))] = sha256_file(p)
    freeze = {"schema": "trialjudge-freeze/1",
              "preregistration_sha256": manifest["preregistration_sha256"],
              "input_file_sha256": manifest["input_file_sha256"],
              "arms": [a["arm"] for a in arms],
              "files": files,
              "note": "本文件写成之后才允许开键比较；散列复核见 compare.py"}
    (out_root / "freeze.json").write_text(
        json.dumps(freeze, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8")
    return freeze


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cases", default=None,
                    help="正式题单 JSON 数组 [{id,goal,given,domain}]（正式模式必填）")
    ap.add_argument("--expect-input-sha256", default=None,
                    help="冻结题单文件 sha256（正式模式必填）")
    ap.add_argument("--out", required=True, help="新建或空的输出目录")
    ap.add_argument("--main-tree", default="/Users/pluto/math")
    ap.add_argument("--construct-tree", default=None,
                    help="bb901e2+construct-v1+修订补丁的目标树（正式模式必填）")
    ap.add_argument("--construct-measurer", default=None,
                    help="构造树专用测量器路径（缺省用本树 b3f6d42 测量器）")
    ap.add_argument("--projection-tree", default=None,
                    help="bb901e2+construct-v1+等式投影补丁的目标树（正式模式必填）")
    ap.add_argument("--projection-mode", default=None,
                    help="投影臂 mode（正式模式必填，交付补丁冻结后传入）")
    ap.add_argument("--projection-component", default=None,
                    help="投影臂 component（正式模式必填）")
    ap.add_argument("--projection-measurer", default=None,
                    help="投影补丁专用测量器路径（缺省用本树测量器）")
    ap.add_argument("--time-budget", type=float, default=5.0)
    ap.add_argument("--smoke", action="store_true",
                    help="烟测：仅 main_default + 自拟 smoke_cases.json")
    ap.add_argument("--smoke-all", action="store_true",
                    help="六臂烟测：自拟 smoke6_cases.json + 须给 construct/projection 树与投影 mode/component")
    args = ap.parse_args(argv)

    problems: list[str] = []
    prereg = json.loads(PREREG.read_text(encoding="utf-8"))
    prereg_sha = sha256_file(PREREG)
    judge_sha = sha256_file(JUDGE_MEASURER)
    if judge_sha != prereg["measurer"]["sha256"]:
        problems.append("judge_measurer_sha_mismatch:%s" % judge_sha)

    main_tree = Path(args.main_tree).resolve()
    if git_out(main_tree, "rev-parse", "HEAD") != MAIN_HEAD_EXPECT:
        problems.append("main_tree_head_not_b3f6d42:%s"
                        % git_out(main_tree, "rev-parse", "HEAD"))

    out = Path(args.out).expanduser().resolve()
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        problems.append("out_must_be_new_or_empty:%s" % out)
        print("ABORT: " + "; ".join(problems), file=sys.stderr)
        return 2
    out.mkdir(parents=True, exist_ok=True)

    if args.smoke:
        cases = SMOKE_CASES
        expect_sha = sha256_file(cases)
        arms = [{"arm": "main_default", "tree": main_tree,
                 "mode": "default", "component": "portfolio",
                 "measurer": JUDGE_MEASURER}]
        kind = "smoke"
    else:
        kind = "smoke6" if args.smoke_all else "formal"
        if kind == "formal":
            if not args.cases or not args.expect_input_sha256:
                problems.append("formal_requires_cases_and_expect_input_sha256")
            if float(args.time_budget) != 5.0:
                problems.append("formal_time_budget_must_be_5.0")
        if not args.construct_tree:
            problems.append("formal_requires_construct_tree")
        if not args.projection_tree or not args.projection_mode \
                or not args.projection_component:
            problems.append("formal_requires_projection_tree_mode_component")
        if kind == "smoke6":
            cases = SMOKE6_CASES
            expect_sha = sha256_file(cases)
        else:
            cases = Path(args.cases).resolve() if args.cases else None
            expect_sha = args.expect_input_sha256 or ""
        if cases is not None and cases.is_file():
            if sha256_file(cases) != expect_sha:
                problems.append("input_sha_mismatch")
        elif cases is not None:
            problems.append("cases_missing:%s" % cases)
        arms = []
        if main_tree and args.construct_tree:
            construct_tree = Path(args.construct_tree).resolve()
            construct_measurer = Path(args.construct_measurer).resolve() \
                if args.construct_measurer else JUDGE_MEASURER
            arms = [
                {"arm": "main_default", "tree": main_tree, "mode": "default",
                 "component": "portfolio", "measurer": JUDGE_MEASURER},
                {"arm": "main_discovery", "tree": main_tree, "mode": "on",
                 "component": "discovery", "measurer": JUDGE_MEASURER},
                {"arm": "construct_off", "tree": construct_tree, "mode": "off",
                 "component": "constructive", "measurer": construct_measurer},
                {"arm": "construct_ablation", "tree": construct_tree,
                 "mode": "ablation", "component": "constructive",
                 "measurer": construct_measurer},
                {"arm": "construct_local", "tree": construct_tree,
                 "mode": "local", "component": "constructive",
                 "measurer": construct_measurer},
            ]
            if args.projection_tree and args.projection_mode \
                    and args.projection_component:
                proj_measurer = Path(args.projection_measurer).resolve() \
                    if args.projection_measurer else JUDGE_MEASURER
                arms.append({"arm": "eq_projection",
                             "tree": Path(args.projection_tree).resolve(),
                             "mode": args.projection_mode,
                             "component": args.projection_component,
                             "measurer": proj_measurer})

    # 题单归一核对（正式模式须恰 18 条、id 唯一、结构合法）
    judge_mod = load_module("_trialjudge_judge_measurer", JUDGE_MEASURER)
    input_info = {}
    if cases is not None and Path(cases).is_file():
        entries, file_sha = judge_mod.load_cases(str(cases))
        input_info = {"file_sha256": file_sha,
                      "problems_sha256": judge_mod.problems_sha256(entries),
                      "n": len(entries),
                      "n_valid": sum(1 for e in entries
                                     if e["problem"] is not None)}
        if kind == "formal":
            if len(entries) != FORMAL_N:
                problems.append("formal_cases_n_not_18:%d" % len(entries))
            if input_info["n_valid"] != len(entries):
                problems.append("formal_cases_have_invalid_entries")
    else:
        file_sha = None

    # 投影臂映射预检：所选测量器须接受 mode/component（禁止自由透传）
    proj_param = None
    for arm in arms:
        if arm["arm"] == "eq_projection":
            try:
                pmod = load_module("_trialjudge_proj_measurer",
                                   Path(arm["measurer"]))
                proj_param = pmod.component_param_of(arm["mode"],
                                                     arm["component"])
            except Exception as exc:
                problems.append("projection_mode_component_rejected:%s" % exc)

    # 每棵唯一目标树预检 + 生效预算核对
    expected_eff = prereg["budgets_public_n"]["effective_defaults_main_b3f6d42"]
    preflights = {}
    for tree in sorted({str(a["tree"]) for a in arms}):
        try:
            sig = target_preflight(Path(tree))
            preflights[tree] = sig
            want_keys = ("node_budget", "witness_budget",
                         "exists_budget", "quantifier_budget")
            check_effective(sig, {k: expected_eff[k] for k in want_keys},
                            tree, problems)
        except Exception as exc:
            problems.append("preflight_error:%s" % str(exc)[:300])

    # 目标树签名须接受该臂测量器映射的全部 prove 参数（防错树静默全 ERROR）
    for arm in arms:
        if arm["mode"] == "default":
            continue
        sig = preflights.get(str(arm["tree"]))
        if sig is None:
            continue
        try:
            amod = load_module("_trialjudge_measurer_" + arm["arm"],
                               Path(arm["measurer"]))
            param = amod.component_param_of(arm["mode"], arm["component"])
            need = set(param) if isinstance(param, dict) else {arm["component"]}
        except Exception as exc:
            problems.append("arm_param_unresolved:%s:%s" % (arm["arm"], exc))
            continue
        missing = sorted(need - set(sig.get("params") or []))
        if missing:
            problems.append("target_tree_lacks_params:%s:%s"
                            % (arm["arm"], ",".join(missing)))

    manifest = {
        "schema": "trialjudge-run-manifest/1",
        "kind": kind,
        "preregistration_sha256": prereg_sha,
        "judge_measurer_sha256": judge_sha,
        "input_file_sha256": file_sha,
        "input": input_info,
        "time_budget_s": float(args.time_budget),
        "qrep": False,
        "integer_budgets_passed": {k: None for k in
                                   ("node_budget", "witness_budget",
                                    "exists_budget", "quantifier_budget")},
        "arms_planned": [{k: str(v) for k, v in a.items()} for a in arms],
        "projection_component_param": proj_param,
        "preflights": preflights,
        "preflight_problems": list(problems),
        "started_note": "run_trial.py formal/smoke; 无键参数",
    }
    (out / "manifest.json").write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8")
    if problems:
        print("ABORT preflight: " + "; ".join(problems), file=sys.stderr)
        (out / "ABORT.json").write_text(json.dumps(
            {"problems": problems}, ensure_ascii=False, indent=2),
            encoding="utf-8")
        return 2

    arm_entries = []
    for arm in arms:
        entry = run_arm(out, arm, Path(arm["measurer"]), Path(cases),
                        expect_sha, float(args.time_budget))
        arm_entries.append(entry)
        fatal = [p for p in entry["problems"]
                 if (p.get("status") if isinstance(p, dict) else None)
                 in ("INPUT_SHA_MISMATCH", "CODE_DRIFT")]
        if entry.get("summary_sha256") is None or fatal:
            manifest["outcome"] = "ABORTED_DURING_ARMS"
            manifest["arm_entries"] = arm_entries
            (out / "manifest.json").write_text(
                json.dumps(manifest, ensure_ascii=False, indent=2) + "\n",
                encoding="utf-8")
            print("ABORT during arms at %s" % arm["arm"], file=sys.stderr)
            return 2

    freeze = write_freeze(out, arms, manifest)
    manifest["freeze_file"] = "freeze.json"
    manifest["freeze_files"] = len(freeze["files"])

    replay = replay_main(out, arms, main_tree, JUDGE_MEASURER)
    (out / "replay_main.json").write_text(
        json.dumps({"schema": "trialjudge-replay-main/1",
                    "main_tree": str(main_tree),
                    "main_head": MAIN_HEAD_EXPECT,
                    "n_certs": len(replay),
                    "n_verified": sum(1 for r in replay
                                      if r["main_verify_status"] == "verified"),
                    "results": replay}, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8")
    manifest["replay_main"] = {
        "n_certs": len(replay),
        "n_verified": sum(1 for r in replay
                          if r["main_verify_status"] == "verified")}
    manifest["arm_entries"] = arm_entries
    manifest["outcome"] = "COMPLETED_ARMS_AND_REPLAY"
    (out / "manifest.json").write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8")
    print(json.dumps({"outcome": manifest["outcome"], "kind": kind,
                      "counts": {e["arm"]: e["counts"] for e in arm_entries},
                      "replay_main": manifest["replay_main"]},
                     ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
