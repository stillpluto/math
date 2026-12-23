#!/usr/bin/env python3
"""同限等式投影对照（eqcontrol）复现脚本。

在临时目录从 bb901e2 归档重建三棵树：
  baseline = bb901e2
  construct = bb901e2 + results/directions/repro/construct-v1.patch（原版）
  eq = construct + results/eqcontrol/eqcontrol-v1.patch（本对照臂）
然后按冻结 N 协议（每题 5 秒、qrep=False）串行运行各臂，逐题在
独立子进程中只输出 case_id 与计数/状态（不打印题面），已证证书
另存 certs/ 并用 baseline 树 qcheck 在新子进程独立重放。

臂定义（目标树 / prove 参数）：
  default  baseline  prove 默认值
  off      construct constructive=False
  local    construct constructive=True, joint=True, products=False
  eqproj   eq        local 参数 + constructive_eqproj=True（至多 3 组，
                     每组按 len(chain) 计候选，与原 _joint_proof 一致）
  eqproj1  eq        同上但至多 1 组（同全局上限单组分区；空生成只记
                     eqproj_no_tuple 拒收，不扣节点/候选/尝试，完整正文
                     搜索不受 0.75 秒生成片逐调用约束，故非严格同额）

用法（仓库根目录）：
  python3 -B results/eqcontrol/run_eqcontrol.py --self-test
  python3 -B results/eqcontrol/run_eqcontrol.py
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import pathlib
import subprocess
import sys
import tarfile
import tempfile
import time

BB901 = "bb901e245fb03c52ed1dd4b73ad8a2d57221bfae"
SEALED_SHA256 = "77d7c183ade12504b3c7f639bcf9348463b1845786cb1f3d3ead82afb2e8fa6f"
VERIFIER_FILES = ["descent/qcheck.py", "descent/whitelist.py",
                  "descent/frozen.py"]
ARM_ORDER = ["default", "off", "local", "eqproj", "eqproj1"]
ARM_TREE = {"default": "baseline", "off": "construct", "local": "construct",
            "eqproj": "eq", "eqproj1": "eq"}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: pathlib.Path) -> str:
    return sha256_bytes(path.read_bytes())


def norm_given(given) -> str:
    return "\n".join(given) if isinstance(given, list) else given


def arm_kwargs(arm: str) -> dict:
    if arm == "default":
        return {}
    if arm == "off":
        return {"constructive": False}
    if arm == "local":
        return {"constructive": True, "constructive_joint": True,
                "constructive_products": False}
    if arm == "eqproj":
        return {"constructive": True, "constructive_joint": True,
                "constructive_products": False, "constructive_eqproj": True}
    if arm == "eqproj1":
        return {"constructive": True, "constructive_joint": True,
                "constructive_products": False, "constructive_eqproj": True,
                "constructive_eqproj_max_tuples": 1}
    raise ValueError(f"unknown arm {arm}")


def stats_subset(stats: dict) -> dict:
    cons = stats.get("constructive") or {}
    keep = ["attempts", "cone_calls", "pivots", "rejected", "reasons",
            "local_successes", "proved", "intersected_successes",
            "final_verified", "in_pool", "evidence_kind", "mode", "modes",
            "sources", "eqproj", "eqproj_attempts", "eqproj_tuples_generated",
            "eqproj_tuples_tried", "eqproj_reasons", "eqproj_success_index",
            "eqproj_max_tuples"]
    return {
        "nodes": stats.get("nodes"), "candidates": stats.get("candidates"),
        "exists_nodes": stats.get("exists_nodes"),
        "reason": stats.get("reason"), "reasons": stats.get("reasons"),
        "constructive": {k: cons.get(k) for k in keep if k in cons},
    }


# ---------------- worker（在目标树子进程中运行） ----------------

def run_worker(args) -> int:
    tree = str(pathlib.Path(args.tree).resolve())
    sys.path.insert(0, tree)
    cases = json.loads(pathlib.Path(args.cases).read_text())
    case = cases[args.index]
    out = {"case_id": case["case_id"], "arm": args.arm}
    try:
        from descent.qsearch import prove
        import descent.qsearch as qs
        out["imported_from_tree"] = qs.__file__.startswith(tree)
        start = time.monotonic()
        result = prove(case["goal"], norm_given(case.get("given", "")),
                       case["domain"],
                       time_budget=args.time_budget, qrep=False,
                       **arm_kwargs(args.arm))
        out["elapsed_s"] = round(time.monotonic() - start, 6)
        out["status"] = result["status"]
        out["stats"] = stats_subset(result["stats"])
        cert = result.get("certificate")
        if cert is not None:
            out["cert_sha256"] = sha256_bytes(
                json.dumps(cert, sort_keys=True, ensure_ascii=False)
                .encode())
            if args.cert_out:
                p = pathlib.Path(args.cert_out)
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(json.dumps(cert, ensure_ascii=False, indent=1))
    except Exception as exc:  # 只记类型名，不回显可能含题面的消息
        out["status"] = "error"
        out["error_type"] = type(exc).__name__
    pathlib.Path(args.out).write_text(json.dumps(out, ensure_ascii=False))
    return 0


def run_replay(args) -> int:
    tree = str(pathlib.Path(args.tree).resolve())
    sys.path.insert(0, tree)
    cases = json.loads(pathlib.Path(args.cases).read_text())
    case = next(c for c in cases if c["case_id"] == args.case_id)
    cert = json.loads(pathlib.Path(args.cert).read_text())
    out = {"case_id": args.case_id, "replay_ok": False}
    try:
        from descent.qcheck import verify
        out["replay_ok"] = verify(case["goal"], cert,
                                  norm_given(case.get("given", "")),
                                  case["domain"], qrep=False) is True
    except Exception as exc:
        out["error_type"] = type(exc).__name__
    pathlib.Path(args.out).write_text(json.dumps(out, ensure_ascii=False))
    return 0


SYNTHETIC = [
    # 混合合取：等式钉死 x,y 后序义务成为恒等，eqproj 应在第 0 组成功。
    ("synthetic-mixed-ok",
     "forall a b. exists x y. x + y = a + b & x - y = a - b "
     "& x + y >= a + b & x - y <= a - b", "", "integer", "proved"),
    # 等式见证不满足序义务：完整正文必须失败，不得只证等式子集。
    ("synthetic-mixed-fail",
     "forall a. exists x. x = a & x >= a + 1", "", "integer", "unknown"),
    # 纯等式：eqproj 拒收非混合正文，原 _joint_proof 路径仍可证。
    ("synthetic-pure-eq",
     "forall a b. exists x y. x + y = a + b & x - y = a - b", "",
     "integer", "proved"),
]


def run_synthetic(args) -> int:
    tree = str(pathlib.Path(args.tree).resolve())
    sys.path.insert(0, tree)
    from descent.qsearch import prove
    from descent.qcheck import verify
    rows = []
    for name, goal, given, domain, expect in SYNTHETIC:
        result = prove(goal, given, domain, time_budget=5.0, qrep=False,
                       constructive=True, constructive_joint=True,
                       constructive_products=False, constructive_eqproj=True)
        cons = result["stats"].get("constructive") or {}
        replay_ok = None
        if result.get("certificate") is not None:
            replay_ok = verify(goal, result["certificate"], given, domain,
                               qrep=False) is True
        rows.append({"case": name, "status": result["status"],
                     "expected": expect, "replay_ok": replay_ok,
                     "eqproj_attempts": cons.get("eqproj_attempts"),
                     "eqproj_success_index": cons.get("eqproj_success_index"),
                     "eqproj_reasons": cons.get("eqproj_reasons"),
                     "mode": cons.get("mode")})
        print(name, result["status"], "replay", replay_ok,
              "eqatt", cons.get("eqproj_attempts"),
              "idx", cons.get("eqproj_success_index"))
    ok = all(r["status"] == r["expected"] and r["replay_ok"] in (True, None)
             for r in rows)
    print("SELF-TEST", "PASS" if ok else "FAIL")
    return 0 if ok else 1


# ---------------- parent（重建三棵树并串行测量） ----------------

def build_trees(repo: pathlib.Path, root: pathlib.Path) -> dict:
    trees = {}
    for name in ("baseline", "construct", "eq"):
        dest = root / name
        dest.mkdir(parents=True)
        blob = subprocess.run(
            ["git", "-C", str(repo), "archive", BB901],
            check=True, stdout=subprocess.PIPE).stdout
        with tarfile.open(fileobj=io.BytesIO(blob)) as tf:
            tf.extractall(dest)  # git archive 自有树，无外部输入
        trees[name] = dest

    def apply(tree: pathlib.Path, patch: pathlib.Path):
        subprocess.run(["patch", "-p1", "-d", str(tree)], check=True,
                       stdin=open(patch, "rb"))

    construct_patch = repo / "results/directions/repro/construct-v1.patch"
    eq_patch = repo / "results/eqcontrol/eqcontrol-v1.patch"
    apply(trees["construct"], construct_patch)
    apply(trees["eq"], construct_patch)
    apply(trees["eq"], eq_patch)
    return trees


def tree_hashes(trees: dict) -> dict:
    out = {}
    for name, tree in trees.items():
        entry = {f: sha256_file(tree / f) for f in VERIFIER_FILES}
        entry["descent/qjoint.py"] = sha256_file(tree / "descent/qjoint.py")
        entry["descent/qsearch.py"] = sha256_file(tree / "descent/qsearch.py")
        out[name] = entry
    return out


def self_test(repo: pathlib.Path) -> int:
    with tempfile.TemporaryDirectory(prefix="eqcontrol-selftest-") as tmp:
        trees = build_trees(repo, pathlib.Path(tmp))
        hashes = tree_hashes(trees)
        same_qcheck = len({hashes[t]["descent/qcheck.py"]
                            for t in hashes}) == 1
        same_qjoint = (hashes["construct"]["descent/qjoint.py"]
                       == hashes["eq"]["descent/qjoint.py"])
        print("verifier-identical", same_qcheck, "qjoint-identical",
              same_qjoint)
        if not (same_qcheck and same_qjoint):
            return 1
        r = subprocess.run([sys.executable, "-B", str(pathlib.Path(__file__)),
                            "--synthetic", "--tree", str(trees["eq"])],
                           cwd=str(trees["eq"]))
        return r.returncode


def measure(repo: pathlib.Path, cases_path: pathlib.Path,
            out_dir: pathlib.Path, time_budget: float, arms, keep_tmp):
    sealed_sha = sha256_file(cases_path)
    if sealed_sha != SEALED_SHA256:
        raise SystemExit(f"sealed sha mismatch: {sealed_sha}")
    case_ids = [c["case_id"] for c in json.loads(cases_path.read_text())]
    tmp_obj = None
    if keep_tmp:
        tmp_root = pathlib.Path(tempfile.mkdtemp(prefix="eqcontrol-"))
    else:
        tmp_obj = tempfile.TemporaryDirectory(prefix="eqcontrol-")
        tmp_root = pathlib.Path(tmp_obj.name)
    try:
        trees = build_trees(repo, tmp_root)
        hashes = tree_hashes(trees)
        script = str(pathlib.Path(__file__).resolve())
        records = []
        for arm in arms:
            tree = trees[ARM_TREE[arm]]
            for idx, cid in enumerate(case_ids):
                rec_path = tmp_root / f"rec-{arm}-{idx}.json"
                cert_path = (out_dir / "certs" / arm
                             / f"{cid}.proof.json")
                cmd = [sys.executable, "-B", script, "--worker",
                       "--tree", str(tree), "--arm", arm,
                       "--cases", str(cases_path), "--index", str(idx),
                       "--out", str(rec_path),
                       "--time-budget", str(time_budget)]
                cmd += ["--cert-out", str(cert_path)]
                subprocess.run(cmd, check=True, cwd=str(tree), timeout=120)
                rec = json.loads(rec_path.read_text())
                rec["tree"] = ARM_TREE[arm]
                records.append(rec)
                print(arm, cid, rec["status"], rec.get("elapsed_s"))
        # 独立重放：baseline 树 qcheck（与各树核验器散列已核对一致）
        for rec in records:
            if rec["status"] == "proved" and rec.get("cert_sha256"):
                cert = (out_dir / "certs" / rec["arm"]
                        / f"{rec['case_id']}.proof.json")
                rep_path = tmp_root / f"rep-{rec['arm']}-{rec['case_id']}.json"
                subprocess.run(
                    [sys.executable, "-B", script, "--replay",
                     "--tree", str(trees["baseline"]),
                     "--cases", str(cases_path), "--case-id",
                     rec["case_id"], "--cert", str(cert),
                     "--out", str(rep_path)],
                    check=True, cwd=str(trees["baseline"]), timeout=60)
                rec["replay_ok_baseline"] = \
                    json.loads(rep_path.read_text())["replay_ok"]
            else:
                rec["replay_ok_baseline"] = None
        summary = {}
        for arm in arms:
            rows = [r for r in records if r["arm"] == arm]
            summary[arm] = {
                "proved": [r["case_id"] for r in rows
                           if r["status"] == "proved"],
                "proved_replay_ok": sum(
                    1 for r in rows if r.get("replay_ok_baseline") is True),
                "disproved": [r["case_id"] for r in rows
                              if r["status"] == "disproved"],
                "unknown": sum(1 for r in rows if r["status"] == "unknown"),
                "error": sum(1 for r in rows if r["status"] == "error"),
                "max_elapsed_s": max((r.get("elapsed_s") or 0) for r in rows),
                "total_elapsed_s": round(
                    sum(r.get("elapsed_s") or 0 for r in rows), 6),
            }
        data = {
            "protocol": {"time_budget_s": time_budget, "qrep": False,
                         "arms": arms, "arm_order": ARM_ORDER,
                         "serial": True, "cases": len(case_ids)},
            "inputs": {"sealed_file": str(cases_path),
                       "sealed_sha256": sealed_sha,
                       "baseline": BB901,
                       "construct_patch_sha256": sha256_file(
                           repo / "results/directions/repro/construct-v1.patch"),
                       "eqcontrol_patch_sha256": sha256_file(
                           repo / "results/eqcontrol/eqcontrol-v1.patch")},
            "tree_hashes": hashes,
            "summary": summary,
            "records": records,
            "tmp_root": str(tmp_root) if keep_tmp else "(deleted)",
        }
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "data.json").write_text(
            json.dumps(data, ensure_ascii=False, indent=1))
        print(json.dumps(summary, ensure_ascii=False))
        print("data:", out_dir / "data.json")
        return 0
    finally:
        if tmp_obj is not None:
            tmp_obj.cleanup()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=None)
    ap.add_argument("--cases", default=None)
    ap.add_argument("--out-dir", default=None)
    ap.add_argument("--time-budget", type=float, default=5.0)
    ap.add_argument("--arms", default=",".join(ARM_ORDER))
    ap.add_argument("--keep-tmp", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--worker", action="store_true")
    ap.add_argument("--replay", action="store_true")
    ap.add_argument("--synthetic", action="store_true")
    ap.add_argument("--tree", default=None)
    ap.add_argument("--arm", default=None)
    ap.add_argument("--index", type=int, default=0)
    ap.add_argument("--case-id", default=None)
    ap.add_argument("--cert", default=None)
    ap.add_argument("--cert-out", default=None)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    if args.worker:
        return run_worker(args)
    if args.replay:
        return run_replay(args)
    if args.synthetic:
        return run_synthetic(args)
    repo = (pathlib.Path(args.repo).resolve() if args.repo
            else pathlib.Path(__file__).resolve().parents[2])
    if args.self_test:
        return self_test(repo)
    cases_path = (pathlib.Path(args.cases) if args.cases
                  else repo / "benchmarks/dir_sealed_n.json")
    out_dir = (pathlib.Path(args.out_dir) if args.out_dir
               else repo / "results/eqcontrol")
    arms = [a for a in args.arms.split(",") if a]
    bad = [a for a in arms if a not in ARM_ORDER]
    if bad:
        raise SystemExit(f"unknown arms: {bad}")
    return measure(repo, cases_path, out_dir, args.time_budget, arms,
                   args.keep_tmp)


if __name__ == "__main__":
    raise SystemExit(main())
