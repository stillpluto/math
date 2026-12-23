#!/usr/bin/env python3
"""丢番图十题冻结测量器：原题转写、默认/--discover CLI、独立新进程重放。

不修改被测仓库、不硬编码任何证明结果、不启用 qrep（预设表示法）。
公式为 benchmarks/diophantine.json 原题的精确转写（见 PROBLEMS）；
与 verify 必须同题、同 domain、同 given，并与证书 goal/domain/given
及 kind/结论绑定；绑定或独立核验失败记 REJECTED，超时记 TIMEOUT，
其余失败记 FAILED，UNKNOWN 不计成功。结果落盘到全新 --out 目录
（已有非空目录拒绝覆盖）：meta.json（命令、源码/工作树散列）、
inputs/、certs/、logs/、summary.json。

源题库保护：运行前复算 benchmarks/diophantine.json 的 sha256 并与
EXPECTED_BENCH_SHA256 比对，不一致（题面漂移）即在测量前报错退出，
不创建输出、不调用搜索。默认模式的量化证书（{goal,given,domain,proof}
形状）在正常 CLI verify 之外，另以新进程 descent.qcheck.verify(...,
qrep=False) 复核；不通过记 REJECTED。基线版本与差异见
results/dioval/CHANGELOG_measurer.md（基线结果不覆盖、不重跑）。

用法示例：
  python3 benchmarks/diophantine_benchmark.py --repo /Users/pluto/math --out results/dioval/before/default
  python3 benchmarks/diophantine_benchmark.py --repo /Users/pluto/math --out results/dioval/before/discover --discover
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

# 原题转写说明（复用原 run_benchmark.py / run_discover.py，不得加提示）：
# - 普通式自由变量由搜索器隐式全称化（given 中出现的变量为参数）；
# - 存在量词明确写 exists；乘法用 *；两方向用 (A=>B) ∧ (B=>A)；
# - 第5题只能表达单步韦达替换，无法表达有限步迭代终止，故 formal_complete=False。
PROBLEMS = [
    {
        "id": 1, "domain": "integer",
        "given": ["a!=0 ∨ b!=0"],
        "goal": "((exists x: exists y: a*x+b*y=c) => gcd(a,b)|c) ∧ (gcd(a,b)|c => exists x: exists y: a*x+b*y=c)",
        "formal_complete": True, "note": "",
    },
    {
        "id": 2, "domain": "positive",
        "given": [],
        "goal": "((x^2+y^2=z^2) => exists d: exists m: exists n: (m>n ∧ gcd(m,n)=1 ∧ 2|(m-n-1) ∧ z=d*(m^2+n^2) ∧ ((x=d*(m^2-n^2) ∧ y=2*d*m*n) ∨ (x=2*d*m*n ∧ y=d*(m^2-n^2))))) ∧ ((exists d: exists m: exists n: (m>n ∧ gcd(m,n)=1 ∧ 2|(m-n-1) ∧ z=d*(m^2+n^2) ∧ ((x=d*(m^2-n^2) ∧ y=2*d*m*n) ∨ (x=2*d*m*n ∧ y=d*(m^2-n^2))))) => x^2+y^2=z^2)",
        "formal_complete": True, "note": "d、m、n 在 positive 域下为正整数；两条直角边允许交换（析取）；未额外添加本原等条件。作用域修正：第二方向必须为 ((exists d: exists m: exists n: (...)) => x^2+y^2=z^2)；初版误写为 (exists ...: (...) => ...) 解析为 Exists(Imp(...))，该次结果作废，修正后仅重跑本项（AST 已复核为 Imp(Exists(...), Eq)）。",
    },
    {
        "id": 3, "domain": "integer",
        "given": ["4|n-3"],
        "goal": "x^2+y^2!=n",
        "formal_complete": True, "note": "",
    },
    {
        "id": 4, "domain": "positive",
        "given": [],
        "goal": "x^4+y^4!=z^4",
        "formal_complete": True, "note": "",
    },
    {
        "id": 5, "domain": "positive",
        "given": ["x<=y", "y<=z", "x^2+y^2+z^2=3*x*y*z", "x!=1 ∨ y!=1 ∨ z!=1"],
        "goal": "(3*x*y-z>0) ∧ (3*x*y-z<z) ∧ (x^2+y^2+(3*x*y-z)^2=3*x*y*(3*x*y-z))",
        "formal_complete": False,
        "note": "仅测单步：展开 z'=3*x*y-z 的正性、严格变小与仍满足方程；原题的每步重排与有限步内到达(1,1,1)未在目标中表达。即使单步 PROVED，也不计入正式完全成功。",
    },
    {
        "id": 6, "domain": "positive",
        "given": ["is_prime(p)"],
        "goal": "((exists x: exists y: x^4+4*y^4=p) => p=5) ∧ ((p=5) => exists x: exists y: x^4+4*y^4=p) ∧ (forall x: forall y: ((p=5 ∧ x^4+4*y^4=p) => (x=1 ∧ y=1)))",
        "formal_complete": True, "note": "",
    },
    {
        "id": 7, "domain": "integer",
        "given": [],
        "goal": "y^2!=x^3+7",
        "formal_complete": True, "note": "",
    },
    {
        "id": 8, "domain": "integer",
        "given": ["is_prime(p)"],
        "goal": "((exists x: exists y: p=x^2+y^2) => (p=2 ∨ 4|(p-1))) ∧ ((p=2 ∨ 4|(p-1)) => exists x: exists y: p=x^2+y^2)",
        "formal_complete": True, "note": "",
    },
    {
        "id": 9, "domain": "positive",
        "given": ["forall t: D!=t^2"],
        "goal": "exists x: exists y: x^2-D*y^2=1",
        "formal_complete": True, "note": "D 非完全平方用 forall t: D!=t^2，在 positive 域下表达。",
    },
    {
        "id": 10, "domain": "natural",
        "given": [],
        "goal": "exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n",
        "formal_complete": True, "note": "natural 域为非负整数，a、b、c、d 可为零。",
    },
]

MEASURER_VERSION = "dioval-2-bench-hash+qrep-false"
# 源题库文件散列（main@518dd25 的 benchmarks/diophantine.json）。
# 题面若漂移必须先停机并同步复核 PROBLEMS 转写，不得静默继续测量。
EXPECTED_BENCH_SHA256 = "365eee89d2bb21c9db39c6738217d3c551800f7972674a0df1cc34c5494e7a00"

PARSE_HINTS = ("无法识别", "这里需要", "需要比较", "多余", "不支持", "未知函数",
               "公式", "量词", "括号", "指数必须", "请使用", "请检查", "不能再",
               "拒绝", "过长", "变量", "多字符", "需要选择", "整除关系")


def _text(v):
    if v is None:
        return ""
    if isinstance(v, bytes):
        return v.decode("utf-8", "replace")
    return v


def run_cmd(cmd, cwd, env, timeout_s, input_text=None):
    start = time.monotonic()
    try:
        r = subprocess.run(cmd, cwd=str(cwd), env=env, timeout=timeout_s, input=input_text,
                           capture_output=True, text=True, encoding="utf-8", errors="replace")
        return {"elapsed_s": round(time.monotonic() - start, 3), "exit_code": r.returncode,
                "stdout": r.stdout or "", "stderr": r.stderr or "", "timed_out": False}
    except subprocess.TimeoutExpired as e:
        return {"elapsed_s": round(time.monotonic() - start, 3), "exit_code": None,
                "stdout": _text(e.stdout), "stderr": _text(e.stderr), "timed_out": True}


def normalize_given(value):
    """证书 given 可能是换行字符串（量化入口）或列表（旧入口），统一为列表。"""
    if value is None:
        return []
    if isinstance(value, str):
        return value.splitlines() if value else []
    if isinstance(value, (list, tuple)):
        return [str(x) for x in value]
    return [str(value)]


def cert_kind_conclusion(data):
    """返回 (kind, conclusion)，conclusion 为 'proved'/'disproved'/None。"""
    if not isinstance(data, dict):
        return None, None
    proof = data.get("proof")
    if isinstance(proof, dict):
        kind = proof.get("kind")
        if kind in ("proved", "roots"):
            return kind, "proved"
        if kind == "counterexample":
            return kind, "disproved"
        if isinstance(kind, str) and kind:
            return kind, None
    method = data.get("method")
    if method == "WITNESS":
        return "WITNESS", "disproved"
    if isinstance(method, str) and method:
        return method, "proved"
    schema = data.get("schema")
    if isinstance(schema, str) and schema:
        return schema, "proved"
    return None, None


def is_quantified_cert_data(data):
    """量化证书形状：键恰为 {goal,given,domain,proof} 且 proof.kind 为已知种类。"""
    if not isinstance(data, dict) or set(data) != {"goal", "given", "domain", "proof"}:
        return False
    proof = data.get("proof")
    return isinstance(proof, dict) and proof.get("kind") in ("proved", "counterexample", "roots")


QREP_FALSE_WORKER = r"""
import json, sys
d = json.loads(sys.stdin.read())
from descent.qcheck import verify
try:
    with open(d["certificate_path"], encoding="utf-8") as f:
        cert = json.load(f)
    ok = verify(d["goal"], cert, given=d["given"], domain=d["domain"], qrep=False)
    print(json.dumps({"ok": ok is True}))
except Exception as e:
    print(json.dumps({"ok": False, "error": type(e).__name__ + ":" + str(e)[:500]}))
"""


def build_qrep_false_cmd():
    return ["python3", "-B", "-c", QREP_FALSE_WORKER]


def qrep_false_ok(qr):
    if qr is None or qr.get("timed_out") or qr.get("exit_code") != 0:
        return False
    lines = [ln for ln in (qr.get("stdout") or "").splitlines() if ln.strip()]
    if not lines:
        return False
    try:
        return json.loads(lines[-1]).get("ok") is True
    except (ValueError, AttributeError):
        return False


def binding_reasons(data, prob):
    """证书须与原题同 goal、同 domain、同 given（归一化后逐项相等）。"""
    if not isinstance(data, dict):
        return ["certificate_not_object"]
    reasons = []
    if data.get("goal") != prob["goal"]:
        reasons.append("goal_mismatch")
    if data.get("domain") != prob["domain"]:
        reasons.append("domain_mismatch")
    if normalize_given(data.get("given")) != list(prob["given"]):
        reasons.append("given_mismatch")
    return reasons


def cert_info(path, prob=None, out_dir=None):
    info = {"path": str(path), "exists": path.is_file()}
    if out_dir is not None:
        try:
            info["relpath"] = path.relative_to(out_dir).as_posix()
        except ValueError:
            info["relpath"] = path.name
    if not info["exists"]:
        info.update({"binding_matches": False, "binding_reasons": ["certificate_missing"],
                     "conclusion": None, "certificate_kind": None, "quantified": False})
        return info
    data_bytes = path.read_bytes()
    info["bytes"] = len(data_bytes)
    info["sha256"] = hashlib.sha256(data_bytes).hexdigest()
    try:
        cert = json.loads(data_bytes.decode("utf-8"))
    except Exception as e:  # 证书不可解析时如实记录，不冒充成功
        info["json_error"] = str(e)
        info.update({"binding_matches": False, "binding_reasons": ["certificate_unparseable"],
                     "conclusion": None, "certificate_kind": None, "quantified": False})
        return info
    if isinstance(cert, dict):
        info["keys"] = sorted(cert.keys())
        info["schema"] = cert.get("schema")
        info["domain"] = cert.get("domain")
        info["goal_field"] = cert.get("goal")
        info["given_field"] = cert.get("given")
        info["given_normalized"] = normalize_given(cert.get("given"))
        info["method"] = cert.get("method")
        proof = cert.get("proof")
        if isinstance(proof, dict):
            info["proof_kind"] = proof.get("kind") or proof.get("rule")
        info["quantified"] = is_quantified_cert_data(cert)
    kind, conclusion = cert_kind_conclusion(cert)
    info["certificate_kind"] = kind
    info["conclusion"] = conclusion
    if prob is not None:
        reasons = binding_reasons(cert, prob)
        info["binding_reasons"] = reasons
        info["binding_matches"] = not reasons
    else:
        info["binding_reasons"] = []
        info["binding_matches"] = True
    return info


def verify_conclusion(stdout):
    if "反例成立" in stdout:
        return "disproved"
    if "命题成立" in stdout:
        return "proved"
    return None


def prove_conclusion(stdout):
    if "已核验反例" in stdout or "已核验反例。" in stdout:
        return "disproved"
    if "反例成立" in stdout and "已证明" not in stdout:
        return "disproved"
    if "已证明并核验" in stdout or "已证明" in stdout:
        return "proved"
    return None


def classify_result(prob, pr, cinfo, vr, qr=None):
    """vr 为 None 表示未跑 verify；qr 为默认量化证书的 qrep=False 附加复验结果。"""
    if pr.get("timed_out"):
        return "TIMEOUT", "prove_timeout"
    if pr.get("exit_code") == 0:
        if not cinfo.get("exists"):
            return "FAILED", "prove_exit0_but_no_certificate"
        if cinfo.get("json_error"):
            return "REJECTED", "certificate_unparseable"
        if not cinfo.get("binding_matches", False):
            return "REJECTED", "certificate_binding_mismatch"
        conclusion = cinfo.get("conclusion")
        if conclusion is None:
            return "REJECTED", "certificate_kind_unknown"
        if vr is None:
            return "FAILED", "missing_verify"
        if vr.get("timed_out"):
            return "TIMEOUT", "verify_timeout"
        if vr.get("exit_code") != 0:
            return "REJECTED", "verify_rejected"
        vout = vr.get("stdout") or ""
        if "核验通过" not in vout:
            return "REJECTED", "verify_conclusion_mismatch"
        if verify_conclusion(vout) != conclusion:
            return "REJECTED", "verify_conclusion_mismatch"
        pconcl = prove_conclusion(pr.get("stdout") or "")
        if pconcl is not None and pconcl != conclusion:
            return "REJECTED", "prove_conclusion_mismatch"
        if qr is not None:
            if qr.get("timed_out"):
                return "TIMEOUT", "verify_qrep_false_timeout"
            if not qrep_false_ok(qr):
                return "REJECTED", "qrep_false_rejected"
        if conclusion == "disproved":
            return "DISPROVED", "prove+verify_exit0_counterexample"
        return "PROVED", "prove+verify_exit0"
    stdout = pr.get("stdout") or ""
    stderr = pr.get("stderr") or ""
    if pr.get("exit_code") == 1 and ("UNKNOWN" in stdout or "未能证明" in stdout
                                     or "未找到证明" in stdout or "深度" in stdout):
        return "UNKNOWN", "prove_exit1_unknown"
    if pr.get("exit_code") == 2 and any(h in (stderr + stdout) for h in PARSE_HINTS):
        return "FAILED", "prove_exit2_parse_or_unsupported"
    return "FAILED", f"prove_exit_{pr.get('exit_code')}"


def build_prove_cmd(prob, mode, cert_path):
    cmd = ["python3", "-B", "-m", "descent", "prove"]
    if mode == "discover":
        cmd.append("--discover")
    cmd += [prob["goal"], "--domain", prob["domain"]]
    for g in prob["given"]:
        cmd += ["--given", g]
    cmd += ["--proof", str(cert_path)]
    return cmd


def build_verify_cmd(prob, mode, cert_path):
    cmd = ["python3", "-B", "-m", "descent", "verify"]
    if mode == "discover":
        cmd.append("--discover")
    cmd += [prob["goal"]]
    for g in prob["given"]:
        cmd += ["--given", g]
    cmd += ["--domain", prob["domain"], str(cert_path)]
    return cmd


def file_sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def worktree_hashes(repo):
    """被测源码散列：descent/**/*.py + benchmarks/diophantine.json。"""
    files = {}
    descent = repo / "descent"
    if descent.is_dir():
        for p in sorted(descent.rglob("*.py")):
            if p.is_file():
                files[p.relative_to(repo).as_posix()] = file_sha256(p)
    bench = repo / "benchmarks" / "diophantine.json"
    if bench.is_file():
        files[bench.relative_to(repo).as_posix()] = file_sha256(bench)
    digest = hashlib.sha256()
    for rel in sorted(files):
        digest.update(rel.encode("utf-8") + b"\0" + files[rel].encode("ascii") + b"\n")
    return digest.hexdigest(), files


def git_info(repo):
    info = {"repo_head": None, "repo_branch": None,
            "repo_status_porcelain": [], "repo_clean": None}
    try:
        head = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"],
                              capture_output=True, text=True, timeout=10)
        if head.returncode == 0:
            info["repo_head"] = head.stdout.strip() or None
        branch = subprocess.run(["git", "-C", str(repo), "rev-parse", "--abbrev-ref", "HEAD"],
                                capture_output=True, text=True, timeout=10)
        if branch.returncode == 0:
            info["repo_branch"] = branch.stdout.strip() or None
        status = subprocess.run(["git", "-C", str(repo), "status", "--porcelain"],
                                capture_output=True, text=True, timeout=10)
        if status.returncode == 0:
            lines = [ln for ln in status.stdout.splitlines() if ln.strip()]
            info["repo_status_porcelain"] = lines
            info["repo_clean"] = (not lines)
    except (OSError, subprocess.SubprocessError):
        pass
    return info


def _default_repo():
    here = Path(__file__).resolve().parent.parent
    if (here / "descent").is_dir():
        return here
    if (Path.cwd() / "descent").is_dir():
        return Path.cwd().resolve()
    return here


def main(argv=None):
    ap = argparse.ArgumentParser(description="丢番图十题冻结测量（默认/--discover CLI，不启用 qrep）")
    ap.add_argument("--repo", default=None, help="仓库工作树根（含 descent/ 与 benchmarks/diophantine.json）")
    ap.add_argument("--out", default=None, help="输出目录（须不存在或为空；非空拒绝覆盖）")
    ap.add_argument("--discover", action="store_true", help="使用 --discover 实际 CLI（prove 与独立 verify 同旗标）")
    ap.add_argument("--timeout", type=int, default=90, help="每题 prove/verify 外部超时秒数（默认 90）")
    ap.add_argument("--only", default=None, help="逗号分隔题号子集（调试用；summary 如实记录所选集）")
    args = ap.parse_args(argv)
    if args.timeout <= 0:
        ap.error("--timeout 须为正数")
    mode = "discover" if args.discover else "default"
    repo = Path(args.repo).expanduser().resolve() if args.repo else _default_repo()
    if args.out:
        out = Path(args.out).expanduser().resolve()
    else:
        out = (repo / "results" / "dioval" / mode).resolve()
    # --out 拒覆盖：非空目录或普通文件一律拒绝，且不做任何写入/子进程调用。
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        print(f"ERROR: --out 已存在，拒绝覆盖: {out}", file=sys.stderr)
        return 2
    bench_path = repo / "benchmarks" / "diophantine.json"
    if not (repo / "descent").is_dir() or not bench_path.is_file():
        print(f"ERROR: --repo 不是含 descent/ 与 benchmarks/diophantine.json 的工作树: {repo}",
              file=sys.stderr)
        return 2
    try:
        bench = json.loads(bench_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as e:
        print(f"ERROR: 无法读取 {bench_path}: {e}", file=sys.stderr)
        return 2
    bench_by_id = {item["id"]: item for item in bench}
    if sorted(bench_by_id) != [p["id"] for p in PROBLEMS] or sorted(bench_by_id) != list(range(1, 11)):
        print(f"ERROR: benchmarks/diophantine.json 题号与转写不一致: {sorted(bench_by_id)}",
              file=sys.stderr)
        return 2
    # 源题库文件散列保护：仅按题号绑定不足以发现题面漂移；散列不符时
    # 在创建输出与调用搜索之前报错退出（--out 拒覆盖检查已在此之前完成）。
    bench_sha = file_sha256(bench_path)
    if bench_sha != EXPECTED_BENCH_SHA256:
        print(f"ERROR: 源题库散列漂移，拒绝测量: {bench_path} actual={bench_sha} "
              f"expected={EXPECTED_BENCH_SHA256}", file=sys.stderr)
        return 2
    only_ids = None
    if args.only:
        try:
            only_ids = {int(x) for x in args.only.split(",") if x.strip()}
        except ValueError:
            print(f"ERROR: --only 不是题号列表: {args.only}", file=sys.stderr)
            return 2
        if not only_ids or not only_ids <= set(range(1, 11)):
            print(f"ERROR: --only 超出 1..10: {args.only}", file=sys.stderr)
            return 2
    selected = [p for p in PROBLEMS if only_ids is None or p["id"] in only_ids]

    out.mkdir(parents=True, exist_ok=True)
    cert_dir = out / "certs"
    log_dir = out / "logs"
    input_dir = out / "inputs"
    for d in (cert_dir, log_dir, input_dir):
        d.mkdir(parents=True, exist_ok=True)

    env = dict(os.environ)
    env["PYTHONHASHSEED"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    ginfo = git_info(repo)
    tree_hash, source_files = worktree_hashes(repo)
    script_path = Path(__file__).resolve()
    script_sha = file_sha256(script_path) if script_path.is_file() else None
    bench_sha = file_sha256(bench_path)

    meta = {
        "kind": "diophantine_frozen_measurement",
        "measurer_version": MEASURER_VERSION,
        "mode": mode,
        "discover": bool(args.discover),
        "qrep": False,
        "experimental_qrep": False,
        "repo": str(repo),
        "bench_file": str(bench_path),
        "bench_sha256": bench_sha,
        "bench_sha256_expected": EXPECTED_BENCH_SHA256,
        "benchmark_script": str(script_path),
        "benchmark_script_sha256": script_sha,
        "source_sha256": script_sha,
        "worktree_hash": tree_hash,
        "worktree_hash_scope": "descent/**/*.py + benchmarks/diophantine.json, sorted relative paths",
        "source_file_sha256": source_files,
        "timeout_s_per_call": args.timeout,
        "env_extra": {"PYTHONHASHSEED": "0", "PYTHONDONTWRITEBYTECODE": "1"},
        "argv": [str(script_path)] + list(sys.argv[1:] if argv is None else argv),
        "selected_ids": [p["id"] for p in selected],
        "started_at_unix": int(time.time()),
        **ginfo,
    }
    (out / "meta.json").write_text(
        json.dumps(meta, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    summary = {
        "repo": str(repo),
        "bench_file": str(bench_path),
        "bench_sha256_expected": EXPECTED_BENCH_SHA256,
        "measurer_version": MEASURER_VERSION,
        "mode": mode,
        "discover": bool(args.discover),
        "qrep": False,
        "experimental_qrep": False,
        "timeout_s_per_call": args.timeout,
        "env_extra": {"PYTHONHASHSEED": "0", "PYTHONDONTWRITEBYTECODE": "1"},
        "repo_head": ginfo["repo_head"],
        "repo_branch": ginfo["repo_branch"],
        "repo_clean": ginfo["repo_clean"],
        "worktree_hash": tree_hash,
        "benchmark_script_sha256": script_sha,
        "bench_sha256": bench_sha,
        "meta_file": "meta.json",
        "selected_ids": [p["id"] for p in selected],
        "results": [],
    }

    def flush():
        (out / "summary.json").write_text(
            json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    flush()
    for prob in selected:
        qid = prob["id"]
        entry_input = {
            "id": qid,
            "name": bench_by_id[qid].get("name"),
            "original_statement": bench_by_id[qid].get("statement"),
            "domain": prob["domain"],
            "given": list(prob["given"]),
            "goal": prob["goal"],
            "formal_complete_expression": prob["formal_complete"],
            "note": prob["note"],
            "mode": mode,
        }
        (input_dir / f"q{qid:02d}.json").write_text(
            json.dumps(entry_input, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        cert_path = cert_dir / f"q{qid:02d}.proof.json"
        prove_cmd = build_prove_cmd(prob, mode, cert_path)
        print(f"[q{qid}] prove start mode={mode} domain={prob['domain']} goal={prob['goal']}", flush=True)
        pr = run_cmd(prove_cmd, repo, env, args.timeout)
        (log_dir / f"q{qid:02d}.prove.stdout.txt").write_text(pr["stdout"], encoding="utf-8")
        (log_dir / f"q{qid:02d}.prove.stderr.txt").write_text(pr["stderr"], encoding="utf-8")
        cinfo = cert_info(cert_path, prob, out_dir=out)

        entry = {
            "id": qid,
            "name": bench_by_id[qid].get("name"),
            "original_statement": bench_by_id[qid].get("statement"),
            "domain": prob["domain"],
            "given": list(prob["given"]),
            "goal": prob["goal"],
            "formal_complete_expression": prob["formal_complete"],
            "note": prob["note"],
            "mode": mode,
            "input_file": f"inputs/q{qid:02d}.json",
            "prove_cmd": prove_cmd,
            "prove_exit_code": pr["exit_code"],
            "prove_elapsed_s": pr["elapsed_s"],
            "prove_timed_out": pr["timed_out"],
            "prove_stdout": pr["stdout"],
            "prove_stderr": pr["stderr"],
            "certificate": cinfo,
        }
        vr = None
        # 独立新进程 verify：仅当 prove 退出 0 且证书文件存在时运行，
        # 与 prove 同旗标、同原题（goal/given/domain）；绑定不符也照跑并记 REJECTED。
        if not pr["timed_out"] and pr["exit_code"] == 0 and cinfo["exists"]:
            verify_cmd = build_verify_cmd(prob, mode, cert_path)
            entry["verify_cmd"] = verify_cmd
            print(f"[q{qid}] verify start", flush=True)
            vr = run_cmd(verify_cmd, repo, env, args.timeout)
            (log_dir / f"q{qid:02d}.verify.stdout.txt").write_text(vr["stdout"], encoding="utf-8")
            (log_dir / f"q{qid:02d}.verify.stderr.txt").write_text(vr["stderr"], encoding="utf-8")
            entry.update({
                "verify_exit_code": vr["exit_code"],
                "verify_elapsed_s": vr["elapsed_s"],
                "verify_timed_out": vr["timed_out"],
                "verify_stdout": vr["stdout"],
                "verify_stderr": vr["stderr"],
                "verify_conclusion": verify_conclusion(vr["stdout"] or ""),
            })
        qr = None
        # 默认模式量化证书附加门：正常 CLI verify（默认 qrep=True）之外，
        # 再以新进程 qcheck(qrep=False) 复核；discover 模式 CLI verify 已是
        # qrep=False，不重复。旧形状证书（elementary 等）不适用此门。
        if mode == "default" and vr is not None and vr["exit_code"] == 0 \
                and cinfo.get("quantified") and cinfo.get("binding_matches"):
            qr_cmd = build_qrep_false_cmd()
            entry["verify_qrep_false_cmd"] = qr_cmd
            print(f"[q{qid}] verify qrep=False start", flush=True)
            payload = {"goal": prob["goal"], "given": "\n".join(prob["given"]),
                       "domain": prob["domain"], "certificate_path": str(cert_path)}
            qr = run_cmd(qr_cmd, repo, env, args.timeout, input_text=json.dumps(payload))
            (log_dir / f"q{qid:02d}.verify_qrep_false.stdout.txt").write_text(
                qr["stdout"], encoding="utf-8")
            (log_dir / f"q{qid:02d}.verify_qrep_false.stderr.txt").write_text(
                qr["stderr"], encoding="utf-8")
            entry.update({
                "verify_qrep_false_exit_code": qr["exit_code"],
                "verify_qrep_false_elapsed_s": qr["elapsed_s"],
                "verify_qrep_false_timed_out": qr["timed_out"],
                "verify_qrep_false_stdout": qr["stdout"],
                "verify_qrep_false_stderr": qr["stderr"],
                "verify_qrep_false_ok": qrep_false_ok(qr),
            })
        status, substatus = classify_result(prob, pr, cinfo, vr, qr)
        entry["conclusion"] = cinfo.get("conclusion") if status in ("PROVED", "DISPROVED") else None
        if cinfo.get("binding_reasons"):
            entry["certificate_binding_reasons"] = cinfo["binding_reasons"]
        entry["status"] = status
        entry["substatus"] = substatus
        entry["counts_toward_formal_success"] = bool(
            status == "PROVED" and prob["formal_complete"])
        summary["results"] = [e for e in summary["results"] if e["id"] != qid] + [entry]
        summary["results"].sort(key=lambda e: e["id"])
        flush()
        print(f"[q{qid}] done status={status} ({substatus}) prove={pr['elapsed_s']}s "
              f"verify={entry.get('verify_elapsed_s')}", flush=True)

    tally = {}
    for e in summary["results"]:
        tally[e["status"]] = tally.get(e["status"], 0) + 1
    summary["tally"] = tally
    summary["proved_raw"] = tally.get("PROVED", 0)
    summary["proved_formal_complete"] = sum(
        1 for e in summary["results"] if e["counts_toward_formal_success"])
    summary["disproved"] = tally.get("DISPROVED", 0)
    summary["unknown"] = tally.get("UNKNOWN", 0)
    flush()
    print(json.dumps({"mode": mode, "tally": tally, "proved_raw": summary["proved_raw"],
                      "proved_formal_complete": summary["proved_formal_complete"],
                      "disproved": summary["disproved"]},
                     ensure_ascii=False), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
