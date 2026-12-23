"""普通统一入口独立对照测量器（只测量，不求解；无任何求解策略）。

目的：回答“普通用户经主干既有公开统一入口是否已能解出这些纯代数题”，
避免把后续 qsearch 实验的进步误记为系统在该基线上的全新能力。本测量器
只加一个固定入口，不改旧测量器，也不向搜索传递任何题外信息：

- 每题一个全新搜索子进程，严格加载 ``--worktree`` 目标树，调用
  ``descent.unified.prove_unified(goal, "\\n".join(given), domain,
  time_budget=5.0)``；除时间预算外全用该函数既有默认参数（默认层级、
  无引理库/提示/轨迹）。``prove_unified`` 无 qrep 参数：其量化路线调用
  ``qsearch.prove`` 时取该函数默认 ``qrep=False``；本测量器另禁止载入
  ``qrep_experiment``、并拒绝 stats 中 qrep 已尝试的结果。
- 搜索声称 proved/disproved 并带证书时，证书先落盘留痕，再由另一个
  全新核验子进程以原始 goal/given/domain 独立重放：恒用目标树
  ``descent.proofcheck.verify``；仅当证书是 kind 形（proved/
  counterexample/roots）时另恒加 ``descent.qcheck.verify(...,
  qrep=False)``，两者都通过才计 PROVED/DISPROVED。普通 rule 形证书
  （含 rule=counterexample 的反例）不走 qcheck（其形状本就要求 kind），
  避免套用 qsearch 专用分类误判普通证书。
- 主进程纯检查（不作数学判断）：证书字段集、形状与声称真值配对、
  goal/domain 精确绑定、given 列表拼接后精确绑定；绑定或配对不符记
  VERIFY_FAILED（证书仍落盘）。
- 状态分列：PROVED/DISPROVED（声称+独立重放通过）；UNKNOWN（程序常规
  未解出）；REJECTED（程序以 “拒绝…” 为由的 unknown）；ERROR（子进程
  异常/退出非 0/坏输出/导入越界/协议矛盾，含 worker 报的依赖导入错误，
  子状态保留异常名）；TIMEOUT（搜索子进程超过进程上限，或墙钟/stat
  自报时间超过 5 秒预算容差）；VERIFY_FAILED（绑定/配对不符或独立核验
  拒绝/超时/坏输出）；INVALID_CASE（题单条目不合规）；
  INPUT_SHA_MISMATCH / SOURCE_SHA_MISMATCH / CODE_DRIFT（散列不符或
  运行期代码漂移，未搜索或中止后续搜索）。

复用口径：题单解析/规范散列与进程输出精简经路径复用同目录稳定的
``benchmarks/four_transfer``（主进程按文件加载，工作子进程不走此路）；
目标树源代码快照沿用 direction_benchmark 的规范合并散列定义
（``descent/**/*.py`` 相对路径+逐文件 sha 的规范 JSON 散列），但在本
文件内自带实现，避免随 v5 更新漂移。子进程自备 env：PYTHONPATH 仅
目标树、清父路径与旧目标变量、PYTHONHASHSEED=0，并核验全部已加载
``descent``/``descent.*`` 源自目标树；核验子进程不得载入搜索模块
（``descent.unified``/``descent.qsearch``）。

用法（仓库根目录）：
  python3 -B -m benchmarks.direction_reference --cases <题单.json> \\
      --out <新建或空目录> [--worktree <绝对路径>] \\
      [--expect-input-sha256 <hash>] [--expect-source-sha256 <hash>]
  python3 -B -m benchmarks.direction_reference --verify-cert <证书.json> \\
      --goal <原题> [--given <条件>]... --domain <域> \\
      --claimed proved|disproved [--worktree <绝对路径>]

--out 必须是新建或空目录。退出码：测量正常完成 0；出现 ERROR /
TIMEOUT / REJECTED / VERIFY_FAILED / INVALID_CASE /
INPUT_SHA_MISMATCH / SOURCE_SHA_MISMATCH / CODE_DRIFT 为 2。UNKNOWN
是正常测量结果，不以失败论。--search-worker/--verify-worker 为内部
接口（stdin/stdout 各恰一行 JSON）。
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

SCHEMA = "direction-reference/1"
THIS_FILE = Path(__file__).resolve()
REPO = THIS_FILE.parent.parent
TIME_BUDGET_S = 5.0
SEARCH_PROCESS_TIMEOUT_S = TIME_BUDGET_S + 15.0  # 只作挂起回收，超额由 overtime 判
VERIFY_TIMEOUT_S = 30.0
SOLVER_OVERHEAD_S = 2.0  # 墙钟超预算+此值判 overtime（含导入开销）
STATS_TOLERANCE_S = 0.25  # stats 自报时间超预算+此值判 overtime
TARGET_ENV = "DIRECTION_REFERENCE_TARGET_ROOT"
BAD_STATUSES = ("ERROR", "TIMEOUT", "VERIFY_FAILED", "REJECTED", "INVALID_CASE")
_ENTRY = ("descent.unified.prove_unified(goal, \"\\n\".join(given), domain, "
          "time_budget=5.0) with library defaults otherwise (no lemma bank/"
          "hints; no qrep argument exists on prove_unified, its qsearch route "
          "defaults qrep=False) in a fresh subprocess in the target worktree")
_VERIFY_ENTRY = ("descent.proofcheck.verify(goal, cert, given, domain) in an "
                 "independent subprocess, plus descent.qcheck.verify(..., "
                 "qrep=False) iff the certificate proof is kind-shaped "
                 "(proved/counterexample/roots); both must pass")

_four_transfer_mod = None


def _four_transfer():
    """主进程按路径复用同目录 four_transfer 的稳定老接口（题单解析、
    规范散列、输出精简）。工作子进程不走此路径。"""
    global _four_transfer_mod
    if _four_transfer_mod is None:
        path = THIS_FILE.parent / "four_transfer.py"
        spec = importlib.util.spec_from_file_location(
            "_direction_reference_reused_four_transfer", path)
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
        _four_transfer_mod = mod
    return _four_transfer_mod


def load_cases(path):
    return _four_transfer().load_cases(path)


def problems_sha256(entries):
    return _four_transfer().problems_sha256(entries)


def given_text(problem):
    return "\n".join(problem["given"])


def search_payload(problem):
    """传入搜索子进程的唯一数学输入：goal/given/domain，别无其他。"""
    return {"goal": problem["goal"], "given": list(problem["given"]),
            "domain": problem["domain"]}


# ---------------- 子进程运行（目标树隔离） ----------------

def env_for(worktree):
    env = dict(os.environ)
    env.pop("PYTHONPATH", None)
    env.pop(TARGET_ENV, None)
    env.pop("FOUR_TRANSFER_TARGET_ROOT", None)
    env.pop("DIRECTION_BENCHMARK_TARGET_ROOT", None)
    env["PYTHONHASHSEED"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    target = str(Path(worktree).resolve())
    env["PYTHONPATH"] = target
    env[TARGET_ENV] = target
    return env


def run_process(cmd, *, cwd, worktree, input_text=None, timeout_s):
    start = time.monotonic()
    try:
        r = subprocess.run(cmd, cwd=str(cwd), env=env_for(worktree), timeout=timeout_s,
                           input=input_text, capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
        return {"cmd": [str(c) for c in cmd], "elapsed_s": round(time.monotonic() - start, 3),
                "exit_code": r.returncode, "stdout": r.stdout or "",
                "stderr": r.stderr or "", "timed_out": False}
    except subprocess.TimeoutExpired as e:
        def _t(v):
            return v.decode("utf-8", "replace") if isinstance(v, bytes) else (v or "")
        return {"cmd": [str(c) for c in cmd], "elapsed_s": round(time.monotonic() - start, 3),
                "exit_code": None, "stdout": _t(e.stdout), "stderr": _t(e.stderr),
                "timed_out": True}


def compact(res, with_stdout=True):
    return _four_transfer().compact(res, with_stdout=with_stdout)


def _last_json_line(stdout):
    return _four_transfer()._last_json_line(stdout)


def _target_imports():
    """工作线程：严格使用 env 注入的指定目标树（唯一），剔除测量树/
    父路径条目后仅置该树首位。"""
    target = os.environ.get(TARGET_ENV)
    if not target:
        raise ValueError("missing_target_root_env")
    target_root = str(Path(target).resolve())
    own = {REPO, THIS_FILE.parent}
    kept = []
    for p in sys.path:
        if not p:
            continue
        try:
            resolved = Path(p).resolve()
        except OSError:
            continue
        if resolved in own or resolved == target_root:
            continue
        kept.append(p)
    sys.path = [target_root] + kept
    return target_root


def _origin_ok(origin, target_root):
    if origin is None or target_root is None:
        return False
    try:
        Path(origin).resolve().relative_to(Path(target_root).resolve())
        return True
    except ValueError:
        return False


def _loaded_descent_origins():
    origins = {}
    for name, mod in sorted(sys.modules.items()):
        if name != "descent" and not name.startswith("descent."):
            continue
        if mod is None:
            continue
        loc = getattr(mod, "__file__", None)
        if loc:
            origins[name] = str(Path(loc).resolve())
            continue
        paths = getattr(mod, "__path__", None)
        if paths:
            origins[name] = str(Path(list(paths)[0]).resolve())
    return origins


def _check_loaded_descent(target_root):
    """任一已加载 descent 模块源自指定树外、或载入 qrep_experiment，
    抛错。返回全部来源供主进程复核。"""
    origins = _loaded_descent_origins()
    bad = {k: v for k, v in origins.items() if not _origin_ok(v, target_root)}
    if bad:
        raise ValueError("loaded_descent_outside_target: %r" % (bad,))
    banned = [k for k in origins if k.endswith("qrep_experiment")]
    if banned:
        raise ValueError("qrep_experiment_loaded: %r" % (banned,))
    return origins


def _imports_ok(imports, worktree):
    if not isinstance(imports, dict) or not imports:
        return False
    return all(_origin_ok(p, str(Path(worktree).resolve())) for p in imports.values())


def _compact_value(value, depth=0):
    if isinstance(value, dict):
        if depth >= 3:
            return {}
        return {str(k): _compact_value(v, depth + 1) for k, v in list(value.items())[:24]}
    if isinstance(value, (list, tuple)):
        return [_compact_value(v, depth + 1) for v in list(value)[:5]
                if isinstance(v, (str, int, float, bool, dict, list, tuple)) or v is None]
    if isinstance(value, str):
        return value[:500]
    if isinstance(value, (int, float, bool)) or value is None:
        return value
    return str(value)[:200]


def _compact_stats(stats):
    if not isinstance(stats, dict):
        return {"reason": str(stats)[:500]} if stats is not None else {}
    return {str(k): _compact_value(v) for k, v in list(stats.items())[:32]}


def _search_loaded():
    return any(name in sys.modules for name in ("descent.unified", "descent.qsearch"))


# ---------------- 搜索工作线程（普通统一入口） ----------------

def search_worker():
    """stdin 一行 {goal,given,domain} -> stdout 一行结果 JSON。
    以固定 5 秒调用目标树 ``descent.unified.prove_unified``，其余全用
    库默认；异常回报 error（含依赖导入错误），绝不写成 unknown。"""
    try:
        target_root = _target_imports()
        req = json.loads(sys.stdin.readline())
        if not isinstance(req, dict) or set(req) != {"goal", "given", "domain"}:
            raise ValueError("worker_payload_must_be_exactly_goal_given_domain")
        if not isinstance(req["goal"], str) or not isinstance(req["domain"], str) \
                or not isinstance(req["given"], list) \
                or not all(isinstance(g, str) for g in req["given"]):
            raise ValueError("worker_payload_bad_types")
        import descent.unified as _entry_module
        _check_loaded_descent(target_root)
        result = _entry_module.prove_unified(
            req["goal"], "\n".join(req["given"]), req["domain"],
            time_budget=TIME_BUDGET_S)
        origins = _check_loaded_descent(target_root)
        if not isinstance(result, dict) or result.get("status") not in (
                "proved", "disproved", "unknown"):
            raise ValueError("worker_bad_result_status")
        print(json.dumps({"status": result.get("status"),
                          "certificate": result.get("certificate"),
                          "stats": _compact_stats(result.get("stats")),
                          "imports": origins, "target_root": target_root},
                         ensure_ascii=False))
    except Exception as exc:
        print(json.dumps({"status": "error",
                          "error": ("%s: %s" % (type(exc).__name__, exc))[:500]},
                         ensure_ascii=False))
    return 0


# ---------------- 证书形状/绑定（主进程纯检查，不作数学判断） ----------------

def cert_shape(cert):
    """按 proof 形状归类并给出其声称真值，不看 claimed：
    kind 形（proved/counterexample/roots）优先，余为 rule 形
    （rule=counterexample 为普通反例，其余 rule 为普通证明）。
    形状不合法/不可判定返回 (None, None)。"""
    if not isinstance(cert, dict):
        return (None, None)
    proof = cert.get("proof")
    if not isinstance(proof, dict):
        return (None, None)
    if "kind" in proof:
        return {
            "proved": ("kind_proved", "proved"),
            "counterexample": ("kind_counterexample", "disproved"),
            "roots": ("kind_roots", "proved"),
        }.get(proof.get("kind"), (None, None))
    if "rule" in proof:
        rule = proof.get("rule")
        if rule == "counterexample":
            return ("ordinary_counterexample", "disproved")
        if isinstance(rule, str) and rule:
            return ("ordinary_proved", "proved")
    return (None, None)


def cert_needs_qcheck(cert):
    """kind 形证书必要走 qcheck(qrep=False) 直核（proofcheck 对该形
    内部转调 qcheck 时不带 qrep=False）；普通 rule 形不走。"""
    return cert_shape(cert)[0] in ("kind_proved", "kind_counterexample", "kind_roots")


def binding_error(problem, cert, claimed):
    """目标题面绑定 + 形状/声称真值配对的纯字段检查。一致返回 None。
    given 为列表时拼接后比较；goal/domain 精确比较。"""
    if not isinstance(cert, dict):
        return "certificate_not_object"
    if set(cert) != {"goal", "given", "domain", "proof"}:
        return "certificate_fields_bad:%s" % (sorted(str(k) for k in cert),)
    shape, truth = cert_shape(cert)
    if shape is None:
        proof = cert.get("proof") if isinstance(cert.get("proof"), dict) else {}
        return "certificate_shape_bad kind=%r rule=%r" % (
            proof.get("kind"), proof.get("rule"))
    if claimed not in ("proved", "disproved") or truth != claimed:
        return "claimed_shape_mismatch claimed=%r shape=%r" % (claimed, shape)
    given_raw = cert.get("given")
    if isinstance(given_raw, list) and all(isinstance(g, str) for g in given_raw):
        cert_given = "\n".join(given_raw)
    elif isinstance(given_raw, str):
        cert_given = given_raw
    else:
        return "certificate_case_mismatch:given_type"
    if cert.get("goal") != problem["goal"] or cert.get("domain") != problem["domain"] \
            or cert_given != given_text(problem):
        return "certificate_case_mismatch"
    return None


# ---------------- 核验工作线程（独立新进程） ----------------

def verify_worker():
    """stdin 一行 {goal,given,domain,cert,claimed} -> stdout 一行 JSON。
    独立进程恒用目标树 proofcheck.verify 重放；kind 形另加
    qcheck.verify(qrep=False)，两者都通过才 verified。绑定/配对已由
    主进程核对，此处纯重放；核验器抛错记 rejected，不崩溃冒充结论。"""
    try:
        target_root = _target_imports()
        req = json.loads(sys.stdin.readline())
        if not isinstance(req, dict) or set(req) != {"goal", "given", "domain", "cert", "claimed"}:
            raise ValueError("verify_payload_bad_keys")
        if req["claimed"] not in ("proved", "disproved") \
                or not isinstance(req["goal"], str) or not isinstance(req["domain"], str) \
                or not isinstance(req["given"], list) \
                or not all(isinstance(g, str) for g in req["given"]):
            raise ValueError("verify_payload_bad_types")
        import descent.proofcheck as _check_module
        origins = _check_loaded_descent(target_root)
        if _search_loaded():
            print(json.dumps({"status": "error",
                              "error": "verify_worker_loaded_search_module",
                              "imports": origins, "search_loaded": True,
                              "target_root": target_root}, ensure_ascii=False))
            return 0
        goal, given_text_req, domain = req["goal"], "\n".join(req["given"]), req["domain"]
        cert, checkers = req["cert"], {}
        try:
            _check_module.verify(goal, cert, given_text_req, domain)
        except Exception as exc:
            checkers["proofcheck"] = "rejected"
            print(json.dumps({"status": "rejected",
                              "reason": ("proofcheck: %s: %s"
                                         % (type(exc).__name__, exc))[:500],
                              "checkers": checkers, "imports": origins,
                              "search_loaded": False, "target_root": target_root},
                             ensure_ascii=False))
            return 0
        checkers["proofcheck"] = "verified"
        if cert_needs_qcheck(cert):
            import descent.qcheck as _qcheck_module
            origins = _check_loaded_descent(target_root)
            if _search_loaded():
                print(json.dumps({"status": "error",
                                  "error": "verify_worker_loaded_search_module",
                                  "imports": origins, "search_loaded": True,
                                  "target_root": target_root}, ensure_ascii=False))
                return 0
            try:
                ok = _qcheck_module.verify(goal, cert, given_text_req, domain, qrep=False)
            except Exception as exc:
                checkers["qcheck"] = "rejected"
                print(json.dumps({"status": "rejected",
                                  "reason": ("qcheck: %s: %s"
                                             % (type(exc).__name__, exc))[:500],
                                  "checkers": checkers, "imports": origins,
                                  "search_loaded": False, "target_root": target_root},
                                 ensure_ascii=False))
                return 0
            if ok is not True:
                checkers["qcheck"] = "rejected"
                print(json.dumps({"status": "rejected", "reason": "qcheck_not_true",
                                  "checkers": checkers, "imports": origins,
                                  "search_loaded": False, "target_root": target_root},
                                 ensure_ascii=False))
                return 0
            checkers["qcheck"] = "verified"
        else:
            checkers["qcheck"] = "not_required"
        print(json.dumps({"status": "verified", "checkers": checkers,
                          "imports": origins, "search_loaded": False,
                          "target_root": target_root}, ensure_ascii=False))
    except Exception as exc:
        print(json.dumps({"status": "error",
                          "error": ("%s: %s" % (type(exc).__name__, exc))[:500]},
                         ensure_ascii=False))
    return 0


def _run_verify_worker(problem, cert, claimed, worktree, timeout_s=VERIFY_TIMEOUT_S):
    """独立新子进程重放（不落盘）。返回 (outcome, result_or_None, seg)，
    outcome ∈ verified/rejected/timeout/error/bad_output/worker_exit<N>/
    import_outside/search_loaded。"""
    worktree = Path(worktree).resolve()
    seg = {"target_root": str(worktree)}
    payload = {"goal": problem["goal"], "given": list(problem["given"]),
               "domain": problem["domain"], "cert": cert, "claimed": claimed}
    cmd = [sys.executable, "-B", str(THIS_FILE), "--verify-worker"]
    res = run_process(cmd, cwd=worktree, worktree=worktree,
                      input_text=json.dumps(payload, ensure_ascii=False) + "\n",
                      timeout_s=timeout_s)
    seg["verify"] = compact(res, with_stdout=False)
    if res["timed_out"]:
        return ("timeout", None, seg)
    if res["exit_code"] != 0:
        return ("worker_exit_%s" % res["exit_code"], None, seg)
    result = _last_json_line(res["stdout"])
    if not isinstance(result, dict):
        return ("bad_output", None, seg)
    seg["verify_imports"] = result.get("imports")
    seg["checkers"] = result.get("checkers")
    if result.get("status") == "error":
        return ("error", result, seg)
    if not _imports_ok(result.get("imports"), worktree):
        return ("import_outside", result, seg)
    if result.get("search_loaded") is not False:
        return ("search_loaded", result, seg)
    if result.get("status") != "verified":
        return ("rejected", result, seg)
    return ("verified", result, seg)


def verify_certificate(problem, cert, claimed, worktree, cert_path,
                       timeout_s=VERIFY_TIMEOUT_S):
    """新子进程以目标树 proofcheck（+必要 qcheck qrep=False）重放。
    证书恒落盘留痕；绑定/配对不符在纯检查阶段即记 VERIFY_FAILED，
    不进入重放子进程。返回 (status, substatus, seg)。"""
    worktree = Path(worktree).resolve()
    seg = {"target_root": str(worktree)}
    cert_path = Path(cert_path)
    cert_path.parent.mkdir(parents=True, exist_ok=True)
    cert_path.write_text(json.dumps(cert, ensure_ascii=False, indent=2) + "\n",
                         encoding="utf-8")
    shape, _truth = cert_shape(cert)
    proof = cert.get("proof") if isinstance(cert, dict) else None
    seg["certificate"] = {
        "path": str(cert_path), "shape": shape,
        "kind": proof.get("kind") if isinstance(proof, dict) else None,
        "rule": proof.get("rule") if isinstance(proof, dict) else None,
        "sha256": hashlib.sha256(cert_path.read_bytes()).hexdigest()}
    err = binding_error(problem, cert, claimed) if isinstance(cert, dict) \
        else "certificate_not_object"
    if err is not None:
        return ("VERIFY_FAILED", err, seg)
    outcome, result, vseg = _run_verify_worker(problem, cert, claimed, worktree, timeout_s)
    seg.update(vseg)
    if outcome == "verified":
        pair = ("PROVED", "proofcheck_verified") if claimed == "proved" \
            else ("DISPROVED", "proofcheck_verified_counterexample")
        if (result or {}).get("checkers", {}).get("qcheck") == "verified":
            pair = (pair[0], pair[1] + "+qcheck_qrepFalse_verified")
        return (pair[0], pair[1], seg)
    if outcome == "rejected":
        return ("VERIFY_FAILED", "verify_rejected:%s" % str(result.get("reason", ""))[:300], seg)
    if outcome == "timeout":
        return ("VERIFY_FAILED", "verify_timeout", seg)
    if outcome == "bad_output":
        return ("VERIFY_FAILED", "verify_worker_bad_output", seg)
    if outcome == "import_outside":
        return ("VERIFY_FAILED", "verify_import_origin_outside_target", seg)
    if outcome == "search_loaded":
        return ("VERIFY_FAILED", "verify_worker_loaded_search_module", seg)
    if outcome == "error":
        return ("VERIFY_FAILED", "verify_worker_error:%s" % str(result.get("error", ""))[:200], seg)
    return ("VERIFY_FAILED", "verify_%s" % outcome, seg)


# ---------------- 搜索结果分类（纯函数） ----------------

def _stats_time_s(stats):
    if not isinstance(stats, dict):
        return None
    for key in ("elapsed_s", "time"):
        value = stats.get(key)
        if isinstance(value, (int, float)) and not isinstance(value, bool):
            return float(value)
    return None


def _is_overtime(wall_s, stats_time_s, time_budget_s=TIME_BUDGET_S):
    if wall_s is not None and float(wall_s) > float(time_budget_s) + SOLVER_OVERHEAD_S:
        return True
    return stats_time_s is not None and float(stats_time_s) > \
        float(time_budget_s) + STATS_TOLERANCE_S


def classify_worker_result(result):
    """纯分类：搜索子进程结果 -> (status, substatus, cert, claimed)。
    status 为 CLAIMED 时表示搜索声称 proved/disproved，须再经独立重放。
    程序以 “拒绝…” 为由的 unknown 单列 REJECTED；worker 异常单列
    ERROR（导入类异常子状态标 dependency_error）；qrep 已尝试记 ERROR；
    unknown 却带证书记 ERROR 协议矛盾。"""
    if not isinstance(result, dict) or "status" not in result:
        return ("ERROR", "worker_bad_output", None, None)
    claimed = result["status"]
    if claimed == "error":
        err = str(result.get("error", "worker_error"))[:500]
        if err.startswith(("ModuleNotFoundError", "ImportError")):
            return ("ERROR", "dependency_error:%s" % err, None, None)
        return ("ERROR", "worker_error:%s" % err, None, None)
    if claimed not in ("proved", "disproved", "unknown"):
        return ("ERROR", "worker_unknown_status=%r" % (claimed,), None, None)
    stats = result.get("stats") if isinstance(result.get("stats"), dict) else {}
    qrep_stats = stats.get("qrep")
    if isinstance(qrep_stats, dict) and qrep_stats.get("attempted") is True:
        return ("ERROR", "qrep_attempted", None, claimed)
    cert = result.get("certificate")
    if claimed in ("proved", "disproved"):
        if not isinstance(cert, dict):
            return ("VERIFY_FAILED", "claimed_but_no_certificate", None, claimed)
        return ("CLAIMED", claimed, cert, claimed)
    if cert is not None:
        return ("ERROR", "unknown_with_certificate", None, None)
    reason = stats.get("reason") if isinstance(stats.get("reason"), str) else ""
    if reason.startswith("拒绝"):
        return ("REJECTED", reason[:500], None, None)
    return ("UNKNOWN", reason[:500], None, None)


# ---------------- 逐题测量（主进程只收集） ----------------

def _safe_name(case_id):
    return "".join(c if c.isalnum() or c in "-_" else "_" for c in str(case_id))[:80] or "case"


def measure_search(problem, worktree, certs_dir, timeout_s=SEARCH_PROCESS_TIMEOUT_S,
                   verify_timeout_s=VERIFY_TIMEOUT_S):
    """新子进程调用普通统一入口 +（若有证书）独立子进程重放。导入越界、
    超时、overtime、协议矛盾单列，绝不把 overtime 的证书计解出。"""
    worktree = Path(worktree).resolve()
    payload = search_payload(problem)
    cmd = [sys.executable, "-B", str(THIS_FILE), "--search-worker"]
    res = run_process(cmd, cwd=worktree, worktree=worktree,
                      input_text=json.dumps(payload, ensure_ascii=False) + "\n",
                      timeout_s=timeout_s)
    seg = {"run": compact(res, with_stdout=False), "elapsed_s": res["elapsed_s"],
           "wall_s": res["elapsed_s"], "stats_time_s": None,
           "time_budget_s": TIME_BUDGET_S}
    if res["timed_out"]:
        seg.update(status="TIMEOUT", substatus="search_worker_timeout")
        return seg
    if res["exit_code"] != 0:
        seg.update(status="ERROR", substatus="search_worker_exit_%s" % res["exit_code"])
        return seg
    result = _last_json_line(res["stdout"])
    status, substatus, cert, claimed = classify_worker_result(result)
    seg["stats"] = (result or {}).get("stats") or {}
    seg["imports"] = (result or {}).get("imports")
    seg["target_root"] = (result or {}).get("target_root")
    seg["stats_time_s"] = _stats_time_s(seg["stats"])
    if claimed is not None:
        seg["claimed"] = claimed
    if status != "ERROR" and _is_overtime(res["elapsed_s"], seg["stats_time_s"]):
        seg.update(status="TIMEOUT",
                   substatus="overtime wall_s=%.3f stats_time_s=%s>time_budget_s=%.3f"
                             % (res["elapsed_s"], seg["stats_time_s"], TIME_BUDGET_S))
        return seg
    if status != "ERROR" and not _imports_ok(seg["imports"], worktree):
        seg.update(status="ERROR", substatus="import_origin_outside_target")
        return seg
    if status != "CLAIMED":
        seg.update(status=status, substatus=substatus)
        return seg
    vstatus, vsub, vseg = verify_certificate(
        problem, cert, claimed, worktree,
        Path(certs_dir) / (_safe_name(problem["case_id"]) + ".proof.json"),
        timeout_s=verify_timeout_s)
    seg.update(vseg)
    cert_info = seg.get("certificate") or {}
    if cert_info.get("path"):
        try:
            cert_info["path"] = Path(cert_info["path"]).relative_to(
                Path(certs_dir).parent).as_posix()
        except ValueError:
            pass
    seg.update(status=vstatus, substatus=vsub, claimed=claimed)
    return seg


def measure_entry(entry, worktree, certs_dir):
    record = {"case_id": entry["case_id"], "elapsed_s": None}
    if entry["problem"] is None:
        record.update(status="INVALID_CASE",
                      substatus=entry["invalid_reason"] or "invalid", problem=None)
        return record
    problem = entry["problem"]
    record["problem"] = {"goal": problem["goal"], "given": list(problem["given"]),
                         "domain": problem["domain"]}
    seg = measure_search(problem, worktree, certs_dir)
    record.update(seg)
    record["elapsed_s"] = seg.get("elapsed_s")
    return record


# ---------------- 汇总辅助（散列口径见模块 docstring） ----------------

def _git_head(worktree):
    try:
        r = subprocess.run(["git", "-C", str(worktree), "rev-parse", "HEAD"],
                           capture_output=True, text=True, timeout=10)
        return r.stdout.strip() if r.returncode == 0 else None
    except Exception:
        return None


def _file_sha256(path):
    p = Path(path)
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None


def descent_snapshot(worktree):
    """目标树全部 descent/**/*.py（含未跟踪新文件）的逐文件散列与
    合并散列。相对路径以目标树根为基准，可移植核对。"""
    root = Path(worktree).resolve()
    base = root / "descent"
    entries = [{"path": p.relative_to(root).as_posix(), "sha256": _file_sha256(p)}
               for p in sorted(base.rglob("*.py")) if base.is_dir() and p.is_file()]
    combined = hashlib.sha256(json.dumps(
        entries, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    return {"combined_sha256": combined, "descent_py": entries}


def code_snapshot():
    return {"direction_reference_sha256": _file_sha256(THIS_FILE),
            "four_transfer_sha256": _file_sha256(THIS_FILE.parent / "four_transfer.py")}


def _status_counts(records):
    counts = {}
    for r in records:
        counts[r.get("status")] = counts.get(r.get("status"), 0) + 1
    return counts


# ---------------- 主入口 ----------------

def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cases", default=None, help="题单 JSON/JSONL 路径（测量模式必填）")
    ap.add_argument("--expect-input-sha256", default=None,
                    help="期望题单文件 sha256（不符则不搜索、退出 2）")
    ap.add_argument("--expect-source-sha256", default=None,
                    help="期望目标树 descent 合并 sha256（不符则不搜索、退出 2）")
    ap.add_argument("--worktree", default=None,
                    help="目标工作树（须为绝对路径；默认测量器所在树）")
    ap.add_argument("--out", default=None, help="新建或空的输出目录")
    ap.add_argument("--verify-cert", default=None, help="仅核验模式：证书 JSON 路径")
    ap.add_argument("--goal", default=None, help="仅核验模式：原始 goal")
    ap.add_argument("--given", action="append", default=[], help="仅核验模式：一条已知条件，可重复")
    ap.add_argument("--domain", default=None, help="仅核验模式：变量范围")
    ap.add_argument("--claimed", choices=("proved", "disproved"),
                    default=None, help="仅核验模式：声称的结论")
    ap.add_argument("--search-worker", action="store_true", help=argparse.SUPPRESS)
    ap.add_argument("--verify-worker", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args(argv)
    if args.search_worker:
        return search_worker()
    if args.verify_worker:
        return verify_worker()
    if args.worktree is not None and not Path(args.worktree).is_absolute():
        ap.error("--worktree 须为绝对路径")
    worktree = Path(args.worktree).resolve() if args.worktree else REPO

    if args.verify_cert:
        if not (args.goal and args.domain and args.claimed):
            ap.error("--verify-cert 模式须给 --goal/--domain/--claimed")
        problem = {"case_id": "verify-cert", "goal": args.goal,
                   "given": list(args.given), "domain": args.domain}
        cert_file = Path(args.verify_cert).expanduser()
        try:
            cert_bytes = cert_file.read_bytes()
            cert = json.loads(cert_bytes.decode("utf-8"))
        except Exception as exc:
            print(json.dumps({"status": "VERIFY_FAILED",
                              "substatus": "cert_unreadable: %s" % exc}, ensure_ascii=False))
            return 2
        import tempfile
        with tempfile.TemporaryDirectory(prefix="direction-reference-verify-") as td:
            tmp = Path(td) / "cert.proof.json"
            status, substatus, seg = verify_certificate(problem, cert, args.claimed, worktree, tmp)
        print(json.dumps({"status": status, "substatus": substatus,
                          "input_cert_sha256": hashlib.sha256(cert_bytes).hexdigest(),
                          "certificate": seg.get("certificate"),
                          "checkers": seg.get("checkers")}, ensure_ascii=False))
        return 0 if status in ("PROVED", "DISPROVED") else 2

    if not args.cases:
        ap.error("--cases 必填（或使用 --verify-cert 模式）")
    if not args.out:
        ap.error("--out 必填（新建或空目录）")
    if args.expect_input_sha256 is not None and not args.expect_input_sha256.strip():
        ap.error("--expect-input-sha256 不得为空串")
    if args.expect_source_sha256 is not None and not args.expect_source_sha256.strip():
        ap.error("--expect-source-sha256 不得为空串")
    try:
        entries, file_sha = load_cases(args.cases)
    except Exception as exc:
        print("ERROR: 题单读取失败: %s" % exc, file=sys.stderr)
        return 2
    out = Path(args.out).expanduser().resolve()
    if out.exists():
        if not out.is_dir() or any(out.iterdir()):
            print("ERROR: --out 必须是新建或空目录: %s" % out, file=sys.stderr)
            return 2
    else:
        out.mkdir(parents=True)
    prob_sha = problems_sha256(entries)
    snapshot = descent_snapshot(worktree)
    summary = {
        "schema": SCHEMA,
        "argv": [str(a) for a in (sys.argv[1:] if argv is None else argv)],
        "preregistration": {
            "entry": _ENTRY,
            "verify_entry": _VERIFY_ENTRY,
            "time_budget_s": TIME_BUDGET_S,
            "search_process_timeout_s": SEARCH_PROCESS_TIMEOUT_S,
            "verify_timeout_s": VERIFY_TIMEOUT_S,
            "selection": "single run per case in a fresh search subprocess; "
                         "no best-of; no answer metadata or hints passed",
            "sealed_input_sha256": args.expect_input_sha256,
            "expect_source_sha256": args.expect_source_sha256,
            "input_file_sha256": file_sha,
            "problems_sha256": prob_sha,
        },
        "input": {"path": str(Path(args.cases).expanduser().resolve()),
                  "file_sha256": file_sha, "problems_sha256": prob_sha,
                  "n_entries": len(entries),
                  "n_valid": sum(1 for e in entries if e["problem"] is not None)},
        "code": code_snapshot(),
        "target": {"path": str(worktree), "head": _git_head(worktree),
                   "descent_snapshot": snapshot},
        "records": [],
        "counts": {},
        "problems": [],
        "total_elapsed_s": None,
    }

    def flush():
        bad = []
        for r in summary["records"]:
            if r.get("status") in BAD_STATUSES:
                bad.append({"case_id": r["case_id"], "status": r["status"],
                            "substatus": r.get("substatus", "")})
        held = [p for p in summary["problems"]
                if p.get("status") in ("INPUT_SHA_MISMATCH", "SOURCE_SHA_MISMATCH", "CODE_DRIFT")]
        summary["problems"] = held + bad
        summary["counts"] = _status_counts(summary["records"])
        (out / "summary.json").write_text(
            json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        return summary["problems"]

    if args.expect_input_sha256 and args.expect_input_sha256 != file_sha:
        summary["problems"].append({
            "case_id": None, "status": "INPUT_SHA_MISMATCH",
            "substatus": "expected %s got %s" % (args.expect_input_sha256, file_sha),
            "searched": False})
        flush()
        print(json.dumps({"input_file_sha256": file_sha, "status": "INPUT_SHA_MISMATCH",
                          "problems": summary["problems"]}, ensure_ascii=False))
        return 2
    if args.expect_source_sha256 and args.expect_source_sha256 != snapshot["combined_sha256"]:
        summary["problems"].append({
            "case_id": None, "status": "SOURCE_SHA_MISMATCH",
            "substatus": "expected %s got %s" % (args.expect_source_sha256,
                                                  snapshot["combined_sha256"]),
            "searched": False})
        flush()
        print(json.dumps({"source_sha256": snapshot["combined_sha256"],
                          "status": "SOURCE_SHA_MISMATCH",
                          "problems": summary["problems"]}, ensure_ascii=False))
        return 2

    started = time.monotonic()
    certs_dir = out / "certs"
    certs_dir.mkdir(parents=True, exist_ok=True)
    initial_target = snapshot["combined_sha256"]
    initial_code = dict(summary["code"])

    def drift_problem(case_id):
        now_target = descent_snapshot(worktree)["combined_sha256"]
        now_code = code_snapshot()
        if now_target == initial_target and now_code == initial_code:
            return None
        return {"case_id": case_id, "status": "CODE_DRIFT",
                "substatus": "target %s->%s code %s->%s" % (
                    initial_target[:12], now_target[:12],
                    str(initial_code)[:80], str(now_code)[:80]),
                "searched": False}

    for entry in entries:
        drift = drift_problem(entry["case_id"])
        if drift is not None:
            summary["problems"].append(drift)
            flush()
            break
        print("[reference] %s start" % (entry["case_id"],), file=sys.stderr, flush=True)
        record = measure_entry(entry, worktree, certs_dir)
        summary["records"].append(record)
        print("[reference] %s -> %s (%.3fs)" % (entry["case_id"], record["status"],
                                                record.get("elapsed_s") or 0.0),
              file=sys.stderr, flush=True)
        flush()
    if not any(p.get("status") == "CODE_DRIFT" for p in summary["problems"]):
        drift = drift_problem(None)
        if drift is not None:
            summary["problems"].append(drift)
    summary["total_elapsed_s"] = round(time.monotonic() - started, 3)
    problems = flush()
    print(json.dumps({"input_file_sha256": file_sha,
                      "source_sha256": initial_target,
                      "counts": summary["counts"], "problems": problems},
                     ensure_ascii=False))
    return 2 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
