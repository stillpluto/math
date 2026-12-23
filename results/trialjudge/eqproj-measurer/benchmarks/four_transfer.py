"""通用盲测测量器（只测量，不求解；无任何求解策略）。

正式入口（预注册、整组一致）：在目标工作树的新子进程中调用既有通用
入口 ``descent.qsearch.prove(goal, given, domain)``，不向其传递任何
预算参数（用库默认预算）；主进程只收集证书、逐题耗时与结果。每题每个
子进程上限 90 秒。搜索返回 proved/disproved 并带证书时，主进程把证书
写入输出目录，再以独立新子进程、绑定原始 goal/given/domain 运行目标
工作树自己的 CLI 核验器 ``python -m descent verify`` 重放；
仅当 claimed 与证书 kind 配对、证书与原题绑定一致且核验退出码 0 且
措辞一致时才记 PROVED/DISPROVED。严格区分：

- PROVED / DISPROVED：搜索声称且独立重放通过；
- UNKNOWN：搜索返回 unknown 且无证书（子状态含拒绝原因时单列 REJECTED）；
- ERROR：搜索子进程异常、退出码非 0、输出不可解析或协议矛盾
  （如 unknown 却带证书）；
- TIMEOUT：搜索子进程超过进程上限；
- VERIFY_FAILED：证书存在但绑定不一致、claimed/kind 不配对、
  核验超时/退出非 0/措辞不符（含 claimed 却无证书）；
- INVALID_CASE：输入条目不合规（缺 goal 等）或 case_id 重复，未进入搜索。

局部可核验变换（单独报告，绝不混入整题结论）：以单独、固定预算
（``LOCAL_TIME_BUDGET_S``，与整题预算无关）在目标工作树的子进程中调用
既有 ``descent.qguard_search.iter_guarded`` 产生候选，并由既有独立
检查端 ``descent.qguard_check.verify`` 逐张核验；记录仅主张
“有条件提升分支存在（附加条件 G=0 下）”这一局部结论（scope=
``local_guarded_lift_only``），不冒充整题 PROVED、不传播到整题状态、
不以有限实验代替证明。``--local`` 默认关闭；启用时整组一致使用上述
固定局部预算，不按题号或数值调整。

双树对比：``--baseline-worktree`` / ``--final-worktree`` 分别在各自
工作树（cwd + PYTHONPATH 指向该树）运行同一正式入口；本测量器模块
由路径从测量树加载，但工作树根会从 sys.path 中剔除测量树根并置于
首位，确保 ``descent`` 只从目标树导入（基线树无需含本文件）。
两树同题记录在 ``diff`` 中逐题并列（不取多次入口最好成绩计分）。

输入格式适配点：``load_cases`` 接受 JSON 列表、含
cases/problems/questions/items/data/results 键的 JSON 对象、或 JSONL；
每条仅取 goal、given（字符串或字符串列表）、domain，其余元数据
（如 expected/name/答案）一律不传入搜索。题面文件摘要恒实测记于
``input.file_sha256``；``preregistration.sealed_input_sha256`` 仅原样
记录命令行 ``--expect-input-sha256`` 的传入值，未传则为 null——不从
题面内容或给定样例猜测任何封存摘要。

子进程导入留痕：搜索/局部工作线程把目标树根置于 sys.path 首位并剔除
测量器自身路径，随后实际导入模块的 ``__file__`` 逐条回报在结果的
``imports`` 中（主进程核对其位于目标树内，否则记 ERROR），使“代码
来自哪棵树”可追踪；统计经 ``_compact_stats`` 递归精简，嵌套路线
（如 recurrence/invariants/qrep/qspec）的 attempted/reason 等字段
予以保留，缺字段时兼容为空。

用法（仓库根目录）：
  python3 -B -m benchmarks.four_transfer --cases <题单.json> \
      --out <新建或空目录> [--worktree <树>] [--local]
  python3 -B -m benchmarks.four_transfer --cases <题单.json> \
      --out <目录> --baseline-worktree <树> --final-worktree <树>
  python3 -B -m benchmarks.four_transfer --verify-cert <证书.json> \
      --goal <原题> [--given <条件>]... --domain <域> \
      --claimed proved|disproved [--worktree <树>]

--out 必须是新建或空目录。退出码：测量正常完成 0；出现 ERROR /
TIMEOUT / VERIFY_FAILED / REJECTED / INVALID_CASE 为 2。UNKNOWN
是正常测量结果，不以失败论。搜索子进程模式（--search-worker /
--local-worker）为内部接口，stdin 一行 JSON、stdout 恰一行 JSON。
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

SCHEMA = "four-transfer/1"
THIS_FILE = Path(__file__).resolve()
REPO = THIS_FILE.parent.parent
PROCESS_TIMEOUT_S = 90.0
LOCAL_TIME_BUDGET_S = 10.0
LOCAL_ENUM_BUDGET = 25000
LOCAL_MAX_STORED_BRANCHES = 20
LOCAL_MAX_REJECTED = 5
BAD_STATUSES = ("ERROR", "TIMEOUT", "VERIFY_FAILED", "REJECTED", "INVALID_CASE")
_CASE_LIST_KEYS = ("cases", "problems", "questions", "items", "data", "results")
_ENTRY = "descent.qsearch.prove(goal, given, domain) with library default budgets (no budget arguments passed)"
_VERIFY_ENTRY = "python -m descent verify (independent subprocess in the producing worktree)"


# ---------------- 输入归一（仅 goal/given/domain 进入搜索） ----------------

def normalise_case(raw, index):
    """把一条原始记录归一为 {case_id, goal, given(list), domain}。

    除 case_id 外只保留 goal/given/domain；元数据（expected/name/答案等）
    丢弃。结构不合规抛 ValueError，由调用方记 INVALID_CASE。
    """
    if not isinstance(raw, dict):
        raise ValueError("case_not_object")
    goal = raw.get("goal")
    if not isinstance(goal, str) or not goal.strip():
        raise ValueError("missing_goal")
    given_raw = raw.get("given", raw.get("givens", []))
    if given_raw is None:
        given = []
    elif isinstance(given_raw, str):
        given = [given_raw] if given_raw.strip() else []
    elif isinstance(given_raw, list) and all(isinstance(g, str) for g in given_raw):
        given = list(given_raw)
    else:
        raise ValueError("bad_given")
    domain = raw.get("domain", "integer")
    if not isinstance(domain, str) or not domain:
        raise ValueError("bad_domain")
    cid = raw.get("case_id", raw.get("id", "case-%d" % index))
    return {"case_id": str(cid), "goal": goal, "given": given, "domain": domain}


def load_cases(path):
    """读取题单文件。返回 (entries, file_sha256)。

    entries 保持文件顺序，每项为 {"case_id", "problem"|None,
    "invalid_reason"|None}；归一失败或 case_id 重复的条目标记为
    无效（不进入搜索），其余条目的 problem 仅含 goal/given/domain。
    """
    data = Path(path).expanduser().read_bytes()
    file_sha = hashlib.sha256(data).hexdigest()
    text = data.decode("utf-8")
    try:
        payload = json.loads(text)
    except Exception:
        try:
            payload = [json.loads(line) for line in text.splitlines() if line.strip()]
        except Exception as exc:
            raise ValueError("题单无法解析为 JSON 或 JSONL: %s" % exc) from exc
    if isinstance(payload, dict):
        for key in _CASE_LIST_KEYS:
            if isinstance(payload.get(key), list):
                payload = payload[key]
                break
        else:
            raise ValueError("题单对象不含已知列表键 %s" % (_CASE_LIST_KEYS,))
    if not isinstance(payload, list):
        raise ValueError("题单顶层必须是列表")
    entries, seen = [], set()
    for index, raw in enumerate(payload):
        try:
            problem = normalise_case(raw, index)
        except ValueError as exc:
            cid = raw.get("case_id", raw.get("id", "case-%d" % index)) if isinstance(raw, dict) else "case-%d" % index
            entries.append({"case_id": str(cid), "problem": None,
                            "invalid_reason": str(exc)})
            continue
        if problem["case_id"] in seen:
            entries.append({"case_id": problem["case_id"], "problem": None,
                            "invalid_reason": "duplicate_case_id"})
            continue
        seen.add(problem["case_id"])
        entries.append({"case_id": problem["case_id"], "problem": problem,
                        "invalid_reason": None})
    return entries, file_sha


def problems_sha256(entries):
    """归一后题目（仅 goal/given/domain 与顺序）的规范哈希。"""
    canon = json.dumps([e["problem"] for e in entries if e["problem"] is not None],
                       ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


def given_text(problem):
    return "\n".join(problem["given"])


def search_payload(problem):
    """传入搜索子进程的唯一数学输入：goal/given/domain， 别无其他。"""
    return {"goal": problem["goal"], "given": list(problem["given"]),
            "domain": problem["domain"]}


# ---------------- 子进程运行（目标树隔离） ----------------

def env_for(worktree):
    env = dict(os.environ)
    env["PYTHONHASHSEED"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    target = str(Path(worktree).resolve())
    env["PYTHONPATH"] = target + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    env["FOUR_TRANSFER_TARGET_ROOT"] = target
    return env


def run_process(cmd, *, cwd, worktree, input_text=None, timeout_s=PROCESS_TIMEOUT_S):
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
    seg = {"cmd": res["cmd"], "elapsed_s": res["elapsed_s"], "exit_code": res["exit_code"],
           "timed_out": res["timed_out"], "stderr_tail": res["stderr"][-2000:]}
    if with_stdout:
        seg["stdout_tail"] = res["stdout"][-2000:]
    return seg


def _last_json_line(stdout):
    for line in reversed((stdout or "").splitlines()):
        try:
            value = json.loads(line)
        except Exception:
            continue
        if isinstance(value, dict):
            return value
    return None


def _target_imports():
    """工作线程入口：把目标树根置于 sys.path 首位，并剔除测量器自身
    路径（脚本目录与仓库根、空条目），再导入 descent，保证搜索/检查
    代码只来自目标工作树。返回目标树根的绝对路径或 None。"""
    target = os.environ.get("FOUR_TRANSFER_TARGET_ROOT")
    if not target:
        return None
    target_root = str(Path(target).resolve())
    own = {REPO, THIS_FILE.parent}
    sys.path = [p for p in sys.path if p and Path(p).resolve() not in own]
    sys.path.insert(0, target_root)
    return target_root


def _module_origin(module):
    location = getattr(module, "__file__", None)
    return str(Path(location).resolve()) if location else None


def _origin_ok(origin, target_root):
    if origin is None or target_root is None:
        return False
    try:
        Path(origin).resolve().relative_to(Path(target_root).resolve())
        return True
    except ValueError:
        return False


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
    """递归精简搜索统计：保留嵌套路线（recurrence/invariants/qrep/
    qspec 等）的 attempted/reason 及标量字段；缺字段返回 {}，不臆造。"""
    if not isinstance(stats, dict):
        return {"reason": str(stats)[:500]} if stats is not None else {}
    return {str(k): _compact_value(v) for k, v in list(stats.items())[:32]}


def search_worker():
    """内部子进程：stdin 一行 {goal,given,domain} -> stdout 一行结果 JSON。
    以默认预算调用目标树正式入口，不传任何预算参数；异常回报 error。
    结果附 imports（实际导入文件位置）与 target_root 供主进程核对。"""
    target_root = _target_imports()
    try:
        req = json.loads(sys.stdin.readline())
        if not isinstance(req, dict) or set(req) != {"goal", "given", "domain"}:
            raise ValueError("worker_payload_must_be_exactly_goal_given_domain")
        import descent.qsearch as _entry_module
        origins = {"descent.qsearch": _module_origin(_entry_module)}
        if not _origin_ok(origins["descent.qsearch"], target_root):
            raise ValueError("import_origin_outside_target: %r" % (origins,))
        result = _entry_module.prove(req["goal"], "\n".join(req["given"]), req["domain"])
        print(json.dumps({"status": result.get("status"),
                         "certificate": result.get("certificate"),
                         "stats": _compact_stats(result.get("stats")),
                         "imports": origins, "target_root": target_root},
                        ensure_ascii=False))
    except Exception as exc:  # 异常绝不写成 unknown
        print(json.dumps({"status": "error",
                          "error": ("%s: %s" % (type(exc).__name__, exc))[:500]},
                         ensure_ascii=False))
    return 0


def local_worker():
    """内部子进程（局部变换，单独固定预算）：iter_guarded 产生候选，
    qguard_check.verify 逐张独立核验。仅报告局部有条件分支，
    结论 scope 为 local_guarded_lift_only，不构成整题证明。"""
    target_root = _target_imports()
    try:
        req = json.loads(sys.stdin.readline())
        if not isinstance(req, dict) or not {"goal", "given", "domain"} <= set(req):
            raise ValueError("local_worker_payload_bad")
        budget = req.get("local_time_budget_s", LOCAL_TIME_BUDGET_S)
        import descent.qguard_check as _local_check_module
        import descent.qguard_search as _local_search_module
        local_verify = _local_check_module.verify
        iter_guarded = _local_search_module.iter_guarded
        origins = {"descent.qguard_check": _module_origin(_local_check_module),
                   "descent.qguard_search": _module_origin(_local_search_module)}
        if not all(_origin_ok(p, target_root) for p in origins.values()):
            raise ValueError("import_origin_outside_target: %r" % (origins,))
        spec = {"goal": req["goal"], "given": list(req["given"]), "domain": req["domain"]}
        stats = {}
        branches, rejected, verified_count = [], [], 0
        for cert in iter_guarded(spec, time_budget_s=budget,
                                 enum_budget=LOCAL_ENUM_BUDGET, stats=stats):
            verdict = local_verify(spec, cert)
            if verdict.get("status") == "verified":
                verified_count += 1
                if len(branches) < LOCAL_MAX_STORED_BRANCHES:
                    branches.append({"k": cert.get("k"), "r": cert.get("r"),
                                     "condition": (cert.get("condition") or {}).get("poly"),
                                     "checker": verdict.get("conclusion")})
            elif len(rejected) < LOCAL_MAX_REJECTED:
                rejected.append(str(verdict.get("reason", ""))[:300])
        print(json.dumps({"status": "local_verified" if verified_count else "local_unknown",
                          "verified_count": verified_count, "branches": branches,
                          "rejected": rejected,
                          "stats": _compact_stats(stats),
                          "imports": origins, "target_root": target_root},
                         ensure_ascii=False))
    except Exception as exc:
        print(json.dumps({"status": "error",
                          "error": ("%s: %s" % (type(exc).__name__, exc))[:500]},
                         ensure_ascii=False))
    return 0


# ---------------- 证书绑定与独立重放 ----------------

def cert_kind(cert):
    proof = cert.get("proof") if isinstance(cert, dict) else None
    return proof.get("kind") if isinstance(proof, dict) else None


def binding_error(problem, cert, claimed):
    """证书与原始输入绑定 + claimed/kind 配对检查（主进程纯检查，
    只比较字段，不作任何数学核验）。一致返回 None。"""
    if not isinstance(cert, dict):
        return "certificate_not_object"
    kind = cert_kind(cert)
    paired = (claimed == "proved" and kind in ("proved", "roots")) or \
             (claimed == "disproved" and kind == "counterexample")
    if not paired:
        return "claimed_kind_mismatch claimed=%r kind=%r" % (claimed, kind)
    cert_given = cert.get("given", "")
    if isinstance(cert_given, list):
        cert_given = "\n".join(cert_given)
    if cert.get("goal") != problem["goal"] or cert.get("domain") != problem["domain"] \
            or cert_given != given_text(problem):
        return "certificate_case_mismatch"
    return None


def verify_certificate(problem, cert, claimed, worktree, cert_path,
                       timeout_s=PROCESS_TIMEOUT_S):
    """新子进程以目标树 CLI 核验器重放证书。返回 (status, substatus, segment)。"""
    seg = {}
    problem = {"goal": problem["goal"], "given": list(problem["given"]),
               "domain": problem["domain"]}
    err = binding_error(problem, cert, claimed)
    if err is not None:
        return ("VERIFY_FAILED", err, seg)
    cert_path = Path(cert_path)
    cert_path.parent.mkdir(parents=True, exist_ok=True)
    cert_path.write_text(json.dumps(cert, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    data = cert_path.read_bytes()
    seg["certificate"] = {"path": str(cert_path), "kind": cert_kind(cert),
                          "sha256": hashlib.sha256(data).hexdigest()}
    seg["target_root"] = str(Path(worktree).resolve())
    seg["verify_cwd"] = seg["target_root"]
    cmd = [sys.executable, "-B", "-m", "descent", "verify", problem["goal"]]
    for g in problem["given"]:
        cmd += ["--given", g]
    cmd += ["--domain", problem["domain"], str(cert_path)]
    res = run_process(cmd, cwd=worktree, worktree=worktree, timeout_s=timeout_s)
    seg["verify"] = compact(res)
    if res["timed_out"]:
        return ("VERIFY_FAILED", "verify_timeout", seg)
    if res["exit_code"] != 0:
        return ("VERIFY_FAILED", "verify_exit_%s" % res["exit_code"], seg)
    out = res["stdout"]
    if cert_kind(cert) == "counterexample":
        if "反例成立" in out and "命题成立" not in out:
            return ("DISPROVED", "prove+verify_exit0_counterexample", seg)
    elif "命题成立" in out and "反例成立" not in out:
        return ("PROVED", "prove+verify_exit0", seg)
    return ("VERIFY_FAILED", "verify_wording_mismatch", seg)


def classify_worker_result(result):
    """纯分类：搜索子进程结果 -> (status, substatus, cert)。
    status 为 CLAIMED 时表示搜索声称 proved/disproved，须再经独立重放。"""
    if not isinstance(result, dict) or "status" not in result:
        return ("ERROR", "worker_bad_output", None)
    claimed = result["status"]
    if claimed == "error":
        return ("ERROR", str(result.get("error", "worker_error"))[:500], None)
    if claimed not in ("proved", "disproved", "unknown"):
        return ("ERROR", "worker_unknown_status=%r" % (claimed,), None)
    cert = result.get("certificate")
    if claimed in ("proved", "disproved"):
        if not isinstance(cert, dict):
            return ("VERIFY_FAILED", "claimed_but_no_certificate", None)
        return ("CLAIMED", claimed, cert)
    if cert is not None:
        return ("ERROR", "unknown_with_certificate", None)
    reason = str((result.get("stats") or {}).get("reason", ""))
    return ("REJECTED" if reason.startswith("拒绝") else "UNKNOWN", reason, None)


# ---------------- 逐题测量（主进程只收集） ----------------

def _safe_name(case_id):
    return "".join(c if c.isalnum() or c in "-_" else "_" for c in str(case_id))[:80] or "case"


def measure_search(problem, worktree, certs_dir, timeout_s=PROCESS_TIMEOUT_S):
    """新子进程搜索 +（若有证书）独立子进程重放。主进程不作数学判断。"""
    worktree = Path(worktree).resolve()
    payload = json.dumps(search_payload(problem), ensure_ascii=False)
    cmd = [sys.executable, "-B", str(THIS_FILE), "--search-worker"]
    res = run_process(cmd, cwd=worktree, worktree=worktree,
                      input_text=payload + "\n", timeout_s=timeout_s)
    seg = {"run": compact(res, with_stdout=False), "elapsed_s": res["elapsed_s"]}
    if res["timed_out"]:
        seg.update(status="TIMEOUT", substatus="search_worker_timeout")
        return seg
    if res["exit_code"] != 0:
        seg.update(status="ERROR", substatus="search_worker_exit_%s" % res["exit_code"])
        return seg
    result = _last_json_line(res["stdout"])
    status, substatus, cert = classify_worker_result(result)
    seg["stats"] = (result or {}).get("stats") or {}
    seg["imports"] = (result or {}).get("imports")
    seg["target_root"] = (result or {}).get("target_root")
    if status != "CLAIMED":
        seg.update(status=status, substatus=substatus)
        return seg
    vstatus, vsub, vseg = verify_certificate(
        problem, cert, substatus, worktree,
        Path(certs_dir) / (_safe_name(problem["case_id"]) + ".proof.json"),
        timeout_s=timeout_s)
    seg.update(vseg)
    seg.update(status=vstatus, substatus=vsub, claimed=substatus)
    return seg


def run_local_transform(problem, worktree, local_time_budget_s=LOCAL_TIME_BUDGET_S,
                        timeout_s=PROCESS_TIMEOUT_S):
    """局部有条件变换的单独测量（独立进程、独立固定预算）。
    返回记录的结论域仅为 local_guarded_lift_only，永不写 PROVED。"""
    worktree = Path(worktree).resolve()
    payload = dict(search_payload(problem))
    payload["local_time_budget_s"] = local_time_budget_s
    cmd = [sys.executable, "-B", str(THIS_FILE), "--local-worker"]
    res = run_process(cmd, cwd=worktree, worktree=worktree,
                      input_text=json.dumps(payload, ensure_ascii=False) + "\n",
                      timeout_s=timeout_s)
    record = {"scope": "local_guarded_lift_only",
              "not_whole_problem": True,
              "budget": {"time_budget_s": local_time_budget_s,
                         "enum_budget": LOCAL_ENUM_BUDGET},
              "elapsed_s": res["elapsed_s"]}
    if res["timed_out"]:
        record.update(status="local_timeout", substatus="local_worker_timeout")
        return record
    if res["exit_code"] != 0:
        record.update(status="local_error",
                      substatus="local_worker_exit_%s" % res["exit_code"])
        return record
    result = _last_json_line(res["stdout"])
    if not isinstance(result, dict) or result.get("status") not in (
            "local_verified", "local_unknown", "error"):
        record.update(status="local_error", substatus="local_worker_bad_output")
        return record
    record.update(status=result["status"],
                  substatus=str(result.get("error", ""))[:500],
                  verified_count=result.get("verified_count"),
                  branches=result.get("branches") or [],
                  rejected=result.get("rejected") or [],
                  stats=result.get("stats") or {},
                  imports=result.get("imports"),
                  target_root=result.get("target_root"))
    return record


def measure_entry(entry, worktree, certs_dir, *, local=False,
                  local_time_budget_s=LOCAL_TIME_BUDGET_S,
                  timeout_s=PROCESS_TIMEOUT_S):
    """测量一条题单记录。无效条目不进入搜索；局部记录独立成栏，
    状态互不影响（局部有结果也绝不改变整题状态）。"""
    record = {"case_id": entry["case_id"], "elapsed_s": None}
    if entry["problem"] is None:
        record.update(status="INVALID_CASE", substatus=entry["invalid_reason"] or "invalid",
                      problem=None)
        return record
    problem = entry["problem"]
    record["problem"] = {"goal": problem["goal"], "given": list(problem["given"]),
                         "domain": problem["domain"]}
    seg = measure_search(problem, worktree, certs_dir, timeout_s=timeout_s)
    record.update(seg)
    record["elapsed_s"] = seg.get("elapsed_s")
    if local:
        record["local_transform"] = run_local_transform(
            problem, worktree, local_time_budget_s=local_time_budget_s,
            timeout_s=timeout_s)
    return record


def diff_records(baseline_records, final_records):
    """逐题并列两树结果（纯汇总，不计分、不取最好）。"""
    final_by_id = {r["case_id"]: r for r in final_records}
    rows = []
    for base in baseline_records:
        fin = final_by_id.get(base["case_id"])
        rows.append({
            "case_id": base["case_id"],
            "baseline_status": base.get("status"),
            "final_status": fin.get("status") if fin else None,
            "changed": bool(fin) and base.get("status") != fin.get("status"),
            "baseline_elapsed_s": base.get("elapsed_s"),
            "final_elapsed_s": fin.get("elapsed_s") if fin else None,
        })
    return rows


def _git_head(worktree):
    try:
        r = subprocess.run(["git", "-C", str(worktree), "rev-parse", "HEAD"],
                           capture_output=True, text=True, timeout=10)
        return r.stdout.strip() if r.returncode == 0 else None
    except Exception:
        return None


def _status_counts(records):
    counts = {}
    for r in records:
        counts[r.get("status")] = counts.get(r.get("status"), 0) + 1
    return counts


# ---------------- 主入口 ----------------

def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cases", default=None, help="题单 JSON/JSONL 路径（测量模式必填）")
    ap.add_argument("--out", default=None, help="新建或空的输出目录")
    ap.add_argument("--worktree", default=None, help="目标工作树（单树模式，默认测量器所在树）")
    ap.add_argument("--baseline-worktree", default=None, help="基线工作树（与 --final-worktree 成对）")
    ap.add_argument("--final-worktree", default=None, help="最终工作树（与 --baseline-worktree 成对）")
    ap.add_argument("--local", action=argparse.BooleanOptionalAction, default=False,
                    help="额外单独测量局部有条件变换（固定预算 LOCAL_TIME_BUDGET_S）")
    ap.add_argument("--expect-input-sha256", default=None,
                    help="期望题单文件 sha256（仅比对记录，不一致退出 2）")
    ap.add_argument("--verify-cert", default=None, help="仅核验模式：证书 JSON 路径")
    ap.add_argument("--goal", default=None, help="仅核验模式：原始 goal")
    ap.add_argument("--given", action="append", default=[], help="仅核验模式：一条已知条件，可重复")
    ap.add_argument("--domain", default=None, help="仅核验模式：变量范围")
    ap.add_argument("--claimed", choices=("proved", "disproved"),
                    default=None, help="仅核验模式：声称的结论")
    ap.add_argument("--search-worker", action="store_true", help=argparse.SUPPRESS)
    ap.add_argument("--local-worker", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args(argv)
    if args.search_worker:
        return search_worker()
    if args.local_worker:
        return local_worker()

    if args.verify_cert:
        if not (args.goal and args.domain and args.claimed):
            ap.error("--verify-cert 模式须给 --goal/--domain/--claimed")
        worktree = Path(args.worktree).resolve() if args.worktree else REPO
        problem = {"case_id": "verify-cert", "goal": args.goal,
                   "given": list(args.given), "domain": args.domain}
        try:
            cert = json.loads(Path(args.verify_cert).expanduser().read_text(encoding="utf-8"))
        except Exception as exc:
            print(json.dumps({"status": "VERIFY_FAILED",
                              "substatus": "cert_unreadable: %s" % exc}, ensure_ascii=False))
            return 2
        import tempfile
        tmp = Path(tempfile.mkdtemp(prefix="four-transfer-verify-")) / "cert.proof.json"
        try:
            status, substatus, seg = verify_certificate(
                problem, cert, args.claimed, worktree, tmp)
        finally:
            tmp.unlink(missing_ok=True)
            tmp.parent.rmdir()
        print(json.dumps({"status": status, "substatus": substatus,
                          "certificate": seg.get("certificate")}, ensure_ascii=False))
        return 0 if status in ("PROVED", "DISPROVED") else 2

    if not args.cases:
        ap.error("--cases 必填（或使用 --verify-cert 模式）")
    if not args.out:
        ap.error("--out 必填（新建或空目录）")
    if bool(args.baseline_worktree) != bool(args.final_worktree):
        ap.error("--baseline-worktree 与 --final-worktree 须成对给出")
    if args.baseline_worktree and args.worktree:
        ap.error("--worktree 不与双树模式混用")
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
    if args.baseline_worktree:
        trees = {"baseline": Path(args.baseline_worktree).resolve(),
                 "final": Path(args.final_worktree).resolve()}
    else:
        trees = {"target": Path(args.worktree).resolve() if args.worktree else REPO}
    summary = {
        "schema": SCHEMA,
        "preregistration": {
            "entry": _ENTRY,
            "verify_entry": _VERIFY_ENTRY,
            "process_timeout_s": PROCESS_TIMEOUT_S,
            "budget_policy": "search called with library defaults; no per-problem budget arguments",
            "selection": "single registered entry per tree; no best-of selection; answer metadata never passed to search",
            "sealed_input_sha256": args.expect_input_sha256,
            "local": {"enabled": bool(args.local),
                      "time_budget_s": LOCAL_TIME_BUDGET_S,
                      "enum_budget": LOCAL_ENUM_BUDGET,
                      "scope": "local_guarded_lift_only (separate budget, never merged into whole-problem status)"},
        },
        "input": {"path": str(Path(args.cases).expanduser().resolve()),
                  "file_sha256": file_sha,
                  "problems_sha256": problems_sha256(entries),
                  "n_entries": len(entries),
                  "n_valid": sum(1 for e in entries if e["problem"] is not None)},
        "worktrees": {label: {"path": str(p), "head": _git_head(p)} for label, p in trees.items()},
        "runs": {},
        "diff": None,
        "problems": [],
    }
    if args.expect_input_sha256 and args.expect_input_sha256 != file_sha:
        summary["problems"].append({"case_id": None, "route": "input",
                                    "status": "INPUT_SHA_MISMATCH",
                                    "substatus": "expected %s got %s" % (args.expect_input_sha256, file_sha)})

    def flush():
        bad = []
        for label, records in summary["runs"].items():
            for r in records:
                if r.get("status") in BAD_STATUSES:
                    bad.append({"case_id": r["case_id"], "tree": label,
                                "status": r["status"], "substatus": r.get("substatus", "")})
        input_bad = [p for p in summary["problems"] if p.get("route") == "input"]
        summary["problems"] = input_bad + bad
        (out / "summary.json").write_text(
            json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        return bad + input_bad

    for label, tree in trees.items():
        summary["runs"][label] = []
        certs_dir = out / "certs" / label
        certs_dir.mkdir(parents=True, exist_ok=True)
        for entry in entries:
            print("[%s] %s start" % (label, entry["case_id"]), file=sys.stderr, flush=True)
            record = measure_entry(entry, tree, certs_dir, local=args.local)
            summary["runs"][label].append(record)
            print("[%s] %s -> %s (%.3fs)" % (label, entry["case_id"], record["status"],
                                            record.get("elapsed_s") or 0.0),
                  file=sys.stderr, flush=True)
            flush()
    if set(trees) == {"baseline", "final"}:
        summary["diff"] = diff_records(summary["runs"]["baseline"], summary["runs"]["final"])
    bad = flush()
    print(json.dumps({"input_file_sha256": file_sha,
                      "counts": {label: _status_counts(recs)
                                 for label, recs in summary["runs"].items()},
                      "problems": bad}, ensure_ascii=False))
    return 2 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
