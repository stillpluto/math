"""基准题单、工作进程输出和证书绑定的纯数据检查。"""
import hashlib
import json
from pathlib import Path

_CASE_LIST_KEYS = ("cases", "problems", "questions", "items", "data", "results")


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
