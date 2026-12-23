"""旧表（与通用步表）最后一步遗漏的生成与重放基准。

两种输入（二选一）：

* --archive results/invariants/guarded_lifts.json：先由
  benchmarks.guarded_lifts.verify_archive 完整重验旧归档，再把
  第10题条目逐项转换成 guarded-gap-table/1 步表：每条有条件
  分支的 F 多项式拆为整数矩阵 A 与平移 c（常数项），并加入
  分支内嵌基证书给出的去重 r=0 基变换。转换只解析实际输入，
  不写死步的数值。
* --table <table.json>：直接读取同格式步表 JSON。

输出一份 JSON（含内嵌步表、下降族证书、v 下降证书、有限模证书，
以及由下降参数导出的第一层定向有限模证书），重放时用
descent.qguard_gap_check.verify 逐张独立核验，核验端不信任
本脚本的任何汇总数字。

用法（仓库根目录）：
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_gap \
      --archive results/invariants/guarded_lifts.json \
      --out results/four/gap-old.json
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_gap \
      --table <table.json> --out <out.json>
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_gap \
      --verify results/four/gap-old.json
"""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import io
import json
import sys
import time
from pathlib import Path

from descent.qguard_gap_check import canonical_sha256, parse_table, verify
from descent.qguard_gap_search import (finite_certificate_for, search_descent,
                                       search_finite, search_v_descent)

SCHEMA = "guarded-gap-benchmark/1"


def _load_json(path):
    return json.loads(Path(path).expanduser().read_text(encoding="utf-8"))


def _affine_rows(F, witnesses_int):
    """把证书 F 多项式列表逐项拆为 (A 行, 常数)，只接受一次项与常数项。"""
    A, c = [], []
    for poly in F:
        row = [0] * len(witnesses_int)
        const = 0
        for mono, coef in poly.items():
            coef = int(coef)
            if mono == "":
                const = coef
            elif len(mono) == 1 and mono in witnesses_int:
                row[witnesses_int.index(mono)] = coef
            else:
                raise ValueError("F 含非仿射项: %r" % (mono,))
        A.append(row)
        c.append(const)
    return A, c


def build_old_table(archive_path):
    """重验旧归档后把第10题条目转换成步表（基变换去重后置于最前）。"""
    from benchmarks.guarded_lifts import verify_archive
    from descent.qlift_check import _norm_problem, _parse_problem
    with contextlib.redirect_stdout(io.StringIO()):
        rc = verify_archive(str(archive_path))
    if rc != 0:
        raise ValueError("旧归档重验失败，拒绝转换")
    data = _load_json(archive_path)
    entry = next((p for p in data.get("problems") or []
                  if isinstance(p, dict) and p.get("case_id") == "main-10"), None)
    if entry is None:
        raise ValueError("归档缺少 main-10 条目")
    spec = entry["problem"]
    parsed = _parse_problem(_norm_problem(spec))
    wits = parsed["witnesses_int"]
    base_steps, seen = [], set()
    guarded_steps = []
    for branch in entry.get("guarded_branches") or []:
        cert = branch["certificate"]
        base = cert["base"]
        A, base_c = _affine_rows(base["F"], wits)
        if any(base_c):
            # 基变换按语义是纯线性的（r=0 基证书）；常数项非零则它不是
            # 基变换而是带平移的另一类步，拒绝按零常数转换，不得静默丢弃。
            raise ValueError("基变换 F 含非零常数项 %r，拒绝按纯线性基变换转换" % (base_c,))
        key = (base["k"], json.dumps(A))
        if key not in seen:
            seen.add(key)
            base_steps.append({"K": base["k"], "r": 0, "A": A,
                               "c": [0] * len(wits)})
        A, c = _affine_rows(cert["F"], wits)
        guarded_steps.append({"K": cert["k"], "r": cert["r"], "A": A, "c": c})
    base_steps.sort(key=lambda s: s["K"])
    return {"schema": "guarded-gap-table/1", "problem": spec,
            "steps": base_steps + guarded_steps}


def _sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _first_family_element(params):
    """下降族在 t=t_min+1、j=0 的首元素与其模数（导出定向有限模证书）。"""
    t = params["t_min"] + 1
    span = params["base_factor"] * params["prime"] ** (2 * t) * params["unit_modulus"]
    a = (params["alpha"]
         + params["base_factor"] * params["prime"] ** (2 * t) * params["unit_residue"]) % span
    return span, a


def build_result(table, source_desc, *, max_finite_modulus=512):
    started = time.time()
    descent_cert, descent_diag = search_descent(table)
    v_cert, v_diag = search_v_descent(table)
    finite_cert, finite_diag = search_finite(
        table, max_modulus=max_finite_modulus)
    targeted = None
    targeted_diag = {"status": "skipped_no_descent_certificate"}
    if descent_cert is not None:
        L, a = _first_family_element(descent_cert["params"])
        # 定向有限模只在规模可控时尝试（核验端另有枚举上限）
        if L <= 200000:
            targeted, targeted_diag = finite_certificate_for(table, L, a)
            targeted_diag = dict(targeted_diag)
            targeted_diag.update({"modulus": L, "residue": a})
    # 独立重放一遍（不信任搜索端的自检结果）
    verified = {}
    for name, cert in (("descent", descent_cert), ("v_descent", v_cert),
                       ("finite", finite_cert), ("targeted", targeted)):
        if cert is None:
            verified[name] = None
        else:
            verified[name] = verify(table, cert)
    parsed = parse_table(table)
    return {
        "schema": SCHEMA,
        "scope": ("相对给定步表的最后一步遗漏：证书参数族中的目标不能由"
                  "表内任一步作用于任一旧表示产生。不主张原命题真伪，"
                  "不涉及表外构造、有限种子与递归可达性"),
        "source": source_desc,
        "table_sha256": canonical_sha256(table),
        "table": table,
        "coeffs": list(parsed["coeffs"]),
        "domain": parsed["domain"],
        "step_count": len(parsed["steps"]),
        "steps_summary": [{"index": s["index"], "K": s["K"], "r": s["r"],
                           "u": list(s["u"]), "delta": s["delta"]}
                          for s in parsed["steps"]],
        "descent": {"diagnostics": descent_diag,
                    "certificate": descent_cert},
        "v_descent": {"diagnostics": v_diag,
                      "certificate": v_cert},
        "finite": {"diagnostics": finite_diag,
                   "certificate": finite_cert},
        "targeted_finite": {"diagnostics": targeted_diag,
                            "certificate": targeted},
        "replay": {name: (None if v is None else
                          {"status": v["status"],
                           "conclusion": v.get("conclusion"),
                           "detail": v.get("detail") if v["status"] == "verified" else v.get("reason")})
                   for name, v in verified.items()},
        "elapsed_s": round(time.time() - started, 3),
        "reproduction": [
            "PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_gap --verify <this.json>",
        ],
    }


def _replay_entry(res):
    """与 build_result 相同的 replay 条目构造（重算对照用）。"""
    if res is None:
        return None
    return {"status": res["status"],
            "conclusion": res.get("conclusion"),
            "detail": res.get("detail") if res["status"] == "verified"
            else res.get("reason")}


def verify_result(data):
    """独立重放结果文件内嵌的全部证书，并逐项核对 replay 汇总与重算一致。

    任一证书重验失败、或 replay 条目与“由证书重算的条目”不一致
    （包括无证书却标 verified、状态/结论/细节被篡改），抛 ValueError。
    旧档兼容：没有 v_descent 节与 v_descent replay 键的旧结果文件
    仍可重放；但只出现一边（伪造一边）同样拒绝。
    """
    if not isinstance(data, dict) or data.get("schema") != SCHEMA:
        raise ValueError("结果 schema 不合法")
    table = data.get("table")
    if table is None or data.get("table_sha256") != canonical_sha256(table):
        raise ValueError("结果内嵌步表哈希不一致")
    replay = data.get("replay")
    if not isinstance(replay, dict):
        raise ValueError("结果 replay 汇总缺失或不合法")
    sections = [("descent", "descent"), ("finite", "finite"),
                ("targeted_finite", "targeted")]
    if "v_descent" in data or "v_descent" in replay:
        sections.append(("v_descent", "v_descent"))
    allowed_keys = {rkey for _sec, rkey in sections}
    if set(replay) != allowed_keys:
        raise ValueError("replay 键集合与证书节不匹配: %r" % (sorted(replay),))
    found = 0
    for section, rkey in sections:
        cert = (data.get(section) or {}).get("certificate")
        if cert is None:
            if replay[rkey] is not None:
                raise ValueError(
                    "replay.%s 伪造：无对应证书却标为 %r" % (rkey, replay[rkey]))
            continue
        res = verify(table, cert)
        if res["status"] != "verified":
            raise ValueError("%s 证书重放失败: %s" % (section, res.get("reason")))
        if replay[rkey] != _replay_entry(res):
            raise ValueError(
                "replay.%s 与重算结果不一致（状态/结论/细节被篡改）" % rkey)
        found += 1
    return found


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--archive", default=None, help="旧 guarded_lifts 归档 JSON")
    ap.add_argument("--table", default=None, help="guarded-gap-table/1 步表 JSON")
    ap.add_argument("--out", default=None, help="输出 JSON（拒绝覆盖）")
    ap.add_argument("--verify", dest="verify_path", default=None,
                    help="重放既有结果 JSON（不能与 --out 同用）")
    ap.add_argument("--max-finite-modulus", type=int, default=512)
    args = ap.parse_args(argv)
    if not args.verify_path and bool(args.archive) == bool(args.table):
        ap.error("--archive 与 --table 须恰填其一（--verify 时可都省略）")
    if args.verify_path and args.out:
        ap.error("--verify 不能与 --out 同时使用")
    if args.verify_path:
        try:
            found = verify_result(_load_json(args.verify_path))
        except Exception as exc:
            print("ERROR: %s" % exc, file=sys.stderr)
            return 2
        print("verify-ok: %d 张证书经独立核验重放通过" % found)
        return 0
    if not args.out:
        ap.error("--out 必填（或使用 --verify）")
    out_path = Path(args.out).expanduser()
    if out_path.exists():
        print("ERROR: 输出已存在，拒绝覆盖: %s" % out_path, file=sys.stderr)
        return 2
    try:
        if args.archive:
            table = build_old_table(args.archive)
            source = {"type": "guarded_lifts_archive",
                      "file": Path(args.archive).name,
                      "sha256": _sha256_file(args.archive)}
        else:
            table = _load_json(args.table)
            source = {"type": "table_file", "file": Path(args.table).name,
                      "sha256": _sha256_file(args.table)}
        result = build_result(table, source,
                              max_finite_modulus=args.max_finite_modulus)
    except Exception as exc:
        print("ERROR: %s" % exc, file=sys.stderr)
        return 2
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("x", encoding="utf-8") as handle:
        handle.write(json.dumps(result, ensure_ascii=False, sort_keys=True,
                                separators=(",", ":")) + "\n")
    replay = result["replay"]
    print("steps=%d coeffs=%s descent=%s v=%s finite=%s targeted=%s elapsed=%.3fs" % (
        result["step_count"], result["coeffs"],
        descent_status(result), replay_status(result, "v_descent"),
        finite_status(result),
        targeted_status(result), result["elapsed_s"]), flush=True)
    print("written %s" % out_path, flush=True)
    return 0


def descent_status(result):
    cert = result["descent"]["certificate"]
    return "unknown" if cert is None else replay_status(result, "descent")


def finite_status(result):
    cert = result["finite"]["certificate"]
    return "unknown" if cert is None else replay_status(result, "finite")


def targeted_status(result):
    cert = result["targeted_finite"]["certificate"]
    return "unknown" if cert is None else replay_status(result, "targeted")


def replay_status(result, name):
    entry = result["replay"].get(name)
    return "unknown" if entry is None else entry["status"]


if __name__ == "__main__":
    sys.exit(main())
