"""construct-v1 缺陷复现与修复重测（同预算四臂 + 等价改写 + 独立重放）。

用法示例：
  python3 -B results/constructfix/reproduce.py \
      --tree <被测树> --problems benchmarks/dir_sealed_n.json \
      --out results/constructfix/results-fixed-n.json \
      [--ids sn-07,sn-19] [--arms off,ablation,local,on] \
      [--variants orig,rename,reorder,scale2,scale3] \
      [--cross-tree <主干树用于交叉重放 qcheck] [--time-budget 5]

每题在目标树内以独立子进程运行 qsearch.prove(qrep=False)，
proved/disproved 证书再以独立子进程 qcheck.verify(qrep=False) 重放
（同树，如给 --cross-tree 再于该树交叉重放）。子进程固定
PYTHONHASHSEED=0。等价改写：单字母一一改名、前提换序、原子两边同乘
正整数 scaleN（整除原子不缩放且标记 incomplete，不计入等价结论）；
改写逻辑与既有 N 诊断器的口径一致并在此自包含复刻。
本脚本只读题面文件，不写被测树。
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time

ARMS = {
    "off": {"constructive": False},
    "ablation": {"constructive": True, "constructive_joint": False,
                 "constructive_products": True},
    "local": {"constructive": True, "constructive_joint": True,
              "constructive_products": False},
    "on": {"constructive": True, "constructive_joint": True,
           "constructive_products": True},
}
KEYWORDS = {"exists", "forall", "and", "or", "not", "gcd"}


# ---------------- 等价改写（自包含） ----------------

def _split_top(s, sep):
    parts, depth, start, i = [], 0, 0, 0
    while i < len(s):
        ch = s[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif depth == 0 and s.startswith(sep, i):
            parts.append(s[start:i])
            i += len(sep)
            start = i
            continue
        i += 1
    parts.append(s[start:])
    return parts


def _outer_parens(s):
    s = s.strip()
    if len(s) < 2 or s[0] != "(" or s[-1] != ")":
        return None
    depth = 0
    for i, ch in enumerate(s):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if depth == 0 and i < len(s) - 1:
            return None
    if depth != 0:
        return None
    return s[1:-1]


_OPS = [">=", "<=", ">", "<", "="]


def _scale_atom(s, ctx, factor):
    s = s.strip()
    if "|" in s:
        ctx["skipped_divisibility_atoms"] += 1
        return s
    depth = 0
    i = 0
    while i < len(s):
        ch = s[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif depth == 0:
            for op in _OPS:
                if s.startswith(op, i):
                    lhs, rhs = s[:i].strip(), s[i + len(op):].strip()
                    if not lhs or not rhs:
                        ctx["unscaled_atoms"] += 1
                        return s
                    ctx["scaled_atoms"] += 1
                    return "%d*(%s)%s%d*(%s)" % (factor, lhs, op, factor, rhs)
        i += 1
    ctx["unscaled_atoms"] += 1
    return s


def _scale_expr(s, ctx, factor):
    s = s.strip()
    inner = _outer_parens(s)
    if inner is not None:
        return "(" + _scale_expr(inner, ctx, factor) + ")"
    m = re.match(r"(exists|forall)\s+[^:]*:(.*)$", s, flags=re.S)
    if m:
        head = s[:m.start(2)]
        return head + _scale_expr(m.group(2).strip(), ctx, factor)
    for sep in ("=>", " & ", " and ", " or "):
        parts = _split_top(s, sep)
        if len(parts) > 1:
            return sep.join(_scale_expr(p, ctx, factor) for p in parts)
    return _scale_atom(s, ctx, factor)


def scale_problem(problem, factor):
    ctx = {"scaled_atoms": 0, "skipped_divisibility_atoms": 0,
           "unscaled_atoms": 0}
    goal = _scale_expr(problem["goal"], ctx, factor)
    given = [_scale_expr(g, ctx, factor) for g in problem["given"]]
    complete = ctx["skipped_divisibility_atoms"] == 0 and \
        ctx["unscaled_atoms"] == 0
    return ({"goal": goal, "given": given, "domain": problem["domain"]},
            {"transform": "atom_both_sides_x%d" % factor,
             "complete": complete, **ctx})


def rename_problem(problem):
    texts = [problem["goal"]] + list(problem["given"])
    vars_found = set()
    for tx in texts:
        for tok in re.findall(r"[A-Za-z]+", tx):
            if len(tok) == 1 and tok not in KEYWORDS:
                vars_found.add(tok)
    fresh = [c for c in "abcdefghijklmnopqrstuvwxyz" if c not in vars_found]
    mp = {v: fresh[i] for i, v in enumerate(sorted(vars_found))}

    def ren(s):
        return re.sub(r"[A-Za-z]+",
                      lambda m: mp.get(m.group(0), m.group(0)), s)

    return ({"goal": ren(problem["goal"]),
             "given": [ren(g) for g in problem["given"]],
             "domain": problem["domain"]},
            {"transform": "bijective_single_letter_rename",
             "complete": True, "mapping": mp})


def reorder_problem(problem):
    return ({"goal": problem["goal"],
             "given": list(reversed(list(problem["given"]))),
             "domain": problem["domain"]},
            {"transform": "reorder_given", "complete": True})


def make_variant(problem, variant):
    if variant == "orig":
        return (dict(problem), {"transform": "orig", "complete": True})
    if variant == "rename":
        return rename_problem(problem)
    if variant == "reorder":
        return reorder_problem(problem)
    if variant.startswith("scale"):
        return scale_problem(problem, int(variant[5:]))
    raise ValueError("unknown variant %r" % variant)


# ---------------- 子进程工人 ----------------

def _worker_search(tree):
    sys.path.insert(0, tree)
    from descent.qsearch import prove
    req = json.loads(sys.stdin.readline())
    t0 = time.monotonic()
    r = prove(req["goal"], "\n".join(req["given"]), req["domain"],
              time_budget=req["time_budget"], qrep=False, **req["kwargs"])
    stats = r.get("stats") or {}
    c = stats.get("constructive") or {}
    out = {
        "status": r.get("status"),
        "reason": stats.get("reason"),
        "nodes": stats.get("nodes"),
        "candidates": stats.get("candidates"),
        "elapsed_s": round(time.monotonic() - t0, 4),
        "constructive": {
            "attempts": c.get("attempts"), "reasons": c.get("reasons"),
            "cone_calls": c.get("cone_calls"), "pivots": c.get("pivots"),
            "proved": c.get("proved"), "mode": c.get("mode"),
            "evidence_kind": c.get("evidence_kind"),
            "fixed_tuples_reached": c.get("fixed_tuples_reached"),
            "columns": c.get("columns"), "rows": c.get("rows"),
        },
        "certificate": r.get("certificate"),
    }
    print(json.dumps(out, ensure_ascii=False))


def _worker_verify(tree):
    sys.path.insert(0, tree)
    from descent.qcheck import verify
    req = json.loads(sys.stdin.readline())
    ok = verify(req["goal"], req["cert"], given="\n".join(req["given"]),
                domain=req["domain"], qrep=False)
    print(json.dumps({"verified": ok is True}, ensure_ascii=False))


def _run_worker(mode, tree, payload, timeout=60):
    env = dict(os.environ)
    env["PYTHONHASHSEED"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONPATH"] = tree
    cmd = [sys.executable, "-B", os.path.abspath(__file__),
           "--worker-" + mode, tree]
    r = subprocess.run(cmd, input=json.dumps(payload), capture_output=True,
                       text=True, timeout=timeout, env=env, cwd=tree)
    lines = (r.stdout or "").strip().splitlines()
    if r.returncode != 0 or not lines:
        return {"error": (r.stderr or "")[-500:], "returncode": r.returncode}
    return json.loads(lines[-1])


# ---------------- 主驱动 ----------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tree")
    ap.add_argument("--problems")
    ap.add_argument("--out")
    ap.add_argument("--ids", default="")
    ap.add_argument("--arms", default="off,ablation,local,on")
    ap.add_argument("--variants", default="orig")
    ap.add_argument("--cross-tree", default="")
    ap.add_argument("--time-budget", type=float, default=5.0)
    ap.add_argument("--worker-search")
    ap.add_argument("--worker-verify")
    args = ap.parse_args()
    if args.worker_search:
        _worker_search(args.worker_search)
        return
    if args.worker_verify:
        _worker_verify(args.worker_verify)
        return
    if not args.tree or not args.problems or not args.out:
        ap.error("--tree/--problems/--out 必填")
    problems = json.loads(open(args.problems, encoding="utf-8").read())
    if isinstance(problems, dict):
        problems = problems["problems"]
    by_id = {p["case_id"]: p for p in problems}
    ids = [s for s in args.ids.split(",") if s] or [p["case_id"] for p in problems]
    arms = [s for s in args.arms.split(",") if s]
    variants = [s for s in args.variants.split(",") if s]
    rows = []
    for cid in ids:
        p0 = by_id[cid]
        base = {"goal": p0["goal"], "given": list(p0["given"]),
                "domain": p0["domain"]}
        for variant in variants:
            prob, info = make_variant(base, variant)
            for arm in arms:
                payload = {"goal": prob["goal"], "given": prob["given"],
                           "domain": prob["domain"],
                           "time_budget": args.time_budget,
                           "kwargs": ARMS[arm]}
                res = _run_worker("search", args.tree, payload)
                row = {"case_id": cid, "variant": variant, "arm": arm,
                       "transform_complete": info.get("complete"),
                       "transform_info": info, "result": res}
                cert = res.get("certificate") if isinstance(res, dict) else None
                if cert:
                    row["certificate_sha256"] = hashlib.sha256(
                        json.dumps(cert, ensure_ascii=False, sort_keys=True)
                        .encode()).hexdigest()
                    payload_v = {"goal": prob["goal"], "given": prob["given"],
                                 "domain": prob["domain"], "cert": cert}
                    row["replay_same_tree"] = _run_worker(
                        "verify", args.tree, payload_v)
                    if args.cross_tree:
                        row["replay_cross_tree"] = _run_worker(
                            "verify", args.cross_tree, payload_v)
                    del res["certificate"]
                rows.append(row)
                c = (res.get("constructive") or {}) if isinstance(res, dict) else {}
                print("%s %s %s %s att=%s reasons=%s" % (
                    cid, variant, arm, res.get("status"),
                    c.get("attempts"), c.get("reasons")), flush=True)
    summary = {}
    for row in rows:
        key = "%s/%s" % (row["variant"], row["arm"])
        summary.setdefault(key, {})[row["result"].get("status")] = \
            summary.setdefault(key, {}).get(row["result"].get("status"), 0) + 1
    out = {"tree": args.tree, "problems": args.problems,
           "problems_sha256": hashlib.sha256(
               open(args.problems, "rb").read()).hexdigest(),
           "time_budget_s": args.time_budget, "arms": arms,
           "variants": variants, "summary": summary, "rows": rows}
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, indent=1)
    print("WROTE", args.out, "rows=", len(rows))
    print(json.dumps(summary, ensure_ascii=False, indent=1))


if __name__ == "__main__":
    main()
