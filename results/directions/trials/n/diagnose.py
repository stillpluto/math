"""N 组增益最小可复现诊断（只读显式输入；不改正式测量；可移植）。

有界成功定义：冻结参数/预算（5s、qrep=False）内、经独立子进程
以原题 qcheck.verify(qrep=False) 重放核验的成功与差集。变体搜索、
证书扰动、逐层池枚举均为诊断观察，不计正式分数、不择优。

用法（无默认输入根、无通配越权搜索旧输出；缺项/散列不符/输出
已存在均拒绝；目标案例仅由冻结差集程序导出，无题号专用逻辑）：

  python3 -B diagnose.py \
    --trials-root <trials/n 目录> \
    --main-tree <主干树> --constructive-tree <构造树> \
    --dev-file <开发集 json> \
    --sealed-file <封存集 json> [--sealed-file ...] \
    --hash-file <SHA256SUMS 清单: 每行 "<64hex>  <绝对路径>"> \
    --out <不存在的新输出 json 路径>

覆盖口径：
- 证书重放：逐证书新子进程 qcheck(qrep=False)（本树与主干交叉）
  及 proofcheck 异常口径记录；
- 证书扰动：combination 原子的 change_ref/coeff_plus1/
  delete_term/delete_square 逐项重放（删项仍通过只逐项记录，
  不概括为无误或有误；核验器可能按原文上下文回退）；
- 逐层池成员：仅主干/构造树 witness_candidates 精确多项式
  成员反事实枚举（不喂搜索器）；joint/qjoint 可达性按 #211 用
  原始未代换量词链/正文核对，等式-only 投影单独分区且不作
  自然入口结论；
- 真实重搜：原题逐臂同参复跑及求解臂第二次重复、变量一一
  改名、前提换序、原子同乘正整数变体搜索（证书不喂搜索器，
  成功后另起进程以变体原题重放）；每变体含无增益对照臂；
- 模板签名：exact/alpha/skeleton 字符串签名比较，不推断独立性。
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

KEYWORDS = {"exists", "forall", "and", "or", "not", "gcd"}


def reject(msg):
    print("REJECT: %s" % msg, file=sys.stderr)
    sys.exit(2)


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def parse_hash_file(path):
    entries = {}
    for ln, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        m = re.match(r"^([0-9a-fA-F]{64})\s+(.+)$", line)
        if not m:
            reject("hash-file 第%d行格式不合规" % ln)
        p = Path(m.group(2).strip())
        if not p.is_absolute():
            reject("hash-file 第%d行路径须为绝对路径" % ln)
        entries[str(p)] = m.group(1).lower()
    if not entries:
        reject("hash-file 无条目")
    return entries


def require_hashed(path, hash_map, verified):
    key = str(Path(path))
    if key not in hash_map:
        reject("缺散列条目: %s" % key)
    actual = sha256(path)
    if actual != hash_map[key]:
        reject("散列不符: %s (清单 %s, 实际 %s)" % (key, hash_map[key], actual))
    verified.append({"path": key, "sha256": actual})


# ---------------- 子进程工人（树由显式参数传入） ----------------

def run_worker(mode, tree, payload, timeout=180):
    env = dict(os.environ)
    env["PYTHONPATH"] = str(tree)
    env["PYTHONHASHSEED"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    cmd = [sys.executable, "-B", str(Path(__file__).resolve()),
           "--worker-" + mode, str(tree)]
    r = subprocess.run(cmd, input=json.dumps(payload), capture_output=True,
                       text=True, timeout=timeout, env=env)
    lines = (r.stdout or "").strip().splitlines()
    if not lines:
        reject("worker %s 无输出: %s" % (mode, (r.stderr or "")[-400:]))
    return json.loads(lines[-1])


def worker_contexts(tree):
    sys.path.insert(0, str(tree))
    from descent import qcheck
    from descent.qformula import formula_to_json
    req = json.loads(sys.stdin.readline())
    orig = qcheck._Verifier._r_exists_intro
    records = []

    def wrap(self, node, gamma, params, goal, depth):
        records.append({
            "gamma": [formula_to_json(g) for g in gamma],
            "params": list(params),
            "goal": formula_to_json(goal),
            "witness": node.get("witness"),
            "depth": depth,
        })
        return orig(self, node, gamma, params, goal, depth)

    qcheck._Verifier._r_exists_intro = wrap
    out = {}
    try:
        for item in req["items"]:
            records.clear()
            ok = qcheck.verify(item["goal"], item["cert"],
                                "\n".join(item["given"]), item["domain"],
                                qrep=False)
            out[item["case_id"]] = {"verified": ok is True,
                                    "domain": item["domain"],
                                    "layers": list(records)}
    finally:
        qcheck._Verifier._r_exists_intro = orig
    print(json.dumps(out, ensure_ascii=False, default=str))


def worker_pools(tree):
    # #211 修正：逐层 witness_candidates 成员按证书顺序代换后的上下文
    # 计算（该部分与审查 pool 复核一致）；joint/qjoint 可达性必须用
    # 原始未代换公式：prepare 后的原始量词链、原始内层正文（混合
    # =/>=）。不得把已代换的下一层正文当原始链传递。等式-only
    # 投影是额外候选分析，不是自然入口调用，单独分区记录。
    sys.path.insert(0, str(tree))
    from descent import qsearch
    from descent.qformula import (And, Exists, formula_from_json,
                                  parse_formula, parse_given, poly_from_json,
                                  poly_to_json, prepare)
    req = json.loads(sys.stdin.readline())
    calls = {"witness_candidates": 0, "joint_witnesses_original": 0,
             "qjoint_tuples_original": 0, "qjoint_equalities_only_extra": 0}
    out = {}
    for cid, ctx in req["cases"].items():
        prov = qsearch._Prover(ctx["domain"], time.monotonic() + 120)
        entries = []
        for li, lay in enumerate(ctx["layers"]):
            gamma = tuple(formula_from_json(g) for g in lay["gamma"])
            params = tuple(lay["params"])
            goal = formula_from_json(lay["goal"])
            witness = poly_from_json(lay["witness"]) if lay["witness"] else {}
            entry = {"layer": li, "depth": lay["depth"],
                     "gamma_len": len(gamma), "params": list(params)}
            if not isinstance(goal, Exists):
                entry["note"] = "goal-not-exists"
                entries.append(entry)
                continue
            calls["witness_candidates"] += 1
            pool = prov.witness_candidates(goal.body, goal.var, params, gamma)
            exact_idx = None
            for pi, w in enumerate(pool):
                if dict(w) == dict(witness):
                    exact_idx = pi
                    break
            entry["pool_size"] = len(pool)
            entry["exact_in_raw_pool"] = exact_idx is not None
            entry["exact_index"] = exact_idx
            entry["cert_witness"] = lay["witness"]
            entry["joint_qjoint_note"] = (
                "per-layer substituted joint/qjoint fields removed in #211; "
                "use original_chain_analysis (original unsubstituted chain/body)")
            entries.append(entry)

        analysis = None
        orig = ctx.get("problem")
        if orig:
            gamma0, f0, params0, _wrapped = prepare(
                parse_formula(orig["goal"]),
                parse_given("\n".join(orig["given"])))
            chain = []
            body = f0
            while isinstance(body, Exists):
                chain.append(body.var)
                body = body.body
            cert_tuple = [poly_from_json(lay["witness"]) if lay["witness"] else {}
                          for lay in ctx["layers"]]

            def _tuple_eq(tup):
                return (tup is not None and len(tup) == len(cert_tuple)
                        and all(dict(a) == dict(b)
                                for a, b in zip(tup, cert_tuple)))

            def _tuples_json(tuples):
                return [[poly_to_json(w) for w in tup] for tup in (tuples or [])]

            analysis = {
                "kind_note": (
                    "original_chain_analysis: joint/qjoint called with the "
                    "ORIGINAL unsubstituted quantifier chain and innermost "
                    "body from prepare(parse_formula(goal), parse_given(given)); "
                    "equalities-only projection is an EXTRA candidate analysis, "
                    "not a natural-entry call"),
                "chain_original": chain,
                "params_original": list(params0),
                "cert_tuple_poly_to_json": [poly_to_json(w) for w in cert_tuple],
                "gating_note": (
                    "main-tree descent/qjoint.py _flatten_eqs returns None for "
                    "mixed =/>= bodies, so natural qjoint on the original mixed "
                    "body yields no tuples; natural call sites are the pure-eq "
                    "path and _joint_witnesses/_qjoint_tuples wrappers in qsearch"),
            }
            if hasattr(prov, "_joint_witnesses"):
                calls["joint_witnesses_original"] += 1
                try:
                    joint = prov._joint_witnesses(gamma0, params0, f0.body, f0.var)
                    analysis["joint_witnesses_original"] = {
                        "returned_poly_to_json": [poly_to_json(w) for w in (joint or [])],
                        "returned_equals_cert_tuple": _tuple_eq(joint),
                    }
                except Exception as e:
                    analysis["joint_witnesses_original"] = {"error": type(e).__name__}
            if hasattr(prov, "_qjoint_tuples"):
                calls["qjoint_tuples_original"] += 1
                try:
                    tuples = prov._qjoint_tuples(params0, tuple(chain), body)
                    analysis["qjoint_original_mixed_body"] = {
                        "tuple_count": len(tuples or []),
                        "tuples_poly_to_json": _tuples_json(tuples),
                        "cert_tuple_in_tuples": any(_tuple_eq(t) for t in (tuples or [])),
                    }
                except Exception as e:
                    analysis["qjoint_original_mixed_body"] = {"error": type(e).__name__}
                calls["qjoint_equalities_only_extra"] += 1
                try:
                    atoms = []
                    prov._collect_atoms(body, atoms)
                    eqs = [a for a in atoms if a.op == "="]
                    eq_formula = eqs[0] if eqs else body
                    for a in eqs[1:]:
                        eq_formula = And(eq_formula, a)
                    tuples_eq = (prov._qjoint_tuples(params0, tuple(chain), eq_formula)
                                 if eqs else [])
                    cert_idx = None
                    for gi, tup in enumerate(tuples_eq or []):
                        if _tuple_eq(tup):
                            cert_idx = gi + 1
                            break
                    analysis["qjoint_equalities_only_EXTRA_NOT_NATURAL_ENTRY"] = {
                        "tuple_count": len(tuples_eq or []),
                        "tuples_poly_to_json": _tuples_json(tuples_eq),
                        "cert_tuple_in_tuples": cert_idx is not None,
                        "cert_tuple_group_index_1based": cert_idx,
                    }
                except Exception as e:
                    analysis["qjoint_equalities_only_EXTRA_NOT_NATURAL_ENTRY"] = {
                        "error": type(e).__name__}
        out[cid] = {"layers": entries, "original_chain_analysis": analysis}
    print(json.dumps({"cases": out, "calls": calls}, ensure_ascii=False, default=str))


def _combination_atoms(node, acc):
    if isinstance(node, dict):
        ev = node.get("evidence")
        if (node.get("rule") == "atom" and isinstance(ev, dict)
                and ev.get("method") == "combination" and ev.get("terms")):
            acc.append(node)
        for v in node.values():
            _combination_atoms(v, acc)
    elif isinstance(node, list):
        for v in node:
            _combination_atoms(v, acc)


def worker_perturb(tree):
    import copy
    from fractions import Fraction
    sys.path.insert(0, str(tree))
    from descent import qcheck
    req = json.loads(sys.stdin.readline())
    calls = {"verify": 0}

    def replay(cert, item):
        calls["verify"] += 1
        try:
            ok = qcheck.verify(item["goal"], cert, "\n".join(item["given"]),
                               item["domain"], qrep=False)
            return ok is True, ""
        except Exception as e:
            return False, ("%s: %s" % (type(e).__name__, e))[:160]

    out = {}
    for item in req["items"]:
        cert = item["cert"]
        base_ok, base_err = replay(copy.deepcopy(cert), item)
        atoms = []
        _combination_atoms(copy.deepcopy(cert), atoms)
        atom_results = []
        for ai, _atom in enumerate(atoms):
            terms = _atom["evidence"].get("terms", [])
            squares = _atom["evidence"].get("squares", []) or []
            term_results = []
            for ti, term in enumerate(terms):
                trials = {}
                if len(terms) > 1:
                    new_ref = terms[(ti + 1) % len(terms)].get("ref")
                else:
                    new_ref = (term.get("ref", 0) or 0) + 1
                pc = copy.deepcopy(cert)
                pa = []
                _combination_atoms(pc, pa)
                pa[ai]["evidence"]["terms"][ti]["ref"] = new_ref
                ok, err = replay(pc, item)
                trials["change_ref"] = {"new_ref": new_ref, "accepted": ok, "error": err}
                pc = copy.deepcopy(cert)
                pa = []
                _combination_atoms(pc, pa)
                t = pa[ai]["evidence"]["terms"][ti]
                old = t.get("coeff", "1")
                t["coeff"] = str(Fraction(old) + 1)
                ok, err = replay(pc, item)
                trials["coeff_plus1"] = {"old_coeff": old, "accepted": ok, "error": err}
                pc = copy.deepcopy(cert)
                pa = []
                _combination_atoms(pc, pa)
                deleted = pa[ai]["evidence"]["terms"].pop(ti)
                ok, err = replay(pc, item)
                trials["delete_term"] = {"deleted_ref": deleted.get("ref"),
                                         "deleted_coeff": deleted.get("coeff"),
                                         "accepted": ok, "error": err}
                term_results.append({"term_index": ti,
                                     "ref": term.get("ref"),
                                     "coeff": term.get("coeff"),
                                     "trials": trials})
            square_results = []
            for si in range(len(squares)):
                pc = copy.deepcopy(cert)
                pa = []
                _combination_atoms(pc, pa)
                pa[ai]["evidence"]["squares"].pop(si)
                ok, err = replay(pc, item)
                square_results.append({"square_index": si, "accepted": ok,
                                       "error": err})
            atom_results.append({"atom_index": ai, "n_terms": len(terms),
                                 "n_squares": len(squares),
                                 "terms": term_results,
                                 "delete_square": square_results})
        out[item["case_id"]] = {"original_verified": base_ok,
                                "original_error": base_err,
                                "combination_atoms": atom_results}
    print(json.dumps({"cases": out, "calls": calls}, ensure_ascii=False, default=str))


def _compact_stats(stats):
    keep = {}
    if not isinstance(stats, dict):
        return keep
    for k in ("nodes", "candidates", "time", "reason", "reasons"):
        if k in stats:
            keep[k] = stats[k]
    for k in ("constructive", "conflict", "discovery", "legacy", "project"):
        v = stats.get(k)
        if isinstance(v, dict):
            sub = {}
            for kk in ("enabled", "joint", "products", "attempts", "local_successes",
                       "proved", "mode", "sources", "evidence_kind", "in_pool",
                       "squares_used", "add_square_columns_used", "used_witnesses",
                       "facts_used", "attempted", "reason", "omit", "squares",
                       "used_conditions", "condition_count", "joint_used",
                       "stage", "offset", "env_attempts", "combos_seen",
                       "cone_calls", "pivots", "limit_reasons", "envs_reached"):
                if kk in v:
                    sub[kk] = v[kk]
            keep[k] = sub
    return keep


def worker_search(tree):
    sys.path.insert(0, str(tree))
    from descent import qsearch
    req = json.loads(sys.stdin.readline())
    prob = req["problem"]
    res = qsearch.prove(prob["goal"], "\n".join(prob["given"]), prob["domain"],
                        **req["kwargs"])
    status = res.get("status")
    cert = res.get("certificate") if status in ("proved", "disproved") else None
    print(json.dumps({"status": status,
                      "certificate": cert,
                      "stats": _compact_stats(res.get("stats", {}))},
                     ensure_ascii=False, default=str))


def worker_verify(tree):
    sys.path.insert(0, str(tree))
    req = json.loads(sys.stdin.readline())
    item = req["item"]
    out = {"qcheck": None, "qcheck_error": "", "proofcheck": None,
           "proofcheck_error": ""}
    try:
        from descent import qcheck
        ok = qcheck.verify(item["goal"], item["cert"], "\n".join(item["given"]),
                           item["domain"], qrep=False)
        out["qcheck"] = ok is True
    except Exception as e:
        out["qcheck"] = False
        out["qcheck_error"] = ("%s: %s" % (type(e).__name__, e))[:200]
    try:
        from descent import proofcheck
        proofcheck.verify(item["goal"], item["cert"], "\n".join(item["given"]),
                          item["domain"])
        out["proofcheck"] = True
    except Exception as e:
        out["proofcheck"] = False
        out["proofcheck_error"] = ("%s: %s" % (type(e).__name__, e))[:200]
    print(json.dumps(out, ensure_ascii=False, default=str))


# ---------------- 通用文本变换 ----------------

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


def _scale_atom(s, ctx):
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
                    return "2*(%s)%s2*(%s)" % (lhs, op, rhs)
        i += 1
    ctx["unscaled_atoms"] += 1
    return s


def scale_expr(s, ctx):
    s = s.strip()
    inner = _outer_parens(s)
    if inner is not None:
        return "(" + scale_expr(inner, ctx) + ")"
    m = re.match(r"(exists|forall)\s+[^:]*:(.*)$", s, flags=re.S)
    if m:
        head = s[:m.start(2)]
        return head + scale_expr(m.group(2).strip(), ctx)
    for sep in ("=>", " & ", " and ", " or "):
        parts = _split_top(s, sep)
        if len(parts) > 1:
            return sep.join(scale_expr(p, ctx) for p in parts)
    return _scale_atom(s, ctx)


def scale_problem(problem):
    ctx = {"scaled_atoms": 0, "skipped_divisibility_atoms": 0, "unscaled_atoms": 0}
    goal = scale_expr(problem["goal"], ctx)
    given = [scale_expr(g, ctx) for g in problem["given"]]
    complete = ctx["skipped_divisibility_atoms"] == 0 and ctx["unscaled_atoms"] == 0
    return ({"goal": goal, "given": given, "domain": problem["domain"]},
            {"transform": "atom_both_sides_x2", "complete": complete, **ctx})


def rename_problem(problem):
    texts = [problem["goal"]] + list(problem["given"])
    vars_found = set()
    for tx in texts:
        for tok in re.findall(r"[A-Za-z]+", tx):
            if len(tok) == 1:
                vars_found.add(tok)
    fresh = [c for c in "abcdefghijklmnopqrstuvwxyz" if c not in vars_found]
    mp = {v: fresh[i] for i, v in enumerate(sorted(vars_found))}

    def ren(s):
        return re.sub(r"[A-Za-z]+", lambda m: mp.get(m.group(0), m.group(0)), s)

    out = {"goal": ren(problem["goal"]),
           "given": [ren(g) for g in problem["given"]],
           "domain": problem["domain"]}
    return out, {"transform": "bijective_single_letter_rename",
                 "complete": True, "mapping": mp}


def reorder_problem(problem):
    out = {"goal": problem["goal"],
           "given": list(reversed(list(problem["given"]))),
           "domain": problem["domain"]}
    return out, {"transform": "given_order_reversed", "complete": len(out["given"]) >= 2}


# ---------------- 同形/模板签名 ----------------

def _alpha(s, mp):
    def rep(m):
        t = m.group(0)
        if t in KEYWORDS:
            return t
        if t not in mp:
            mp[t] = "v%d" % len(mp)
        return mp[t]
    return re.sub(r"[A-Za-z]+", rep, s)


def signatures(problem):
    exact = (problem["goal"], tuple(problem["given"]), problem["domain"])
    mp = {}
    alpha = (_alpha(problem["goal"], mp),
             tuple(_alpha(g, mp) for g in problem["given"]),
             problem["domain"])

    def skel(x):
        if isinstance(x, str):
            return re.sub(r"\d+(?:/\d+)?", "#", x)
        return tuple(skel(v) for v in x)
    return {"exact": exact, "alpha": alpha, "skeleton": skel(alpha)}


def load_case_list(path):
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if isinstance(data, dict):
        for k in ("problems", "cases", "entries", "items", "records"):
            if isinstance(data.get(k), list):
                data = data[k]
                break
    out = []
    if not isinstance(data, list):
        return out
    for it in data:
        if not isinstance(it, dict) or not isinstance(it.get("goal"), str):
            # 嵌套 problem 形
            inner = it.get("problem") if isinstance(it.get("problem"), dict) else None
            if not inner or not isinstance(inner.get("goal"), str):
                continue
            it = inner
        given = it.get("given", it.get("givens", []))
        if isinstance(given, str):
            given = [given] if given.strip() else []
        if not isinstance(given, list) or not all(isinstance(x, str) for x in given):
            continue
        out.append({"case_id": str(it.get("case_id", it.get("id", "?"))),
                    "goal": it["goal"], "given": list(given),
                    "domain": it.get("domain", "integer")})
    return out


# ---------------- 主流程 ----------------

def load_groups(trials_root):
    groups = {}
    for p in sorted(Path(trials_root).glob("*/summary.json")):
        s = json.loads(p.read_text(encoding="utf-8"))
        runs_list = list(s["runs"].values())[0]
        runs = {r["case_id"]: r for r in runs_list}
        groups[p.parent.name] = {"summary": s, "runs": runs, "path": p,
                                 "tree": s["target"]["path"]}
    return groups


def prove_kwargs(summary):
    kw = {"time_budget": 5.0, "qrep": False}
    param = summary["preregistration"].get("component_param")
    if isinstance(param, dict):
        kw.update(param)
    return kw


def main():
    for flag, fn in (("--worker-contexts", worker_contexts),
                     ("--worker-pools", worker_pools),
                     ("--worker-perturb", worker_perturb),
                     ("--worker-search", worker_search),
                     ("--worker-verify", worker_verify)):
        if flag in sys.argv:
            return fn(sys.argv[sys.argv.index(flag) + 1])
    ap = argparse.ArgumentParser(
        description="N 增益最小可复现诊断（显式输入；无默认根/输出）")
    ap.add_argument("--worker-contexts", default=None)
    ap.add_argument("--worker-pools", default=None)
    ap.add_argument("--worker-perturb", default=None)
    ap.add_argument("--worker-search", default=None)
    ap.add_argument("--worker-verify", default=None)
    ap.add_argument("--trials-root", required=True, help="含各组 summary.json 的目录")
    ap.add_argument("--main-tree", required=True)
    ap.add_argument("--constructive-tree", required=True)
    ap.add_argument("--dev-file", required=True)
    ap.add_argument("--sealed-file", action="append", required=True,
                    help="显式封存集文件（可重复；不通配）")
    ap.add_argument("--hash-file", required=True,
                    help="SHA256SUMS 清单，每行 '<64hex>  <绝对路径>'")
    ap.add_argument("--out", required=True, help="不存在的新输出路径")
    args = ap.parse_args()

    out_path = Path(args.out)
    if out_path.exists():
        reject("输出已存在，拒绝覆盖: %s" % out_path)
    if out_path.parent and not out_path.parent.is_dir():
        reject("输出父目录不存在: %s" % out_path.parent)
    trials_root = Path(args.trials_root)
    trees = {"main": Path(args.main_tree),
             "constructive": Path(args.constructive_tree)}
    for label, tp in (("trials-root", trials_root), *trees.items()):
        if not tp.is_dir():
            reject("%s 不存在或不是目录: %s" % (label, tp))
    for label in list(trees):
        if not (trees[label] / "descent" / "qcheck.py").is_file():
            reject("树 %s 缺 descent/qcheck.py" % label)
        if not (trees[label] / "descent" / "qsearch.py").is_file():
            reject("树 %s 缺 descent/qsearch.py" % label)
    dev_file = Path(args.dev_file)
    sealed_files = [Path(p) for p in args.sealed_file]
    for p in [dev_file, *sealed_files, Path(args.hash_file)]:
        if not p.is_file():
            reject("输入文件不存在: %s" % p)
    hash_map = parse_hash_file(args.hash_file)
    groups = load_groups(trials_root)
    if not groups:
        reject("trials-root 下无 */summary.json: %s" % trials_root)

    # 目标仅由差集导出：任一组已解（非 UNKNOWN）且存在证书
    targets = set()
    solving = collections.defaultdict(list)  # case -> [group names in load order]
    for gname in sorted(groups):
        for cid, r in groups[gname]["runs"].items():
            if r.get("status") in ("PROVED", "DISPROVED"):
                targets.add(cid)
                solving[cid].append(gname)
    targets = sorted(targets)
    if not targets:
        reject("无已解目标，差集为空")

    verified = []
    for g in groups.values():
        require_hashed(g["path"], hash_map, verified)
    require_hashed(dev_file, hash_map, verified)
    for p in sealed_files:
        require_hashed(p, hash_map, verified)

    def cert_obj(gname, case):
        rel = groups[gname]["runs"][case]["certificate"]["path"]
        p = trials_root / gname / rel
        if not p.is_file():
            reject("证书文件不存在: %s" % p)
        require_hashed(p, hash_map, verified)
        actual_rel = sha256(p)
        recorded = groups[gname]["runs"][case]["certificate"].get("sha256")
        if recorded and actual_rel != recorded:
            reject("证书散列与 summary 记录不符: %s" % p)
        return p, json.loads(p.read_text(encoding="utf-8"))

    calls = collections.Counter()

    # A. 逐证书独立重放：本树 qcheck + 主干交叉（每证书一新进程）
    replay = []
    unique_certs = {}  # sha -> (gname, case, cert)
    for cid in targets:
        for gname in solving[cid]:
            p, cert = cert_obj(gname, cid)
            rec = {"group": gname, "case_id": cid,
                   "claimed_status": groups[gname]["runs"][cid]["status"],
                   "certificate_path": str(p), "certificate_sha256": sha256(p)}
            for label, tree in (("own_tree", groups[gname]["tree"]),
                                ("main_tree", str(trees["main"]))):
                calls["verify_worker_calls"] += 1
                v = run_worker("verify", tree,
                               {"item": {"goal": cert["goal"],
                                         "given": cert["given"].split("\n")
                                         if isinstance(cert["given"], str) else cert["given"],
                                         "domain": cert["domain"],
                                         "cert": cert}})
                rec[label] = v
            replay.append(rec)
            unique_certs.setdefault(rec["certificate_sha256"], (gname, cid, cert))

    # B. 已证案例逐层上下文（首个求解组树，仅重放捕获见证层）
    proved_targets = [c for c in targets
                      if any(groups[g]["runs"][c]["status"] == "PROVED"
                             for g in solving[c])]
    contexts = {}
    if proved_targets:
        items = []
        for c in proved_targets:
            g = solving[c][0]
            _p, cert = cert_obj(g, c)
            prob = groups[g]["runs"][c]["problem"]
            items.append({"case_id": c, "goal": prob["goal"],
                          "given": prob["given"], "domain": prob["domain"],
                          "cert": cert})
        # 按首求解树分组（通常同树）
        by_tree = collections.defaultdict(list)
        for it in items:
            g = solving[it["case_id"]][0]
            by_tree[groups[g]["tree"]].append(it)
        for tree, its in by_tree.items():
            calls["worker_contexts_calls"] += 1
            res = run_worker("contexts", tree, {"items": its})
            contexts.update(res)

    # C. 反事实逐层池成员：主干树与构造树各一次（不喂搜索器）
    pool_results = {}
    if contexts:
        # #211：附原始题面，worker 据此用 prepare 的原始未代换链/正文
        # 计算 joint/qjoint，不得用已代换的下一层正文当原始链。
        cases_with_problem = {}
        for cid, ctx in contexts.items():
            g0 = solving[cid][0]
            cases_with_problem[cid] = dict(ctx, problem=groups[g0]["runs"][cid]["problem"])
        for label, tree in (("main", trees["main"]),
                            ("constructive", trees["constructive"])):
            calls["worker_pools_calls"] += 1
            res = run_worker("pools", tree, {"cases": cases_with_problem})
            pool_results[str(label)] = {
                "tree": str(tree),
                "verified_contexts": {c: v["verified"] for c, v in contexts.items()},
                "cases": res["cases"],
                "call_counts": res.get("calls", {}),
            }
            for k, v in res.get("calls", {}).items():
                calls["pools_" + k] += v

    # D. 证书扰动逐项重放（唯一证书内容各一次，首求解组树）
    perturb_cases = {}
    for sha, (gname, cid, cert) in sorted(unique_certs.items()):
        prob = groups[gname]["runs"][cid]["problem"]
        item = {"case_id": cid, "goal": prob["goal"], "given": prob["given"],
                "domain": prob["domain"], "cert": cert}
        calls["worker_perturb_calls"] += 1
        res = run_worker("perturb", groups[gname]["tree"], {"items": [item]})
        calls["perturb_verify_calls"] += res.get("calls", {}).get("verify", 0)
        perturb_cases[cid] = {"first_solving_group": gname,
                              "certificate_sha256": sha,
                              "result": res["cases"][cid]}

    # E. 真实重搜：原题逐臂复跑 + 求解臂第二次重复 + 变体搜索
    def do_search(gname, case_id, problem, tag):
        tree = groups[gname]["tree"]
        kw = prove_kwargs(groups[gname]["summary"])
        calls["worker_search_calls"] += 1
        res = run_worker("search", tree,
                         {"problem": problem, "kwargs": kw}, timeout=90)
        rec = {"tag": tag, "group": gname, "case_id": case_id,
               "tree": tree, "kwargs": kw,
               "search_status": res.get("status"),
               "stats": res.get("stats", {})}
        if res.get("status") in ("proved", "disproved") and res.get("certificate"):
            cert = res["certificate"]
            calls["verify_worker_calls"] += 1
            v = run_worker("verify", tree,
                           {"item": {"goal": problem["goal"],
                                     "given": problem["given"],
                                     "domain": problem["domain"],
                                     "cert": cert}})
            rec["cert_verify_same_tree"] = v
            rec["certificate_sha256"] = hashlib.sha256(
                json.dumps(cert, ensure_ascii=False, sort_keys=True).encode()).hexdigest()
        return rec

    def base_problem(case_id):
        g = solving[case_id][0]
        return groups[g]["runs"][case_id]["problem"]

    original_reruns = []
    for cid in targets:
        prob = groups[solving[cid][0]]["runs"][cid]["problem"]
        # 各组记录的 problem 应一致（绑定在评分阶段另核）；此处用首组原题
        for gname in sorted(groups):
            original_reruns.append(do_search(gname, cid, prob, "original_repeat1"))
    repeat2 = []
    for cid in targets:
        prob = groups[solving[cid][0]]["runs"][cid]["problem"]
        for gname in solving[cid]:
            repeat2.append(do_search(gname, cid, prob, "original_repeat2_solving_only"))

    # 变体：求解臂 + 无增益对照（同树 off/ablation 与 default 臂）
    variant_records = []
    default_groups = [g for g in sorted(groups)
                      if groups[g]["summary"]["preregistration"].get("mode") == "default"]
    for cid in targets:
        prob0 = base_problem(cid)
        control_groups = list(default_groups)
        solving_trees = {groups[g]["tree"] for g in solving[cid]}
        for gname in sorted(groups):
            pr = groups[gname]["summary"]["preregistration"]
            if (groups[gname]["tree"] in solving_trees
                    and pr.get("mode") in ("off", "ablation")
                    and gname not in solving[cid]):
                control_groups.append(gname)
        arms_for_variant = list(solving[cid]) + [g for g in control_groups
                                                 if g not in solving[cid]]
        variants = []
        rp, rinfo = rename_problem(prob0)
        variants.append(("rename", rp, rinfo))
        op, oinfo = reorder_problem(prob0)
        variants.append(("reorder_given", op, oinfo))
        sp, sinfo = scale_problem(prob0)
        variants.append(("scale_x2", sp, sinfo))
        for vname, vprob, vinfo in variants:
            for gname in arms_for_variant:
                role = "solving" if gname in solving[cid] else "control_no_gain_expected"
                if not vinfo.get("complete"):
                    variant_records.append({
                        "variant": vname, "case_id": cid, "group": gname,
                        "role": role, "transform_info": vinfo,
                        "search_status": "not_run_incomplete_transform",
                        "preserved": False})
                    continue
                rec = do_search(gname, cid, vprob, "variant_" + vname)
                rec["variant"] = vname
                rec["role"] = role
                rec["transform_info"] = vinfo
                exp = groups[gname]["runs"][cid]["status"].lower()
                rec["preserved_vs_frozen"] = (rec.get("search_status") == exp)
                variant_records.append(rec)

    # F. 冻结实际记录（直接读已校验 summary，不新跑）
    frozen = {}
    for cid in targets:
        frozen[cid] = {}
        for gname in sorted(groups):
            r = groups[gname]["runs"][cid]
            entry = {"status": r["status"],
                     "candidates": r["stats"].get("candidates"),
                     "nodes": r["stats"].get("nodes"),
                     "elapsed_s": r.get("elapsed_s")}
            for kk in ("constructive", "conflict", "discovery", "legacy"):
                if kk in r["stats"]:
                    entry[kk] = _compact_stats(r["stats"]).get(kk)
            frozen[cid][gname] = entry

    # G. 同形/模板检查（显式文件清单；无通配）
    ref_sets = {"dev": load_case_list(dev_file)}
    for p in sealed_files:
        ref_sets[p.stem] = load_case_list(p)
    similarity = {}
    for tcase in targets:
        prob = base_problem(tcase)
        sig = signatures(prob)
        per = {}
        for name, lst in ref_sets.items():
            hits = {}
            for kind in ("exact", "alpha", "skeleton"):
                ref_sigs = {signatures(x)[kind] for x in lst}
                hits[kind] = sig[kind] in ref_sigs
            per[name] = hits
        similarity[tcase] = per
    # 目标间互比（同机制签名聚集只记录，不推断独立性）
    within = {}
    for a in targets:
        pa = signatures(base_problem(a))
        within[a] = {b: {kind: pa[kind] == signatures(base_problem(b))[kind]
                         for kind in ("exact", "alpha", "skeleton")}
                     for b in targets if b != a}

    out = {
        "schema": "directions-n-diagnosis/1",
        "bounded_success_definition": "冻结参数/预算/工具池内、经独立重放核验的成功与差集；变体/扰动/池枚举为诊断观察，不计正式分数。",
        "note": "诊断数据，不替代正式 5 秒计数；证书未传给搜索器；反事实枚举与实际复现分开标记。",
        "coverage": {
            "certificate_replay": "逐证书新子进程 qcheck(qrep=False) 本树+主干交叉；proofcheck 仅记录异常口径（无异常=True）",
            "certificate_perturbation": "combination 原子 change_ref/coeff_plus1/delete_term/delete_square 逐项；删项仍通过逐项原样记录",
            "counterfactual_pool_membership": "主干+构造树 witness_candidates 精确多项式成员（反事实，不喂搜索器）；joint/qjoint 按原始未代换量词链/正文核对，等式-only 投影为额外分区、非自然入口",
            "real_research": "原题逐臂同参复跑、求解臂第二重复、改名/换序/同乘变体，均新进程搜索且成功证书以变体原题新进程重放",
            "template_similarity": "exact/alpha/skeleton 签名比较；不推断模板独立性",
        },
        "inputs": {
            "trials_root": str(trials_root),
            "trees": {k: str(v) for k, v in trees.items()},
            "dev_file": str(dev_file),
            "sealed_files_explicit": [str(p) for p in sealed_files],
            "hash_file": str(args.hash_file),
            "verified_inputs": verified,
            "output_basename": out_path.name,
        },
        "targets_derived_from_diff_sets": {
            "all_solved_cases": targets,
            "solving_groups_by_case": {c: solving[c] for c in targets},
        },
        "certificate_replay": replay,
        "counterfactual_pool_membership": {
            "kind": "counterfactual_local_enumeration_not_search",
            "pools_by_tree": pool_results,
        },
        "conflict_and_constructive_perturbations": {
            "kind": "certificate_replay_trials_only",
            "cases": perturb_cases,
            "classes_in_package": ["change_ref", "coeff_plus1", "delete_term", "delete_square"],
            "note": "组件 stats 中的 joint/squares/used_conditions 为冻结记录（见 frozen_actual_records）；删单项仍成立不判有误，也不判无误。",
        },
        "real_research": {
            "kind": "actual_reproduction_not_formal_score",
            "original_repeat1_all_arms": original_reruns,
            "original_repeat2_solving_only": repeat2,
            "variants": variant_records,
        },
        "frozen_actual_records": {
            "kind": "verified_summary_records_not_new_runs",
            "per_case_per_group": frozen,
        },
        "template_similarity": {
            "kind": "read_only_signature_comparison_explicit_files",
            "signatures": ["exact", "alpha_renamed", "skeleton_constants_erased"],
            "reference_sets": {n: len(v) for n, v in ref_sets.items()},
            "per_gain_case": similarity,
            "within_targets": within,
        },
        "call_counts": dict(sorted(calls.items())),
    }
    out_path.write_text(json.dumps(out, ensure_ascii=False, indent=1, default=str) + "\n",
                        encoding="utf-8")
    print("wrote %s" % out_path)
    print(json.dumps({"targets": out["targets_derived_from_diff_sets"],
                      "calls": out["call_counts"]}, ensure_ascii=False))


if __name__ == "__main__":
    main()
