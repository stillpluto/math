"""K 增益最小可复现诊断（只读显式输入；不改正式测量；可移植）。

有界成功（统一定义）：冻结参数/预算/工具池内、经独立重放核验的成功与差集。
超出该边界的放宽上限、删 cut、单因素消融等仅作外部观察（见 diagnosis.json
external_observations），不是本包结论。

用法（无默认输入根、无通配搜索、无默认输出；缺项/散列不符/输出已存在均拒绝）：
  python3 -B diagnose.py --help
  python3 -B diagnose.py \
    --trials-root <TRIALS_K 目录> \
    --main-tree <主干树> --constructive-tree <构造树> \
    --conflict-tree <冲突树> --discovery-tree <discovery 树> \
    --dev-file <开发集 json> \
    --sealed-file <封存集 json> [--sealed-file ...] \
    --hash-file <SHA256SUMS 式清单: 每行 "<64hex>  <绝对路径>"> \
    --out <不存在的新输出 json 路径>

可移植示例（干净临时目录；先由上述显式文件生成 hashes.txt 再运行）：
  mkdir -p /tmp/kdiag && cp diagnose.py /tmp/kdiag/
  sha256sum <各 summary/dev/sealed/证书文件> > /tmp/kdiag/hashes.txt
  python3 -B /tmp/kdiag/diagnose.py --trials-root <...> ... --out /tmp/kdiag/diagnosis.json

覆盖口径（与脚本实际行为一致）：
- 反事实逐层池成员：仅主干 witness_candidates 逐层精确多项式成员比较；
- 证书重放/扰动：仅 qcheck 重放（含改引用、改系数、删单项、删平方逐项）；
- 缩放：仅核验原子变形后搜索状态是否保留（不核证书等价）；
- 模板签名：仅 exact/alpha/skeleton 字符串签名比较，不推断独立性。
证书绝不传给生产搜索器；搜索复跑只用原题/变形题与冻结参数、5s 预算。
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

KEYWORDS = {"exists", "forall", "and", "or", "not"}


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


# ---------------- 子进程工人（内部；树由显式参数传入） ----------------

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
        reject("worker %s 无输出: %s" % (mode, (r.stderr or "")[-300:]))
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
    print(json.dumps(out, ensure_ascii=False))


def worker_pools(tree):
    sys.path.insert(0, str(tree))
    from descent import qsearch
    from descent.qformula import Exists, formula_from_json, poly_from_json
    req = json.loads(sys.stdin.readline())
    calls = {"witness_candidates": 0, "joint_witnesses": 0, "qjoint_tuples": 0}
    out = {}
    for cid, ctx in req["cases"].items():
        prov = qsearch._Prover(ctx["domain"], time.monotonic() + 120)
        layers = ctx["layers"]
        entries = []
        for li, lay in enumerate(layers):
            gamma = tuple(formula_from_json(g) for g in lay["gamma"])
            params = tuple(lay["params"])
            goal = formula_from_json(lay["goal"])
            witness = poly_from_json(lay["witness"]) if lay["witness"] else {}
            entry = {"layer": li, "depth": lay["depth"]}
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
            chain = [goal.var]
            body = goal.body
            lj = li + 1
            while isinstance(body, Exists) and lj < len(layers):
                nxt = layers[lj]
                ng = formula_from_json(nxt["goal"])
                if (not isinstance(ng, Exists)
                        or nxt["gamma"] != lay["gamma"]
                        or nxt["params"] != lay["params"]):
                    break
                chain.append(ng.var)
                body = ng.body
                lj += 1
            entry["chain_len_at_layer"] = len(chain)
            if len(chain) >= 2:
                calls["joint_witnesses"] += 1
                try:
                    joint = prov._joint_witnesses(gamma, params, goal.body,
                                                  goal.var)
                    entry["joint_first_equals_cert_witness"] = (
                        bool(joint) and dict(joint[0]) == dict(witness))
                except Exception as e:
                    entry["joint_witnesses_error"] = type(e).__name__
                calls["qjoint_tuples"] += 1
                try:
                    tuples = prov._qjoint_tuples(params, tuple(chain), body)
                    entry["qjoint_tuple_count"] = len(tuples)
                    entry["cert_witness_in_qjoint_tuples"] = any(
                        t and dict(t[0]) == dict(witness) for t in tuples)
                except Exception as e:
                    entry["qjoint_tuples_error"] = type(e).__name__
            entries.append(entry)
        out[cid] = entries
    print(json.dumps({"cases": out, "calls": calls}, ensure_ascii=False))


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
            return False, ("%s: %s" % (type(e).__name__, e))[:120]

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
    print(json.dumps({"cases": out, "calls": calls}, ensure_ascii=False))


def worker_search(tree):
    sys.path.insert(0, str(tree))
    from descent import qsearch
    req = json.loads(sys.stdin.readline())
    prob = req["problem"]
    res = qsearch.prove(prob["goal"], "\n".join(prob["given"]), prob["domain"],
                        **req["kwargs"])
    print(json.dumps({"status": res.get("status"),
                      "has_certificate": bool(res.get("certificate"))},
                     ensure_ascii=False))


# ---------------- 原子正比例变形（通用文本变换） ----------------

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
    return s[1:-1] if depth == 0 else None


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
    parts = _split_top(s, "=>")
    if len(parts) > 1:
        return "=>".join(scale_expr(p, ctx) for p in parts)
    parts = _split_top(s, " and ")
    if len(parts) > 1:
        return " and ".join(scale_expr(p, ctx) for p in parts)
    parts = _split_top(s, " or ")
    if len(parts) > 1:
        return " or ".join(scale_expr(p, ctx) for p in parts)
    return _scale_atom(s, ctx)


def scale_problem(problem):
    ctx = {"scaled_atoms": 0, "skipped_divisibility_atoms": 0, "unscaled_atoms": 0}
    goal = scale_expr(problem["goal"], ctx)
    given = [scale_expr(g, ctx) for g in problem["given"]]
    complete = ctx["skipped_divisibility_atoms"] == 0 and ctx["unscaled_atoms"] == 0
    return ({"goal": goal, "given": given, "domain": problem["domain"]},
            {"transform": "atom_both_sides_x2", "complete": complete, **ctx})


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
        for k in ("problems", "cases", "entries", "items"):
            if isinstance(data.get(k), list):
                data = data[k]
                break
    out = []
    for it in data:
        if not isinstance(it, dict) or not isinstance(it.get("goal"), str):
            continue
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
        runs = {r["case_id"]: r for r in list(s["runs"].values())[0]}
        groups[p.parent.name] = {"summary": s, "runs": runs, "path": p}
    return groups


def pick(groups, component, mode):
    for name, g in groups.items():
        pr = g["summary"]["preregistration"]
        if pr.get("component") == component and pr.get("mode") == mode:
            return name, g
    reject("trials-root 缺组: component=%s mode=%s" % (component, mode))


def prove_kwargs(summary):
    kw = {"time_budget": 5.0, "qrep": False}
    param = summary["preregistration"].get("component_param")
    if isinstance(param, dict):
        kw.update(param)
    return kw


def main():
    # 工人模式优先直达（不触发主模式必填校验）
    for flag, fn in (("--worker-contexts", worker_contexts),
                     ("--worker-pools", worker_pools),
                     ("--worker-perturb", worker_perturb),
                     ("--worker-search", worker_search)):
        if flag in sys.argv:
            return fn(sys.argv[sys.argv.index(flag) + 1])
    ap = argparse.ArgumentParser(
        description="K 增益最小可复现诊断（显式输入；无默认根/输出）")
    ap.add_argument("--worker-contexts", default=None)
    ap.add_argument("--worker-pools", default=None)
    ap.add_argument("--worker-perturb", default=None)
    ap.add_argument("--worker-search", default=None)
    ap.add_argument("--trials-root", required=True, help="含各组 summary.json 的目录")
    ap.add_argument("--main-tree", required=True)
    ap.add_argument("--constructive-tree", required=True)
    ap.add_argument("--conflict-tree", required=True)
    ap.add_argument("--discovery-tree", required=True)
    ap.add_argument("--dev-file", required=True)
    ap.add_argument("--sealed-file", action="append", required=True,
                    help="显式封存集文件（可重复；不通配）")
    ap.add_argument("--hash-file", required=True,
                    help="SHA256SUMS 式清单，每行 '<64hex>  <绝对路径>'")
    ap.add_argument("--out", required=True, help="不存在的新输出路径")
    args = ap.parse_args()
    if args.worker_contexts:
        return worker_contexts(args.worker_contexts)
    if args.worker_pools:
        return worker_pools(args.worker_pools)
    if args.worker_perturb:
        return worker_perturb(args.worker_perturb)
    if args.worker_search:
        return worker_search(args.worker_search)

    # --- 校验阶段（任何搜索/枚举之前；失败明确拒绝、不写输出） ---
    out_path = Path(args.out)
    if out_path.exists():
        reject("输出已存在，拒绝覆盖: %s" % out_path)
    if out_path.parent and not out_path.parent.is_dir():
        reject("输出父目录不存在: %s" % out_path.parent)
    trials_root = Path(args.trials_root)
    trees = {"main": Path(args.main_tree), "constructive": Path(args.constructive_tree),
             "conflict": Path(args.conflict_tree), "discovery": Path(args.discovery_tree)}
    for label, tp in (("trials-root", trials_root), *trees.items()):
        if not tp.is_dir():
            reject("%s 不存在或不是目录: %s" % (label, tp))
    for label, need in (("main", "qsearch.py"), ("constructive", "qcheck.py"),
                        ("conflict", "qcheck.py"), ("discovery", "qsearch.py")):
        if not (trees[label] / "descent" / need).is_file():
            reject("树 %s 缺 descent/%s" % (label, need))
    dev_file = Path(args.dev_file)
    sealed_files = [Path(p) for p in args.sealed_file]
    for p in [dev_file, *sealed_files, Path(args.hash_file)]:
        if not p.is_file():
            reject("输入文件不存在: %s" % p)
    hash_map = parse_hash_file(args.hash_file)
    groups = load_groups(trials_root)
    if not groups:
        reject("trials-root 下无 */summary.json: %s" % trials_root)
    default_name, default_g = pick(groups, "constructive", "default")
    cons_name, cons_g = pick(groups, "constructive", "on")
    _off_name, off_g = pick(groups, "constructive", "off")
    _abl_name, abl_g = pick(groups, "constructive", "ablation")
    _disc_name, disc_g = pick(groups, "discovery", "on")
    conf_name, conf_g = pick(groups, "conflict", "on")

    def gains(gg, status):
        return sorted(c for c, r in gg["runs"].items()
                      if r["status"] == status
                      and default_g["runs"][c]["status"] != status)

    cons_cases = gains(cons_g, "PROVED")
    disc_cases = gains(disc_g, "PROVED")
    conf_cases = gains(conf_g, "DISPROVED")

    verified = []
    for g in groups.values():
        require_hashed(g["path"], hash_map, verified)
    require_hashed(dev_file, hash_map, verified)
    for p in sealed_files:
        require_hashed(p, hash_map, verified)

    def cert_path_and_obj(gname, gg, case):
        rel = gg["runs"][case]["certificate"]["path"]
        p = trials_root / gname / rel
        if not p.is_file():
            reject("证书文件不存在: %s" % p)
        require_hashed(p, hash_map, verified)
        actual_rel = sha256(p)
        recorded = gg["runs"][case]["certificate"].get("sha256")
        if recorded and actual_rel != recorded:
            reject("证书散列与 summary 记录不符: %s" % p)
        return json.loads(p.read_text(encoding="utf-8"))

    calls = collections.Counter()

    # A. 恢复构造证书逐层上下文（construct 树，仅重放）
    items = []
    for c in cons_cases:
        r = cons_g["runs"][c]
        items.append({"case_id": c, "goal": r["problem"]["goal"],
                      "given": r["problem"]["given"],
                      "domain": r["problem"]["domain"],
                      "cert": cert_path_and_obj(cons_name, cons_g, c)})
    calls["worker_contexts_calls"] += 1
    calls["context_verify_calls"] += len(items)
    contexts = run_worker("contexts", trees["constructive"], {"items": items})

    # B. 反事实逐层成员（主干树，仅本地枚举比较，不喂搜索器）
    calls["worker_pools_calls"] += 1
    pool_res = run_worker("pools", trees["main"], {"cases": contexts})
    for k, v in pool_res.get("calls", {}).items():
        calls["pools_" + k] += v

    # C. 冻结实际记录（直接读已校验 summary，不新跑搜索）
    frozen = {}
    for c in cons_cases:
        frozen[c] = {}
        for label, gg in (("default", default_g), ("off", off_g), ("ablation", abl_g)):
            r = gg["runs"][c]
            frozen[c][label] = {"status": r["status"],
                                "candidates": r["stats"].get("candidates"),
                                "nodes": r["stats"].get("nodes"),
                                "reason": r["stats"].get("reason"),
                                "reasons": r["stats"].get("reasons")}

    # D. 冲突证书扰动逐项重放（conflict 树，仅 qcheck）
    citems = []
    for c in conf_cases:
        r = conf_g["runs"][c]
        citems.append({"case_id": c, "goal": r["problem"]["goal"],
                       "given": r["problem"]["given"],
                       "domain": r["problem"]["domain"],
                       "cert": cert_path_and_obj(conf_name, conf_g, c)})
    calls["worker_perturb_calls"] += 1
    perturb_res = run_worker("perturb", trees["conflict"], {"items": citems})
    calls["perturb_verify_calls"] += perturb_res.get("calls", {}).get("verify", 0)

    # E. 原子正比例变形搜索复跑（实际复现；只用变形原题+冻结参数，不喂证书；
    #    仅核验缩放后状态保留，不核证书等价）
    scaling = []
    for label, gg, case_list, status, tree_key in (
            ("constructive", cons_g, cons_cases, "PROVED", "constructive"),
            ("discovery", disc_g, disc_cases, "PROVED", "discovery"),
            ("conflict", conf_g, conf_cases, "DISPROVED", "conflict")):
        for c in case_list:
            problem = gg["runs"][c]["problem"]
            scaled, tinfo = scale_problem(problem)
            rec = {"arm": label, "case_id": c, "expected_frozen_status": status,
                   "domain": problem["domain"], **tinfo}
            if tinfo["complete"]:
                calls["worker_search_calls"] += 1
                res = run_worker("search", trees[tree_key],
                                 {"problem": scaled,
                                  "kwargs": prove_kwargs(gg["summary"])},
                                 timeout=60)
                rec["scaled_search_status"] = res.get("status")
                rec["preserved"] = res.get("status") == ("proved" if status == "PROVED" else "disproved")
            else:
                rec["scaled_search_status"] = "not_run_incomplete_transform"
                rec["preserved"] = False
            scaling.append(rec)

    # F. 同形/模板检查（explicit 文件清单；无通配）
    k_problems = {c: {k: default_g["runs"][c]["problem"][k]
                      for k in ("goal", "given", "domain")}
                  for c in default_g["runs"]}
    targets = sorted(set(cons_cases) | set(disc_cases) | set(conf_cases))
    ref_sets = {"dev": load_case_list(dev_file)}
    for p in sealed_files:
        ref_sets[p.stem] = load_case_list(p)
    similarity = {}
    for tcase in targets:
        sig = signatures(k_problems[tcase])
        per = {}
        for name, lst in ref_sets.items():
            hits = {}
            for kind in ("exact", "alpha", "skeleton"):
                ref_sigs = {signatures(x)[kind] for x in lst}
                hits[kind] = sig[kind] in ref_sigs
            per[name] = hits
        similarity[tcase] = per

    out = {
        "schema": "directions-k-diagnosis/2",
        "bounded_success_definition": "冻结参数/预算/工具池内、经独立重放核验的成功与差集；超出边界的诊断为 external_observations，不计正式分数。",
        "note": "诊断数据，不替代正式 5 秒计数；证书未传给搜索器；反事实枚举与实际复现已分开标记。",
        "coverage": {
            "counterfactual_pool_membership": "仅主干 witness_candidates 逐层精确多项式成员比较（反事实，不喂搜索器）",
            "certificate_replay_and_perturbation": "仅 qcheck 重放；扰动类为 change_ref/coeff_plus1/delete_term/delete_square 逐项",
            "atom_scaling_search": "仅核验原子变形后搜索状态保留；不核证书等价；变换完整性逐例记录",
            "template_similarity": "仅 exact/alpha/skeleton 签名比较；不推断模板独立性",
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
            "constructive_proved_gains": cons_cases,
            "discovery_proved_gains": disc_cases,
            "conflict_disproved_gains": conf_cases,
        },
        "counterfactual_pool_membership": {
            "kind": "counterfactual_local_enumeration_not_search",
            "verified_contexts": {c: v["verified"] for c, v in contexts.items()},
            "layers": pool_res["cases"],
            "call_counts": pool_res.get("calls", {}),
        },
        "frozen_actual_records": {
            "kind": "verified_summary_records_not_new_runs",
            "default_off_ablation_for_constructive_gains": frozen,
        },
        "conflict_perturbations": {
            "kind": "certificate_replay_trials_only",
            "cases": perturb_res["cases"],
            "call_counts": perturb_res.get("calls", {}),
            "classes_in_package": ["change_ref", "coeff_plus1", "delete_term", "delete_square"],
            "note": "删 cut 并重编号类不在本包复现（见 external_observations）；单项删除可能被核验器上下文回退接受，逐项原样记录，不概括为全拒。",
        },
        "atom_scaling_search": {
            "kind": "actual_reproduction_on_scaled_problem_not_formal_score",
            "records": scaling,
        },
        "template_similarity": {
            "kind": "read_only_signature_comparison_explicit_files",
            "signatures": ["exact", "alpha_renamed", "skeleton_constants_erased"],
            "reference_sets": {n: len(v) for n, v in ref_sets.items()},
            "per_gain_case": similarity,
        },
        "external_observations_not_in_package": [
            {"item": "cap_relaxation", "status": "external_observation_not_reproduced_by_package",
             "summary": "对构造增益案例，主干原题仅单独放宽一个公开上限(witness 或 quantifier)后以相同见证闭合，反向单改另一上限失败。公开命令模式: 在主干树以 qsearch.prove(goal,given,domain,time_budget=5,qrep=False,<单个上限参数>) 新进程运行并以主干 qcheck(qrep=False) 重放所得证书。",
             "limits": "触发条件为改动单个公开上限；本包未加额重跑，不替代正式计数，未复现细节不作脚本结论。"},
            {"item": "delete_cut_with_renumber", "status": "external_observation_not_reproduced_by_package",
             "summary": "冲突证书逐个移除对应 cut 并重编号后重放均被拒（独立审查记录）。",
             "limits": "本包未实现该类扰动；仅引为外部观察，与包内四类逐项结果分开。"},
            {"item": "discovery_single_factor_ablations", "status": "external_observation_not_reproduced_by_package",
             "summary": "discovery 关闭/仅局部/全开与单因素干预的候选计数对照（独立审查记录），支持共享 witness 预算归因。",
             "limits": "含 monkeypatch 单因素与临时副本干预，本包未复现；正式差集以冻结 summary 为准。"},
        ],
        "call_counts": dict(sorted(calls.items())),
    }
    out_path.write_text(json.dumps(out, ensure_ascii=False, indent=1) + "\n",
                        encoding="utf-8")
    print("wrote %s" % out_path)
    print(json.dumps({"targets": out["targets_derived_from_diff_sets"],
                      "calls": out["call_counts"]}, ensure_ascii=False))


if __name__ == "__main__":
    main()
