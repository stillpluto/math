#!/usr/bin/env python3
"""M 组冻结协议的独立诊断（只读输入 + 系统临时目录写入）。

仅做通用处理：散列与预注册核对、评分键计分、逐证书独立进程重放、
证书干预、改名/条件交换后的定向搜索复验、同形骨架去重。
不含任何单题分支逻辑，不扫描目录（所有输入文件均由命令行精确指定），
输出文件已存在时拒绝覆盖。不修改任何原始测量文件。
"""
import argparse
import collections
import copy
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def sha256_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def canon_problems_sha(entries):
    canon = json.dumps(entries, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":"))
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


def env_for(target):
    env = dict(os.environ)
    env.pop("PYTHONPATH", None)
    env.pop("FOUR_TRANSFER_TARGET_ROOT", None)
    env["PYTHONHASHSEED"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONPATH"] = str(Path(target).resolve())
    return env


KEYWORDS = {"forall", "exists", "and", "or", "not", "true", "false"}


def appearance_vars(goal, given_list):
    seen, out = set(), []
    for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", goal + "\n" + "\n".join(given_list)):
        if tok.lower() in KEYWORDS or tok in seen:
            continue
        seen.add(tok)
        out.append(tok)
    return out


def rename_text(text, mapping):
    if not mapping:
        return text
    for i, old in enumerate(sorted(mapping, key=len, reverse=True)):
        text = re.sub(r"(?<![A-Za-z0-9_])" + re.escape(old) + r"(?![A-Za-z0-9_])",
                      "\x00%d\x00" % i, text)
    for i, old in enumerate(sorted(mapping, key=len, reverse=True)):
        text = text.replace("\x00%d\x00" % i, mapping[old])
    return text


VERIFY_CODE = r"""
import json, sys
req = json.loads(sys.stdin.readline())
target = req["target"]
import descent.qcheck as qc
origin = str(getattr(qc, "__file__", ""))
result = {"origin": origin}
try:
    if req["mode"] == "proofcheck":
        import descent.proofcheck as pc
        pc.verify(req["goal"], req["cert"], "\n".join(req["given"]), req["domain"])
        result["result"] = "verified"
    else:
        ok = qc.verify(req["goal"], req["cert"], "\n".join(req["given"]),
                       req["domain"], qrep=False)
        result["result"] = "verified" if ok is True else "rejected"
        if ok is not True:
            result["reason"] = "verify_not_true:%r" % (ok,)
except Exception as exc:
    result["result"] = "rejected"
    result["reason"] = ("%s: %s" % (type(exc).__name__, exc))[:400]
print(json.dumps(result, ensure_ascii=False))
"""

SEARCH_CODE = r"""
import json, sys
req = json.loads(sys.stdin.readline())
import descent.qsearch as qs
res = qs.prove(req["goal"], "\n".join(req["given"]), req["domain"],
               time_budget=req["time_budget"], qrep=False, **req["params"])
stats = res.get("stats") if isinstance(res, dict) else None
logic = stats.get("logic") if isinstance(stats, dict) else None
compact = None
if isinstance(logic, dict):
    compact = {k: logic.get(k) for k in
               ("status", "triggered", "case_actions", "local_actions",
                "branch_callbacks", "gated", "errors",
                "final_case_contributions", "final_dependent_nodes",
                "final_dependent_conditions", "final_uncertain",
                "final_direct_covers", "final_local_used")}
out = {"status": res.get("status") if isinstance(res, dict) else None,
       "certificate": res.get("certificate") if isinstance(res, dict) else None,
       "logic": compact}
print(json.dumps(out, ensure_ascii=False))
"""

SKELETON_CODE = r"""
import json, sys
from fractions import Fraction
req = json.loads(sys.stdin.readline())
from descent.qformula import parse_formula, parse_given, Atom, Not, And, Or, Imp, ForAll, Exists, FalseF, Predicate, all_vars
items = req["items"]
def split_mono(s, varnames):
    if not s:
        return []
    cand = sorted(varnames, key=len, reverse=True)
    def bt(pos, acc):
        if pos == len(s):
            return acc
        for v in cand:
            if s.startswith(v, pos):
                r = bt(pos + len(v), acc + [v])
                if r is not None:
                    return r
        return None
    r = bt(0, [])
    return r if r is not None else [s]
out = []
for it in items:
    goal_s, given_l, domain = it["goal"], it["given"], it["domain"]
    try:
        formulas = [parse_formula(goal_s)] + list(parse_given("\n".join(given_l)))
        varnames = set()
        for f in formulas:
            varnames.update(all_vars(f))
        order = []
        def collect(f):
            if isinstance(f, Atom):
                for m, _c in f.poly:
                    for v in split_mono(m, varnames):
                        if v not in order: order.append(v)
            elif isinstance(f, Predicate):
                for a in f.args:
                    for m, _c in a:
                        for v in split_mono(m, varnames):
                            if v not in order: order.append(v)
            elif isinstance(f, Not):
                collect(f.sub)
            elif isinstance(f, (And, Or, Imp)):
                collect(f.left); collect(f.right)
            elif isinstance(f, (ForAll, Exists)):
                if f.var not in order: order.append(f.var)
                collect(f.body)
        for f in formulas: collect(f)
        ren = {v: "v%d" % i for i, v in enumerate(order)}
        def poly_repr(poly, level):
            parts = []
            for m, c in poly:
                mv = tuple(ren.get(v, v) if level != "exact" else v for v in split_mono(m, varnames))
                if level == "exact" or level == "alpha":
                    cs = str(c)
                elif level == "alpha_sign":
                    cs = "0" if c == 0 else ("+" if c > 0 else "-")
                else:
                    cs = "*"
                parts.append([list(mv), cs])
            return parts
        def frepr(f, level):
            if isinstance(f, Atom):
                return ["atom", poly_repr(f.poly, level), f.op, f.modulus]
            if isinstance(f, Predicate):
                return ["pred", f.name, [poly_repr(a, level) for a in f.args]]
            if isinstance(f, Not):
                return ["not", frepr(f.sub, level)]
            if isinstance(f, And):
                return ["and", frepr(f.left, level), frepr(f.right, level)]
            if isinstance(f, Or):
                return ["or", frepr(f.left, level), frepr(f.right, level)]
            if isinstance(f, Imp):
                return ["imp", frepr(f.left, level), frepr(f.right, level)]
            if isinstance(f, ForAll):
                return ["forall", ren.get(f.var, f.var) if level != "exact" else f.var, frepr(f.body, level)]
            if isinstance(f, Exists):
                return ["exists", ren.get(f.var, f.var) if level != "exact" else f.var, frepr(f.body, level)]
            return ["false"]
        rec = {"n_vars": len(order), "domain": domain, "parse": "ok"}
        import hashlib as _h
        for level in ("exact", "alpha", "alpha_sign"):
            blob = json.dumps([frepr(f, level) for f in formulas], sort_keys=True)
            rec[level] = _h.sha256(blob.encode("utf-8")).hexdigest()
        # alpha with coefficients abstracted to "*" (formerly misnamed "skeleton")
        def frepr_abs(f):
            if isinstance(f, Atom):
                return ["atom", [[list(tuple(ren.get(v, v) for v in split_mono(m, varnames))), "*"] for m, _c in f.poly], f.op, f.modulus]
            if isinstance(f, Predicate):
                return ["pred", f.name, len(f.args)]
            if isinstance(f, Not):
                return ["not", frepr_abs(f.sub)]
            if isinstance(f, (And, Or, Imp)):
                return [type(f).__name__.lower(), frepr_abs(f.left), frepr_abs(f.right)]
            if isinstance(f, (ForAll, Exists)):
                return [type(f).__name__.lower(), ren.get(f.var, f.var), frepr_abs(f.body)]
            return ["false"]
        rec["alpha_coeff_abstract"] = _h.sha256(json.dumps([frepr_abs(f) for f in formulas], sort_keys=True).encode("utf-8")).hexdigest()
        # shape_perm: min over variable permutations; And/Or children sorted;
        # coefficients and signs ignored, monomials + domain retained.
        # Variables > 5 are skipped (recorded), mirroring the review method.
        import itertools as _it
        vs_sorted = sorted(varnames)
        if len(vs_sorted) > 5:
            rec["shape_perm_skipped"] = True
        else:
            def shape_form(f, ren2):
                if isinstance(f, Atom):
                    return ("A", f.op, f.modulus, tuple(sorted(tuple(sorted(ren2[v] for v in split_mono(m, varnames))) for m, _c in f.poly)))
                if isinstance(f, Predicate):
                    return ("P", f.name, len(f.args))
                if isinstance(f, Not):
                    return ("N", shape_form(f.sub, ren2))
                if isinstance(f, (ForAll, Exists)):
                    return (type(f).__name__, ren2[f.var], shape_form(f.body, ren2))
                if isinstance(f, (And, Or, Imp)):
                    a2, b2 = shape_form(f.left, ren2), shape_form(f.right, ren2)
                    return (type(f).__name__, (a2, b2) if isinstance(f, Imp) else tuple(sorted([a2, b2])))
                return ("F",)
            best = None
            for perm in _it.permutations(range(len(vs_sorted))):
                ren2 = dict(zip(vs_sorted, perm))
                cand = repr((domain, shape_form(formulas[0], ren2), tuple(sorted(shape_form(f, ren2) for f in formulas[1:]))))
                if best is None or cand < best:
                    best = cand
            rec["shape_perm"] = _h.sha256(best.encode("utf-8")).hexdigest()
        def conn(f):
            if isinstance(f, Atom):
                return ["atom", f.op, 0 if f.modulus == 0 else 1]
            if isinstance(f, Predicate):
                return ["pred", f.name, len(f.args)]
            if isinstance(f, Not):
                return ["not", conn(f.sub)]
            if isinstance(f, And):
                return ["and", conn(f.left), conn(f.right)]
            if isinstance(f, Or):
                return ["or", conn(f.left), conn(f.right)]
            if isinstance(f, Imp):
                return ["imp", conn(f.left), conn(f.right)]
            if isinstance(f, ForAll):
                return ["forall", conn(f.body)]
            if isinstance(f, Exists):
                return ["exists", conn(f.body)]
            return ["false"]
        rec["goal_alpha_sign"] = _h.sha256(json.dumps(frepr(formulas[0], "alpha_sign"), sort_keys=True).encode("utf-8")).hexdigest()
        rec["given_alpha_sign"] = _h.sha256(json.dumps([frepr(f, "alpha_sign") for f in formulas[1:]], sort_keys=True).encode("utf-8")).hexdigest()
        rec["goal_conn"] = _h.sha256(json.dumps(conn(formulas[0]), sort_keys=True).encode("utf-8")).hexdigest()
        rec["all_conn"] = _h.sha256(json.dumps([conn(f) for f in formulas], sort_keys=True).encode("utf-8")).hexdigest()
        out.append(rec)
    except Exception as exc:
        rec = {"n_vars": None, "domain": domain, "parse": "error:%s" % type(exc).__name__}
        import hashlib as _h, re as _re
        toks = []
        for t in _re.findall(r"[A-Za-z_][A-Za-z0-9_]*", goal_s + "\n" + "\n".join(given_l)):
            if t.lower() not in ("forall", "exists", "and", "or", "not") and t not in toks:
                toks.append(t)
        ren = {v: "v%d" % i for i, v in enumerate(toks)}
        def tx(s):
            for i, old in enumerate(sorted(ren, key=len, reverse=True)):
                s = _re.sub(r"(?<![A-Za-z0-9_])" + _re.escape(old) + r"(?![A-Za-z0-9_])", "\x00%d\x00" % i, s)
            for i, old in enumerate(sorted(ren, key=len, reverse=True)):
                s = s.replace("\x00%d\x00" % i, ren[old])
            return _re.sub(r"\s+", "", s)
        blob = tx(goal_s) + "|" + "|".join(tx(g) for g in given_l) + "|" + domain
        rec["textual_alpha"] = _h.sha256(blob.encode("utf-8")).hexdigest()
        out.append(rec)
print(json.dumps(out, ensure_ascii=False))
"""


def run_worker(target, code, payload, timeout=60):
    t0 = time.monotonic()
    try:
        r = subprocess.run([sys.executable, "-B", "-c", code], cwd=str(target),
                           env=env_for(target), input=json.dumps(payload),
                           capture_output=True, text=True, encoding="utf-8",
                           errors="replace", timeout=timeout)
        elapsed = round(time.monotonic() - t0, 3)
        if r.returncode != 0:
            return {"worker_exit": r.returncode, "elapsed_s": elapsed,
                    "stderr_tail": (r.stderr or "")[-400:]}
        lines = [ln for ln in (r.stdout or "").splitlines() if ln.strip()]
        return {"elapsed_s": elapsed, "result": json.loads(lines[-1]) if lines else None}
    except subprocess.TimeoutExpired:
        return {"worker_exit": "timeout", "elapsed_s": round(time.monotonic() - t0, 3)}
    except Exception as exc:
        return {"worker_exit": "error:%s" % type(exc).__name__,
                "elapsed_s": round(time.monotonic() - t0, 3)}


def load_records(summary):
    if isinstance(summary.get("runs"), dict):
        vals = list(summary["runs"].values())
        return vals[0] if vals else []
    if isinstance(summary.get("records"), list):
        return summary["records"]
    return []


def walk_nodes(node, path=()):
    if isinstance(node, dict):
        yield path, node
        for k, v in node.items():
            yield from walk_nodes(v, path + (k,))
    elif isinstance(node, list):
        for i, v in enumerate(node):
            yield from walk_nodes(v, path + (i,))


def tree_profile(cert):
    proof = cert.get("proof") or {}
    tree = proof.get("tree") if isinstance(proof, dict) else None
    rules = collections.Counter()
    assumptions = collections.Counter()
    n_nodes = 0
    for _p, nd in walk_nodes(tree if tree is not None else proof):
        if "rule" in nd:
            n_nodes += 1
            rules[str(nd.get("rule"))] += 1
            if nd.get("rule") == "assumption":
                assumptions[str(nd.get("index"))] += 1
    return {"n_rule_nodes": n_nodes, "rules": dict(sorted(rules.items())),
            "assumption_indices": dict(sorted(assumptions.items())),
            "proof_kind": proof.get("kind") if isinstance(proof, dict) else None}


def first_or_elim(tree):
    for path, nd in walk_nodes(tree):
        if nd.get("rule") == "or_elim" and "left" in nd and "right" in nd:
            return path, nd
    return None, None


def get_at(root, path):
    cur = root
    for p in path:
        cur = cur[p]
    return cur


SCALE_CODE = r"""
import json, sys
from fractions import Fraction
req = json.loads(sys.stdin.readline())
from descent.qformula import parse_formula, parse_given, Atom, Not, And, Or, Imp, ForAll, Exists, FalseF, Predicate, all_vars
def split_mono(s, varnames):
    if not s:
        return []
    cand = sorted(varnames, key=len, reverse=True)
    def bt(pos, acc):
        if pos == len(s):
            return acc
        for v in cand:
            if s.startswith(v, pos):
                r = bt(pos + len(v), acc + [v])
                if r is not None:
                    return r
        return None
    r = bt(0, [])
    return r if r is not None else [s]
def render_poly(poly, varnames, scale):
    terms = []
    for m, c0 in poly:
        c = c0 * scale
        vs = split_mono(m, varnames)
        if not vs:
            body = "1"
        else:
            parts = []
            for v in dict.fromkeys(vs):
                nn = vs.count(v)
                parts.append(v if nn == 1 else "%s^%d" % (v, nn))
            body = "*".join(parts)
        if body == "1":
            t = str(c.numerator) if c.denominator == 1 else "(%d/%d)" % (c.numerator, c.denominator)
        elif c == 1:
            t = body
        elif c.denominator == 1:
            t = "%d*(%s)" % (c.numerator, body)
        else:
            t = "(%d/%d)*(%s)" % (c.numerator, c.denominator, body)
        terms.append(t)
    if not terms:
        return "0"
    out = terms[0]
    for t in terms[1:]:
        out += (" - " + t[1:]) if t.startswith("-") else (" + " + t)
    return out
def render(f, varnames, scale):
    if isinstance(f, Atom):
        if f.modulus:
            raise ValueError("modulus_atom_unsupported")
        return "(%s %s 0)" % (render_poly(f.poly, varnames, scale), f.op)
    if isinstance(f, Predicate):
        raise ValueError("predicate_unsupported")
    if isinstance(f, Not):
        return "(not %s)" % render(f.sub, varnames, scale)
    if isinstance(f, And):
        return "(%s and %s)" % (render(f.left, varnames, scale), render(f.right, varnames, scale))
    if isinstance(f, Or):
        return "(%s or %s)" % (render(f.left, varnames, scale), render(f.right, varnames, scale))
    if isinstance(f, Imp):
        return "(%s => %s)" % (render(f.left, varnames, scale), render(f.right, varnames, scale))
    if isinstance(f, ForAll):
        return "forall %s: %s" % (f.var, render(f.body, varnames, scale))
    if isinstance(f, Exists):
        return "exists %s: %s" % (f.var, render(f.body, varnames, scale))
    return "false"
def check(a, b, scale):
    if type(a) is not type(b):
        return False
    if isinstance(a, Atom):
        return a.op == b.op and a.modulus == b.modulus and len(a.poly) == len(b.poly) and all(m1 == m2 and c2 == scale * c1 for (m1, c1), (m2, c2) in zip(a.poly, b.poly))
    if isinstance(a, Not):
        return check(a.sub, b.sub, scale)
    if isinstance(a, (And, Or, Imp)):
        return check(a.left, b.left, scale) and check(a.right, b.right, scale)
    if isinstance(a, (ForAll, Exists)):
        return a.var == b.var and check(a.body, b.body, scale)
    return isinstance(a, FalseF) and isinstance(b, FalseF)
try:
    scale = int(req["scale"])
    fs = [parse_formula(req["goal"])] + list(parse_given("\n".join(req["given"])))
    vn = set()
    for f in fs:
        vn.update(all_vars(f))
    gtext = render(fs[0], vn, scale)
    givens = [render(f, vn, scale) for f in fs[1:]]
    g2 = parse_formula(gtext)
    gv2 = list(parse_given("\n".join(givens))) if givens else []
    ok = check(fs[0], g2, scale) and len(gv2) == len(fs) - 1 and all(check(a, b, scale) for a, b in zip(fs[1:], gv2))
    print(json.dumps({"ok": bool(ok), "goal": gtext, "given": givens, "scale": scale}))
except Exception as exc:
    print(json.dumps({"ok": False, "error": ("%s: %s" % (type(exc).__name__, exc))[:300]}))
"""


def parse_args():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sealed", required=True)
    ap.add_argument("--key", required=True)
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--measurer")
    ap.add_argument("--expect-measurer-sha256")
    ap.add_argument("--expect-reference-summary-sha256")
    ap.add_argument("--cross-discovery-target")
    ap.add_argument("--expect-input-sha256")
    ap.add_argument("--expect-problems-sha256")
    ap.add_argument("--expect-key-sha256")
    ap.add_argument("--group", action="append", required=True,
                    help="NAME=SUMMARY_JSON (trial groups)")
    ap.add_argument("--reference-group", action="append", default=[],
                    help="NAME=SUMMARY_JSON (reference groups)")
    ap.add_argument("--allow-target", action="append", required=True)
    ap.add_argument("--cross-target", required=True, help="trunk target for cross qcheck + skeleton parser")
    ap.add_argument("--external", action="append", default=[],
                    help="LABEL=SEALED_JSON (same-shape comparison only)")
    ap.add_argument("--diag-arm", action="append", required=True)
    ap.add_argument("--diag-baseline", required=True)
    ap.add_argument("--diag-repeats", type=int, default=2)
    ap.add_argument("--temp-parent", required=True)
    ap.add_argument("--out", required=True)
    return ap.parse_args()


def main():
    args = parse_args()
    out_path = Path(args.out)
    if out_path.exists():
        print("refusing to overwrite existing output: %s" % out_path, file=sys.stderr)
        return 2
    allow = {str(Path(p).resolve()) for p in args.allow_target}
    if str(Path(args.cross_target).resolve()) not in allow:
        print("cross-target not in --allow-target list", file=sys.stderr)
        return 2
    work = Path(tempfile.mkdtemp(prefix="m-diagnose-", dir=str(Path(args.temp_parent))))
    diag = {"schema": "m-diagnose/1", "temp_workdir": str(work),
            "inputs": {}, "groups": {}, "replay": {}, "cross_trunk_qcheck": {},
            "cert_profiles": {}, "interventions": {}, "diagnostic_search": {},
            "skeleton": {}}

    sealed_raw = json.loads(Path(args.sealed).read_text(encoding="utf-8"))
    entries = sealed_raw if isinstance(sealed_raw, list) else []
    sealed = {e["case_id"]: e for e in entries}
    key = json.loads(Path(args.key).read_text(encoding="utf-8"))
    key_by = {e["case_id"]: e for e in key}
    manifest = json.loads(Path(args.manifest).read_text(encoding="utf-8"))
    manifest_groups = {g["group"]: g for g in manifest.get("groups", [])}

    diag["inputs"] = {
        "sealed_file_sha256": sha256_file(args.sealed),
        "expect_input_sha256": args.expect_input_sha256,
        "problems_canon_sha256": canon_problems_sha(entries),
        "expect_problems_sha256": args.expect_problems_sha256,
        "key_file_sha256": sha256_file(args.key),
        "expect_key_sha256": args.expect_key_sha256,
        "manifest_file_sha256": sha256_file(args.manifest),
        "n_entries": len(entries),
        "key_n": len(key),
    }
    # Enforced hash checks: any mismatch aborts before writing output.
    def _enforce(label, actual, expect):
        if expect and actual != expect:
            print("HASH MISMATCH %s: actual=%s expect=%s" % (label, actual, expect), file=sys.stderr)
            sys.exit(3)
    _enforce("sealed_input", diag["inputs"]["sealed_file_sha256"], args.expect_input_sha256)
    _enforce("problems_canon", diag["inputs"]["problems_canon_sha256"], args.expect_problems_sha256)
    _enforce("key", diag["inputs"]["key_file_sha256"], args.expect_key_sha256)
    if args.measurer:
        mh = sha256_file(args.measurer)
        diag["inputs"]["measurer_path"] = args.measurer
        diag["inputs"]["measurer_file_sha256"] = mh
        diag["inputs"]["expect_measurer_sha256"] = args.expect_measurer_sha256
        _enforce("measurer", mh, args.expect_measurer_sha256)
    if args.cross_discovery_target and str(Path(args.cross_discovery_target).resolve()) not in allow:
        print("cross-discovery-target not in --allow-target list", file=sys.stderr)
        return 2

    groups = {}
    for spec in args.group:
        name, path = spec.split("=", 1)
        groups[name] = ("trial", path)
    for spec in args.reference_group:
        name, path = spec.split("=", 1)
        groups[name] = ("reference", path)

    all_records = {}
    for name, (gtype, path) in groups.items():
        summ = json.loads(Path(path).read_text(encoding="utf-8"))
        records = load_records(summ)
        all_records[name] = records
        by_id = {r["case_id"]: r for r in records}
        # problem binding vs sealed
        mism = [cid for cid, r in by_id.items()
                if cid in sealed and (r.get("problem", {}).get("goal") != sealed[cid]["goal"]
                                      or r.get("problem", {}).get("given") != sealed[cid]["given"]
                                      or r.get("problem", {}).get("domain") != sealed[cid]["domain"])]
        # snapshot verification
        target = str(summ.get("target", {}).get("path", ""))
        snap = (summ.get("target", {}).get("descent_snapshot") or {}).get("descent_py") or []
        snap_mism = []
        if str(Path(target).resolve()) not in allow:
            snap_mism = ["target_not_in_allowlist"]
        else:
            for f in snap:
                fp = Path(target) / f["path"]
                if not fp.exists() or sha256_file(fp) != f["sha256"]:
                    snap_mism.append(f["path"])
        run_errors = [r["case_id"] for r in records
                      if (r.get("run") or {}).get("timed_out")
                      or (r.get("run") or {}).get("exit_code") not in (0, None)
                      or r.get("error")]
        scores = {"correct": 0, "wrong_direction": 0, "unknown": 0,
                  "by_tier_correct": {}, "by_truth_correct": {}, "by_cluster_correct": {}}
        for cid, r in by_id.items():
            k = key_by.get(cid)
            if k is None:
                continue
            st = r.get("status")
            ok = (st == "PROVED" and k.get("truth") is True) or (st == "DISPROVED" and k.get("truth") is False)
            wrong = (st == "PROVED" and k.get("truth") is False) or (st == "DISPROVED" and k.get("truth") is True)
            if ok:
                scores["correct"] += 1
                for dim, field in (("by_tier_correct", "tier"), ("by_truth_correct", "truth"),
                                   ("by_cluster_correct", "cluster")):
                    kk = str(k.get(field))
                    scores[dim][kk] = scores[dim].get(kk, 0) + 1
            elif wrong:
                scores["wrong_direction"] += 1
            else:
                scores["unknown"] += 1
        mg = manifest_groups.get(name) or {}
        if mg.get("summary_sha256") and mg["summary_sha256"] != sha256_file(path):
            print("HASH MISMATCH manifest summary for group %s" % name, file=sys.stderr)
            sys.exit(3)
        if gtype == "reference" and args.expect_reference_summary_sha256:
            _enforce("reference_summary", sha256_file(path), args.expect_reference_summary_sha256)
        diag["groups"][name] = {
            "type": gtype,
            "summary_path": path,
            "summary_sha256": sha256_file(path),
            "manifest_summary_sha256": mg.get("summary_sha256"),
            "manifest_summary_match": (mg.get("summary_sha256") == sha256_file(path)) if mg else None,
            "counts": summ.get("counts"),
            "total_elapsed_s": summ.get("total_elapsed_s"),
            "preregistration": summ.get("preregistration"),
            "target_path": target,
            "target_head": (summ.get("target") or {}).get("head"),
            "snapshot_n_files": len(snap),
            "snapshot_combined": (summ.get("target", {}).get("descent_snapshot") or {}).get("combined_sha256"),
            "snapshot_mismatches": snap_mism,
            "problem_binding_mismatches": mism,
            "run_errors_timeouts": run_errors,
            "n_records": len(records),
            "scores_vs_key": scores,
            "truncated_actions_sum": sum((r.get("logic") or {}).get("truncated_actions", 0) or 0 for r in records if isinstance(r.get("logic"), dict)),
            "gated_sum": sum((r.get("logic") or {}).get("gated", 0) or 0 for r in records if isinstance(r.get("logic"), dict)),
            "branch_callbacks_sum": sum((r.get("logic") or {}).get("branch_callbacks", 0) or 0 for r in records if isinstance(r.get("logic"), dict)),
            "status_by_case": {cid: r.get("status") for cid, r in sorted(by_id.items())},
        }

    # ---- replay every claimed certificate in a fresh subprocess ----
    cert_cache = {}
    for name, (gtype, path) in groups.items():
        summ_dir = Path(path).parent
        target = diag["groups"][name]["target_path"]
        if str(Path(target).resolve()) not in allow:
            diag["replay"][name] = {"skipped": "target_not_in_allowlist"}
            continue
        per = {}
        for r in all_records[name]:
            cert_info = r.get("certificate")
            if not cert_info or r.get("status") not in ("PROVED", "DISPROVED"):
                continue
            cid = r["case_id"]
            cpath = summ_dir / cert_info["path"]
            sha_ok = cpath.exists() and sha256_file(cpath) == cert_info.get("sha256")
            cert = json.loads(cpath.read_text(encoding="utf-8")) if cpath.exists() else {}
            cert_cache[(name, cid)] = cert
            prob = sealed[cid]
            kind = (cert.get("proof") or {}).get("kind") if isinstance(cert.get("proof"), dict) else None
            if gtype == "reference":
                mode = "proofcheck"
            else:
                mode = "qcheck"
            w = run_worker(target, VERIFY_CODE,
                           {"target": target, "mode": mode, "goal": prob["goal"],
                            "given": prob["given"], "domain": prob["domain"], "cert": cert})
            entry = {"cert_sha256_file": sha256_file(cpath) if cpath.exists() else None,
                     "cert_sha256_summary": cert_info.get("sha256"), "sha_match": bool(sha_ok),
                     "primary_mode": mode, "primary": w.get("result"), "primary_elapsed_s": w.get("elapsed_s")}
            if gtype == "reference" and kind in ("proved", "counterexample", "roots"):
                w2 = run_worker(target, VERIFY_CODE,
                                {"target": target, "mode": "qcheck", "goal": prob["goal"],
                                 "given": prob["given"], "domain": prob["domain"], "cert": cert})
                entry["qcheck_qrepFalse"] = w2.get("result")
            per[cid] = entry
            if gtype == "trial" and str(Path(target).resolve()) != str(Path(args.cross_target).resolve()):
                wx = run_worker(args.cross_target, VERIFY_CODE,
                                {"target": args.cross_target, "mode": "qcheck", "goal": prob["goal"],
                                 "given": prob["given"], "domain": prob["domain"], "cert": cert})
                diag["cross_trunk_qcheck"].setdefault(name, {})[cid] = wx.get("result")
            if gtype == "trial" and args.cross_discovery_target and str(Path(target).resolve()) != str(Path(args.cross_discovery_target).resolve()):
                wd = run_worker(args.cross_discovery_target, VERIFY_CODE,
                                {"target": args.cross_discovery_target, "mode": "qcheck", "goal": prob["goal"],
                                 "given": prob["given"], "domain": prob["domain"], "cert": cert})
                diag.setdefault("cross_discovery_v1_qcheck", {}).setdefault(name, {})[cid] = wd.get("result")
        diag["replay"][name] = per

    # ---- certificate profiles for proved trial certificates ----
    for name, (gtype, _p) in groups.items():
        if gtype != "trial":
            continue
        for r in all_records[name]:
            if r.get("status") != "PROVED":
                continue
            cid = r["case_id"]
            cert = cert_cache.get((name, cid))
            if cert is None:
                continue
            logic = r.get("logic") if isinstance(r.get("logic"), dict) else {}
            used = []
            for u in (logic.get("final_used") or []):
                uu = u.get("used") or {}
                used.append({"mode": uu.get("mode"), "source": uu.get("source"),
                             "feedback": uu.get("feedback"), "reason": u.get("reason"),
                             "checked": u.get("checked"), "paid_callbacks": u.get("paid_callbacks"),
                             "tree_paid_callbacks": u.get("tree_paid_callbacks"),
                             "condition": uu.get("condition")})
            diag["cert_profiles"].setdefault(name, {})[cid] = {
                **tree_profile(cert),
                "logic_status": logic.get("status"),
                "logic_final_used": used,
                "final_case_contributions": logic.get("final_case_contributions"),
                "final_dependent_nodes": logic.get("final_dependent_nodes"),
                "final_dependent_conditions": logic.get("final_dependent_conditions"),
                "final_uncertain": logic.get("final_uncertain"),
                "final_direct_covers": logic.get("final_direct_covers"),
            }

    # ---- changed cases (derived from data, protocol arms via CLI) ----
    def status_of(gname, cid):
        for r in all_records.get(gname, []):
            if r["case_id"] == cid:
                return r.get("status")
        return None

    changed = []
    for cid in sealed:
        base = status_of(args.diag_baseline, cid)
        arm_stats = {a: status_of(a, cid) for a in args.diag_arm}
        if len(set(arm_stats.values())) > 1 or any(s != base for s in arm_stats.values()):
            changed.append(cid)
    diag["changed_cases"] = changed

    # ---- interventions: per-node scheme over every cover/intro node ----
    mut_dir = work / "mutated"
    mut_dir.mkdir(exist_ok=True)
    for name in args.diag_arm:
        target = diag["groups"][name]["target_path"]
        for cid in changed:
            cert = cert_cache.get((name, cid))
            if cert is None or status_of(name, cid) != "PROVED":
                continue
            prob = sealed[cid]
            tree0 = (cert.get("proof") or {}).get("tree")
            if not isinstance(tree0, dict):
                continue
            nodes = list(walk_nodes(tree0))
            res = {}
            for ix, (path, node) in enumerate(nodes):
                rule = str(node.get("rule") or "")
                prem = node.get("premise") or {}
                if rule == "or_elim" and isinstance(prem, dict) and prem.get("rule") == "order_cover":
                    ops = ["delete_right", "condition_zero", "delete_premise"]
                elif rule.startswith("or_intro"):
                    ops = ["wrong_option"]
                else:
                    continue
                for op in ops:
                    b = copy.deepcopy(cert)
                    try:
                        z = get_at(b["proof"]["tree"], path)
                    except Exception:
                        continue
                    try:
                        if op == "delete_right":
                            z.pop("right", None)
                        elif op == "delete_premise":
                            z.pop("premise", None)
                        elif op == "condition_zero":
                            atom = z["formula"]
                            while atom.get("kind") != "atom" and "left" in atom:
                                atom = atom["left"]
                            atom["poly"] = {}
                        elif op == "wrong_option":
                            z["rule"] = "or_intro_" + ("right" if rule.endswith("left") else "left")
                    except Exception:
                        continue
                    key = "%d-%s" % (ix, op) if rule.startswith("or_intro") else "%d-%s" % (ix, op)
                    # keep keys unique per node/op
                    key = "node%d_%s" % (ix, op)
                    mp = mut_dir / ("%s-%s-%s.json" % (name, cid, key))
                    mp.write_text(json.dumps(b, ensure_ascii=False), encoding="utf-8")
                    w = run_worker(target, VERIFY_CODE,
                                   {"target": target, "mode": "qcheck", "goal": prob["goal"],
                                    "given": prob["given"], "domain": prob["domain"], "cert": b})
                    res[key] = {"result": (w.get("result") or {}).get("result"),
                                "reason": ((w.get("result") or {}).get("reason") or "")[:200]}
            diag["interventions"].setdefault(name, {})[cid] = res

    # ---- diagnostic search: original / rename / positive-scaled variants ----
    def run_variant_arms(v_goal, v_given, v_domain):
        arms = {}
        for arm in args.diag_arm:
            ginfo = diag["groups"][arm]
            target = ginfo["target_path"]
            params = {}
            pr = ginfo.get("preregistration") or {}
            lp = pr.get("logic_param")
            if isinstance(lp, dict):
                params = dict(lp)
            runs = []
            for rep in range(args.diag_repeats):
                w = run_worker(target, SEARCH_CODE,
                               {"goal": v_goal, "given": v_given, "domain": v_domain,
                                "params": params, "time_budget": 5.0}, timeout=30)
                rr = w.get("result") or {}
                run_rec = {"rep": rep + 1, "elapsed_s": w.get("elapsed_s"),
                           "status": rr.get("status"), "logic": rr.get("logic")}
                cert_new = rr.get("certificate")
                if cert_new and rr.get("status") in ("proved", "disproved"):
                    wv = run_worker(target, VERIFY_CODE,
                                    {"target": target, "mode": "qcheck", "goal": v_goal,
                                     "given": v_given, "domain": v_domain, "cert": cert_new})
                    run_rec["verify_variant"] = (wv.get("result") or {}).get("result")
                    run_rec["cert_sha256"] = hashlib.sha256(json.dumps(cert_new, ensure_ascii=False, sort_keys=True).encode("utf-8")).hexdigest()
                    run_rec["cert_proved_profile"] = tree_profile(cert_new) if isinstance(cert_new, dict) else None
                runs.append(run_rec)
            arms[arm] = runs
        return arms

    for cid in changed:
        prob = sealed[cid]
        vars_old = appearance_vars(prob["goal"], prob["given"])
        fresh_pool = [c for c in "abcdefghijklmnopqrstuvwxyz" if c not in vars_old]
        mapping = {v: fresh_pool[i] for i, v in enumerate(vars_old) if i < len(fresh_pool)}
        entry = {"domain": prob["domain"], "variants": {}}
        entry["variants"]["original"] = {
            "goal": prob["goal"], "given": prob["given"],
            "arms": run_variant_arms(prob["goal"], list(prob["given"]), prob["domain"])}
        if len(mapping) == len(vars_old):
            r_goal = rename_text(prob["goal"], mapping)
            r_given = [rename_text(g, mapping) for g in prob["given"]]
            entry["variants"]["rename"] = {
                "mapping": mapping, "goal": r_goal, "given": r_given,
                "arms": run_variant_arms(r_goal, r_given, prob["domain"])}
        else:
            entry["variants"]["rename"] = {"skipped": "not_enough_fresh_names"}
        ws = run_worker(args.cross_target, SCALE_CODE,
                        {"goal": prob["goal"], "given": list(prob["given"]), "domain": prob["domain"], "scale": 2}, timeout=60)
        sr = ws.get("result") or {}
        if sr.get("ok"):
            entry["variants"]["scaled2"] = {
                "scale": 2, "checked_ast_proportional": True,
                "goal": sr["goal"], "given": sr["given"],
                "arms": run_variant_arms(sr["goal"], list(sr["given"]), prob["domain"])}
        else:
            entry["variants"]["scaled2"] = {"ok": False, "error": sr.get("error")}
        diag["diagnostic_search"][cid] = entry

    # ---- skeleton dedup (within M and vs external same-shape sets) ----
    def load_external(path):
        data = json.loads(Path(path).read_text(encoding="utf-8"))
        if isinstance(data, dict):
            for kk in ("cases", "problems", "entries"):
                if isinstance(data.get(kk), list):
                    data = data[kk]
                    break
        out = []
        if isinstance(data, list):
            for e in data:
                if isinstance(e, dict) and "goal" in e:
                    given = e.get("given") or []
                    if isinstance(given, str):
                        given = given.split("\n") if given else []
                    out.append({"case_id": str(e.get("case_id", e.get("id", ""))),
                                "goal": e["goal"], "given": list(given),
                                "domain": e.get("domain", "")})
        return out

    def skeleton_for(items):
        payload = {"items": [{"goal": i["goal"], "given": i["given"], "domain": i["domain"]} for i in items]}
        w = run_worker(args.cross_target, SKELETON_CODE, payload, timeout=120)
        return (w.get("result") or [])

    m_items = [{"case_id": cid, **{k: sealed[cid][k] for k in ("goal", "given", "domain")}}
               for cid in sorted(sealed)]
    m_skel = skeleton_for(m_items)
    diag["skeleton"]["m"] = {"n": len(m_items),
                             "parse_errors": sum(1 for s in m_skel if not str(s.get("parse", "")).startswith("ok")),
                             "per_case": {m_items[i]["case_id"]: m_skel[i] for i in range(min(len(m_items), len(m_skel)))}}
    for level in ("exact", "alpha", "alpha_sign", "alpha_coeff_abstract", "shape_perm", "goal_alpha_sign", "given_alpha_sign", "goal_conn", "all_conn", "textual_alpha"):
        groups_map = collections.defaultdict(list)
        for i, s in enumerate(m_skel):
            if level in s:
                groups_map[s[level]].append(m_items[i]["case_id"])
        dups = {k: v for k, v in groups_map.items() if len(v) > 1}
        diag["skeleton"].setdefault("within_m_duplicate_groups", {})[level] = dups
    ext_labels = []
    for spec in args.external:
        label, path = spec.split("=", 1)
        ext_labels.append(label)
        items = load_external(path)
        sk = skeleton_for(items)
        diag["skeleton"].setdefault("external", {})[label] = {"n": len(items), "path": path,
                                                              "parse_errors": sum(1 for s in sk if not str(s.get("parse", "")).startswith("ok"))}
        for level in ("exact", "alpha", "alpha_sign", "alpha_coeff_abstract", "shape_perm", "goal_alpha_sign", "given_alpha_sign", "goal_conn", "all_conn", "textual_alpha"):
            m_map = {}
            for i, s in enumerate(m_skel):
                if level in s:
                    m_map.setdefault(s[level], []).append(m_items[i]["case_id"])
            hits = []
            for j, s in enumerate(sk):
                if level in s and s[level] in m_map:
                    hits.append({"m": m_map[s[level]], "external": items[j]["case_id"]})
            if hits:
                diag["skeleton"]["external"][label].setdefault("hits", {}).setdefault(level, []).extend(hits)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_out = out_path.with_suffix(out_path.suffix + ".tmp-diag")
    if tmp_out.exists():
        print("refusing: temp output exists", file=sys.stderr)
        return 2
    tmp_out.write_text(json.dumps(diag, ensure_ascii=False, indent=1), encoding="utf-8")
    os.replace(tmp_out, out_path)
    print("wrote %s (temp workdir %s)" % (out_path, work))
    return 0


if __name__ == "__main__":
    sys.exit(main())
