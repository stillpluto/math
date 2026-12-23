"""O 组冻结协议独立诊断（冻结证书重放诊断；本脚本不做搜索复现）。

复现入口（显式输入根 + 已核准文件精确列表，散列不符或输出已存在即拒绝）：
  python3 -B results/directions/trials/o/diagnose.py \
      --input-root /Users/pluto/math-dirjudge \
      --out /private/tmp/<tmp>/diagnosis.json
  python3 -B results/directions/trials/o/diagnose.py --self-test

流程：先核全部已核准文件散列、测量器版本、目标树源快照、题面
given 换行原文与域、错误/拒绝/超时记录、预注册参数与版本；
全部通过后才读取评分键。冻结证书逐份校验文件散列与原题绑定，
以独立新子进程在各自目标树重放（七组 qcheck qrep=False；
统一入口对照 proofcheck，kind 形另加 qcheck qrep=False）。
与主干对照组不同的冻结成功另对同一冻结证书做第二次重放、
无捕获改名与同值正比例证书改写（仅原子级可通用缩放的证书形）
及证书项删改扰动；注意这些是对冻结证书的核验器干预，不是搜索，
不得据此声称搜索可重复。无操作变换不计验证。本脚本绝不调用
任何搜索入口；搜索层面的重复/变体搜索见同目录
search_diagnosis.py（单独诊断，不升级为正式分数）。
同形检查除文本签名外，另以主干现有解析器把可比较原子题的
展开差式按正比例归一、变量全置换、前提排序后比对。
本脚本无任何单题逻辑：分组、题面与证书均由显式输入文件驱动。
"""
from __future__ import annotations

import argparse
import ast
import copy
import hashlib
import importlib.util
import itertools
import json
import re
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from pathlib import Path

# ---------------- 已核准文件精确列表（散列与冻结清单一致） ----------------
SEALED_INPUT_SHA = "ba7aefd3fa6b96c519a024907ec4b0203b673530bb6b1758bf00e81553cd503e"
KEY_SHA = "fb24a3f854d2ec4fc4f43b26b14bc7b20c61e50af4a27ba86a73d0cb5f9952bb"
SEALED_MANIFEST_SHA = "dc2af68db4ff6afbeb95e5515cbd8cf68b4b2aa430bd23701363cb0f3ab33758"
BENCH_SHA = "3a282509e4728a94136fdc15b778c88b51252fcbb945536b0f3b583be3e3f7c7"
REFPROG_SHA = "884515c8440298c4aefc08b1a01829479145da75bc8c4fbb93d7f57a0182b7e1"
FOUR_SHA = "d3697f9cbf37a0d736a626f319098ad283e3a46f1161ad30823efdfb37314344"
TRIALS_MANIFEST_SHA = "05608c4417c55dfccadeca9df0efb5c46e4570128ec4d489de8516e76a74b7ab"
DEV_SHA = "01c530199594d2959977508fe186171f0c34d0c15e4d13af875484656ac7acc9"
PROBLEMS_SHA = "f4bbd22013d129ab8110466e673b49585766d048518778eff2f4c4a761591a1b"
GROUP_SUMMARY_SHA = {
    "ablation": "25b7fea1425f217cc30eb16c275d2f99ea0816159ffb5666d6bc3fe01cde6bdd",
    "basis": "6d2bf075a55953d2547945779d0a477aae0872f3c637d2eeb5acf7668dd7bf77",
    "default": "98207d7f4b5edbe1a6a5f02f9187e4f2e666a3d9aa2caf818836284dd5349f11",
    "local": "13faff955b73b0a2c42b5494f94ddfb3aecf52f1b396d2caa87d635fc0707033",
    "off": "577b2b6eddb2af51f3b2eaab28d275712b238f5f193524e2bb3fca3a62877be0",
    "on": "119b5f2bcee0c502a04bafe1f3b664083551fb04edbc407c05a03e1f3cd49db4",
    "previous": "778857209e035b5c06901545eb8a011c61f72f6fbdff685c0174a5b9ff43d06f",
}
REFERENCE_SUMMARY_SHA = "5e4e84d5c2ff38331a1d502e1b9adc42bbd308d034526905d638381cf2508cba"
OLD_SEALED_SHA = {  # 仅旧组相似性比对；文件名逐个列明，不使用通配
    "dir_sealed_a.json": "96e599cc98e53e941de7a8e892792f5a2759ed5863ad4dfc36baf3fde5ce357c",
    "dir_sealed_b.json": "8f444a1ccd8dcac1b05e692607e0dbb7bc9f9ba351db53ef742d3ccf98a6ae65",
    "dir_sealed_c.json": "4df43267bb43299b76e7d5ebd5e67f56c2c8cdd064230220a75013749a5dc19c",
    "dir_sealed_d.json": "580a67c17b050ce26375d53f29ea7e0dc5a02025814b8e9343a8b4d227732615",
    "dir_sealed_e.json": "b7ec1d321b977d12c7439e59a0278d0187826bb4acf252d967a6fa1155dad310",
    "dir_sealed_f.json": "f8931608462a0c6a5ad258fbc3cbae7330b4481833b344016ef19deb0f767838",
    "dir_sealed_g.json": "9974481c62d0a008f1fd46a6c93f3de21489c8bd07859f711f26a6ca9f7cacbc",
    "dir_sealed_h.json": "d16425bb3c06cd5ee63fcb8234a717b7f254c136b0cfa17162ae94ee07cef231",
    "dir_sealed_i.json": "7e928e25f8ab81cae6011f43821c96f0aa6e76c8ab95f9a33f59c16e237d2586",
    "dir_sealed_j.json": "ad74547b0a5d8b3673ac0551e7180721ffb1744befd95a822ae5daf27b806165",
    "dir_sealed_k.json": "b7e03eff0556ada2ed951a5582ef46bdc3d242120f7daab1fd614584b632fec4",
}
OLD_M_SHA = "d46ccfcece436b4640ed61fea732290b950faafada3c8d2e9a1ed7ea6c527056"
TEST_QVANISH_SHA = "91efc26bfa6155e163a13dc334c256b509633a4b7e37dc7ac71bef24990301a3"
GROUPS = ("default", "previous", "off", "ablation", "local", "basis", "on")
EXPECTED_GROUP = {
    "default": {"mode": "default", "component": "vanish", "param": "not_passed", "param_field": "vanish_param"},
    "previous": {"mode": "on", "component": "discovery",
                 "param": {"discovery": True, "discovery_compose": True}, "param_field": "discovery_param"},
    "off": {"mode": "off", "component": "vanish", "param": {"vanish": False}, "param_field": "vanish_param"},
    "ablation": {"mode": "ablation", "component": "vanish",
                 "param": {"vanish": True, "vanish_constraints": False, "vanish_prune": False},
                 "param_field": "vanish_param"},
    "local": {"mode": "local", "component": "vanish",
              "param": {"vanish": True, "vanish_constraints": False, "vanish_prune": True},
              "param_field": "vanish_param"},
    "basis": {"mode": "basis", "component": "vanish",
              "param": {"vanish": True, "vanish_constraints": True, "vanish_prune": False},
              "param_field": "vanish_param"},
    "on": {"mode": "on", "component": "vanish",
           "param": {"vanish": True, "vanish_constraints": True, "vanish_prune": True},
           "param_field": "vanish_param"},
}
IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def require_hash(path, expected, label):
    p = Path(path)
    if not p.is_file():
        raise ValueError("approved_file_missing:%s:%s" % (label, p))
    got = sha256_file(p)
    if got != expected:
        raise ValueError("sha_mismatch:%s expected=%s got=%s" % (label, expected, got))
    return got


def validate_out_path(out):
    p = Path(out)
    if p.exists():
        raise ValueError("output_exists_refuse_overwrite:%s" % p)
    if not p.parent.is_dir():
        raise ValueError("output_parent_missing:%s" % p.parent)
    return p


def validate_input_root(root):
    p = Path(root)
    if not p.is_dir():
        raise ValueError("input_root_not_dir:%s" % p)
    return p.resolve()


def expected_param_check(group, prereg):
    exp = EXPECTED_GROUP.get(group)
    if exp is None:
        raise ValueError("unknown_group:%s" % group)
    if not isinstance(prereg, dict):
        raise ValueError("prereg_not_object:%s" % group)
    if prereg.get("mode") != exp["mode"] or prereg.get("component") != exp["component"]:
        raise ValueError("group_mode_component_mismatch:%s" % group)
    if prereg.get("component_param") != exp["param"]:
        raise ValueError("group_component_param_mismatch:%s" % group)
    if prereg.get(exp["param_field"]) != exp["param"]:
        raise ValueError("group_param_field_mismatch:%s" % group)
    other_fields = [k for k in prereg if k.endswith("_param")
                    and k not in ("component_param", exp["param_field"])]
    if any(prereg.get(k) is not None for k in other_fields):
        raise ValueError("group_unexpected_param_field:%s:%r" % (group, other_fields))
    if prereg.get("time_budget_s") != 5.0:
        raise ValueError("time_budget_not_5:%s" % group)
    if prereg.get("integer_budgets") != {"node_budget": None, "witness_budget": None,
                                         "exists_budget": None, "quantifier_budget": None}:
        raise ValueError("integer_budgets_not_null:%s" % group)
    if "qrep=False" not in str(prereg.get("verify_entry", "")):
        raise ValueError("verify_entry_not_qrep_false:%s" % group)
    return True


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def git_head(worktree):
    r = subprocess.run(["git", "-C", str(worktree), "rev-parse", "HEAD"],
                       capture_output=True, text=True, timeout=10)
    return r.stdout.strip() if r.returncode == 0 else None


# ---------------- 通用表达式/证书变换（无单题逻辑） ----------------

def discover_vars(problem):
    txt = problem["goal"] + "\n" + "\n".join(problem["given"])
    return sorted(set(IDENT_RE.findall(txt)))


def rename_mapping(vars_, forbidden=()):
    """无捕获改名：新名取原变量与证书绑定名之外的新鲜名，按原名序分配。"""
    if not vars_:
        return {}
    bad = set(vars_) | set(forbidden)
    if all(len(v) == 1 for v in vars_):
        fresh = [c for c in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
                 if c not in bad]
        if len(fresh) < len(vars_):
            raise ValueError("no_fresh_var_name")
        return {v: fresh[i] for i, v in enumerate(vars_)}
    out, i = {}, 0
    while len(out) < len(vars_):
        cand = "r%d" % i
        i += 1
        if cand not in bad:
            out[list(vars_)[len(out)]] = cand
    return out


def cert_bound_names(cert):
    """收集证书中的绑定/辅助变量名（eigen/var/new_var 值、多项式键字母、
    env/values 键），供改名时避让。"""
    names = set()

    def walk(node, parent_key=None):
        if isinstance(node, dict):
            if _is_poly_dict(node):
                for k in node:
                    if all(len(v) == 1 for v in [k]) or k.isalpha():
                        names.update(k)
                return
            for k, v in node.items():
                if k in ("eigen", "var", "new_var") and isinstance(v, str):
                    names.add(v)
                elif k in ("values", "env", "domains") and isinstance(v, dict):
                    names.update(str(x) for x in v)
                elif k in ("vars", "gaps") and isinstance(v, list):
                    for x in v:
                        if isinstance(x, str):
                            names.add(x)
                            names.update(x)
                elif k == "branches" and isinstance(v, dict):
                    for bk in v:
                        if isinstance(bk, str):
                            names.update(bk)
                walk(v, k)
        elif isinstance(node, list):
            for v in node:
                walk(v, parent_key)

    walk(cert)
    return names


def transform_expr(text, mapping):
    return IDENT_RE.sub(lambda m: mapping.get(m.group(0), m.group(0)), text)


def transform_monomial(key, mapping, vars_):
    if all(len(v) == 1 for v in vars_):
        mapped = "".join(mapping.get(ch, ch) for ch in key)
        # 证书单项式键须按变量名字典序规范（重命名后亦然）
        if mapped.isalpha():
            return "".join(sorted(mapped))
        return mapped
    if any(v in key for v in vars_):
        raise ValueError("rename_monomial_multichar_unsupported")
    return key


def rename_problem(problem, mapping):
    return {"goal": transform_expr(problem["goal"], mapping),
            "given": [transform_expr(g, mapping) for g in problem["given"]],
            "domain": problem["domain"]}


_FIELD_KEYS = {"rule", "kind", "method", "coeff", "ref", "weight", "op", "multiplier",
               "amount", "target", "formula", "proof", "evidence", "squares", "terms",
               "offset", "goal", "given", "domain", "eigen", "var", "new_var", "pattern",
               "split", "groups", "monos", "left", "right", "child", "cases", "env",
               "values", "poly", "then", "gamma", "params"}


def _is_poly_dict(d):
    if not d:
        return True
    if any(k in _FIELD_KEYS for k in d):
        return False
    for k, v in d.items():
        if not isinstance(k, str) or not re.fullmatch(r"[A-Za-z0-9^*_]*", k):
            return False
        if isinstance(v, bool) or not isinstance(v, (str, int)):
            return False
        try:
            Fraction(str(v))
        except Exception:
            return False
    return True


def _rename_walk(node, mapping, vars_, parent_key=None):
    if isinstance(node, dict):
        if _is_poly_dict(node):
            return {transform_monomial(mk, mapping, vars_): cv for mk, cv in node.items()}
        out = {}
        for k, v in node.items():
            if k in ("poly", "lemma_poly", "remainder_poly") and isinstance(v, dict):
                out[k] = {transform_monomial(mk, mapping, vars_): cv for mk, cv in v.items()}
            elif k in ("values", "env", "domains") and isinstance(v, dict):
                out[k] = {mapping.get(mk, mk): cv for mk, cv in v.items()}
            elif k in ("goal", "given") and isinstance(v, str):
                out[k] = transform_expr(v, mapping)
            elif k == "given" and isinstance(v, list):
                out[k] = [transform_expr(g, mapping) if isinstance(g, str) else g for g in v]
            elif k in ("eigen", "var", "new_var") and isinstance(v, str):
                out[k] = mapping.get(v, v)
            elif k == "vars" and isinstance(v, list):
                out[k] = [mapping.get(x, x) if isinstance(x, str) else x for x in v]
            elif k == "branches" and isinstance(v, dict):
                # 分支键是变量排列串：逐字映射但不排序（排序会合并不同分支）
                out[k] = {"".join(mapping.get(ch, ch) for ch in bk): _rename_walk(bv, mapping, vars_, k)
                          for bk, bv in v.items()}
            elif k == "monos" and isinstance(v, list):
                out[k] = [transform_monomial(s, mapping, vars_) if isinstance(s, str) else s for s in v]
            elif k == "target" and isinstance(v, str) and v \
                    and all(ch in "".join(vars_) for ch in v) and all(len(x) == 1 for x in vars_):
                out[k] = transform_monomial(v, mapping, vars_)
            else:
                out[k] = _rename_walk(v, mapping, vars_, k)
        return out
    if isinstance(node, list):
        return [_rename_walk(x, mapping, vars_, parent_key) for x in node]
    return node


def rename_cert(cert, problem, mapping):
    vars_ = discover_vars(problem)
    new = _rename_walk(copy.deepcopy(cert), mapping, vars_)
    # 顶层 goal/given 与改名题面精确对齐（列表形与字符串形皆然）
    orig_given = cert.get("given")
    new["goal"] = transform_expr(problem["goal"], mapping)
    if isinstance(orig_given, list):
        new["given"] = [transform_expr(g, mapping) for g in problem["given"]]
    else:
        new["given"] = "\n".join(transform_expr(g, mapping) for g in problem["given"])
    return new


OPS = (">=", "<=", "!=", "==", ">", "<", "=")


def split_comparison(expr):
    best = None
    for op in OPS:
        i = expr.find(op)
        if i >= 0 and (best is None or i < best[0] or (i == best[0] and len(op) > len(best[1]))):
            best = (i, op)
    if best is None:
        raise ValueError("comparison_op_not_found")
    i, op = best
    return expr[:i], op, expr[i + len(op):]


def _scale_coeff_str(value, factor):
    return str(Fraction(str(value)) * factor)


def _scale_walk(node, factor):
    if isinstance(node, dict):
        if node.get("method") == "combination":
            node = copy.deepcopy(node)
            for sq in node.get("squares") or []:
                if isinstance(sq, dict) and "coeff" in sq:
                    sq["coeff"] = _scale_coeff_str(sq["coeff"], factor)
            for tm in node.get("terms") or []:
                if isinstance(tm, dict) and "coeff" in tm:
                    tm["coeff"] = _scale_coeff_str(tm["coeff"], factor)
            if "offset" in node:
                node["offset"] = _scale_coeff_str(node["offset"], factor)
            return node
        return {k: _scale_walk(v, factor) for k, v in node.items()}
    if isinstance(node, list):
        return [_scale_walk(x, factor) for x in node]
    return node


def find_combination(node):
    if isinstance(node, dict):
        if node.get("method") == "combination":
            return node
        for v in node.values():
            got = find_combination(v)
            if got is not None:
                return got
    elif isinstance(node, list):
        for v in node:
            got = find_combination(v)
            if got is not None:
                return got
    return None


def scale_problem_cert(problem, cert, factor=Fraction(2)):
    """原子级正比例改写：目标两边乘正因子；kind combination 证书的
    平方/前提项系数与偏移同乘（代数一致）。无可缩放结构返回原因。"""
    if factor <= 0 or factor == 1:
        raise ValueError("scale_factor_must_be_positive_nontrivial")
    proof = cert.get("proof") if isinstance(cert, dict) else None
    kind = proof.get("kind") if isinstance(proof, dict) else None
    lhs, op, rhs = split_comparison(problem["goal"])
    fs = str(factor.numerator) if factor.denominator == 1 else "(%s/%s)" % (factor.numerator, factor.denominator)
    new_goal = "%s*(%s)%s%s*(%s)" % (fs, lhs, op, fs, rhs)
    if new_goal == problem["goal"]:
        return None, None, "scale_noop_invalid"
    new_problem = {"goal": new_goal, "given": list(problem["given"]), "domain": problem["domain"]}
    new_cert = copy.deepcopy(cert)
    new_cert["goal"] = new_goal
    if kind == "proved":
        if find_combination(new_cert) is None:
            return None, None, "scale_not_applicable_no_combination"
        new_cert = _scale_walk(new_cert, factor)
    elif kind == "counterexample":
        pass  # 环境点对正缩放目标的真值不变
    elif kind == "roots":
        return None, None, "scale_not_applicable_roots_kind"
    else:
        return None, None, "scale_not_applicable_nonkind_shape"
    return new_problem, new_cert, "scaled"


def perturb_cert(cert):
    """删去第一项非零平方（combination 或任意 squares 列表）；
    无平方则扰动第一项反例赋值。返回 (新证书, 说明) 或 (None, 原因)。"""
    new = copy.deepcopy(cert)
    comb = find_combination(new)
    if comb is not None:
        squares = comb.get("squares") or []
        for i, sq in enumerate(squares):
            try:
                c = Fraction(str(sq.get("coeff")))
            except Exception:
                continue
            if c != 0:
                removed = {"poly": sq.get("poly"), "coeff": sq.get("coeff")}
                del squares[i]
                return new, {"method": "delete_first_nonzero_square", "removed": removed}
        return None, "perturb_no_nonzero_square_in_combination"

    def walk_del(node):
        if isinstance(node, dict):
            sqs = node.get("squares")
            if isinstance(sqs, list):
                for i, sq in enumerate(sqs):
                    if not isinstance(sq, dict):
                        continue
                    raw = sq.get("weight", sq.get("coeff"))
                    try:
                        c = Fraction(str(raw))
                    except Exception:
                        continue
                    if c != 0:
                        removed = {"poly": sq.get("poly"), "weight_or_coeff": raw}
                        del sqs[i]
                        return {"method": "delete_first_nonzero_square", "removed": removed}
            for v in node.values():
                got = walk_del(v)
                if got is not None:
                    return got
        elif isinstance(node, list):
            for v in node:
                got = walk_del(v)
                if got is not None:
                    return got
        return None

    removed = walk_del(new)
    if removed is not None:
        return new, removed
    # 反例赋值扰动
    def walk_env(node):
        if isinstance(node, dict):
            for key in ("env", "values"):
                vals = node.get(key)
                if isinstance(vals, dict) and vals:
                    k0 = sorted(vals)[0]
                    try:
                        old = Fraction(str(vals[k0]))
                    except Exception:
                        continue
                    vals[k0] = str(old + 1)
                    return {"method": "perturb_first_counterexample_value",
                            "key": k0, "from": str(old), "to": str(old + 1)}
            for v in node.values():
                got = walk_env(v)
                if got is not None:
                    return got
        elif isinstance(node, list):
            for v in node:
                got = walk_env(v)
                if got is not None:
                    return got
        return None

    got = walk_env(new)
    if got is not None:
        return new, got
    return None, "perturb_not_applicable_no_square_or_counterexample"


# ---------------- 精确求值（零点/消失性证据，纯有理） ----------------

def _eval_expr(text, env):
    expr = text.replace("^", "**")
    tree = ast.parse(expr, mode="eval")
    def ev(node):
        if isinstance(node, ast.Expression):
            return ev(node.body)
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool) or not isinstance(node.value, (int, float)):
                raise ValueError("bad_constant")
            return Fraction(str(node.value))
        if isinstance(node, ast.Name):
            return env[node.id]
        if isinstance(node, ast.BinOp):
            a, b = ev(node.left), ev(node.right)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            if isinstance(node.op, ast.Mult):
                return a * b
            if isinstance(node.op, ast.Div):
                return a / b
            if isinstance(node.op, ast.Pow):
                if b.denominator != 1:
                    raise ValueError("noninteger_pow")
                return a ** int(b)
            raise ValueError("bad_binop")
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -ev(node.operand)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.UAdd):
            return ev(node.operand)
        raise ValueError("bad_ast_node:%s" % type(node).__name__)
    return ev(tree)


def _holds(expr, env):
    lhs, op, rhs = split_comparison(expr)
    a, b = _eval_expr(lhs, env), _eval_expr(rhs, env)
    return {">=": a >= b, "<=": a <= b, ">": a > b, "<": a < b,
            "=": a == b, "==": a == b, "!=": a != b}[op]


def _diff(expr, env):
    lhs, op, rhs = split_comparison(expr)
    assert op in (">=", "=", ">"), op
    return _eval_expr(lhs, env) - _eval_expr(rhs, env)


def _domain_ok(env, domain):
    if domain == "real":
        return True
    if any(v.denominator != 1 for v in env.values()):
        return False
    if domain == "integer":
        return True
    if domain == "natural":
        return all(v >= 0 for v in env.values())
    if domain == "positive":
        return all(v > 0 for v in env.values())
    return False


def _mono_value(key, env, vars_):
    if key == "":
        return Fraction(1)
    if all(len(v) == 1 for v in vars_):
        val = Fraction(1)
        for ch in key:
            if ch in env:
                val *= env[ch]
            elif ch in "^*0123456789":
                continue
            else:
                raise ValueError("mono_unknown_char")
        return val
    # 多字符变量：按最长优先贪心切分
    ordered = sorted(vars_, key=len, reverse=True)
    rest, val, i = key, Fraction(1), 0
    while i < len(rest):
        hit = next((v for v in ordered if rest.startswith(v, i)), None)
        if hit is None:
            raise ValueError("mono_tokenize_failed")
        val *= env[hit]
        i += len(hit)
    return val


def zero_point_evidence(problem, cert):
    """在小有理网格中找可行且目标差为零的点，检验组合证书平方底在该点
    是否全消失。找不到记 found=False（不作任何证明结论）。"""
    comb = find_combination(cert)
    if comb is None:
        return {"found": None, "reason": "no_combination_squares"}
    vars_ = discover_vars(problem)
    if not (1 <= len(vars_) <= 4):
        return {"found": None, "reason": "grid_var_count_out_of_range"}
    squares = comb.get("squares") or []
    domain = problem["domain"]
    grids = {"real": [Fraction(-2), Fraction(-1), Fraction(-1, 2), Fraction(0),
                      Fraction(1, 2), Fraction(1), Fraction(2)],
             "positive": [Fraction(1, 2), Fraction(1), Fraction(2), Fraction(3)],
             "natural": [Fraction(0), Fraction(1), Fraction(2), Fraction(3)],
             "integer": [Fraction(-2), Fraction(-1), Fraction(0), Fraction(1), Fraction(2)]}
    values = grids.get(domain)
    if values is None:
        return {"found": None, "reason": "unknown_domain_grid"}
    checked = 0
    for combo in itertools.product(values, repeat=len(vars_)):
        env = dict(zip(vars_, combo))
        if not _domain_ok(env, domain):
            continue
        checked += 1
        try:
            if not all(_holds(g, env) for g in problem["given"]):
                continue
            if _diff(problem["goal"], env) != 0:
                continue
        except Exception:
            continue
        base_vals = []
        try:
            for sq in squares:
                total = Fraction(0)
                for mk, cv in (sq.get("poly") or {}).items():
                    total += Fraction(str(cv)) * _mono_value(_mono_key_normalize(mk), env, vars_)
                base_vals.append(str(total))
        except Exception as exc:
            return {"found": True, "point": {k: str(v) for k, v in env.items()},
                    "goal_diff": "0", "all_given_hold": True,
                    "square_bases_at_point": None,
                    "all_square_bases_zero": None,
                    "reason": "square_base_evaluation_failed:%s" % exc,
                    "grid_points_checked": checked}
        return {"found": True, "point": {k: str(v) for k, v in env.items()},
                "goal_diff": "0", "all_given_hold": True,
                "square_bases_at_point": base_vals,
                "all_square_bases_zero": all(v == "0" for v in base_vals),
                "grid_points_checked": checked}
    return {"found": False, "reason": "no_zero_point_on_grid", "grid_points_checked": checked}


def _mono_key_normalize(key):
    # 证书单项式键可能含 ^n ；求值前展开为重复字符（单字符变量口径）
    if "^" not in key:
        return key
    out = []
    for part in re.split(r"(\^)", key):
        out.append(part)
    # 例 a^2 -> aa ；ab^2 -> abb （仅作求值口径，解析失败由上层记账）
    res, i = "", 0
    toks = re.findall(r"[A-Za-z_][A-Za-z0-9_]*|\^|\d+|\*", key)
    if "^" in toks:
        base_chars = [t for t in toks if t not in ("^", "*") and not t.isdigit()]
        exp = int(toks[toks.index("^") + 1])
        return "".join(base_chars) * exp if len(base_chars) == 1 else key
    return key


def _poly_sig(poly_items, order):
    """单个已展开差式多项式在变量序 order 下的签名：
    单项式指数元组排序，系数除以首项系数绝对值（正比例归一）。"""
    entries = {}
    for mono, coeff in poly_items:
        key = tuple(mono.count(x) for x in order)
        entries[key] = entries.get(key, Fraction(0)) + Fraction(coeff)
    items = sorted((k, v) for k, v in entries.items() if v != 0)
    if not items:
        return ()
    scale = abs(items[0][1])
    return tuple((k, str(v / scale)) for k, v in items)


def expanded_atom_signature(problem, qf):
    """用主干现有解析器规范化可比较原子题：域、目标差式与各前提差式
    分别正比例归一，变量全置换取最小签名，前提排序。
    非原子/带模/变量数>5/解析失败返回 None（记不可比较）。"""
    try:
        goal_text, given_obj, _ctx = qf.compile_context(problem["goal"], list(problem["given"]))
        items = [qf.parse_formula(goal_text)] + list(qf.parse_given(given_obj))
    except Exception:
        return None
    if not all(isinstance(v, qf.Atom) and not v.modulus for v in items):
        return None
    names = sorted(set("".join(k for v in items for k in v.p)))
    if not names or len(names) > 5:
        return None

    def perm(order):
        goal_sig = (items[0].op, _poly_sig(items[0].p.items(), order))
        given_sigs = tuple(sorted((v.op, _poly_sig(v.p.items(), order)) for v in items[1:]))
        return (goal_sig, given_sigs)

    try:
        best = min(perm(order) for order in itertools.permutations(names))
    except Exception:
        return None
    return json.dumps([problem["domain"], best], sort_keys=True, default=str)


def goal_poly_signature(problem, qf):
    """单目标差式多项式签名（供与测试夹具裸目标多项式比对）。"""
    try:
        goal_text, _given_obj, _ctx = qf.compile_context(problem["goal"], list(problem["given"]))
        atom = qf.parse_formula(goal_text)
    except Exception:
        return None
    if not isinstance(atom, qf.Atom) or atom.modulus:
        return None
    names = sorted(set("".join(k for k in atom.p)))
    if not names or len(names) > 5:
        return None
    try:
        return json.dumps(min(_poly_sig(atom.p.items(), order)
                               for order in itertools.permutations(names)), default=str)
    except Exception:
        return None


def fixture_target_polys(test_path):
    """从测试文件以 AST 提取赋给变量 target 的 _poly({...}) 字面多项式。
    仅语法定位，不含任何题面信息；每项记测试函数与行号。"""
    tree = ast.parse(Path(test_path).read_text(encoding="utf-8"))
    out = []

    def const_value(node):
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) \
                and not isinstance(node.value, bool):
            return Fraction(str(node.value))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            v = const_value(node.operand)
            return -v if v is not None else None
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.UAdd):
            return const_value(node.operand)
        return None

    def walk(node, func_name):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            func_name = node.name
        if isinstance(node, ast.Assign) and len(node.targets) == 1 \
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id == "target" \
                and isinstance(node.value, ast.Call) and isinstance(node.value.func, ast.Name) \
                and node.value.func.id == "_poly" and len(node.value.args) == 1 \
                and isinstance(node.value.args[0], ast.Dict):
            poly = {}
            ok = True
            for k_node, v_node in zip(node.value.args[0].keys, node.value.args[0].values):
                if not (isinstance(k_node, ast.Constant) and isinstance(k_node.value, str)
                        and re.fullmatch(r"[A-Za-z]*", k_node.value)):
                    ok = False
                    break
                cv = const_value(v_node)
                if cv is None:
                    ok = False
                    break
                poly[k_node.value] = cv
            if ok and poly:
                out.append({"test_function": func_name, "line": node.lineno,
                            "poly": {k: str(v) for k, v in sorted(poly.items())}})
        for child in ast.iter_child_nodes(node):
            walk(child, func_name)

    walk(tree, None)
    return out


# ---------------- 规范签名（相似性，仅精确重命名等价） ----------------

def canonical_signature(problem):
    vars_ = discover_vars(problem)
    if len(vars_) <= 5:
        perms = itertools.permutations(vars_)
    else:
        perms = [tuple(vars_), tuple(reversed(vars_))]
    best = None
    for perm in perms:
        mp = {v: "v%d" % i for i, v in enumerate(perm)}
        sig = (problem["domain"], transform_expr(problem["goal"], mp),
               tuple(sorted(transform_expr(g, mp) for g in problem["given"])))
        js = json.dumps(sig, sort_keys=True)
        if best is None or js < best:
            best = js
    return best


# ---------------- 自检（负例与不变性） ----------------

def self_test():
    results = []

    def expect_reject(name, fn):
        try:
            fn()
        except Exception as e:
            results.append({"name": name, "outcome": "rejected_as_expected", "detail": str(e)[:200]})
            return
        results.append({"name": name, "outcome": "FAIL_not_rejected", "detail": ""})

    def expect_ok(name, fn, check=None):
        try:
            val = fn()
            ok = True if check is None else bool(check(val))
            results.append({"name": name, "outcome": "ok" if ok else "FAIL_check", "detail": str(val)[:200]})
        except Exception as e:
            results.append({"name": name, "outcome": "FAIL_exception", "detail": str(e)[:200]})

    with tempfile.TemporaryDirectory(prefix="o-diagnose-selftest-") as td:
        p = Path(td) / "f.json"
        p.write_text("{}\n", encoding="utf-8")
        expect_reject("sha_mismatch_rejected", lambda: require_hash(p, "0" * 64, "selftest"))
        expect_reject("output_exists_rejected", lambda: validate_out_path(p))
        expect_reject("missing_input_root_rejected",
                      lambda: validate_input_root(Path(td) / "nope"))
        expect_reject("unknown_group_rejected", lambda: expected_param_check("nope", {}))
        expect_reject("bad_group_param_rejected",
                      lambda: expected_param_check("on", {"mode": "on", "component": "vanish",
                                                          "component_param": {"vanish": True},
                                                          "vanish_param": {}}))
        expect_reject("scale_factor_one_rejected",
                      lambda: scale_problem_cert({"goal": "x>=0", "given": [], "domain": "real"},
                                                 {"goal": "x>=0", "given": "", "domain": "real",
                                                  "proof": {"kind": "counterexample", "env": {}}},
                                                 Fraction(1)))
    # 改名不变性与签名灵敏性（合成题面，非任何真实题）
    prob = {"goal": "a*b>=a+b-1", "given": ["a>=0"], "domain": "real"}
    vars_ = discover_vars(prob)
    mp = rename_mapping(vars_)
    expect_ok("rename_is_bijective_no_capture",
              lambda: (mp, rename_problem(prob, mp)),
              lambda v: len(set(v[0].values())) == len(vars_)
              and not (set(v[0].values()) & set(vars_)) and v[1]["goal"] != prob["goal"])
    expect_ok("canonical_signature_rename_invariant",
              lambda: canonical_signature(rename_problem(prob, {vars_[0]: vars_[1], vars_[1]: vars_[0]})) == canonical_signature(prob))
    expect_ok("canonical_signature_coeff_sensitive",
              lambda: canonical_signature({"goal": "a*b>=a+b-2", "given": prob["given"],
                                           "domain": "real"}) != canonical_signature(prob))
    cert = {"goal": prob["goal"], "given": "a>=0", "domain": "real",
            "proof": {"kind": "proved", "tree": {"rule": "atom", "evidence": {
                "method": "combination", "terms": [{"ref": 0, "coeff": "1"}],
                "squares": [{"poly": {"a": "1", "b": "-1"}, "coeff": "3/2"}], "offset": "0"}}}}
    expect_ok("scale_doubles_combination_coeffs",
              lambda: scale_problem_cert(prob, cert, Fraction(2)),
              lambda v: v[2] == "scaled" and find_combination(v[1])["squares"][0]["coeff"] == "3"
              and find_combination(v[1])["terms"][0]["coeff"] == "2")
    expect_ok("perturbation_deletes_square",
              lambda: perturb_cert(cert),
              lambda v: v[0] is not None and len(find_combination(v[0])["squares"]) == 0)
    expect_ok("rename_cert_touches_poly_keys",
              lambda: rename_cert(cert, prob, {vars_[0]: vars_[1], vars_[1]: vars_[0]}),
              lambda c: set(find_combination(c)["squares"][0]["poly"]) == {vars_[0], vars_[1]})
    expect_ok("expanded_poly_sig_positive_scale_invariant",
              lambda: _poly_sig({("aa"): Fraction(2), ("ab"): Fraction(-2)}.items(), ("a", "b"))
              == _poly_sig({("aa"): Fraction(6), ("ab"): Fraction(-6)}.items(), ("a", "b")))
    expect_ok("expanded_poly_sig_coeff_sensitive",
              lambda: _poly_sig({("aa"): Fraction(2), ("ab"): Fraction(-1)}.items(), ("a", "b"))
              != _poly_sig({("aa"): Fraction(2), ("ab"): Fraction(-2)}.items(), ("a", "b")))
    with tempfile.TemporaryDirectory(prefix="o-diagnose-fixture-") as td:
        fx = Path(td) / "test_fixture.py"
        fx.write_text("def test_x():\n    target = _poly({'aa': 1, 'ab': -1})\n", encoding="utf-8")
        expect_ok("fixture_extraction_synthetic",
                  lambda: fixture_target_polys(fx),
                  lambda v: len(v) == 1 and v[0]["poly"] == {"aa": "1", "ab": "-1"})
    passed = all(r["outcome"] in ("ok", "rejected_as_expected") for r in results)
    print(json.dumps({"self_test": "PASS" if passed else "FAIL", "results": results},
                     ensure_ascii=False, indent=2))
    return 0 if passed else 2


# ---------------- 主诊断 ----------------

def solved(status):
    return status in ("PROVED", "DISPROVED")


def run_verify(harness, problem, cert, claimed, worktree):
    outcome, _result, _seg = harness._run_verify_worker(problem, cert, claimed, worktree)
    return outcome


def intervene(subjects, verifier_for_group, reference_mod=None):
    """对去重后的代表证书逐个串行做第二次重放、改名x2、正比例x2、删改扰动。
    verifier_for_group(group)->(harness, worktree)。"""
    out = []
    for subj in subjects:
        harness, worktree = verifier_for_group(subj["group"])
        problem, cert, claimed = subj["problem"], subj["cert"], subj["claimed"]
        entry = {"case_id": subj["case_id"], "group": subj["group"],
                 "groups_sharing_cert": subj["groups"], "cert_sha256": subj["cert_sha256"],
                 "claimed": claimed.upper(),
                 "evidence_kind": "frozen_cert_replay_not_search",
                 "subject_dedup_note": "按题/证书散列/目标树去重的一份代表证书重放，不代表每个入口分别重新搜索"}
        entry["repeat_replay"] = run_verify(harness, problem, cert, claimed, worktree)
        vars_ = discover_vars(problem)
        mapping = rename_mapping(vars_, cert_bound_names(cert))
        if not vars_:
            entry["rename"] = {"outcome": "invalid_noop_no_variables", "runs": []}
        else:
            try:
                rp = rename_problem(problem, mapping)
                rc = rename_cert(cert, problem, mapping)
            except Exception as exc:
                entry["rename"] = {"outcome": "transform_failed_not_counted",
                                    "runs": [], "mapping": mapping,
                                    "reason": ("%s: %s" % (type(exc).__name__, exc))[:300]}
            else:
                renamed_problem = {"case_id": problem.get("case_id", subj["case_id"]),
                                   "goal": rp["goal"], "given": rp["given"], "domain": rp["domain"]}
                runs = [run_verify(harness, renamed_problem, rc, claimed, worktree) for _ in range(2)]
                changed = renamed_problem["goal"] != problem["goal"] or renamed_problem["given"] != problem["given"]
                entry["rename"] = {"outcome": "verified_x2" if runs == ["verified", "verified"] else "not_all_verified",
                                    "runs": runs, "mapping": mapping, "transform_changed_problem": bool(changed)}
        try:
            sp, sc, why = scale_problem_cert(problem, cert, Fraction(2))
        except Exception as exc:
            sp, sc, why = None, None, "scale_transform_failed:%s" % exc
        if sp is None:
            entry["positive_scaling"] = {"outcome": "not_counted", "reason": why, "runs": []}
        else:
            sprob = {"case_id": problem.get("case_id", subj["case_id"]),
                     "goal": sp["goal"], "given": sp["given"], "domain": sp["domain"]}
            runs = [run_verify(harness, sprob, sc, claimed, worktree) for _ in range(2)]
            entry["positive_scaling"] = {"outcome": "verified_x2" if runs == ["verified", "verified"] else "not_all_verified",
                                          "runs": runs, "reason": why}
        pc, pinfo = perturb_cert(cert)
        if pc is None:
            entry["perturbation"] = {"outcome": "not_applicable", "reason": pinfo, "runs": []}
        else:
            outcome = run_verify(harness, problem, pc, claimed, worktree)
            entry["perturbation"] = {"outcome": "rejected_as_expected" if outcome == "rejected" else outcome,
                                      "runs": [outcome], "detail": pinfo}
        entry["zero_point"] = zero_point_evidence(problem, cert)
        out.append(entry)
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--input-root", default=None)
    ap.add_argument("--out", default=None)
    ap.add_argument("--sealed-input", default="/Users/pluto/math-direstimates/benchmarks/dir_sealed_o.json")
    ap.add_argument("--key", default="/Users/pluto/math-direstimates/results/directions/sealed_o_key.json")
    ap.add_argument("--sealed-manifest", default="/Users/pluto/math-direstimates/results/directions/sealed_o_manifest.json")
    ap.add_argument("--discovery-root", default="/Users/pluto/math-discovery")
    ap.add_argument("--relations-root", default="/Users/pluto/math-dirrelations")
    ap.add_argument("--dirnull-root", default="/Users/pluto/math-dirnull")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)
    if args.self_test:
        return self_test()
    if not args.input_root or not args.out:
        ap.error("--input-root 与 --out 必填（或 --self-test）")
    try:
        root = validate_input_root(args.input_root)
        out_path = validate_out_path(args.out)
        bench_path = root / "benchmarks/direction_benchmark.py"
        refprog_path = root / "benchmarks/direction_reference.py"
        # --- 已核准文件散列（内容解析前） ---
        require_hash(bench_path, BENCH_SHA, "direction_benchmark")
        require_hash(refprog_path, REFPROG_SHA, "direction_reference")
        require_hash(root / "benchmarks/four_transfer.py", FOUR_SHA, "four_transfer")
        require_hash(root / "benchmarks/dir_development.json", DEV_SHA, "dir_development")
        require_hash(root / "results/directions/trials/o/manifest.json", TRIALS_MANIFEST_SHA, "trials_manifest")
        require_hash(args.sealed_input, SEALED_INPUT_SHA, "sealed_input")
        require_hash(args.key, KEY_SHA, "sealed_key_filebytes")
        require_hash(args.sealed_manifest, SEALED_MANIFEST_SHA, "sealed_manifest")
        for g, exp in GROUP_SUMMARY_SHA.items():
            require_hash(root / "results/directions/trials/o" / g / "summary.json", exp, "summary:" + g)
        require_hash(root / "results/directions/reference/o/summary.json", REFERENCE_SUMMARY_SHA, "reference_summary")
        disc_root = Path(args.discovery_root)
        for fname, exp in OLD_SEALED_SHA.items():
            require_hash(disc_root / "benchmarks" / fname, exp, "old:" + fname)
        require_hash(Path(args.relations_root) / "benchmarks/dir_sealed_m.json", OLD_M_SHA, "old:dir_sealed_m.json")
        require_hash(Path(args.dirnull_root) / "tests/test_qvanish.py", TEST_QVANISH_SHA, "dirnull_test_qvanish")

        bench = load_module("_o_diagnose_benchmark", bench_path)
        refmod = load_module("_o_diagnose_reference", refprog_path)

        def jload(p):
            return json.loads(Path(p).read_text(encoding="utf-8"))

        trials_manifest = jload(root / "results/directions/trials/o/manifest.json")
        sealed_manifest = jload(args.sealed_manifest)
        summaries = {g: jload(root / "results/directions/trials/o" / g / "summary.json") for g in GROUPS}
        ref_summary = jload(root / "results/directions/reference/o/summary.json")
        entries, file_sha = bench.load_cases(args.sealed_input)
        if file_sha != SEALED_INPUT_SHA:
            raise ValueError("sealed_input_sha_drift")
        if bench.problems_sha256(entries) != PROBLEMS_SHA:
            raise ValueError("problems_sha_drift")
        sealed_problems = {}
        for e in entries:
            if e["problem"] is None:
                raise ValueError("invalid_case_in_sealed:%s" % e["case_id"])
            sealed_problems[e["case_id"]] = e["problem"]
            # join 口径：given 列表换行拼接即原题 given 文本；域须合法字符串
            _ = "\n".join(e["problem"]["given"])

        # --- 源快照/参数/计数/题面绑定（开键前） ---
        pre = {"groups": {}, "manifest_groups": {}, "errors_rejections_timeouts": {}}
        group_records = {}
        group_target = {}
        for g in GROUPS:
            s = summaries[g]
            expected_param_check(g, s["preregistration"])
            if s.get("schema") != "direction-benchmark/10":
                raise ValueError("schema_bad:%s" % g)
            if s["code"] != {"benchmark_sha256": BENCH_SHA, "four_transfer_sha256": FOUR_SHA}:
                raise ValueError("code_hashes_bad:%s" % g)
            if s["input"] != {"path": str(Path(args.sealed_input).resolve()),
                                "file_sha256": SEALED_INPUT_SHA,
                                "problems_sha256": PROBLEMS_SHA, "n_entries": 36, "n_valid": 36}:
                raise ValueError("input_block_bad:%s" % g)
            mode_key = list(s["runs"])[0] if len(s["runs"]) == 1 else None
            if mode_key is None:
                raise ValueError("runs_mode_key_bad:%s" % g)
            records = s["runs"][mode_key]
            if len(records) != 36 or len({r["case_id"] for r in records}) != 36 \
                    or {r["case_id"] for r in records} != set(sealed_problems):
                raise ValueError("case_set_bad:%s" % g)
            if Counter(r["status"] for r in records) != Counter(s["counts"][mode_key]):
                raise ValueError("counts_bad:%s" % g)
            for r in records:
                sp = sealed_problems[r["case_id"]]
                if r["problem"] != {"goal": sp["goal"], "given": list(sp["given"]), "domain": sp["domain"]}:
                    raise ValueError("problem_binding_bad:%s:%s" % (g, r["case_id"]))
                if r["run"]["exit_code"] != 0 or r["run"]["timed_out"] or r["run"]["stderr_tail"]:
                    raise ValueError("run_process_bad:%s:%s" % (g, r["case_id"]))
                if not bench._imports_ok(r.get("imports"), s["target"]["path"]):
                    raise ValueError("imports_outside:%s:%s" % (g, r["case_id"]))
                if r.get("time_budget_s") != 5.0:
                    raise ValueError("run_budget_bad:%s:%s" % (g, r["case_id"]))
            if s["problems"]:
                raise ValueError("group_problems_nonempty:%s:%r" % (g, s["problems"][:2]))
            target = s["target"]
            snap = bench.descent_snapshot(target["path"])
            if snap != target["descent_snapshot"]:
                raise ValueError("source_snapshot_bad:%s" % g)
            if target["head"] != git_head(target["path"]):
                raise ValueError("target_head_bad:%s" % g)
            group_records[g] = records
            group_target[g] = target["path"]
            pre["groups"][g] = {
                "mode": s["preregistration"]["mode"], "component": s["preregistration"]["component"],
                "component_param": s["preregistration"]["component_param"],
                "target_path": target["path"], "target_head": target["head"],
                "descent_combined_sha256": target["descent_snapshot"]["combined_sha256"],
                "descent_py_count": len(target["descent_snapshot"]["descent_py"]),
                "counts": s["counts"][mode_key], "total_elapsed_s": s["total_elapsed_s"],
                "all_exit0_no_stderr_no_process_timeout": True,
                "problems_list_empty": True}
        # trials manifest 与各组登记一致、授权目标散列一致
        if trials_manifest.get("schema") != "direction-o-manifest/1":
            raise ValueError("trials_manifest_schema_bad")
        if trials_manifest["protocol"]["sealed_input_sha256"] != SEALED_INPUT_SHA \
                or trials_manifest["protocol"]["time_budget_s"] != 5 \
                or trials_manifest["protocol"]["qrep"] is not False:
            raise ValueError("trials_manifest_protocol_bad")
        if trials_manifest["measurement_harness"]["sha256"] != BENCH_SHA:
            raise ValueError("trials_manifest_harness_bad")
        for mg in trials_manifest["groups"]:
            g = mg["group"]
            if g not in GROUPS:
                raise ValueError("manifest_unknown_group:%s" % g)
            seg = pre["groups"][g]
            for field in ("mode", "worktree", "worktree_head", "input_file_sha256", "problems_sha256",
                          "time_budget_s"):
                pass
            if mg["mode"] != seg["mode"] or mg["worktree"] != seg["target_path"] \
                    or mg["worktree_head"] != seg["target_head"] \
                    or mg["input_file_sha256"] != SEALED_INPUT_SHA \
                    or mg["problems_sha256"] != PROBLEMS_SHA or float(mg["time_budget_s"]) != 5.0 \
                    or not mg["no_code_drift"] or mg["n_entries"] != 36 or mg["n_valid"] != 36 \
                    or mg["code_start"]["benchmark_sha256"] != BENCH_SHA \
                    or mg["target_descent_combined_sha256_start"] != seg["descent_combined_sha256"] \
                    or mg["counts"] != {seg["mode"]: seg["counts"]}:
                raise ValueError("manifest_group_mismatch:%s" % g)
            pre["manifest_groups"][g] = "match"
        if {mg["group"] for mg in trials_manifest["groups"]} != set(GROUPS):
            raise ValueError("manifest_group_set_bad")
        for path, exp in trials_manifest["authorized_target_hashes"].items():
            require_hash(path, exp, "authorized_target:" + Path(path).name)
        # reference 源绑定与记录（开键前；超时单列保留）
        if ref_summary.get("schema") != "direction-reference/1":
            raise ValueError("reference_schema_bad")
        if ref_summary["code"] != {"direction_reference_sha256": REFPROG_SHA, "four_transfer_sha256": FOUR_SHA}:
            raise ValueError("reference_code_bad")
        if ref_summary["input"]["file_sha256"] != SEALED_INPUT_SHA or ref_summary["input"]["n_valid"] != 36:
            raise ValueError("reference_input_bad")
        rt = ref_summary["target"]
        if bench.descent_snapshot(rt["path"]) != rt["descent_snapshot"] or rt["head"] != git_head(rt["path"]):
            raise ValueError("reference_snapshot_bad")
        ref_records = ref_summary["records"]
        if len(ref_records) != 36 or {r["case_id"] for r in ref_records} != set(sealed_problems):
            raise ValueError("reference_case_set_bad")
        if Counter(r["status"] for r in ref_records) != Counter(ref_summary["counts"]):
            raise ValueError("reference_counts_bad")
        for r in ref_records:
            sp = sealed_problems[r["case_id"]]
            if r["problem"] != {"goal": sp["goal"], "given": list(sp["given"]), "domain": sp["domain"]}:
                raise ValueError("reference_problem_binding_bad:%s" % r["case_id"])
            if r["run"]["exit_code"] != 0 or r["run"]["timed_out"] or r["run"]["stderr_tail"]:
                raise ValueError("reference_run_bad:%s" % r["case_id"])
            if not refmod._imports_ok(r.get("imports"), rt["path"]):
                raise ValueError("reference_imports_outside:%s" % r["case_id"])
        ref_bad = [p for p in ref_summary["problems"] if p.get("status") in refmod.BAD_STATUSES]
        ref_timeouts = [r for r in ref_records if r["status"] == "TIMEOUT"]
        pre["reference"] = {
            "counts": ref_summary["counts"], "target_path": rt["path"], "target_head": rt["head"],
            "descent_combined_sha256": rt["descent_snapshot"]["combined_sha256"],
            "descent_py_count": len(rt["descent_snapshot"]["descent_py"]),
            "problems": ref_summary["problems"],
            "timeout_records": [{"case_id": r["case_id"], "substatus": r.get("substatus"),
                                 "wall_s": r.get("wall_s"), "stats_time_s": r.get("stats_time_s"),
                                 "exit_code": r["run"]["exit_code"], "timed_out": r["run"]["timed_out"],
                                 "has_certificate": bool(r.get("certificate"))}
                                for r in ref_timeouts],
            "total_elapsed_s": ref_summary["total_elapsed_s"]}
        if len(ref_bad) != len(ref_timeouts) or any(p["status"] != "TIMEOUT" for p in ref_bad):
            raise ValueError("reference_problems_not_only_timeout:%r" % ref_bad)
        # 域/层计数只能以 sealed manifest（非键）先核域；层在开键后核
        domain_counts = Counter(p["domain"] for p in sealed_problems.values())
        if dict(domain_counts) != sealed_manifest["counts"]["domains"]:
            raise ValueError("domain_counts_vs_sealed_manifest_bad")
        pre["sealed_manifest_counts"] = sealed_manifest["counts"]
        pre["domain_counts"] = dict(domain_counts)

        # --- 至此才读取评分键内容（散列已在解析前核验） ---
        key = jload(args.key)
        if not isinstance(key, list) or len(key) != 36:
            raise ValueError("key_len_bad")
        truth, layer = {}, {}
        for e in key:
            if set(e) != {"case_id", "truth", "layer", "source", "proof_or_counterexample", "premise_evidence"}:
                raise ValueError("key_fields_bad:%s" % e.get("case_id"))
            if not isinstance(e["truth"], bool) or e["layer"] not in (1, 2, 3):
                raise ValueError("key_truth_layer_bad:%s" % e["case_id"])
            truth[e["case_id"]] = e["truth"]
            layer[e["case_id"]] = e["layer"]
        if set(truth) != set(sealed_problems) or Counter(truth.values()) != Counter({True: 27, False: 9}) \
                or Counter(layer.values()) != Counter({1: 12, 2: 12, 3: 12}) \
                or sealed_manifest["input_sha256"] != SEALED_INPUT_SHA \
                or sealed_manifest["answer_key_sha256"] != KEY_SHA \
                or sealed_manifest["counts"]["total"] != 36:
            raise ValueError("key_counts_bad")
        clusters = {}
        for cl in sealed_manifest.get("structure_clusters") or []:
            for cid in cl["case_ids"]:
                clusters.setdefault(cid, []).append(cl["label"])

        # --- 评分（只用 truth/layer；proof 文本不参与任何判定） ---
        status_map = {g: {r["case_id"]: r["status"] for r in group_records[g]} for g in GROUPS}
        ref_status = {r["case_id"]: r["status"] for r in ref_records}

        def expected_status(cid):
            return "PROVED" if truth[cid] else "DISPROVED"

        scoring = {}
        for g in GROUPS:
            sm = status_map[g]
            correct = [c for c in sm if sm[c] == expected_status(c)]
            wrong_direction = [c for c in sm if solved(sm[c]) and sm[c] != expected_status(c)]
            scoring[g] = {
                "counts": dict(Counter(sm.values())),
                "correct": len(correct),
                "correct_by_layer": {str(L): sum(1 for c in correct if layer[c] == L) for L in (1, 2, 3)},
                "correct_by_domain": dict(Counter(sealed_problems[c]["domain"] for c in correct)),
                "false_claims": wrong_direction,
                "missed_true_unknown": sorted(c for c in sm if truth[c] and sm[c] == "UNKNOWN"),
                "missed_false_unknown": sorted(c for c in sm if not truth[c] and sm[c] == "UNKNOWN"),
                "solved_correct_ids": sorted(correct)}
            if wrong_direction:
                raise ValueError("false_claim_against_key:%s:%r" % (g, wrong_direction))
        ref_correct = [c for c in ref_status if ref_status[c] == expected_status(c)]
        ref_wrong = [c for c in ref_status if solved(ref_status[c]) and ref_status[c] != expected_status(c)]
        if ref_wrong:
            raise ValueError("reference_false_claim:%r" % ref_wrong)
        ref_scoring = {"counts": dict(Counter(ref_status.values())), "correct": len(ref_correct),
                       "correct_by_layer": {str(L): sum(1 for c in ref_correct if layer[c] == L) for L in (1, 2, 3)},
                       "correct_by_domain": dict(Counter(sealed_problems[c]["domain"] for c in ref_correct)),
                       "false_claims": ref_wrong, "solved_correct_ids": sorted(ref_correct),
                       "timeout_ids": sorted(c for c in ref_status if ref_status[c] == "TIMEOUT")}

        # --- 证书散列、绑定与逐份新进程重放（串行） ---
        def load_cert(group_dir, rel):
            p = Path(group_dir) / rel
            return p, jload(p)

        replay = {}
        cert_subjects = {}  # (case, sha, target) -> subject（七组）
        for g in GROUPS:
            gdir = root / "results/directions/trials/o" / g
            tally = Counter()
            for r in group_records[g]:
                if not solved(r["status"]):
                    tally["not_claimed"] += 1
                    continue
                rel = r["certificate"]["path"]
                p, cert = load_cert(gdir, rel)
                if sha256_file(p) != r["certificate"]["sha256"]:
                    raise ValueError("cert_sha_mismatch:%s:%s" % (g, r["case_id"]))
                problem = {"case_id": r["case_id"], **sealed_problems[r["case_id"]]}
                claimed = "proved" if r["status"] == "PROVED" else "disproved"
                err = bench.binding_error(problem, cert, claimed)
                if err is not None:
                    raise ValueError("cert_binding_bad:%s:%s:%s" % (g, r["case_id"], err))
                outcome = run_verify(bench, problem, cert, claimed, group_target[g])
                tally[outcome] += 1
                if outcome != "verified":
                    raise ValueError("cert_replay_failed:%s:%s:%s" % (g, r["case_id"], outcome))
                key3 = (r["case_id"], r["certificate"]["sha256"], group_target[g])
                subj = cert_subjects.setdefault(key3, {
                    "case_id": r["case_id"], "cert_sha256": r["certificate"]["sha256"],
                    "group": g, "groups": [], "claimed": claimed,
                    "problem": problem, "cert": cert})
                if g not in subj["groups"]:
                    subj["groups"].append(g)
            replay[g] = dict(tally)
        # reference 证书：proofcheck 重放（kind 形另加 qcheck，由 harness 决定）
        ref_replay = Counter()
        ref_shapes = Counter()
        ref_cert_by_case = {}
        for r in ref_records:
            if not solved(r["status"]):
                ref_replay["not_claimed"] += 1
                continue
            rel = r["certificate"]["path"]
            p, cert = load_cert(root / "results/directions/reference/o", rel)
            if sha256_file(p) != r["certificate"]["sha256"]:
                raise ValueError("reference_cert_sha_mismatch:%s" % r["case_id"])
            problem = {"case_id": r["case_id"], **sealed_problems[r["case_id"]]}
            claimed = "proved" if r["status"] == "PROVED" else "disproved"
            err = refmod.binding_error(problem, cert, claimed)
            if err is not None:
                raise ValueError("reference_cert_binding_bad:%s:%s" % (r["case_id"], err))
            shape, _truth = refmod.cert_shape(cert)
            ref_shapes[shape] += 1
            outcome = run_verify(refmod, problem, cert, claimed, rt["path"])
            ref_replay[outcome] += 1
            if outcome != "verified":
                raise ValueError("reference_replay_failed:%s:%s" % (r["case_id"], outcome))
            ref_cert_by_case[r["case_id"]] = {"cert": cert, "sha": r["certificate"]["sha256"],
                                             "claimed": claimed, "shape": shape}
        replay["reference"] = dict(ref_replay)

        # --- 与主干默认组差集的干预（七组） ---
        default_sm = status_map["default"]
        diff_subjects = []
        for (cid, csha, target), subj in sorted(cert_subjects.items()):
            gs = [g for g in subj["groups"] if solved(status_map[g][cid]) and not solved(default_sm[cid])]
            lost = [g for g in GROUPS if solved(default_sm[cid]) and not solved(status_map[g][cid])]
            if gs:
                diff_subjects.append(subj)
        def verifier7(group):
            return bench, group_target[group]
        # 代表组取该证书出现组中第一个（目标树相同者同验证器）
        for subj in diff_subjects:
            subj["group"] = subj["groups"][0]
        interventions = intervene(diff_subjects, verifier7)

        losses = {g: sorted(c for c in status_map[g]
                             if solved(default_sm[c]) and not solved(status_map[g][c])) for g in GROUPS}
        net_new = {g: sorted(c for c in status_map[g]
                              if solved(status_map[g][c]) and not solved(default_sm[c])) for g in GROUPS}

        # --- vanish 归因分层 ---
        vanish_by = {}
        for g in ("off", "ablation", "local", "basis", "on"):
            vanish_by[g] = {r["case_id"]: (r.get("vanish") or {}) for r in group_records[g]}

        def actual_reduction(v):
            return bool(v.get("basis_reduction") and isinstance(v.get("reduced_dim"), int)
                        and isinstance(v.get("base_dim"), int)
                        and v["reduced_dim"] < v["base_dim"]
                        and v.get("gram_params_reduced", 0) < v.get("gram_params_full", 0)
                        and v.get("evidence_nonzero") and bool(v.get("squares")))

        dirnull_proved_union = sorted({c for g in ("ablation", "local", "basis", "on")
                                       for c in status_map[g] if status_map[g][c] == "PROVED"})
        older_solved = lambda c: solved(default_sm[c]) or solved(status_map["off"][c]) \
            or solved(status_map["previous"][c]) or solved(ref_status[c])
        attribution = []
        for cid in dirnull_proved_union:
            row = {"case_id": cid,
                   "solved_by": {g: status_map[g][cid] for g in GROUPS},
                   "reference_status": ref_status[cid],
                   "vanish": {g: {k: vanish_by[g][cid].get(k) for k in
                                  ("reason", "attempts", "truncation_reason", "base_dim", "reduced_dim",
                                   "gram_params_full", "gram_params_reduced", "eval_rank", "nullity",
                                   "sample_evals", "feasible_points", "zero_points", "negative_points",
                                   "sample_truncated", "pool_truncated", "eliminated",
                                   "basis_reduction", "prune_enabled", "basis_enabled",
                                   "evidence_nonzero", "squares")}
                              for g in ("ablation", "local", "basis", "on")},
                   "actual_reduction": {g: actual_reduction(vanish_by[g][cid])
                                        for g in ("ablation", "local", "basis", "on")},
                   "structure_clusters_sealed_manifest": clusters.get(cid, [])}
            in_static = status_map["ablation"][cid] == "PROVED"
            in_local = status_map["local"][cid] == "PROVED"
            in_basis = status_map["basis"][cid] == "PROVED"
            in_on = status_map["on"][cid] == "PROVED"
            if in_on and in_basis and not in_static and not in_local:
                row["within_tool_class"] = "basis_unique_vs_static_and_prune"
            elif in_local and not in_static:
                row["within_tool_class"] = "prune_unique_vs_static"
            elif in_on and not in_basis and not in_local:
                row["within_tool_class"] = "synergy_unique"
            elif in_static:
                row["within_tool_class"] = "static_ablation_already"
            else:
                row["within_tool_class"] = "other"
            row["overall_new_vs_all_prior_entries"] = bool(
                (in_basis or in_on) and not in_static and not in_local and not older_solved(cid)
                and actual_reduction(vanish_by["basis"][cid] if in_basis else vanish_by["on"][cid]))
            attribution.append(row)
        bounded = sorted(r["case_id"] for r in attribution if r["overall_new_vs_all_prior_entries"])
        vanish_reason_counts = {g: dict(Counter((v.get("reason") if isinstance(v, dict) else "no_field")
                                                 for v in vanish_by[g].values())) for g in vanish_by}
        # vanish 失败分布中维度确实缩小但未解的计数（不要求已找到证据）
        def dimension_reduced(v):
            return bool(v.get("basis_reduction") and isinstance(v.get("reduced_dim"), int)
                        and isinstance(v.get("base_dim"), int)
                        and v["reduced_dim"] < v["base_dim"])
        reduction_unsolved = {}
        for g in ("basis", "on"):
            reduction_unsolved[g] = sorted(c for c in status_map[g]
                                           if not solved(status_map[g][c])
                                           and dimension_reduced(vanish_by[g][c]))

        # --- reference 与七组交叉（只比较可证已解集合；TIMEOUT 单列） ---
        union7_solved = {c: any(solved(status_map[g][c]) for g in GROUPS) for c in sealed_problems}
        union7_proved = {c: any(status_map[g][c] == "PROVED" for g in GROUPS) for c in sealed_problems}
        union7_disproved = {c: any(status_map[g][c] == "DISPROVED" for g in GROUPS) for c in sealed_problems}
        ref_only = sorted(c for c in ref_status if solved(ref_status[c]) and not union7_solved[c])
        seven_only_vs_ref = sorted(c for c in sealed_problems if union7_solved[c] and not solved(ref_status[c]))
        cross = {}
        for g in GROUPS:
            cross[g] = {
                "ref_solved_this_group_not": sorted(c for c in ref_status if solved(ref_status[c]) and not solved(status_map[g][c])),
                "this_group_solved_ref_not": sorted(c for c in status_map[g] if solved(status_map[g][c]) and not solved(ref_status[c]))}
        # reference 差集干预（仅 ref-only 证书，串行）
        ref_subjects = []
        for cid in ref_only:
            info = ref_cert_by_case[cid]
            problem = {"case_id": cid, **sealed_problems[cid]}
            ref_subjects.append({"case_id": cid, "cert_sha256": info["sha"], "group": "reference",
                                 "groups": ["reference"], "claimed": info["claimed"],
                                 "problem": problem, "cert": info["cert"]})
        def verifier_ref(group):
            return refmod, rt["path"]
        ref_interventions = intervene(ref_subjects, verifier_ref)

        # --- 相似性：精确重命名规范签名（开发集 + 旧组 a-k,m） ---
        sig_o = {cid: canonical_signature(p) for cid, p in sealed_problems.items()}
        within_o = {}
        by_sig = {}
        for cid, s in sig_o.items():
            by_sig.setdefault(s, []).append(cid)
        within_o = {s: sorted(ids) for s, ids in by_sig.items() if len(ids) > 1}
        sim_sources = {"development_in_tree": (root / "benchmarks/dir_development.json", DEV_SHA)}
        for fname in OLD_SEALED_SHA:
            sim_sources[fname] = (disc_root / "benchmarks" / fname, OLD_SEALED_SHA[fname])
        sim_sources["dir_sealed_m.json"] = (Path(args.relations_root) / "benchmarks/dir_sealed_m.json", OLD_M_SHA)
        similarity = {"within_o_exact_canonical_duplicates": sorted(within_o.values()),
                      "matches_by_source": {}}
        all_old_sigs = {}
        for label, (path, _exp) in sim_sources.items():
            olds = jload(path)
            sigmap = {}
            for e in olds:
                prob = {"goal": e["goal"], "given": list(e["given"]), "domain": e["domain"]}
                sigmap.setdefault(canonical_signature(prob), []).append(e["case_id"])
            hits = {cid: sigmap[s] for cid, s in sig_o.items() if s in sigmap}
            similarity["matches_by_source"][label] = hits
            for cid, old_ids in hits.items():
                all_old_sigs.setdefault(cid, {})[label] = old_ids
        similarity["o_cases_with_any_exact_old_match"] = sorted(all_old_sigs)

        # --- 展开差式同形（主干现有解析器；纠正仅文本签名口径） ---
        trunk_root = rt["path"]
        _added = str(Path(trunk_root).resolve()) not in sys.path
        if _added:
            sys.path.insert(0, str(Path(trunk_root).resolve()))
        try:
            import descent.qformula as _qf
        finally:
            if _added and str(Path(trunk_root).resolve()) in sys.path:
                sys.path.remove(str(Path(trunk_root).resolve()))
        exp_o = {}
        exp_o_goalpoly = {}
        for cid, p in sealed_problems.items():
            prob = {"goal": p["goal"], "given": list(p["given"]), "domain": p["domain"]}
            exp_o[cid] = expanded_atom_signature(prob, _qf)
            exp_o_goalpoly[cid] = goal_poly_signature(prob, _qf)
        by_exp = {}
        for cid, s in exp_o.items():
            if s is not None:
                by_exp.setdefault(s, []).append(cid)
        expanded = {
            "method": "trunk qformula compile_context/parse_formula/parse_given; Atom无模; "
                      "每原子展开差式正比例归一(除首项系数绝对值); 变量全置换(>5不可比较); 前提排序",
            "o_comparable_count": sum(1 for s in exp_o.values() if s is not None),
            "o_uncomparable_ids": sorted(c for c, s in exp_o.items() if s is None),
            "within_o_expanded_duplicates": sorted(sorted(v) for v in by_exp.values() if len(v) > 1),
            "matches_by_source": {},
            "comparable_counts_by_source": {},
            "uncomparable_counts_by_source": {},
        }
        exp_all_old = {}
        for label, (path, _exp) in sim_sources.items():
            olds = jload(path)
            sigmap, n_comp, n_uncomp = {}, 0, 0
            for e in olds:
                prob = {"goal": e["goal"], "given": list(e["given"]), "domain": e["domain"]}
                s = expanded_atom_signature(prob, _qf)
                if s is None:
                    n_uncomp += 1
                else:
                    n_comp += 1
                    sigmap.setdefault(s, []).append(e["case_id"])
            expanded["comparable_counts_by_source"][label] = n_comp
            expanded["uncomparable_counts_by_source"][label] = n_uncomp
            hits = {cid: sigmap[s] for cid, s in exp_o.items() if s is not None and s in sigmap}
            expanded["matches_by_source"][label] = hits
            for cid, old_ids in hits.items():
                exp_all_old.setdefault(cid, {})[label] = old_ids
        expanded["o_cases_with_any_expanded_old_match"] = sorted(exp_all_old)
        expanded["old_total_entries_a_k_m"] = \
            expanded["comparable_counts_by_source"].get("dir_sealed_m.json", 0)
        # 测试夹具裸目标多项式比对（与 O 目标差式逐系数归一后）
        fixture_matches = []
        goalpoly_by_sig = {}
        for cid, s in exp_o_goalpoly.items():
            if s is not None:
                goalpoly_by_sig.setdefault(s, []).append(cid)
        for fx in fixture_target_polys(Path(args.dirnull_root) / "tests/test_qvanish.py"):
            poly = {k: Fraction(v) for k, v in fx["poly"].items()}
            names = sorted(set("".join(poly)))
            if not names or len(names) > 5:
                continue
            sig = json.dumps(min(_poly_sig(poly.items(), order)
                                  for order in itertools.permutations(names)), default=str)
            if sig in goalpoly_by_sig:
                fixture_matches.append({"test_function": fx["test_function"], "line": fx["line"],
                                        "poly": fx["poly"],
                                        "matched_o_cases_goal_poly": sorted(goalpoly_by_sig[sig])})
        expanded["dirnull_test_target_poly_fixture_matches"] = fixture_matches

        # vanish 触顶与采样/缩维计数（供失败分布复核）
        vanish_extra_counts = {}
        for g in vanish_by:
            vs = list(vanish_by[g].values())
            vanish_extra_counts[g] = {
                "attempts_cap_cases": sum(1 for v in vs if v.get("truncation_reason") == "attempts_cap"),
                "sampled_cases": sum(1 for v in vs if (v.get("sample_evals") or 0) > 0),
                "sample_truncated_cases": sum(1 for v in vs if v.get("sample_truncated")),
                "pool_truncated_cases": sum(1 for v in vs if v.get("pool_truncated")),
                "with_zero_points_cases": sum(1 for v in vs if (v.get("zero_points") or 0) > 0),
                "dimension_reduced_cases": sum(1 for v in vs if dimension_reduced(v)),
                "eliminated_nonempty_cases": sum(1 for v in vs if v.get("eliminated")),
            }

        signature_case = bounded[0] if len(bounded) == 1 else None
        diagnosis = {
            "schema": "direction-o-diagnosis/1",
            "protocol": {
                "sealed_input_sha256": SEALED_INPUT_SHA, "key_sha256": KEY_SHA,
                "sealed_manifest_sha256": SEALED_MANIFEST_SHA,
                "benchmark_sha256": BENCH_SHA, "reference_sha256": REFPROG_SHA,
                "four_transfer_sha256": FOUR_SHA, "problems_sha256": PROBLEMS_SHA,
                "time_budget_s_each": 5.0, "qrep": False,
                "formal_measurement_rerun": False,
                "key_read_only_after_prechecks": True,
                "interventions_serial": True},
            "precheck": pre,
            "key_counts": {"truth": dict(Counter(truth.values())), "layer": dict(Counter(layer.values()))},
            "scoring_seven_groups": scoring,
            "scoring_reference": ref_scoring,
            "cert_replay_first_pass": replay,
            "reference_cert_shapes": dict(ref_shapes),
            "diff_vs_default_trunk_qsearch": {"net_new_solved": net_new, "losses": losses},
            "interventions_vs_default": interventions,
            "vanish_attribution": attribution,
            "vanish_reason_counts": vanish_reason_counts,
            "vanish_extra_counts": vanish_extra_counts,
            "dimension_reduced_unsolved_ids": reduction_unsolved,
            "bounded_overall_new_ids": bounded,
            "reference_cross": {"per_group": cross, "ref_only_vs_union7": ref_only,
                                "union7_only_vs_ref": seven_only_vs_ref,
                                "reference_timeout_ids": ref_scoring["timeout_ids"]},
            "reference_interventions_ref_only": ref_interventions,
            "similarity_exact_canonical_text_only": similarity,
            "similarity_expanded_atom": expanded,
            "structure_clusters_sealed_manifest": {cid: clusters[cid] for cid in sorted(clusters)},
            "signature_example_case_id": signature_case,
            "signature_example_problem": ({**sealed_problems[signature_case]} if signature_case else None),
            "notes": [
                "TIMEOUT 不计为已解，reference 的 overtime 记录单列保留。",
                "本脚本的重复/改名/正比例项目均为对冻结证书的核验器重放与证书改写，不是搜索，不得据此声称可重复搜索；搜索重复见 search_diagnosis.py。",
                "改名/正比例变换若为无操作或不可通用缩放，记 not_counted，不计验证通过。",
                "文本规范签名（similarity_exact_canonical_text_only）只检文本重命名等价；展开差式签名（similarity_expanded_atom）才按域/差式正比例/变量全置换/前提排序比对可比较原子题，不可比较者单列计数、不得断言无同形。",
                "本诊断不调用任何搜索入口，正式测量不重跑。"]}
        out_path.write_text(json.dumps(diagnosis, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
                            encoding="utf-8")
        print(json.dumps({"out": str(out_path), "bounded_overall_new_ids": bounded,
                          "ref_only_vs_union7": ref_only}, ensure_ascii=False))
        return 0
    except Exception as exc:
        print("DIAGNOSE_FAILED: %s: %s" % (type(exc).__name__, exc), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
