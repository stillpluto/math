"""已核验有条件分支表的真实递归可达性诊断（仅 main-10 口径，不签发证明）。

与 benchmarks.guarded_coverage 的差别是决定性的：旧口径对每个待构造
参数 M 只问“是否存在任意旧表示满足某条分支的守卫”，每一步都可重新
挑选一个从未被递归生成过的旧表示。本模块只从合法基例出发，沿源表
中实际保留的分支逐步生成：每一步的父见证必须是上一阶段真实可达
的见证（同一参数的全部可达见证都保留，不按参数只留一个），并逐项
重算旧等式、守卫、输出域、绝对值与新等式。

允许使用的分支只有两类，均从源归档提取并重新核验：

* 基分支：每条有条件证书内嵌的无条件 conditional_lift（r=0），按
  完整证书去重后独立调用 descent.qlift_check.verify；
* 有条件分支：源表的 guarded_branches，逐张调用 descent.qguard_check
  并核对记录的 checker、F、condition 与展示串。

种子只有自然数域下的全零解 (n=0, 全部见证=0)，须逐项核验等式与
给定前提；extra_seeds 恒为空数组，证书 example、有限枚举表示绝不
充当种子。对称只用经多项式恒等核验过的见证置换/符号变换：变换后
每条等式多项式与原式逐项相等，且变换结果仍在原域内才加入可达集。

旧单步（任意前驱表示）仅作对照：当方程恰为四见证平方和减参数时，
复用 benchmarks.guarded_coverage.unordered_solutions 枚举抽象表示，
统计“抽象上能走最后一步”与“递归上能走最后一步”的差集。由此可区
分：无可算术适用的分支、单步失败（无抽象前驱满足守卫）、仅递归失
败（抽象满足守卫的前驱存在，但无一真实可达）。同一 (K,r,G) 在
guarded-lifts/2 中至多保留一个 F，故同一守卫的其他 F 输出不在给
定表内、本诊断看不到；未达只相对给定源表与种子，不表示原命题无
解。有限界覆盖统计不签发 PROVED。

用法（仓库根目录）：
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_reach \
      --source <guarded_lifts.json> --bound 500 \
      --out results/four/reach_base_500.json
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_reach \
      --source <guarded_lifts.json> --verify <reach.json>
"""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import io
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

from descent.qformula import compile_context, poly_from_json
from descent.qlift_check import _norm_problem, _parse_problem
from descent.qlift_check import verify as _verify_base
from descent.qguard_check import _eval_ground, _given_formulas, verify as _verify_guarded
from benchmarks.guarded_lifts import (_condition_display, _f_display,
                                      selected_cases)

SCHEMA = "guarded-reach/1"
_SOURCE_SCHEMAS = ("guarded-lifts/1", "guarded-lifts/2")
_BRANCH_FIELDS = {"k", "r", "F", "F_display", "condition", "condition_display",
                  "example", "perturbation", "certificate", "checker"}
_ENTRY_REQUIRED = {"case_id", "problem", "status",
                   "external_premises_not_propagated", "param", "witnesses",
                   "guarded_branches", "branch_keys_covered"}
_SCOPE = ("有限诊断：仅从自然数零解出发，沿给定已核验源表（内嵌基倍率+"
          "有条件分支+经恒等核验的对称）真实递归生成的可达见证，限参数"
          "界内；未达仅表示该源表与种子下递归未达，不表示原命题无解，"
          "不涉及表外构造（同一守卫的其他 F、其他基例均不在内）")
_SAME_GUARD_LIMIT = ("guarded-lifts/2 每组 (K,r,规范化条件) 至多保留一个 F："
                    "同一守卫在原理上可能另有输出不同的 F，但它们不在给定"
                    "源表内，本诊断不搜索、不假定其存在或不存在；可达/未达"
                    "结论严格相对源表所保留的分支")


class ReachError(ValueError):
    """源归档/分支/存储结果不一致，或重算、父链重放失败。"""


def _req(cond, msg):
    if not cond:
        raise ReachError(msg)


def _canonical_sha256(data):
    canon = json.dumps(data, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":"))
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


def _is_int(value):
    return type(value) is int


def _int_list_ok(value, length=None):
    """列表/元组且元素逐项为真整数（bool/float 不算，防 1==True、1==1.0）。"""
    return isinstance(value, (list, tuple)) \
        and (length is None or len(value) == length) \
        and all(_is_int(v) for v in value)


def _strict_equal(a, b):
    """递归严格相等：容器与标量类型必须一致，拒绝跨类型相等。"""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if len(a) != len(b):
            return False
        b_items = list(b.items())
        for ka, va in a.items():
            matched = [vb for kb, vb in b_items
                       if type(kb) is type(ka) and kb == ka]
            if len(matched) != 1 or not _strict_equal(va, matched[0]):
                return False
        return True
    if isinstance(a, (list, tuple)):
        return len(a) == len(b) and all(
            _strict_equal(x, y) for x, y in zip(a, b))
    return a == b


# ---------------------------------------------------------------- 多项式求值
def _poly_terms(poly_json, var_positions):
    """把 JSON 多项式转成 (整数系数, 指数向量) 项表；变量序为参数+见证。"""
    try:
        poly = poly_from_json(poly_json)
    except Exception as exc:
        raise ReachError("多项式 JSON 非法: %s" % exc) from None
    terms = []
    for mono, coeff in poly.items():
        _req(coeff.denominator == 1, "多项式系数必须为整数")
        exps = [0] * len(var_positions)
        for ch in mono:
            _req(ch in var_positions, "多项式含未声明变量 %r" % ch)
            exps[var_positions[ch]] += 1
        terms.append((int(coeff), tuple(exps)))
    return tuple(sorted(terms))


def _eval_terms(terms, values):
    total = 0
    for coeff, exps in terms:
        term = coeff
        for v, e in zip(values, exps):
            if e == 1:
                term *= v
            elif e:
                term *= v ** e
        total += term
    return total


def _affine_of(terms):
    """仿射项表 -> (常数, 系数向量)；非仿射返回 None。"""
    const = 0
    coeffs = None
    for coeff, exps in terms:
        if sum(exps) == 0:
            const += coeff
        elif sum(exps) == 1:
            if coeffs is None:
                coeffs = [0] * len(exps)
            for i, e in enumerate(exps):
                if e:
                    coeffs[i] += coeff
        else:
            return None
    width = len(terms[0][1]) if terms else 0
    return const, tuple(coeffs or [0] * width)


class _Context:
    """单题解析结果与逐项重算工具（等式/给定前提/域/对称）。"""

    def __init__(self, spec):
        self.spec = _norm_problem(spec)
        parsed = _parse_problem(self.spec)
        self.parsed = parsed
        self.param_int = parsed["param_int"]
        self.wits_int = list(parsed["witnesses_int"])
        self.var_positions = {self.param_int: 0}
        for i, w in enumerate(self.wits_int):
            self.var_positions[w] = i + 1
        self.eq_terms = [_poly_terms_from_parsed(eq, self.var_positions)
                         for eq in parsed["eq_polys"]]
        self.lo = 0 if self.spec["domain"] == "natural" else 1
        try:
            self.given_formulas = _given_formulas(self.spec)
        except Exception:
            self.given_formulas = None  # 给定前提不可地面求值

    def values(self, n, wit):
        return (n,) + tuple(wit)

    def in_domain(self, n, wit):
        return n >= self.lo and all(v >= self.lo for v in wit)

    def eqs_ok(self, n, wit):
        values = self.values(n, wit)
        return all(_eval_terms(t, values) == 0 for t in self.eq_terms)

    def givens_ok(self, n, wit):
        """空前提为真；可地面求值时逐项核验；不可求值返回 None。"""
        if self.given_formulas is None:
            return None
        if not self.given_formulas:
            return True
        env = {self.param_int: n}
        env.update(zip(self.wits_int, wit))
        try:
            return all(_eval_ground(f, env) for f in self.given_formulas)
        except Exception:
            return None


def _poly_terms_from_parsed(poly, var_positions):
    terms = []
    for mono, coeff in poly.items():
        _req(coeff.denominator == 1, "等式系数必须为整数")
        exps = [0] * len(var_positions)
        for ch in mono:
            _req(ch in var_positions, "等式含未声明变量 %r" % ch)
            exps[var_positions[ch]] += 1
        terms.append((int(coeff), tuple(exps)))
    return tuple(sorted(terms))


# --------------------------------------------------------------------- 对称
def symmetry_transforms(ctx):
    """全部保持每条等式恒等式的见证符号置换 (perm, signs)。

    约定输出见证第 i 分量 = signs[i] * 输入见证[perm[i]]，参数不变。
    须整多项式逐项相等才收录；调用方仍须按原域过滤变换结果。
    """
    _req(all(len(v) == 1 for v in [ctx.param_int] + ctx.wits_int),
         "对称核验仅支持单字符内部变量")
    eq_polys = ctx.parsed["eq_polys"]
    nw = len(ctx.wits_int)
    wit_index = {w: i for i, w in enumerate(ctx.wits_int)}
    out = []
    for perm in itertools.permutations(range(nw)):
        for signs in itertools.product((1, -1), repeat=nw):
            ok = True
            for eq in eq_polys:
                transformed = {}
                for mono, coeff in eq.items():
                    new_chars = []
                    factor = 1
                    for ch in mono:
                        if ch == ctx.param_int:
                            new_chars.append(ch)
                        else:
                            i = wit_index[ch]
                            new_chars.append(ctx.wits_int[perm[i]])
                            factor *= signs[i]
                    key = "".join(sorted(new_chars))
                    transformed[key] = transformed.get(key, Fraction(0)) \
                        + coeff * factor
                transformed = {k: v for k, v in transformed.items() if v}
                original = {k: v for k, v in eq.items() if v}
                if transformed != original:
                    ok = False
                    break
            if ok:
                out.append((perm, signs))
    return out


def _orbit(wit, transforms, lo):
    """wit 在全部合法对称下的轨道（域内），返回 {tuple: (perm, signs)}。"""
    by_perm = {}
    for perm, signs in transforms:
        by_perm.setdefault(perm, []).append(signs)
    out = {}
    for perm, sign_patterns in by_perm.items():
        for signs in sign_patterns:
            cand = tuple(signs[i] * wit[perm[i]] for i in range(len(wit)))
            if all(v >= lo for v in cand):
                out.setdefault(cand, (perm, signs))
                break  # 零分量处符号不改变结果，找到一个兼容模式即可
    return out


# ------------------------------------------------------------------ 分支单元
def _unit_from_cert(cert, kind, branch_id, ctx, condition_display=None,
                    f_display=None):
    abs_flags = []
    for entry in cert["positivity"]:
        _req(isinstance(entry, dict) and type(entry.get("abs_value")) is bool,
             "证书 positivity/abs_value 非法")
        abs_flags.append(entry["abs_value"])
    unit = {
        "id": branch_id,
        "kind": kind,
        "k": cert["k"],
        "r": cert["r"],
        "F_json": cert["F"],
        "F_terms": [_poly_terms(f, ctx.var_positions) for f in cert["F"]],
        "abs_flags": abs_flags,
        "condition_terms": None,
        "condition_affine": None,
        "condition_json": None,
        "condition_display": condition_display,
        "F_display": f_display,
    }
    if kind == "guarded":
        cond = cert["condition"]["poly"]
        unit["condition_json"] = cond
        unit["condition_terms"] = _poly_terms(cond, ctx.var_positions)
        unit["condition_affine"] = _affine_of(unit["condition_terms"])
        _req(unit["condition_affine"] is not None, "守卫必须为仿射式")
    return unit


def extract_units(data, case_id):
    """从源归档条目提取并逐张重验基/有条件分支，返回 (ctx, bases, guarded)。

    本函数不调用 verify_archive（归档级关口由 CLI 负责），但逐张调用
    qlift/qguard 核验器并核对条目结构、checker 记录与展示串，篡改
    任一字段都会在此被拒绝。
    """
    _req(isinstance(data, dict) and data.get("schema") in _SOURCE_SCHEMAS,
         "源归档 schema 非法或缺失")
    entry = next((p for p in data.get("problems") or []
                  if isinstance(p, dict) and p.get("case_id") == case_id), None)
    _req(entry is not None, "源归档无 %s 条目" % case_id)
    _req(_ENTRY_REQUIRED <= set(entry), "%s 条目缺少字段" % case_id)
    spec = _norm_problem(entry["problem"])
    _req(entry["problem"] == spec, "%s problem 与规范化原式不一致" % case_id)
    ctx = _Context(spec)
    _req(entry["external_premises_not_propagated"] == spec["given"],
         "%s 未传播前提与原式不一致" % case_id)
    _req(entry["param"] == ctx.parsed["param"]
         and entry["witnesses"] == ctx.parsed["witnesses"],
         "%s param/witnesses 与原式不一致" % case_id)
    branches = entry["guarded_branches"]
    _req(isinstance(branches, list), "%s guarded_branches 非法" % case_id)
    _req(entry["status"] == ("guarded_lifts_found" if branches else "unknown"),
         "%s status 与分支记录不一致" % case_id)
    try:
        _, _, mapping = compile_context(spec["goal"], list(spec["given"]))
        inverse = {internal: original for original, internal in mapping.items()}
    except Exception as exc:
        raise ReachError("%s 变量映射失败: %s" % (case_id, exc)) from None

    seen_keys, guarded = set(), []
    bases_by_key = {}

    def _branch_sort_key(b):
        if not isinstance(b, dict) or not isinstance(b.get("certificate"), dict):
            return (0, 0, "", "")
        return (b.get("k") if _is_int(b.get("k")) else 0,
                b.get("r") if _is_int(b.get("r")) else 0,
                b.get("condition_display") or "",
                json.dumps(b["certificate"].get("F"), sort_keys=True))

    ordered = sorted(branches, key=_branch_sort_key)
    for branch in ordered:
        _req(isinstance(branch, dict) and set(branch) == _BRANCH_FIELDS,
             "%s 分支记录字段非法或缺失" % case_id)
        k, r = branch["k"], branch["r"]
        _req(_is_int(k) and _is_int(r) and 0 < r < k,
             "%s 非法 k/r: %r/%r" % (case_id, k, r))
        cert = branch["certificate"]
        _req(isinstance(cert, dict) and cert.get("k") == k and cert.get("r") == r,
             "%s 证书 k/r 与分支记录不一致" % case_id)
        _req(branch.get("F") == cert.get("F"),
             "%s 分支 F 与证书不一致" % case_id)
        _req(isinstance(cert.get("condition"), dict)
             and branch.get("condition") == cert["condition"].get("poly"),
             "%s 分支 condition 与证书不一致" % case_id)
        _req(branch.get("example") == cert.get("example")
             and branch.get("perturbation") == cert.get("perturbation"),
             "%s 分支 example/perturbation 与证书不一致" % case_id)
        cond_key = json.dumps(cert["condition"].get("poly"), sort_keys=True)
        key = (k, r, cond_key) if data.get("schema") == "guarded-lifts/2" \
            else (k, r, json.dumps(cert.get("F"), sort_keys=True), cond_key)
        _req(key not in seen_keys, "%s 分支重复: %r" % (case_id, key[:2]))
        seen_keys.add(key)
        _req(branch.get("F_display") == _f_display(cert, inverse),
             "%s F_display 与证书/abs 标记不一致" % case_id)
        _req(branch.get("condition_display") == _condition_display(cert, inverse),
             "%s condition_display 与证书不一致" % case_id)
        fresh = _verify_guarded(spec, cert)
        _req(fresh.get("status") == "verified",
             "%s 分支重验失败 k=%d r=%d: %s" % (
                 case_id, k, r, fresh.get("reason", "")))
        _req(_strict_equal(branch.get("checker"), fresh),
             "%s checker 记录与本次重验不一致" % case_id)
        guarded.append(cert)
        base = cert.get("base")
        _req(isinstance(base, dict), "%s 证书缺少内嵌基变换" % case_id)
        # 去重键是完整基证书：同一倍率 k 允许多个 F/乘子/正性证明不同
        # 的基础映射（扩表时逐个保留），绝不按 k 合并。
        bases_by_key[json.dumps(base, sort_keys=True)] = base
    expected_keys = sorted({(b["k"], b["r"]) for b in branches})
    _req(entry.get("branch_keys_covered") == [[a, b] for a, b in expected_keys],
         "%s branch_keys_covered 与分支记录不一致" % case_id)

    base_units = []
    for i, base in enumerate(sorted(
            bases_by_key.values(),
            key=lambda b: (b["k"], b["r"], json.dumps(b["F"], sort_keys=True)))):
        fresh = _verify_base(spec, base)
        _req(fresh.get("status") == "verified",
             "%s 内嵌基变换重验失败: %s" % (case_id, fresh.get("reason", "")))
        base_units.append(_unit_from_cert(
            base, "base", "B%d" % i, ctx, f_display=_f_display(base, inverse)))
    guarded_units = []
    for i, (cert, branch) in enumerate(zip(guarded, ordered)):
        guarded_units.append(_unit_from_cert(
            cert, "guarded", "G%d" % i, ctx,
            condition_display=branch["condition_display"],
            f_display=branch["F_display"]))
    return ctx, base_units, guarded_units


def apply_branch(unit, ctx, n, wit):
    """对一个父见证应用分支并逐项重算；返回 (状态, 新参数, 输出见证)。

    状态：applied / guard_failed / out_of_domain / equation_failed /
    givens_failed。绝对值只在该分量 abs 标记为真时使用（标记合法性
    已由分支证书核验器独立核对），输出仍逐项复算等式与域。
    """
    values = ctx.values(n, wit)
    if unit["kind"] == "guarded":
        const, coeffs = unit["condition_affine"]
        guard = const + sum(c * v for c, v in zip(coeffs, values))
        if guard != 0:
            return "guard_failed", None, None
    out = []
    for terms, use_abs in zip(unit["F_terms"], unit["abs_flags"]):
        raw = _eval_terms(terms, values)
        out.append(abs(raw) if use_abs else raw)
    out = tuple(out)
    new_n = unit["k"] * n + unit["r"]
    if not ctx.in_domain(new_n, out):
        return "out_of_domain", new_n, out
    if not ctx.eqs_ok(new_n, out):
        return "equation_failed", new_n, out
    if ctx.givens_ok(new_n, out) is not True:
        return "givens_failed", new_n, out
    return "applied", new_n, out


# --------------------------------------------------------------- 递归可达性
def compute_reachability(ctx, base_units, guarded_units, bound):
    """从零解种子（若合法）沿源表分支递增参数真实生成，保留全部见证。"""
    _req(_is_int(bound) and bound >= 0, "bound 必须是非负整数")
    nw = len(ctx.wits_int)
    transforms = symmetry_transforms(ctx)
    stats = {
        "bound": bound,
        "parent_witnesses_processed": 0,
        "applications_considered_within_bound": 0,
        "applications_applied": 0,
        "guard_failures": 0,
        "out_of_domain_failures": 0,
        "equation_failures": 0,
        "givens_failures": 0,
        "self_loop_skipped": 0,
        "symmetry_witnesses_added": 0,
        "nodes_via_base": 0,
        "nodes_via_guarded": 0,
        "nodes_via_symmetry": 0,
    }
    # 种子：仅自然数域全零解，须逐项核验；无其他种子。
    seeds, seed_reason = [], "domain_not_natural"
    if ctx.spec["domain"] == "natural":
        zero_w = (0,) * nw
        if ctx.eqs_ok(0, zero_w) and ctx.givens_ok(0, zero_w) is True:
            seeds = [(0, zero_w)]
            seed_reason = "verified"
        else:
            seed_reason = "zero_seed_fails_equations_or_givens"
    nodes = {}  # (n, wit) -> {"depth": int, "via": {...}}
    by_n = {}
    for n, wit in seeds:
        nodes[(n, wit)] = {"depth": 0, "via": {"kind": "seed"}}
        by_n.setdefault(n, set()).add(wit)

    def offer(n_new, wit_new, depth, via):
        key = (n_new, wit_new)
        old = nodes.get(key)
        if old is None:
            nodes[key] = {"depth": depth, "via": via}
            by_n.setdefault(n_new, set()).add(wit_new)
            return True
        if depth < old["depth"]:
            nodes[key] = {"depth": depth, "via": via}
            return True
        return False

    units = list(base_units) + list(guarded_units)
    for n in range(ctx.lo, bound + 1):
        present = sorted(by_n.get(n, ()))
        if not present:
            continue
        # 同一参数的对称轨道在此一次补齐（父深度不变）；轨道成员父指针
        # 指向补齐前的真实可达见证，链中对称步深度不变。
        for wit in present:
            for cand, (perm, signs) in _orbit(wit, transforms, ctx.lo).items():
                if cand == wit:
                    continue
                if ctx.eqs_ok(n, cand) and offer(
                        n, cand, nodes[(n, wit)]["depth"], {
                            "kind": "symmetry", "parent_n": n,
                            "parent_w": list(wit),
                            "perm": list(perm), "signs": list(signs)}):
                    stats["symmetry_witnesses_added"] += 1
        parents = sorted(by_n.get(n, ()))
        for wit in parents:
            stats["parent_witnesses_processed"] += 1
            depth = nodes[(n, wit)]["depth"]
            for unit in units:
                new_n = unit["k"] * n + unit["r"]
                if new_n == n:
                    stats["self_loop_skipped"] += 1
                    continue
                if new_n > bound:
                    continue
                stats["applications_considered_within_bound"] += 1
                status, _, out = apply_branch(unit, ctx, n, wit)
                if status == "applied":
                    stats["applications_applied"] += 1
                    offer(new_n, out, depth + 1, {
                        "kind": unit["kind"], "branch_id": unit["id"],
                        "parent_n": n, "parent_w": list(wit)})
                elif status == "guard_failed":
                    stats["guard_failures"] += 1
                elif status == "out_of_domain":
                    stats["out_of_domain_failures"] += 1
                elif status == "equation_failed":
                    stats["equation_failures"] += 1
                else:
                    stats["givens_failures"] += 1
    # 节点来源计数按最终父指针计（浅深度替换后以现存指针为准）。
    for i, kind in enumerate(("base", "guarded", "symmetry")):
        stats["nodes_via_" + kind] = sum(
            1 for rec in nodes.values() if rec["via"]["kind"] == kind)
    stats["symmetry_witnesses_added"] = stats["nodes_via_symmetry"]
    reachable = {}
    for (n, wit), rec in sorted(nodes.items()):
        if ctx.eqs_ok(n, wit) and ctx.in_domain(n, wit):
            reachable.setdefault(n, []).append(
                {"w": list(wit), "depth": rec["depth"], "via": rec["via"]})
    return {
        "reachable": reachable,
        "seeds": [{"n": n, "w": list(w), "origin": "natural_zero_all_zero"}
                  for n, w in seeds],
        "seed_reason": seed_reason,
        "transforms": transforms,
        "stats": stats,
    }


def replay_stored(reachable, ctx, base_units, guarded_units):
    """独立重放存储的每条见证父链；任一步不合即抛 ReachError。"""
    units = {u["id"]: u for u in list(base_units) + list(guarded_units)}
    transforms = set(symmetry_transforms(ctx))
    _req(isinstance(reachable, dict), "reachable 必须是对象")
    nodes = {}
    for n_key, records in reachable.items():
        _req(isinstance(n_key, str), "reachable 键必须是字符串: %r" % (n_key,))
        try:
            n = int(n_key)
        except Exception:
            raise ReachError("reachable 数字键畸形: %r" % (n_key,)) from None
        _req(str(n) == n_key and n >= ctx.lo,
             "reachable 数字键畸形: %r" % (n_key,))
        _req(isinstance(records, list), "reachable[%r] 必须是列表" % n_key)
        for rec in records:
            _req(isinstance(rec, dict) and set(rec) == {"w", "depth", "via"},
                 "reachable 记录字段非法")
            _req(_int_list_ok(rec["w"], len(ctx.wits_int))
                 and _is_int(rec["depth"]) and rec["depth"] >= 0,
                 "见证/深度非法")
            wit = tuple(rec["w"])
            _req((n, wit) not in nodes, "reachable 见证重复")
            _req(ctx.in_domain(n, wit) and ctx.eqs_ok(n, wit),
                 "存储见证不满足域/等式: n=%d w=%r" % (n, wit))
            _req(ctx.givens_ok(n, wit) is True, "存储见证不满足给定前提")
            nodes[(n, wit)] = rec
    for (n, wit), rec in sorted(nodes.items()):
        seen, cur = set(), (n, wit)
        while True:
            _req(cur not in seen, "父链成环: %r" % (cur,))
            seen.add(cur)
            node = nodes.get(cur)
            _req(node is not None, "父链缺失父见证: %r" % (cur,))
            via = node["via"]
            _req(isinstance(via, dict) and "kind" in via, "via 非法")
            if via["kind"] == "seed":
                _req(set(via) == {"kind"} and node["depth"] == 0
                     and cur[0] == 0 and all(v == 0 for v in cur[1]),
                     "seed 节点非法（仅允许自然数全零解）")
                break
            if via["kind"] == "symmetry":
                _req(set(via) == {"kind", "parent_n", "parent_w", "perm", "signs"},
                     "symmetry via 字段非法")
                _req(_is_int(via["parent_n"])
                     and _int_list_ok(via["parent_w"], len(ctx.wits_int))
                     and _int_list_ok(via["perm"], len(ctx.wits_int))
                     and _int_list_ok(via["signs"], len(ctx.wits_int)),
                     "symmetry 父指针/变换元素必须逐项为真整数")
                parent = (via["parent_n"], tuple(via["parent_w"]))
                trans = (tuple(via["perm"]), tuple(via["signs"]))
                _req(trans in transforms, "对称变换不保持等式恒等式")
                cand = tuple(trans[1][i] * parent[1][trans[0][i]]
                             for i in range(len(cur[1])))
                _req(cand == cur[1] and parent[0] == cur[0],
                     "对称步重算不一致")
                _req(parent in nodes, "对称步父见证不在存储可达集中")
                _req(node["depth"] == nodes[parent]["depth"],
                     "对称步深度变化非法")
                cur = parent
                continue
            _req(via["kind"] in ("base", "guarded")
                 and set(via) == {"kind", "branch_id", "parent_n", "parent_w"},
                 "lift via 字段非法")
            _req(_is_int(via["parent_n"])
                 and _int_list_ok(via["parent_w"], len(ctx.wits_int))
                 and isinstance(via["branch_id"], str),
                 "lift 父指针元素必须逐项为真整数、分支编号必须是字符串")
            parent = (via["parent_n"], tuple(via["parent_w"]))
            _req(parent in nodes, "父见证不在存储可达集中")
            unit = units.get(via["branch_id"])
            _req(unit is not None and unit["kind"] == via["kind"],
                 "分支编号与源表不符")
            status, new_n, out = apply_branch(unit, ctx, parent[0], parent[1])
            _req(status == "applied" and new_n == cur[0] and out == cur[1],
                 "父链一步重算不一致: %r via %s" % (cur, via["branch_id"]))
            _req(node["depth"] == nodes[parent]["depth"] + 1,
                 "父链深度不一致")
            cur = parent
    return True


# ------------------------------------------------------------- 旧单步对照
def _is_four_squares(ctx):
    if len(ctx.wits_int) != 4 or len(ctx.parsed["eq_polys"]) != 1:
        return False
    eq = ctx.parsed["eq_polys"][0]
    expect = {w * 2: Fraction(1) for w in ctx.wits_int}
    expect[ctx.param_int] = Fraction(-1)
    return eq == expect


def _old_single_step(ctx, base_units, guarded_units, bound, reachable):
    """抽象前驱（任意表示）单步对照；仅四平方和情形有枚举，未达原因
    在此与递归区分。返回内部结构（含逐前驱缓存），不作种子使用。"""
    if not _is_four_squares(ctx):
        return {"supported": False, "reason": "equation_not_four_squares_sum"}
        # 抽象枚举仅对四平方和有现成精确枚举接口
    from benchmarks.guarded_coverage import unordered_solutions

    max_pred = bound // 2 if bound >= 0 else 0
    ordered_by_p = {}
    for p in range(max_pred + 1):
        reps = set()
        for tup in unordered_solutions(p):
            reps.update(itertools.permutations(tup))
        ordered_by_p[p] = sorted(reps)
    units = list(base_units) + list(guarded_units)
    # 每前驱、每守卫分支的抽象满足见证（计数与前三个示例）
    sat = {}
    for p, reps in ordered_by_p.items():
        values_by_rep = [ctx.values(p, r) for r in reps]
        for unit in guarded_units:
            const, coeffs = unit["condition_affine"]
            hits = [reps[i] for i, vals in enumerate(values_by_rep)
                    if const + sum(c * v for c, v in zip(coeffs, vals)) == 0]
            sat[(unit["id"], p)] = hits
    old_reachable = set()
    for m in range(bound + 1):
        for unit in units:
            if m < unit["r"] or (m - unit["r"]) % unit["k"]:
                continue
            p = (m - unit["r"]) // unit["k"]
            if unit["kind"] == "base":
                if ordered_by_p.get(p):
                    old_reachable.add(m)
                    break
            elif sat.get((unit["id"], p)):
                old_reachable.add(m)
                break
    return {"supported": True, "old_reachable": old_reachable,
            "ordered_by_p": ordered_by_p, "sat": sat}


def _gap_detail(m, ctx, base_units, guarded_units, reachable, old):
    units = list(base_units) + list(guarded_units)
    predecessors = []
    for unit in units:
        if m < unit["r"] or (m - unit["r"]) % unit["k"]:
            continue
        p = (m - unit["r"]) // unit["k"]
        entry = {
            "branch_id": unit["id"], "kind": unit["kind"],
            "k": unit["k"], "r": unit["r"],
            "condition_display": unit["condition_display"],
            "predecessor_n": p,
            "recursive_reachable_witnesses_for_predecessor":
                len(reachable.get(p, [])),
        }
        if old["supported"]:
            abstract = old["ordered_by_p"].get(p, [])
            entry["abstract_representations_for_predecessor"] = len(abstract)
            if unit["kind"] == "base":
                hits = abstract
            else:
                hits = old["sat"].get((unit["id"], p), [])
            entry["abstract_satisfying_witnesses"] = len(hits)
            entry["abstract_satisfying_examples"] = [list(h) for h in hits[:3]]
            reach_wits = [tuple(r["w"]) for r in reachable.get(p, [])]
            if unit["kind"] == "base":
                both = reach_wits
            else:
                both = [w for w in reach_wits if w in set(hits)]
            entry["recursive_satisfying_witnesses"] = len(both)
        predecessors.append(entry)
    return {"M": m, "parity": "odd" if m % 2 else "even",
            "predecessors": predecessors}


def _classify(m, ctx, base_units, guarded_units, reachable, old):
    if m in reachable:
        return "reachable_recursive"
    applicable = any(m >= u["r"] and (m - u["r"]) % u["k"] == 0
                     for u in list(base_units) + list(guarded_units))
    if not applicable:
        return "no_applicable_branch_arithmetic"
    if not old["supported"]:
        return "unknown_old_single_step_unsupported"
    if m not in old["old_reachable"]:
        # 无基分支抽象成功、且无守卫分支有抽象满足前驱
        return "single_step_failure"
    return "recursive_failure_only"


def build_evidence(data, *, case_id="main-10", bound=500,
                   source_verified_by_upstream=False):
    """由源归档数据重算完整诊断（纯函数；分支逐张重验见 extract_units）。"""
    ctx, base_units, guarded_units = extract_units(data, case_id)
    _req(_is_int(bound) and bound >= 0, "bound 必须是非负整数")
    core = compute_reachability(ctx, base_units, guarded_units, bound)
    reachable = core["reachable"]
    old = _old_single_step(ctx, base_units, guarded_units, bound, reachable)

    categories = {}
    by_parity = {}
    for parity in ("even", "odd"):
        nums = [m for m in range(bound + 1) if (m % 2 == (parity == "odd"))]
        # 参数须在原域内才计入（natural 为全部 0..bound）
        nums = [m for m in nums if m >= ctx.lo]
        rec = [m for m in nums if m in reachable]
        if old["supported"]:
            old_rec = [m for m in nums if m in old["old_reachable"]]
            recursive_only = [m for m in nums
                              if m in old["old_reachable"] and m not in reachable]
            single_fail = [m for m in nums if m not in old["old_reachable"]]
        else:
            old_rec = recursive_only = single_fail = None
        by_parity[parity] = {
            "total": len(nums),
            "recursive_reachable_count": len(rec),
            "recursive_unreachable": [m for m in nums if m not in reachable],
            "old_single_step_reachable_count":
                (len(old_rec) if old_rec is not None else None),
            "old_single_step_unreachable":
                (single_fail if single_fail is not None else None),
            "recursive_only_failures": recursive_only,
            "single_step_failures": (single_fail if single_fail is not None else None),
        }
    for m in range(ctx.lo, bound + 1):
        categories[m] = _classify(m, ctx, base_units, guarded_units,
                                  reachable, old)

    def first(pred):
        for m in range(ctx.lo, bound + 1):
            if pred(m):
                return m
        return None

    first_overall = first(lambda m: m not in reachable)
    first_by_parity = {
        p: first(lambda m, p=p: m not in reachable and (m % 2 == (p == "odd")))
        for p in ("even", "odd")}
    first_recursive_only = first(lambda m: categories[m] == "recursive_failure_only")
    first_single = first(lambda m: categories[m] == "single_step_failure")
    first_gaps = {
        "first_unreachable_overall": (
            _gap_detail(first_overall, ctx, base_units, guarded_units,
                        reachable, old) if first_overall is not None else None),
        "first_unreachable_by_parity": {
            p: (dict(_gap_detail(m, ctx, base_units, guarded_units,
                                 reachable, old),
                     category=categories[m]) if m is not None else None)
            for p, m in first_by_parity.items()},
        "first_recursive_only_failure": (
            dict(_gap_detail(first_recursive_only, ctx, base_units,
                             guarded_units, reachable, old),
                 category="recursive_failure_only")
            if first_recursive_only is not None else None),
        "first_single_step_failure": (
            dict(_gap_detail(first_single, ctx, base_units, guarded_units,
                             reachable, old),
                 category="single_step_failure")
            if first_single is not None else None),
        "categories_note": (
            "no_applicable_branch_arithmetic=无源表分支算术可达；"
            "single_step_failure=有算术适用分支但无抽象前驱表示满足"
            "守卫（或基分支前驱无抽象表示）；"
            "recursive_failure_only=抽象满足守卫的前驱存在，但无一为"
            "真实递归可达见证；unknown_old_single_step_unsupported="
            "旧单步枚举接口不适用，未作分类"),
    }
    if first_overall is not None:
        first_gaps["first_unreachable_overall"]["category"] = categories[first_overall]

    def inventory(unit):
        return {
            "id": unit["id"], "kind": unit["kind"], "k": unit["k"],
            "r": unit["r"], "F": unit["F_json"],
            "F_display": unit["F_display"],
            "abs_components": [ctx.parsed["witnesses"][i]
                               for i, f in enumerate(unit["abs_flags"]) if f],
            "condition": unit["condition_json"],
            "condition_display": unit["condition_display"],
        }

    total_witnesses = sum(len(v) for v in reachable.values())
    return {
        "schema": SCHEMA,
        "status": "finite_diagnostic_only",
        "scope": _SCOPE,
        "not_claimed": ("不签发 PROVED/DISPROVED；有限界覆盖不冒充全称覆盖；"
                        "未达不表示无解或表外不可达；不对源表外同一守卫的"
                        "其他 F、其他基例或其他种子作任何主张"),
        "same_guard_limitation": _SAME_GUARD_LIMIT,
        "problem": {"case_id": case_id, "goal": ctx.spec["goal"],
                    "given": list(ctx.spec["given"]),
                    "domain": ctx.spec["domain"],
                    "param": ctx.parsed["param"],
                    "witnesses": list(ctx.parsed["witnesses"])},
        "source": {"schema": data.get("schema"),
                   "sha256": _canonical_sha256(data),
                   "verified_by_upstream": bool(source_verified_by_upstream),
                   "problem_count": len(data.get("problems") or [])},
        "method": {
            "bound": bound,
            "seeds": core["seeds"],
            "seed_reason": core["seed_reason"],
            "extra_seeds": [],
            "seed_policy": ("仅自然数零解 (0, 全零见证) 经等式与前提逐项"
                            "核验后作种子；分支 example 与任何有限枚举"
                            "表示不作种子"),
            "branch_counts": {"base": len(base_units),
                              "guarded": len(guarded_units)},
            "symmetry": {
                "description": ("见证符号置换须使每条等式多项式恒等不变"
                                "且结果在原域内；输出分量 i = signs[i]*"
                                "父见证[perm[i]]"),
                "transform_count": len(core["transforms"]),
                "unsigned_permutations": [list(p) for p in sorted(
                    {p for p, s in core["transforms"] if all(v == 1 for v in s)})],
            },
            "processing": ("参数递增处理：基分支 K>=2、守卫分支 r>=1，故"
                           "新参数严格大于父参数（零的基自环跳过）；对称"
                           "步在同参数内补齐轨道。源表分支先经 "
                           "qlift/qguard 独立核验器逐张重放"),
            "old_single_step": {
                "supported": old["supported"],
                "definition": ("抽象单步：存在源表分支与任意非负旧表示"
                               "（允许任意重排）使守卫成立（基分支无守卫）"
                               "；仅作对照，不进入递归生成"),
                "reason_if_unsupported": (None if old["supported"]
                                          else old.get("reason")),
            },
            "application_stats": core["stats"],
        },
        "branch_inventory": {
            "bases": [inventory(u) for u in base_units],
            "guarded": [inventory(u) for u in guarded_units],
        },
        "reachable": {str(n): recs for n, recs in sorted(reachable.items())},
        "summary": {
            "bound": bound,
            "total_in_range": len([m for m in range(bound + 1) if m >= ctx.lo]),
            "recursive_reachable_count": len(
                [m for m in range(ctx.lo, bound + 1) if m in reachable]),
            "by_parity": by_parity,
            "category_counts": {
                c: sum(1 for v in categories.values() if v == c)
                for c in sorted(set(categories.values()))},
            "witness_stats": {
                "total_reachable_witnesses": total_witnesses,
                "max_per_number": max((len(v) for v in reachable.values()),
                                      default=0),
                "numbers_with_witnesses": len(reachable),
            },
        },
        "first_gaps": first_gaps,
        "reproduction": [
            "PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_reach "
            "--source <guarded-archive.json> --bound %d --out "
            "results/four/reach_base_%d.json" % (bound, bound),
            "PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_reach "
            "--source <guarded-archive.json> --verify "
            "results/four/reach_base_%d.json" % bound,
        ],
    }


def verify_reach_archive(source_data, stored):
    """不信任 stored：先重放其全部父链，再由源表全量重算并严格比较。

    前置条件（调用方责任，CLI 的 --verify 已先满足且保留该关口）：调用方
    须已对与 source_data 的 sha256 一致的源文件成功运行
    benchmarks.guarded_lifts.verify_archive。本函数不读文件、不替代
    该文件级关口；作为补充，它把 case_id 显式绑定到 selected_cases 的
    原始题面、要求源归档条目集合与原始题面登记完全一致，并逐分支
    重验。因此仅伪造 verified_by_upstream 标记不能放行：题面、条目
    集合、sha256 或任一分支与原始登记不符都会被拒。
    """
    _req(isinstance(stored, dict) and stored.get("schema") == SCHEMA,
         "reach schema 非法或缺失")
    _req(stored.get("status") == "finite_diagnostic_only",
         "reach status 非法（诊断不得冒充证明结论）")
    source = stored.get("source")
    _req(isinstance(source, dict)
         and source.get("verified_by_upstream") is True,
         "未记录源归档经上游重验（前置条件：须先成功运行 "
         "benchmarks.guarded_lifts.verify_archive）")
    _req(source.get("schema") in _SOURCE_SCHEMAS, "存储源 schema 非法")
    _req(source.get("sha256") == _canonical_sha256(source_data),
         "存储的源归档 sha256 与当前源表不一致")
    cases = selected_cases()
    expected_ids = sorted(c["case_id"] for c in cases)
    problems = source_data.get("problems") \
        if isinstance(source_data, dict) else None
    _req(isinstance(problems, list), "源归档 problems 缺失或非法")
    seen_ids = [p.get("case_id") if isinstance(p, dict) else None
                for p in problems]
    _req(sorted(seen_ids, key=str) == expected_ids
         and len(seen_ids) == len(set(seen_ids)),
         "源归档条目集合与原始题面登记不一致（须恰含全部登记条目）")
    _req(source.get("problem_count") == len(problems),
         "存储源条目数与源归档不一致")
    method = stored.get("method") or {}
    bound = method.get("bound") if isinstance(method, dict) else None
    _req(_is_int(bound) and bound >= 0, "存储 bound 非法")
    problem = stored.get("problem") or {}
    case_id = problem.get("case_id") if isinstance(problem, dict) else None
    _req(isinstance(case_id, str) and case_id, "存储 case_id 非法")
    original = next((c for c in cases if c["case_id"] == case_id), None)
    _req(original is not None, "case_id 未登记于原始题面: %s" % case_id)
    original_spec = {"goal": original["goal"], "given": list(original["given"]),
                     "domain": original["domain"]}
    entry_case = next(p for p in problems if p.get("case_id") == case_id)
    try:
        entry_spec = _norm_problem(entry_case.get("problem"))
    except Exception as exc:
        raise ReachError("源条目题面不可解析: %s" % exc) from None
    _req(_strict_equal(entry_spec, original_spec),
         "源条目题面与原始题面不一致")
    ctx, base_units, guarded_units = extract_units(source_data, case_id)
    _req(_strict_equal(ctx.spec, original_spec),
         "源条目题面与原始题面不一致")
    _req(_strict_equal(stored.get("problem"),
                       {"case_id": case_id, "goal": ctx.spec["goal"],
                        "given": list(ctx.spec["given"]),
                        "domain": ctx.spec["domain"],
                        "param": ctx.parsed["param"],
                        "witnesses": list(ctx.parsed["witnesses"])}),
         "存储问题与原始题面不一致")
    reachable = stored.get("reachable")
    _req(isinstance(reachable, dict), "存储 reachable 非法")
    replay_stored(reachable, ctx, base_units, guarded_units)
    try:
        expected = build_evidence(source_data, case_id=case_id, bound=bound,
                                  source_verified_by_upstream=True)
    except ReachError:
        raise
    except Exception as exc:
        raise ReachError("重算失败: %s" % exc) from None
    if not _strict_equal(expected, stored):
        where = next((k for k in sorted(expected, key=str)
                      if not _strict_equal(expected.get(k), stored.get(k))),
                     "reachable")
        raise ReachError("存储结果与由源归档重算不一致: %s" % where)
    return True


def _require_verified_source(path):
    try:
        from benchmarks.guarded_lifts import verify_archive
    except ImportError as exc:
        raise ReachError(
            "benchmarks.guarded_lifts 不可用，拒绝处理未核验源归档: %s" % exc) from None
    with contextlib.redirect_stdout(io.StringIO()):
        rc = verify_archive(path)
    if rc != 0:
        raise ReachError("源归档未通过 benchmarks.guarded_lifts.verify_archive 重验")


def _load_json(path, what):
    try:
        return json.loads(Path(path).expanduser().read_text(encoding="utf-8"))
    except Exception as exc:
        raise ReachError("无法读取%s JSON: %s" % (what, exc)) from None


def _target_for_out(out_arg):
    out = Path(out_arg).expanduser()
    return out if out.suffix == ".json" else out / "reach_base.json"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", default=None,
                    help="已核验有条件分支归档 guarded_lifts JSON（生产与 --verify 均填写）")
    ap.add_argument("--out", default=None,
                    help="输出目录或 .json 文件；拒绝覆盖已存在数据")
    ap.add_argument("--verify", dest="verify_path", default=None, metavar="JSON",
                    help="读回以往 reach JSON 并由源归档重算核对（不能与 --out 同用）")
    ap.add_argument("--bound", type=int, default=500,
                    help="有限诊断参数上界（含，自然数域从 0 起；默认 500）")
    ap.add_argument("--case-id", default="main-10",
                    help="源归档条目（默认 main-10 第10题）")
    args = ap.parse_args(argv)
    if args.verify_path and args.out:
        ap.error("--verify 不能与 --out 同时使用")
    if not args.source:
        ap.error("--source 必填：生产与 --verify 均先重验该源归档")
    if not args.verify_path and not args.out:
        ap.error("--out 必填（或使用 --verify）")
    if args.bound < 0:
        print("ERROR: --bound 必须是非负整数", file=sys.stderr)
        return 2
    try:
        _require_verified_source(args.source)
    except ReachError as exc:
        print("ERROR: %s" % exc, file=sys.stderr)
        return 2
    if args.verify_path:
        try:
            verify_reach_archive(_load_json(args.source, "源归档"),
                                 _load_json(args.verify_path, "reach 结果"))
        except ReachError as exc:
            print("ERROR: %s" % exc, file=sys.stderr)
            return 2
        print("verify-ok: 源归档已重验；父链已逐项重放且与源表重算完全一致")
        return 0
    target = _target_for_out(args.out)
    if target.exists():
        print("ERROR: 输出已存在，拒绝覆盖: %s" % target, file=sys.stderr)
        return 2
    try:
        result = build_evidence(_load_json(args.source, "源归档"),
                                case_id=args.case_id, bound=args.bound,
                                source_verified_by_upstream=True)
    except ReachError as exc:
        print("ERROR: %s" % exc, file=sys.stderr)
        return 2
    target.parent.mkdir(parents=True, exist_ok=True)
    try:
        with target.open("x", encoding="utf-8") as handle:
            handle.write(json.dumps(result, ensure_ascii=False, sort_keys=True,
                                    separators=(",", ":")) + "\n")
    except FileExistsError:
        print("ERROR: 输出已存在，拒绝覆盖: %s" % target, file=sys.stderr)
        return 2
    summ = result["summary"]
    print("[%s] bound=%d reachable=%d/%d witnesses=%d" % (
        args.case_id, args.bound, summ["recursive_reachable_count"],
        summ["total_in_range"], summ["witness_stats"]["total_reachable_witnesses"]),
        flush=True)
    print("written %s" % target, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
