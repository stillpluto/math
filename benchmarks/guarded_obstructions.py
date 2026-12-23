"""对已核验有条件分支表自动发现模障碍（仅相对该分支表，不否证原命题）。

数据源是 benchmarks.guarded_lifts 的归档（含主组第 9、10 题与迁移组，
每张证书经 descent.qguard_check 独立重验）。本脚本只分析其中的
非空完整分支表：对每条分支 (K, r, G)，在模数 m 下穷尽旧参数
n mod m 与旧见证的可能余数，要求旧等式组与仿射条件 G=0 均在
Z/mZ 中成立；于是目标参数 N=K*n+r 模 K*m 只可能取相应余数。
各分支按同一目标模数 M（M 为各 K 的公倍数，旧模数按 K 取 M//K）
合并，得到该分支表在模 M 下的可达余数集，其补集即必不可达类。

重要范围：可达集只是必要条件给出的超集（忽略原域下界与给定
前提，见证只取模剩余），补集仅说明给定有条件分支表无法产出
这些参数类，不代表原命题无解，不涉及表外构造（基变换、其他
分支、直接构造）。全程不针对具体题目硬编码字母、系数、维度、
方程、缺口或剩余类：旧等式由原始题目解析、可分离性与候选
模数均由数据自动导出，不可分离的等式（如积等式）整题拒绝。

用法（仓库根目录）：
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_obstructions \
      --source <guarded_lifts.json> --out results/invariants/obstructions.json
  PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_obstructions \
      --verify results/invariants/obstructions.json \
      --source <guarded_lifts.json>

生产与 --verify 均先调用 benchmarks.guarded_lifts.verify_archive
完整重验源归档；该模块缺失或重验失败立即报错退出，绝不仅凭
结构校验继续处理。--verify 不信任归档中存的可达/不可达列表：
由源归档重新穷尽
全部同余重算（小模数另以朴素枚举对照 DP），再逐项比较。
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path

from descent.qformula import poly_from_json
from descent.qlift_check import _norm_problem, _parse_problem

SCHEMA = "guarded-obstructions/1"
_SOURCE_SCHEMAS = ("guarded-lifts/1", "guarded-lifts/2")
_BRANCH_FIELDS = {"k", "r", "F", "F_display", "condition", "condition_display",
                  "example", "perturbation", "certificate", "checker"}
_ENTRY_REQUIRED = {"case_id", "problem", "status",
                   "external_premises_not_propagated", "param", "witnesses",
                   "guarded_branches", "branch_keys_covered"}
_SCOPE = ("仅针对给定已核验有条件分支表：每条分支的旧解须满足旧等式且 "
          "G=0，目标参数模 M 的补集余数类不能由该表产出；不代表原命题"
          "无解或被否证，不涉及表外构造")


class ArchiveError(ValueError):
    """源归档结构非法、篡改不一致或存储结果与重算不符。"""


def _req(cond, msg):
    if not cond:
        raise ArchiveError(msg)


def _canonical_sha256(data):
    canon = json.dumps(data, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":"))
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


def _lcm(a, b):
    return a * b // gcd(a, b)


def _prime_factors(n):
    out, x, p = set(), n, 2
    while p * p <= x:
        while x % p == 0:
            out.add(p)
            x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        out.add(x)
    return out


def _separable(eq, param_int, wits_int):
    """把一条等式拆为 (常数项, 参数项, 逐见证项)；出现跨变量单项式返回 None。

    允许的单项式仅为常数、纯参数幂、单个见证的幂；同一单项式含
    两个及以上不同变量（积等式、参数与见证乘积等）即不可分离。
    """
    const, p_terms = 0, []
    w_terms = [[] for _ in wits_int]
    for mono, coeff in eq.items():
        _req(isinstance(coeff, Fraction) and coeff.denominator == 1,
             "旧等式系数必须为整数")
        coeff = int(coeff)
        chars = set(mono)
        if not chars:
            const += coeff
        elif len(chars) == 1:
            ch, exp = next(iter(chars)), len(mono)
            if ch == param_int:
                p_terms.append((exp, coeff))
            elif ch in wits_int:
                w_terms[wits_int.index(ch)].append((exp, coeff))
            else:
                return None
        else:
            return None
    return const, tuple(p_terms), tuple(tuple(t) for t in w_terms)


def _parse_condition(raw, param_int, wits_int):
    """解析证书原始条件多项式（不用 display）。返回 (g0, gn, gw) 或 (None, 理由)。

    非仿射、非整系数、零多项式或变量不明的条件不进入 DP，该分支
    按全可能保守处理（记录理由），绝不据此排除任何余数。
    """
    try:
        poly = poly_from_json(raw)
    except Exception as exc:
        raise ArchiveError("条件多项式非法: %s" % exc) from None
    g0, gn, gw = 0, 0, [0] * len(wits_int)
    for mono, coeff in poly.items():
        if coeff.denominator != 1:
            return None, "condition_non_integer"
        coeff = int(coeff)
        if mono == "":
            g0 += coeff
        elif len(mono) == 1 and mono == param_int:
            gn += coeff
        elif len(mono) == 1 and mono in wits_int:
            gw[wits_int.index(mono)] += coeff
        else:
            return None, "condition_non_affine_or_unknown_variable"
    if not poly:
        return None, "condition_zero"
    return (g0, gn, tuple(gw)), None


def _validate_source(data):
    """镜像上游按记录的结构不变量（不替代上游证书重验），返回预处理条目。"""
    _req(isinstance(data, dict) and data.get("schema") in _SOURCE_SCHEMAS,
         "源归档 schema 非法或缺失")
    problems = data.get("problems")
    _req(isinstance(problems, list) and problems, "源归档 problems 缺失或非法")
    prepared, seen_cases = [], set()
    for entry in problems:
        _req(isinstance(entry, dict) and _ENTRY_REQUIRED <= set(entry),
             "源归档条目缺少字段")
        case_id = entry["case_id"]
        _req(isinstance(case_id, str) and case_id and case_id not in seen_cases,
             "case_id 缺失或重复")
        seen_cases.add(case_id)
        try:
            spec = _norm_problem(entry["problem"])
            parsed = _parse_problem(spec)
        except ArchiveError:
            raise
        except Exception as exc:
            raise ArchiveError("%s 原始题目不可解析: %s" % (case_id, exc)) from None
        _req(entry["external_premises_not_propagated"] == spec["given"],
             "%s 的未传播前提与原始给定不一致" % case_id)
        _req(entry.get("param") == parsed["param"]
             and entry.get("witnesses") == parsed["witnesses"],
             "%s param/witnesses 与原始题目不一致" % case_id)
        branches = entry["guarded_branches"]
        _req(isinstance(branches, list), "%s guarded_branches 非法" % case_id)
        _req(entry["status"] == ("guarded_lifts_found" if branches else "unknown"),
             "%s status 与分支记录不一致" % case_id)
        param_int, wits_int = parsed["param_int"], parsed["witnesses_int"]
        sep_list = [_separable(eq, param_int, wits_int)
                    for eq in parsed["eq_polys"]]
        sep_eqs = tuple(sep_list) if all(s is not None for s in sep_list) else None
        sep_ok = sep_eqs is not None
        seen_keys, prep_branches = set(), []
        for branch in branches:
            _req(isinstance(branch, dict) and set(branch) == _BRANCH_FIELDS,
                 "%s 分支记录字段非法或缺失" % case_id)
            k, r = branch["k"], branch["r"]
            _req(type(k) is int and type(r) is int and 0 < r < k,
                 "%s 非法 k/r: %r/%r" % (case_id, k, r))
            cert = branch["certificate"]
            _req(isinstance(cert, dict) and cert.get("k") == k
                 and cert.get("r") == r, "%s 证书 k/r 与分支记录不一致" % case_id)
            _req(branch.get("F") == cert.get("F"),
                 "%s 分支 F 与证书不一致" % case_id)
            cond = cert.get("condition")
            _req(isinstance(cond, dict) and "poly" in cond
                 and branch.get("condition") == cond.get("poly"),
                 "%s 分支 condition 与证书不一致" % case_id)
            _req(branch.get("example") == cert.get("example")
                 and branch.get("perturbation") == cert.get("perturbation"),
                 "%s 分支 example/perturbation 与证书不一致" % case_id)
            checker = branch.get("checker")
            _req(isinstance(checker, dict) and checker.get("status") == "verified",
                 "%s 分支 checker 不是 verified" % case_id)
            cond_key = json.dumps(cond.get("poly"), sort_keys=True)
            if data.get("schema") == "guarded-lifts/2":
                key = (k, r, cond_key)
            else:
                key = (k, r, json.dumps(cert.get("F"), sort_keys=True), cond_key)
            _req(key not in seen_keys, "%s 分支重复: %r" % (case_id, key[:2]))
            seen_keys.add(key)
            g, g_reason = _parse_condition(cond.get("poly"), param_int, wits_int)
            prep_branches.append({"k": k, "r": r, "g": g, "g_reason": g_reason,
                                  "g_raw": cond.get("poly")})
        expected_keys = sorted({(b["k"], b["r"]) for b in prep_branches})
        _req(entry.get("branch_keys_covered") == [[a, b] for a, b in expected_keys],
             "%s branch_keys_covered 与分支记录不一致" % case_id)
        prepared.append({
            "case_id": case_id, "spec": spec, "param": parsed["param"],
            "witnesses": list(parsed["witnesses"]), "param_int": param_int,
            "wits_int": list(wits_int), "eq_polys": parsed["eq_polys"],
            "sep_eqs": sep_eqs if sep_ok else None,
            "branches": prep_branches,
        })
    return prepared


def _rotate(mask, shift, m):
    shift %= m
    if not shift:
        return mask
    full = (1 << m) - 1
    return ((mask << shift) & full) | (mask >> (m - shift))


def _achievable(sep_eqs, gw, m, state_cap):
    """单变量贡献集合 DP：返回 {等式贡献编码: G 部分和bitmask}，超限返回 None。

    按见证逐个扩张：每步状态为各等式中已累加的逐见证项之和（基 m
    编码）与已累加的 G 见证部分和的 bitmask；参数项与常数项在查表
    时按 n 补入。状态数超过 state_cap 时返回 None，调用方须把该
    分支当作全可能，禁止漏算。
    """
    if m == 1:
        return {0: 1}
    ne, nw = len(sep_eqs), len(gw)
    mult = [m ** j for j in range(ne)]
    full_mask = (1 << m) - 1
    dp = {0: 1}
    for wi in range(nw):
        opts = set()
        for x in range(m):
            code = 0
            for j, (_, _, w_terms) in enumerate(sep_eqs):
                s = 0
                for exp, coeff in w_terms[wi]:
                    s += coeff * pow(x, exp, m)
                code += mult[j] * (s % m)
            opts.add((code, (gw[wi] * x) % m))
        ndp = {}
        for code, mask in dp.items():
            digits = [(code // mult[j]) % m for j in range(ne)]
            for o_code, o_shift in opts:
                n_code = 0
                for j in range(ne):
                    n_code += mult[j] * ((digits[j] + (o_code // mult[j]) % m) % m)
                ndp[n_code] = ndp.get(n_code, 0) | _rotate(mask, o_shift, m)
                if len(ndp) > state_cap:
                    return None
        dp = ndp
        if len(dp) == m ** ne and all(v == full_mask for v in dp.values()):
            break  # 已全满：其余见证的平移仍保持全满
    return dp


def _branch_residues(sep_eqs, g, m, dp_cache, state_cap):
    """返回该分支在旧模数 m 下可能的 n 余数集；资源超限返回 None（全可能）。"""
    g0, gn, gw = g
    key = (m, gw)
    if key not in dp_cache:
        dp_cache[key] = _achievable(sep_eqs, gw, m, state_cap)
    dp = dp_cache[key]
    if dp is None:
        return None
    ne = len(sep_eqs)
    out = set()
    for a in range(m):
        code = 0
        for j, (const, p_terms, _) in enumerate(sep_eqs):
            t = -const
            for exp, coeff in p_terms:
                t -= coeff * pow(a, exp, m)
            code += (m ** j) * (t % m)
        gt = (-g0 - gn * a) % m
        if (dp.get(code, 0) >> gt) & 1:
            out.add(a)
    return out


def _poly_terms(poly):
    return tuple((int(c), tuple((ch, mono.count(ch)) for ch in sorted(set(mono))))
                 for mono, c in poly.items())


def _eval_terms(terms, env, m):
    total = 0
    for coeff, factors in terms:
        term = coeff % m
        for ch, exp in factors:
            term = term * pow(env[ch], exp, m) % m
        total = (total + term) % m
    return total


def _brute_residues(eq_polys, g_raw, prep, m, work_cap):
    """朴素枚举全部 (n, 见证) 余数组合；工作量超上限返回 None（跳过对照）。"""
    nw = len(prep["wits_int"])
    if m ** (nw + 1) > work_cap:
        return None
    eq_terms = [_poly_terms(eq) for eq in eq_polys]
    try:
        g_terms = _poly_terms(poly_from_json(g_raw))
    except Exception:
        return None
    if any(c.denominator != 1 for eq in eq_polys for c in eq.values()):
        return None
    out = set()
    for a in range(m):
        for wt in itertools.product(range(m), repeat=nw):
            env = {prep["param_int"]: a}
            env.update(zip(prep["wits_int"], wt))
            if all(_eval_terms(t, env, m) == 0 for t in eq_terms) \
                    and _eval_terms(g_terms, env, m) == 0:
                out.add(a)
                break
    return out


def _candidate_moduli(ks, old_cap, factor_cap, target_cap):
    """目标模数候选：M = lcm(K) * t，t 为 1 或 lcm(K) 素因子的幂（<=factor_cap），

    且每条分支的旧模数 M//K <= old_cap、M <= target_cap，按递增序。
    """
    big_l = 1
    for k in ks:
        big_l = _lcm(big_l, k)
    ts = {1}
    for p in _prime_factors(big_l):
        v = p
        while v <= factor_cap:
            ts.add(v)
            v *= p
    out = []
    for t in sorted(ts):
        M = big_l * t
        if M > target_cap:
            break
        if all(M % k == 0 and M // k <= old_cap for k in ks):
            out.append(M)
    return out


def _compress_ranges(sorted_vals):
    ranges = []
    for v in sorted_vals:
        if ranges and v == ranges[-1][1] + 1:
            ranges[-1][1] = v
        else:
            ranges.append([v, v])
    return ranges


def _analyze_problem(prep, *, old_cap, factor_cap, state_cap, target_cap,
                     brute_work_cap):
    record = {"case_id": prep["case_id"], "param": prep["param"],
              "witnesses": prep["witnesses"],
              "branch_count": len(prep["branches"]),
              "ks": sorted({b["k"] for b in prep["branches"]}),
              "progression": [], "smallest_gap_modulus": None,
              "unreachable_ranges_at_smallest_gap": None,
              "brute_crosschecked_branch_moduli": 0}
    if not prep["branches"]:
        record.update(status="skipped_no_verified_branches",
                      reason="分支表为空：无可分析的已核验分支，不作任何排除")
        return record
    if prep["sep_eqs"] is None:
        record.update(status="skipped_unsupported_equations",
                      reason="旧等式不可分离（如积等式或跨变量单项式），整题拒绝")
        return record
    record["status"] = "no_obstruction_at_tried_moduli"
    record["reason"] = ("已试候选模数下可达集覆盖全部余数（无缺口）；"
                        "该结论仅限所试模数与给定分支表")
    dp_cache = {}
    for M in _candidate_moduli(record["ks"], old_cap, factor_cap, target_cap):
        reachable, limited = set(), 0
        for br in prep["branches"]:
            m = M // br["k"]
            if br["g"] is None:
                residues = None
            else:
                residues = _branch_residues(prep["sep_eqs"], br["g"], m,
                                            dp_cache, state_cap)
                if residues is not None:
                    brute = _brute_residues(prep["eq_polys"], br["g_raw"], prep,
                                            m, brute_work_cap)
                    if brute is not None:
                        record["brute_crosschecked_branch_moduli"] += 1
                        _req(brute == residues,
                             "%s DP 与朴素枚举不一致 (M=%d)" % (prep["case_id"], M))
            if residues is None:  # 资源超限或条件不支持：当全可能
                limited += 1
                reachable.update((br["k"] * a + br["r"]) % M for a in range(m))
            else:
                reachable.update((br["k"] * a + br["r"]) % M for a in residues)
        unreachable = sorted(set(range(M)) - reachable)
        record["progression"].append({
            "target_modulus": M,
            "old_modulus_by_k": [[k, M // k] for k in record["ks"]],
            "reachable_count": len(reachable),
            "unreachable_count": len(unreachable),
            "unreachable_ranges": _compress_ranges(unreachable),
            "resource_limited_branches": limited,
        })
        if unreachable and record["smallest_gap_modulus"] is None:
            record["smallest_gap_modulus"] = M
            record["unreachable_ranges_at_smallest_gap"] = _compress_ranges(unreachable)
    if record["smallest_gap_modulus"] is not None:
        record["status"] = "obstruction_found"
        record["reason"] = ("最小缺口模数见 smallest_gap_modulus；该模数下补集"
                            "余数类不能由给定有条件分支表产出")
    return record


def analyze_archive(data, *, old_cap=64, factor_cap=64, state_cap=65536,
                    target_cap=4096, brute_work_cap=60000,
                    source_verified_by_upstream=False):
    """由源归档数据重算完整障碍摘要（纯函数：不读文件、不信存档结论）。"""
    prepared = _validate_source(data)
    return {
        "schema": SCHEMA,
        "scope": _SCOPE,
        "not_claimed": ("不冒充整题 DISPROVED；可达集为必要条件超集，空缺口"
                        "只表示所试模数无排除，资源超限分支按全可能保守处理"),
        "method": {
            "old_modulus_cap": old_cap,
            "factor_power_cap": factor_cap,
            "state_cap": state_cap,
            "target_modulus_cap": target_cap,
            "brute_work_cap": brute_work_cap,
            "candidate_rule": ("M=lcm(K)*t 递增，t=1 或 lcm(K) 的素因子幂"
                               "(<=factor_power_cap)，且各分支旧模数 M//K"
                               "<=old_modulus_cap"),
            "computation": ("逐分支按单变量贡献集合DP（等式贡献编码+G部分和"
                            "bitmask），同 (m,G见证系数) 缓存复用；工作量"
                            "<=brute_work_cap 的分支-modulus 对另以朴素枚举"
                            "全部 (n,见证) 余数组合对照，须完全一致"),
            "residue_semantics": ("旧等式与 G=0 在 Z/mZ 中的余数存在性；"
                                 "忽略原域下界与给定前提，故可达为超集、"
                                 "补集为相对分支表的真不可达"),
        },
        "source": {"schema": data.get("schema"),
                   "sha256": _canonical_sha256(data),
                   "verified_by_upstream": bool(source_verified_by_upstream),
                   "problem_count": len(prepared)},
        "reproduction": [
            "PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_obstructions "
            "--source <guarded-archive.json> "
            "--out results/invariants/obstructions.json",
            "PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_obstructions "
            "--verify results/invariants/obstructions.json "
            "--source <guarded-archive.json>",
        ],
        "problems": [_analyze_problem(p, old_cap=old_cap, factor_cap=factor_cap,
                                      state_cap=state_cap,
                                      target_cap=target_cap,
                                      brute_work_cap=brute_work_cap)
                     for p in prepared],
    }


def verify_obstruction_archive(source_data, stored):
    """不信任 stored：以 stored.method 记录的上限由源数据全量重算并比较。

    纯函数：源归档的上游证书重验由 CLI 关口负责（见
    _require_verified_source）；此处只要求 stored 如实记录
    verified_by_upstream 为真并据此重算比较。
    """
    _req(isinstance(stored, dict) and stored.get("schema") == SCHEMA,
         "obstructions schema 非法或缺失")
    method, source = stored.get("method"), stored.get("source")
    _req(isinstance(method, dict) and isinstance(source, dict),
         "obstructions method/source 缺失")
    _req(source.get("verified_by_upstream") is True,
         "obstructions 未记录源归档经上游重验（verified_by_upstream）")
    try:
        expected = analyze_archive(
            source_data, old_cap=method["old_modulus_cap"],
            factor_cap=method["factor_power_cap"],
            state_cap=method["state_cap"],
            target_cap=method["target_modulus_cap"],
            brute_work_cap=method["brute_work_cap"],
            source_verified_by_upstream=True)
    except ArchiveError:
        raise
    except Exception as exc:
        raise ArchiveError("重算失败: %s" % exc) from None
    if expected != stored:
        where = next((k for k in stored if expected.get(k) != stored.get(k)),
                     "problems")
        if where == "problems":
            for i, (a, b) in enumerate(zip(expected["problems"],
                                           stored.get("problems") or [])):
                if a != b:
                    keys = [k for k in a if a.get(k) != b.get(k)]
                    where = "problems[%d].%s" % (i, ",".join(keys))
                    break
            else:
                where = "problems 长度"
        raise ArchiveError("存储结果与由源归档重算不一致: %s" % where)
    return True


def _require_verified_source(path):
    """CLI 共享关口：完整重验源归档；模块缺失或重验失败抛 ArchiveError。"""
    try:
        from benchmarks.guarded_lifts import verify_archive
    except ImportError as exc:
        raise ArchiveError(
            "benchmarks.guarded_lifts 不可用，拒绝处理未核验源归档: %s" % exc) from None
    if verify_archive(path) != 0:
        raise ArchiveError("源归档未通过 benchmarks.guarded_lifts.verify_archive 重验")


def _load_json(path, what):
    try:
        return json.loads(Path(path).expanduser().read_text(encoding="utf-8"))
    except Exception as exc:
        raise ArchiveError("无法读取%s JSON: %s" % (what, exc)) from None


def _target_for_out(out_arg):
    out = Path(out_arg).expanduser()
    return out if out.suffix == ".json" else out / "obstructions.json"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", default=None,
                    help="已核验有条件分支归档 guarded_lifts JSON（生产与 --verify 均填写）")
    ap.add_argument("--out", default=None,
                    help="输出目录或 .json 文件；拒绝覆盖已存在数据")
    ap.add_argument("--verify", dest="verify_path", default=None, metavar="JSON",
                    help="读回以往 obstructions JSON 并由源归档重算核对（不能与 --out 同用）")
    ap.add_argument("--old-modulus-cap", type=int, default=64)
    ap.add_argument("--factor-cap", type=int, default=64)
    ap.add_argument("--state-cap", type=int, default=65536)
    ap.add_argument("--target-cap", type=int, default=4096)
    ap.add_argument("--brute-work-cap", type=int, default=60000)
    args = ap.parse_args(argv)
    caps = {"old_cap": args.old_modulus_cap, "factor_cap": args.factor_cap,
            "state_cap": args.state_cap, "target_cap": args.target_cap,
            "brute_work_cap": args.brute_work_cap}
    if args.verify_path and args.out:
        ap.error("--verify 不能与 --out 同时使用")
    if not args.source:
        ap.error("--source 必填：生产与 --verify 均先重验该源归档")
    if not args.verify_path and not args.out:
        ap.error("--out 必填（或使用 --verify）")
    try:
        _require_verified_source(args.source)
    except ArchiveError as exc:
        print("ERROR: %s" % exc, file=sys.stderr)
        return 2
    if args.verify_path:
        try:
            verify_obstruction_archive(_load_json(args.source, "源归档"),
                                       _load_json(args.verify_path, "obstructions"))
        except ArchiveError as exc:
            print("ERROR: %s" % exc, file=sys.stderr)
            return 2
        print("verify-ok: 源归档已重验；由其重新穷尽同余重算与存储结果完全一致")
        return 0
    target = _target_for_out(args.out)
    if target.exists():
        print("ERROR: 输出已存在，拒绝覆盖: %s" % target, file=sys.stderr)
        return 2
    try:
        result = analyze_archive(_load_json(args.source, "源归档"),
                                 source_verified_by_upstream=True, **caps)
    except ArchiveError as exc:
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
    for p in result["problems"]:
        print("[%s] status=%s smallest_gap=%s branches=%d" % (
            p["case_id"], p["status"], p["smallest_gap_modulus"],
            p["branch_count"]), flush=True)
    print("written %s" % target, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
