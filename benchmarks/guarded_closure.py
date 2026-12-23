"""实测现有四平方和 guarded 分支表在固定符号/重排模型下的状态转移图。

只读 results/invariants/guarded_lifts.json 中 main-10 的已归档分支，
不重新搜索、不查询其他任务。每个分支的源状态是其唯一附加条件
G(w)=0（实测确认：不含参数 n、次数<=1、仿射形式只含见证）；
候选目标状态取表中全部不同守卫（规范化等式）加无条件状态。
对每个分支枚举输出坐标的固定置换与符号 (perm, signs)，用像超平面
的规范化方程做快速匹配，再由 descent.qguard_closure 对每条候选边
完整复核：整个源超平面上的恒等式 Q(F(w))=kQ(w)+r 与目标包含成立。

用法（仓库根目录）：
  python3 -B -m benchmarks.guarded_closure [--out results/four/closure.json]
输出确定性排序的 JSON 至 results/four/closure.json；
候选边与逐边复核不一致时记录在案。
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from descent.qguard_closure import (affine_minimum, apply_signed_permutation,
                                    check_transition, parametrize,
                                    signed_permutations)
from descent.qlift_check import _parse_problem

DIM = 4
IDENTITY = tuple(tuple(Fraction(1) if i == j else Fraction(0)
                       for j in range(DIM)) for i in range(DIM))


def _normalize_equation(values):
    """(coeffs..., rhs) -> primitive int tuple，首个非零系数为正。"""
    scale = 1
    for v in values:
        scale = scale * v.denominator // math.gcd(scale, v.denominator)
    ints = [int(v * scale) for v in values]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if g > 1:
        ints = [v // g for v in ints]
    for v in ints[:-1]:
        if v:
            if v < 0:
                ints = [-x for x in ints]
            break
    return tuple(ints)


def _as_fraction(value):
    if type(value) is int:
        return Fraction(value)
    return Fraction(value)


def _affine_row(poly, witnesses_int):
    """从证书多项式字典提取仿射行 (coeffs, const)；非仿射立即报错。"""
    coeffs = [Fraction(0)] * DIM
    const = Fraction(0)
    for mono, coeff in poly.items():
        value = _as_fraction(coeff)
        if mono == "":
            const += value
        elif len(mono) == 1 and mono in witnesses_int:
            coeffs[witnesses_int.index(mono)] += value
        else:
            raise ValueError("非见证仿射单项式: %r" % (mono,))
    return tuple(coeffs), const


def _sccs(nodes, edges):
    """Kosaraju（迭代版），edges 为 (u,v) 键对列表。"""
    adj = {n: [] for n in nodes}
    radj = {n: [] for n in nodes}
    for u, v in edges:
        adj[u].append(v)
        radj[v].append(u)
    seen = set()
    order = []
    for start in nodes:
        if start in seen:
            continue
        stack = [(start, 0)]
        while stack:
            node, state = stack.pop()
            if state == 0:
                if node in seen:
                    continue
                seen.add(node)
                stack.append((node, 1))
                for nb in adj[node]:
                    if nb not in seen:
                        stack.append((nb, 0))
            else:
                order.append(node)
    comps = []
    assigned = set()
    for start in reversed(order):
        if start in assigned:
            continue
        comp = []
        stack = [start]
        assigned.add(start)
        while stack:
            node = stack.pop()
            comp.append(node)
            for nb in radj[node]:
                if nb not in assigned:
                    assigned.add(nb)
                    stack.append(nb)
        comps.append(sorted(comp))
    return comps


def _longest_path(nodes, edges):
    """DAG 最长有向路径边数（有环时返回 None）。"""
    adj = {n: [] for n in nodes}
    indeg = {n: 0 for n in nodes}
    for u, v in edges:
        adj[u].append(v)
        indeg[v] += 1
    queue = [n for n in nodes if indeg[n] == 0]
    dist = {n: 0 for n in nodes}
    done = 0
    while queue:
        node = queue.pop()
        done += 1
        for nb in adj[node]:
            dist[nb] = max(dist[nb], dist[node] + 1)
            indeg[nb] -= 1
            if indeg[nb] == 0:
                queue.append(nb)
    return max(dist.values()) if done == len(nodes) else None


def measure(archive_path):
    data = json.loads(Path(archive_path).read_text(encoding="utf-8"))
    entry = next(p for p in data["problems"] if p["case_id"] == "main-10")
    spec = entry["problem"]
    parsed = _parse_problem(spec)
    witnesses_int = parsed["witnesses_int"]
    branches = entry["guarded_branches"]

    # ---- 状态节点：规范化守卫等式 ----
    nodes = {}
    guard_of_branch = []
    for idx, branch in enumerate(branches):
        cert = branch["certificate"]
        if cert["witnesses"] != parsed["witnesses"]:
            raise ValueError("分支 %d witnesses 与原题解析不一致" % idx)
        coeffs, const = _affine_row(cert["condition"]["poly"], witnesses_int)
        rhs = -const
        key = _normalize_equation([*coeffs, rhs])
        guard_of_branch.append(key)
        if key not in nodes:
            nodes[key] = {
                "key": list(key),
                "display": branch["condition_display"],
                "coeffs": [str(v) for v in coeffs],
                "rhs": str(rhs),
                "branch_indices": [],
            }
        nodes[key]["branch_indices"].append(idx)
    for node in nodes.values():
        eq = [(tuple(Fraction(v) for v in node["coeffs"]), Fraction(node["rhs"]))]
        info = affine_minimum(eq, DIM, IDENTITY)
        node["dimension"] = info["dimension"]
        node["minimum_Q"] = (None if info["minimum"] is None
                             else str(info["minimum"]))
        node["stationary_point"] = (None if info["stationary_point"] is None
                                    else [str(v) for v in info["stationary_point"]])
    node_keys = sorted(nodes)

    edges = []
    discrepancies = []
    unsigned_verified = 0
    fallback_branches = []
    t0 = time.monotonic()
    for idx, branch in enumerate(branches):
        cert = branch["certificate"]
        rows = [_affine_row(poly, witnesses_int) for poly in cert["F"]]
        matrix = tuple(row[0] for row in rows)
        offset = tuple(row[1] for row in rows)
        k, r = cert["k"], cert["r"]
        src_node = nodes[guard_of_branch[idx]]
        src_eq = [(tuple(Fraction(v) for v in src_node["coeffs"]),
                   Fraction(src_node["rhs"]))]
        base_check = check_transition(src_eq, [], matrix, offset, k, r, IDENTITY)
        if base_check["status"] != "verified":
            discrepancies.append({"branch": idx, "stage": "unsigned_identity",
                                  "reason": base_check["reason"]})
            continue
        unsigned_verified += 1

        # 像超平面（仿射源维数须为 DIM-1；否则走通用回退枚举）
        param = parametrize(src_eq, DIM)
        particular, basis = param
        image_point = tuple(
            sum(matrix[i][j] * particular[j] for j in range(DIM)) + offset[i]
            for i in range(DIM))
        image_basis = [tuple(
            sum(matrix[i][j] * vec[j] for j in range(DIM)) for i in range(DIM))
            for vec in basis]
        normal_param = parametrize([(vec, Fraction(0)) for vec in image_basis], DIM)
        use_hash = (len(basis) == DIM - 1 and normal_param is not None
                    and len(normal_param[1]) == 1)
        if use_hash:
            normal = normal_param[1][0]
            image_rhs = sum(normal[i] * image_point[i] for i in range(DIM))
            candidates = []
            for perm, signs in signed_permutations(DIM):
                v_image = tuple(signs[i] * normal[perm[i]] for i in range(DIM))
                key = _normalize_equation([*v_image, image_rhs])
                if key in nodes:
                    candidates.append((key, perm, signs))
        else:
            fallback_branches.append(idx)
            candidates = []
            for perm, signs in signed_permutations(DIM):
                mp, tp = apply_signed_permutation(matrix, offset, perm, signs)
                for key in node_keys:
                    tgt = nodes[key]
                    coeffs = tuple(Fraction(v) for v in tgt["coeffs"])
                    rhs = Fraction(tgt["rhs"])
                    form = tuple(
                        sum(coeffs[i] * mp[i][j] for i in range(DIM))
                        for j in range(DIM))
                    const_val = (sum(coeffs[i] * tp[i] for i in range(DIM)) - rhs)
                    at = sum(form[j] * particular[j] for j in range(DIM)) + const_val
                    if at == 0 and all(
                            sum(form[j] * vec[j] for j in range(DIM)) == 0
                            for vec in basis):
                        candidates.append((key, perm, signs))

        for key, perm, signs in candidates:
            mp, tp = apply_signed_permutation(matrix, offset, perm, signs)
            tgt = nodes[key]
            tgt_eq = [(tuple(Fraction(v) for v in tgt["coeffs"]),
                       Fraction(tgt["rhs"]))]
            full = check_transition(src_eq, tgt_eq, mp, tp, k, r, IDENTITY)
            record = {
                "branch": idx,
                "source_display": src_node["display"],
                "target_display": tgt["display"],
                "source_key": list(guard_of_branch[idx]),
                "target_key": list(key),
                "k": k, "r": r,
                "perm": list(perm), "signs": list(signs),
                "full_check": full["status"],
            }
            if full["status"] == "verified":
                edges.append(record)
            else:
                discrepancies.append({**record, "stage": "full_recheck",
                                      "reason": full["reason"]})
    elapsed = round(time.monotonic() - t0, 3)

    verified_pairs = sorted({(tuple(e["source_key"]), tuple(e["target_key"]))
                             for e in edges})
    comps = _sccs(node_keys, verified_pairs)
    self_loops = sorted({s for s, t in verified_pairs if s == t})
    has_cycle = any(len(c) > 1 for c in comps) or bool(self_loops)
    outdeg = {}
    indeg = {}
    for s, t in verified_pairs:
        # s/t 是规范化等式的整数元组（可哈希）；切勿用 list 作键。
        outdeg[s] = outdeg.get(s, 0) + 1
        indeg[t] = indeg.get(t, 0) + 1
    min_values = sorted({v["minimum_Q"] for v in nodes.values()},
                        key=lambda s: Fraction(s))
    return {
        "schema": "four-closure-measure/1",
        "source_archive": "results/invariants/guarded_lifts.json",
        "case": "main-10",
        "scope": ("固定输出置换与符号的仿射映射、整源超平面恒等、"
                  "单守卫状态（表中全部60个不同守卫）；无条件目标状态不计入守卫图。"
                  "这是任务限定的充分模型，abs随点变号的分支不在此枚举内。"),
        "method": ("每分支先以 qguard_closure 复核无符号映射在源超平面上恒等；"
                   "再枚举384种固定置换/符号，以像超平面规范化方程匹配目标守卫；"
                   "候选边逐条由 check_transition 完整复核后才计入。"),
        "branches_total": len(branches),
        "unsigned_identity_verified": unsigned_verified,
        "distinct_guard_states": len(nodes),
        "guard_states": [nodes[k] for k in node_keys],
        "minimum_Q_values": min_values,
        "guard_states_min_Q_zero": sum(
            1 for v in nodes.values() if v["minimum_Q"] == "0"),
        "candidate_edges_verified": len(edges),
        "distinct_state_pairs": len(verified_pairs),
        "edges": edges,
        "discrepancies": discrepancies,
        "fallback_hash_branches": fallback_branches,
        "graph": {
            "nodes": len(node_keys),
            "pairs": [[list(s), list(t)] for s, t in verified_pairs],
            "self_loops": [list(s) for s in self_loops],
            "scc_sizes": sorted((len(c) for c in comps), reverse=True),
            "has_directed_cycle": has_cycle,
            "longest_path_edges": (None if has_cycle
                                   else _longest_path(node_keys, verified_pairs)),
            "outdegree_by_display": {
                nodes[s]["display"]: c
                for s, c in sorted(outdeg.items(),
                                   key=lambda kv: nodes[kv[0]]["display"])},
            "indegree_by_display": {
                nodes[t]["display"]: c
                for t, c in sorted(indeg.items(),
                                   key=lambda kv: nodes[kv[0]]["display"])},
        },
        "elapsed_s": elapsed,
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", default=str(ROOT / "results/four/closure.json"))
    ap.add_argument("--archive", default=str(ROOT / "results/invariants/guarded_lifts.json"))
    args = ap.parse_args(argv)
    result = measure(args.archive)
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, ensure_ascii=False, sort_keys=True,
                              indent=1) + "\n", encoding="utf-8")
    g = result["graph"]
    print("branches=%d unsigned_verified=%d states=%d edges_verified=%d "
          "pairs=%d cycle=%s longest=%s elapsed=%.3fs written=%s" % (
              result["branches_total"], result["unsigned_identity_verified"],
              result["distinct_guard_states"], result["candidate_edges_verified"],
              result["distinct_state_pairs"], g["has_directed_cycle"],
              g["longest_path_edges"], result["elapsed_s"], out), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
