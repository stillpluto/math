"""通用整数构造递推分支的搜索器（研究性诊断，不作整题结论）。

输入规格为 {"goal": ..., "given": [...], "domain": "natural"|"positive"}。
目标式解析复用项目既有语法层 descent.qformula
（compile_context + parse_formula + parse_given + check_domain + free_vars）：
连续 Exists 见证链、恰一自由参数、多项式等式合取；其余形式
（谓词、不等式、非整系数等式、重复绑定、嵌套量词等）明确拒绝，
不自建 tokenizer/parser。内部搜索用指数元组多项式做带余除法与
正规形匹配，输入等式与输出证书在边界处与既有多项式表示互转
（poly_to_json）。

搜索按“低总次数、低系数绝对值优先”的通用分层进行：
先在一次单项式、系数绝对值≤1、每分量至多两项的池内跑完双半
余项匹配，再在二次单项、系数绝对值≤2的池内尝试（tier 顺序固定，
同一候选跨层去重）。每分量 1/2 项、参数倍率 k=2..6、0<=r<k。

* 可分离方程用 meet-in-the-middle：按贡献在旧等式模下的正规形
  分组索引、余项碰撞配对；
* 含跨见证乘积项的方程用同层回溯枚举；
* natural 域中某见证在每条等式每个单项式均为偶次时，该分量允许
  取绝对值输出，证书以 abs_value 显式标记（正数域不使用）；
* 候选须使变换后各等式能被旧等式整除（给出乘子）且正性成立。

搜索只产生候选证书，最终结论须由独立的 descent.qlift_check 重放；
本模块不导入检查器。时间/枚举预算耗尽时对应分支层记
budget_exceeded 或 not_reached，整体返回 UNKNOWN 语义（无候选），
绝不冒称无解。
"""
from __future__ import annotations

import time
from fractions import Fraction
from itertools import combinations

from descent.qformula import (And, Atom, Exists, check_domain, compile_context,
                              free_vars, parse_formula, parse_given, poly_to_json)

_MAX_TERMS = 4096
_MAX_COEFF = 10 ** 15
TIERS = (("deg1_coeff1", 1, (1, -1)), ("deg2_coeff2", 2, (1, 2, -1, -2)))


class _TooLarge(ValueError):
    pass


class _Deadline(Exception):
    pass


# ---------------- 整系数多项式（指数元组单项式，搜索内部表示） ----------------

def _clean(out):
    return {k: v for k, v in out.items() if v}


def _add_scaled(out, p, weight=1):
    for mono, coeff in p.items():
        nv = out.get(mono, 0) + weight * coeff
        if nv:
            out[mono] = nv
        else:
            out.pop(mono, None)


def _mul(p, q):
    if len(p) * len(q) > _MAX_TERMS:
        raise _TooLarge("乘积项数过大")
    out = {}
    for a, ca in p.items():
        for b, cb in q.items():
            mono = tuple(x + y for x, y in zip(a, b))
            if sum(mono) > 24:
                raise _TooLarge("多项式次数过大")
            out[mono] = out.get(mono, 0) + ca * cb
    out = _clean(out)
    if any(abs(v) > _MAX_COEFF for v in out.values()):
        raise _TooLarge("多项式系数过大")
    return out


def _pow(p, e):
    if not p:
        return {}
    result = {tuple(0 for _ in next(iter(p))): 1}
    base = dict(p)
    while e:
        if e & 1:
            result = _mul(result, base)
        e >>= 1
        if e:
            base = _mul(base, base)
    return result


def _scale(p, c):
    return {k: c * v for k, v in p.items()} if c else {}


def _mono_key(mono):
    return (sum(mono), mono)  # 分次字典序：单项式序


def _divmod(p, divisor):
    """以单一 divisor 的首项消元，返回 (商, 余)；系数不可整除则返回 None。"""
    if not divisor:
        return None
    d_mono, d_coeff = max(divisor.items(), key=lambda kv: _mono_key(kv[0]))
    quotient, remainder = {}, dict(p)
    for _ in range(5000):
        if not remainder:
            break
        r_mono, r_coeff = max(remainder.items(), key=lambda kv: _mono_key(kv[0]))
        if any(r_mono[i] < d_mono[i] for i in range(len(d_mono))):
            break
        if r_coeff % d_coeff:
            return None
        ratio = r_coeff // d_coeff
        t_mono = tuple(r_mono[i] - d_mono[i] for i in range(len(d_mono)))
        _add_scaled(quotient, {t_mono: ratio})
        _add_scaled(remainder, _mul({t_mono: ratio}, divisor), -1)
    else:
        return None
    return quotient, remainder


def _reduce_seq(p, eqs):
    """顺序以各旧等式带余除法，返回 (乘子列表, 余项) 或 None。"""
    mults = []
    cur = dict(p)
    for eq in eqs:
        dm = _divmod(cur, eq)
        if dm is None:
            return None
        mults.append(dm[0])
        cur = dm[1]
    return mults, cur


def _add_dicts(items_a, items_b):
    out = dict(items_a)
    _add_scaled(out, dict(items_b))
    return out


# ---------------- 规格归一与目标式识别（复用既有语法层） ----------------

def _norm_given(given):
    if isinstance(given, str):
        return [ln.strip() for ln in given.splitlines() if ln.strip()]
    if (isinstance(given, (list, tuple)) and len(given) <= 16
            and all(isinstance(g, str) and len(g) <= 512 for g in given)):
        return list(given)
    raise ValueError("given 不合法")


def _norm_problem(problem):
    if not isinstance(problem, dict) or set(problem) != {"goal", "given", "domain"}:
        raise ValueError("问题规格字段不合法")
    if problem.get("domain") not in ("natural", "positive"):
        raise ValueError("仅支持 natural/positive 域")
    if not isinstance(problem["goal"], str) or not (0 < len(problem["goal"]) <= 512):
        raise ValueError("goal 不合法")
    return {"goal": problem["goal"], "given": _norm_given(problem["given"]),
            "domain": problem["domain"]}


def _extract(spec):
    """返回 (原参数名, 原见证名列表, 内部变量序, 指数多项式等式列表)。"""
    encoded_goal, encoded_given, mapping = compile_context(
        spec["goal"], list(spec["given"]))
    goal_f = parse_formula(encoded_goal)
    given_fs = parse_given(encoded_given)
    check_domain(spec["domain"], goal_f, *given_fs)

    witnesses_int = []
    node = goal_f
    while isinstance(node, Exists):
        witnesses_int.append(node.var)
        node = node.body
    if not (1 <= len(witnesses_int) <= 8) or len(set(witnesses_int)) != len(witnesses_int):
        raise ValueError("需要连续 Exists 见证链且不得重复绑定")
    body = node

    atoms = []

    def flatten(f):
        if isinstance(f, And):
            flatten(f.left)
            flatten(f.right)
        else:
            atoms.append(f)

    flatten(body)
    if not (1 <= len(atoms) <= 16):
        raise ValueError("等式条数超出上限")
    eq_statement = []
    for f in atoms:
        if not isinstance(f, Atom) or f.op != "=" or type(f.modulus) is not int \
                or f.modulus != 0:
            raise ValueError("仅支持多项式等式合取")
        if any(v.denominator != 1 for v in f.p.values()):
            raise ValueError("等式必须为整系数多项式")
        eq_statement.append(dict(f.p))

    free = free_vars(goal_f)
    if len(free) != 1:
        raise ValueError("目标式必须恰有一个自由参数")
    param_int = free[0]
    if param_int in witnesses_int:
        raise ValueError("参数与见证变量捕获冲突")
    body_free = set(free_vars(body))
    if param_int not in body_free or set(witnesses_int) - body_free:
        raise ValueError("参数与每个见证都必须出现在等式中")

    inverse = {internal: original for original, internal in mapping.items()}
    if param_int not in inverse or any(w not in inverse for w in witnesses_int):
        raise ValueError("变量映射不完整")
    variables = [param_int] + witnesses_int
    index = {v: i for i, v in enumerate(variables)}
    eqs = []
    for poly in eq_statement:
        out = {}
        for mono_str, coeff in poly.items():
            exp = [0] * len(variables)
            for ch in mono_str:
                exp[index[ch]] += 1
            out[tuple(exp)] = int(coeff)
        eqs.append(out)
    return inverse[param_int], [inverse[w] for w in witnesses_int], variables, eqs


# ---------------- 搜索主体 ----------------

class _Search:
    def __init__(self, spec, *, deadline, enum_budget, stats, k_max):
        self.spec = spec
        self.deadline = deadline
        self.enum_budget = enum_budget
        self.stats = stats
        self.k_max = k_max
        self.param, self.witnesses, self.variables, self.eqs = _extract(spec)
        self.m = len(self.witnesses)
        self.n = len(self.variables)
        if self.m > 6:
            raise ValueError("见证变量过多，超出本次搜索预算范围")
        self.zero = (0,) * self.n
        self.offset = 0 if spec["domain"] == "natural" else 1
        self.tiers = [{"name": name, "pools": self._make_pools(max_degree, coeffs)}
                      for name, max_degree, coeffs in TIERS]
        self.separable = all(
            sum(1 for e in mono[1:] if e) <= 1
            for eq in self.eqs for mono in eq)
        # 通用符号对称：该见证在每条等式每个单项式中均为偶次
        self.even_witnesses = tuple(
            all(mono[i + 1] % 2 == 0 for eq in self.eqs for mono in eq)
            for i in range(self.m))
        self._seen = set()
        self._tick_count = 0
        self.coverage = {}
        stats["coverage"] = []
        for tier in self.tiers:
            for total_terms in range(self.m, 2 * self.m + 1):
                for k in range(2, k_max + 1):
                    for r in range(k):
                        entry = {"tier": tier["name"], "total_terms": total_terms,
                                 "k": k, "r": r, "status": "not_reached"}
                        stats["coverage"].append(entry)
                        self.coverage[(tier["name"], total_terms, k, r)] = entry

    # -- 候选池（按 tier）：单项/双项，正系数与低次单项优先 --
    def _make_pools(self, max_degree, coeff_order):
        n = self.n
        monos = [self.zero]
        for i in range(n):
            mono = [0] * n
            mono[i] = 1
            monos.append(tuple(mono))
        if max_degree >= 2:
            for i in range(n):
                for j in range(i, n):
                    mono = [0] * n
                    mono[i] += 1
                    mono[j] += 1
                    monos.append(tuple(mono))

        def order_key(mono):
            deg = sum(mono)
            deg_rank = {1: 0, 2: 1, 0: 2}[deg]
            return (mono[0] > 0, deg_rank, tuple(-e for e in mono))

        monos.sort(key=order_key)
        pool1 = [tuple(sorted(((mono, c),))) for mono in monos for c in coeff_order]
        pool2 = []
        for m1, m2 in combinations(monos, 2):
            for c1 in coeff_order:
                for c2 in coeff_order:
                    pool2.append(tuple(sorted(((m1, c1), (m2, c2)))))
        return {1: pool1, 2: pool2}

    def _tick(self):
        self._tick_count += 1
        if self._tick_count % 256 == 0 and time.monotonic() >= self.deadline:
            raise _Deadline

    def _set_status(self, tier_name, total_terms, k, r, status):
        self.coverage[(tier_name, total_terms, k, r)]["status"] = status

    def _status(self, tier_name, total_terms, k, r):
        return self.coverage[(tier_name, total_terms, k, r)]["status"]

    def _to_json(self, poly):
        statement = {}
        for mono, coeff in poly.items():
            letters = "".join(self.variables[i] * e for i, e in enumerate(mono) if e)
            statement["".join(sorted(letters))] = Fraction(coeff)
        return poly_to_json(statement)

    def _param_sub(self, k, r):
        sub = {}
        unit = [0] * self.n
        unit[0] = 1
        sub[tuple(unit)] = k
        if r:
            sub[self.zero] = r
        return sub

    def _shifted_positive(self, poly):
        shifted = {}
        for mono, coeff in poly.items():
            term = {self.zero: coeff}
            for i, e in enumerate(mono):
                if not e:
                    continue
                unit = [0] * self.n
                unit[i] = 1
                base = {tuple(unit): 1}
                if self.offset:
                    base[self.zero] = self.offset
                term = _mul(term, _pow(base, e))
            _add_scaled(shifted, term)
        if any(v < 0 for v in shifted.values()):
            return False
        return self.spec["domain"] == "natural" or shifted.get(self.zero, 0) > 0

    def _positivity_proof(self, f_poly, witness_index):
        zeros = [{} for _ in self.eqs]
        if self._shifted_positive(f_poly):
            return {"poly": self._to_json(f_poly), "multipliers": zeros,
                    "abs_value": False}
        red = _reduce_seq(f_poly, self.eqs)
        if red is not None and self._shifted_positive(red[1]):
            return {"poly": self._to_json(red[1]),
                    "multipliers": [self._to_json(q) for q in red[0]],
                    "abs_value": False}
        # 通用符号对称：仅 natural 域且该见证在每条等式中均为偶次
        if self.offset == 0 and self.even_witnesses[witness_index]:
            return {"poly": self._to_json(f_poly), "multipliers": zeros,
                    "abs_value": True}
        return None

    def _substituted(self, eq, f_polys, param_sub):
        cache = {}
        out = {}
        for mono, coeff in eq.items():
            term = {self.zero: coeff}
            exps = [(0, mono[0], param_sub)] + [
                (i + 1, mono[i + 1], f_polys[i]) for i in range(self.m)]
            for key, e, base in exps:
                if not e:
                    continue
                ck = (key, e)
                if ck not in cache:
                    cache[ck] = _pow(base, e)
                term = _mul(term, cache[ck])
            _add_scaled(out, term)
        return out

    def _make_cert(self, f_items, k, r):
        dedupe_key = (k, r, tuple(f_items))
        if dedupe_key in self._seen:
            return None
        self._seen.add(dedupe_key)
        f_polys = [dict(items) for items in f_items]
        param_sub = self._param_sub(k, r)
        mults = []
        try:
            for eq in self.eqs:
                sub = self._substituted(eq, f_polys, param_sub)
                red = _reduce_seq(sub, self.eqs)
                if red is None or red[1]:
                    return None
                mults.append(red[0])
        except _TooLarge:
            return None
        self.stats["equation_candidates"] = self.stats.get("equation_candidates", 0) + 1
        positivity = []
        for idx, f_poly in enumerate(f_polys):
            try:
                proof = self._positivity_proof(f_poly, idx)
            except _TooLarge:
                return None
            if proof is None:
                return None
            positivity.append(proof)
        return {
            "kind": "conditional_lift",
            "problem": {"goal": self.spec["goal"], "given": list(self.spec["given"]),
                        "domain": self.spec["domain"]},
            "param": self.param,
            "witnesses": list(self.witnesses),
            "k": k, "r": r,
            "F": [self._to_json(f) for f in f_polys],
            "multipliers": [[self._to_json(q) for q in row] for row in mults],
            "positivity": positivity,
            "external_premises_not_propagated": list(self.spec["given"]),
            "conclusion": "conditional_lift",
        }

    def branch(self, tier, total_terms, k, r):
        if self.separable:
            yield from self._branch_separable(tier, total_terms, k, r)
        else:
            yield from self._branch_general(tier, total_terms, k, r)

    # -- 枚举计数（生成前精确计数，超预算直接跳过该层） --
    def _half_count(self, pools, indices, total_terms):
        cap = self.enum_budget + 1

        def rec(pos, rem):
            if pos == len(indices):
                return 1 if rem == 0 else 0
            left_after = len(indices) - pos - 1
            total = 0
            for tc in (1, 2):
                rest = rem - tc
                if rest < left_after or rest > 2 * left_after:
                    continue
                sub = rec(pos + 1, rest)
                if sub:
                    total += len(pools[tc]) * sub
                    if total >= cap:
                        return cap
            return total

        return rec(0, total_terms)

    def _half_assignments(self, pools, indices, total_terms):
        def rec(pos, rem, prefix):
            if pos == len(indices):
                if rem == 0:
                    yield tuple(prefix)
                return
            left_after = len(indices) - pos - 1
            for tc in (1, 2):
                rest = rem - tc
                if rest < left_after or rest > 2 * left_after:
                    continue
                for item in pools[tc]:
                    prefix.append(item)
                    yield from rec(pos + 1, rest, prefix)
                    prefix.pop()

        yield from rec(0, total_terms, [])

    # -- 可分离情形：贡献正规形 meet-in-the-middle --
    def _component_vec(self, i, f_items, cache, param_sub):
        key = (i, f_items)
        if key in cache:
            return cache[key]
        f_poly = dict(f_items)
        vec = []
        for eq in self.eqs:
            raw = {}
            for mono, coeff in eq.items():
                support = [j for j in range(self.m) if mono[j + 1]]
                if support != [i]:
                    continue
                term = _mul(_pow(param_sub, mono[0]), _pow(f_poly, mono[i + 1]))
                _add_scaled(raw, _scale(term, coeff))
            if raw:
                red = _reduce_seq(raw, self.eqs)
                rem = red[1] if red is not None else raw
            else:
                rem = {}
            vec.append(tuple(sorted(rem.items())))
        cache[key] = tuple(vec)
        return cache[key]

    def _base_vec(self, param_sub):
        vec = []
        for eq in self.eqs:
            raw = {}
            for mono, coeff in eq.items():
                if any(mono[j + 1] for j in range(self.m)):
                    continue
                _add_scaled(raw, _scale(_pow(param_sub, mono[0]), coeff))
            if raw:
                red = _reduce_seq(raw, self.eqs)
                rem = red[1] if red is not None else raw
            else:
                rem = {}
            vec.append(tuple(sorted(rem.items())))
        return tuple(vec)

    def _normalize_vec(self, vec):
        out = []
        for part in vec:
            red = _reduce_seq(dict(part), self.eqs)
            rem = red[1] if red is not None else dict(part)
            out.append(tuple(sorted(rem.items())))
        return tuple(out)

    def _assignment_vec(self, assign, indices, cache, param_sub):
        sums = [{} for _ in self.eqs]
        for idx_pos, i in enumerate(indices):
            comp = self._component_vec(i, assign[idx_pos], cache, param_sub)
            for j in range(len(self.eqs)):
                _add_scaled(sums[j], dict(comp[j]))
        return self._normalize_vec(tuple(tuple(sorted(s.items())) for s in sums))

    def _branch_separable(self, tier, total_terms, k, r):
        pools = tier["pools"]
        tier_name = tier["name"]
        param_sub = self._param_sub(k, r)
        try:
            if self.m == 1:
                for f_items in pools[total_terms]:
                    self._tick()
                    cert = self._make_cert((f_items,), k, r)
                    if cert is not None:
                        yield cert
                self._set_status(tier_name, total_terms, k, r, "complete")
                return
            cache = {}
            base_vec = self._base_vec(param_sub)
            left_idx = list(range(self.m // 2))
            right_idx = list(range(self.m // 2, self.m))
            for t_left in range(max(len(left_idx), total_terms - 2 * len(right_idx)),
                                min(2 * len(left_idx), total_terms - len(right_idx)) + 1):
                t_right = total_terms - t_left
                if (self._half_count(pools, left_idx, t_left)
                        + self._half_count(pools, right_idx, t_right) > self.enum_budget):
                    self._set_status(tier_name, total_terms, k, r, "budget_exceeded")
                    return
                right_dict = {}
                for assign_r in self._half_assignments(pools, right_idx, t_right):
                    self._tick()
                    vec_r = self._assignment_vec(assign_r, right_idx, cache, param_sub)
                    right_dict.setdefault(vec_r, []).append(assign_r)
                for assign_l in self._half_assignments(pools, left_idx, t_left):
                    self._tick()
                    vec_l = self._assignment_vec(assign_l, left_idx, cache, param_sub)
                    combined = self._normalize_vec(tuple(
                        tuple(sorted(_add_dicts(base_vec[j], vec_l[j]).items()))
                        for j in range(len(self.eqs))))
                    needed = tuple(tuple(sorted((mono, -c) for mono, c in part))
                                     for part in combined)
                    for assign_r in right_dict.get(needed, ()):
                        cert = self._make_cert(assign_l + assign_r, k, r)
                        if cert is not None:
                            yield cert
            self._set_status(tier_name, total_terms, k, r, "complete")
        except _Deadline:
            self._set_status(tier_name, total_terms, k, r, "deadline")
        except _TooLarge:
            self._set_status(tier_name, total_terms, k, r, "budget_exceeded")

    # -- 含跨项情形：同层回溯枚举 --
    def _branch_general(self, tier, total_terms, k, r):
        pools = tier["pools"]
        tier_name = tier["name"]
        if self._half_count(pools, list(range(self.m)), total_terms) > self.enum_budget:
            self._set_status(tier_name, total_terms, k, r, "budget_exceeded")
            return

        def rec(pos, rem, prefix):
            if pos == self.m:
                if rem == 0:
                    cert = self._make_cert(tuple(prefix), k, r)
                    if cert is not None:
                        yield cert
                return
            left_after = self.m - pos - 1
            for tc in (1, 2):
                rest = rem - tc
                if rest < left_after or rest > 2 * left_after:
                    continue
                for item in pools[tc]:
                    self._tick()
                    prefix.append(item)
                    yield from rec(pos + 1, rest, prefix)
                    prefix.pop()

        try:
            yield from rec(0, total_terms, [])
            self._set_status(tier_name, total_terms, k, r, "complete")
        except _Deadline:
            self._set_status(tier_name, total_terms, k, r, "deadline")


def iter_candidates(problem, *, time_budget_s=10.0, enum_budget=25000,
                    max_per_branch_layer=6, max_total_candidates=256,
                    k_max=6, stats=None):
    """按确定性顺序产生候选证书；stats 字典在迭代中被原地更新。"""
    if stats is None:
        stats = {}
    start = time.monotonic()
    stats.update({"status": "running", "candidates_yielded": 0,
                  "equation_candidates": 0, "coverage": [],
                  "time_budget_s": time_budget_s, "enum_budget": enum_budget})
    try:
        if not (time_budget_s > 0) or enum_budget <= 0 or k_max < 2:
            raise ValueError("预算参数不合法")
        spec = _norm_problem(problem)
        search = _Search(spec, deadline=start + float(time_budget_s),
                         enum_budget=int(enum_budget), stats=stats, k_max=int(k_max))
    except Exception as exc:
        stats.update({"status": "unsupported", "reason": str(exc)[:300],
                      "elapsed_s": round(time.monotonic() - start, 3)})
        return
    stats.update({"param": search.param, "witnesses": list(search.witnesses),
                  "tiers": [t["name"] for t in search.tiers]})
    total = 0
    try:
        stop = False
        for tier in search.tiers:
            if stop:
                break
            for total_terms in range(search.m, 2 * search.m + 1):
                if stop:
                    break
                for k in range(2, int(k_max) + 1):
                    if stop:
                        break
                    for r in range(k):
                        if time.monotonic() >= search.deadline:
                            stats["status"] = "deadline"
                            stop = True
                            break
                        yielded = 0
                        gen = search.branch(tier, total_terms, k, r)
                        for cert in gen:
                            yielded += 1
                            total += 1
                            stats["candidates_yielded"] = total
                            yield cert
                            if yielded >= max_per_branch_layer:
                                search._set_status(tier["name"], total_terms, k, r,
                                                   "candidate_cap")
                                gen.close()
                                break
                            if total >= max_total_candidates:
                                search._set_status(tier["name"], total_terms, k, r,
                                                   "candidate_cap")
                                gen.close()
                                stop = True
                                break
                        if search._status(tier["name"], total_terms, k, r) == "deadline":
                            stats["status"] = "deadline"
                            stop = True
                            break
                        if stop:
                            break
        if stats["status"] == "running":
            stats["status"] = "deadline" if time.monotonic() >= search.deadline else "complete"
    finally:
        stats["elapsed_s"] = round(time.monotonic() - start, 3)


def search_lifts(problem, **budgets):
    """收集候选并返回诊断结果；无候选时 status 为 unknown（不表示无解）。"""
    stats = {}
    candidates = []
    try:
        for cert in iter_candidates(problem, stats=stats, **budgets):
            candidates.append(cert)
    except Exception as exc:
        stats.update({"status": "error", "reason": str(exc)[:300]})
    if stats.get("status") == "unsupported" or stats.get("status") == "error":
        status = stats["status"]
    elif candidates:
        status = "candidates_found"
    else:
        status = "unknown"
    return {"status": status, "candidates": candidates, "stats": stats}
