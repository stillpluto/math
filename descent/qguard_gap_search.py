"""“最后一步遗漏”证书的生成器（LLM 引导的候选参数搜索；不拥有证明权）。

生成器与核验器分工：本模块只按 descent.qguard_gap_check 中同一
数学恒等式派生每步的 (u, delta)，搜索有限模证书与下降族证书的
参数；每个候选参数在返回前都调用独立核验器
descent.qguard_gap_check.verify 完整重放，未通过者丢弃并继续。
找不到证书只返回 diagnostics（status=unknown），不作“无障碍”
或原命题真伪的结论。搜索不按题号、具体数值或已知缺口硬编码：
素数、alpha、单位类、模数与阈值全部由表的 K、D 与派生的
u/delta 经有界枚举得到。

搜索范围（有界，超界即 UNKNOWN）：
- descent_family：p 取 2、3、5 与表内 K/D 的素因子（<=13）；
  B=lcm(K)（过大则放弃）；alpha 穷尽 [0,B)；单位模 U=p^e
  (e<=4, U<=128)、mu 穷尽与 p 互素的剩余；下降指数 E 取
  使小模引理成立的第一个 E in {2,3,4}；constant_modulus 的
  E 与 descent_zero 的 final exponent 使 p^E <= 256。
- finite_modulus：L = B * p^e（p 为 B 的素因子或 <=5 的素数）
  按递增序，上限由参数给出；逐 L 计算可达余数补集。
"""
from __future__ import annotations

import itertools
from math import gcd

from descent.qguard_gap_check import canonical_sha256, parse_table, verify, vp_int

_MAX_ENUM = 2_000_000
_MAX_RESIDUE_MOD = 256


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
    return sorted(out)


def _is_prime(p):
    if p < 2:
        return False
    q = 2
    while q * q <= p:
        if p % q == 0:
            return False
        q += 1 if q == 2 else 2
    return True


def _ceil_div(a, b):
    return -((-a) // b)


class _Searcher:
    def __init__(self, parsed):
        self.coeffs = parsed["coeffs"]
        self.steps = parsed["steps"]
        self._exists_cache = {}
        self._lemma_cache = {}

    def exists(self, step_index, lin, q_targets, lin_target, m):
        key = (step_index, tuple(lin), frozenset(q % m for q in q_targets),
               lin_target % m, m)
        if key in self._exists_cache:
            return self._exists_cache[key]
        coeffs = self.coeffs
        n = len(coeffs)
        q_targets = {q % m for q in q_targets}
        lin_target %= m
        result = False
        if m == 1:
            result = 0 in q_targets and lin_target == 0
        else:
            half = n // 2
            if m ** half <= _MAX_ENUM and m ** (n - half) <= _MAX_ENUM:
                def enum_half(idxs):
                    out = []
                    ranges = [range(m)] * len(idxs)
                    for tup in itertools.product(*ranges):
                        q = l = 0
                        for pos, x in zip(idxs, tup):
                            q = (q + coeffs[pos] * x * x) % m
                            l = (l + lin[pos] * x) % m
                        out.append((q, l))
                    return out
                first = set(enum_half(range(half)))
                for q, l in enum_half(range(half, n)):
                    if any(((qt - q) % m, (lin_target - l) % m) in first
                           for qt in q_targets):
                        result = True
                        break
            else:
                result = True  # 超限保守当作可达，禁止据此排除
        self._exists_cache[key] = result
        return result

    def descent_lemma(self, p, exp):
        key = (p, exp)
        if key not in self._lemma_cache:
            m = p ** exp
            n = len(self.coeffs)
            if m ** n > _MAX_ENUM:
                self._lemma_cache[key] = None
            else:
                ok = True
                for tup in itertools.product(range(m), repeat=n):
                    if sum(self.coeffs[i] * x * x
                           for i, x in enumerate(tup)) % m == 0 \
                            and any(x % p for x in tup):
                        ok = False
                        break
                self._lemma_cache[key] = ok
        return self._lemma_cache[key]

    def reachable_residues(self, step, L):
        """该步在目标模 L 下可达的余数集（DP 按变量推进 (Q, 线性) 状态）。"""
        K, r = step["K"], step["r"]
        m = L // K
        coeffs = self.coeffs
        lin = [2 * ui for ui in step["u"]]
        target_lin = step["delta"] % m
        if m == 1:
            return {r % L}
        full = (1 << m) - 1
        dp = [0] * m
        dp[0] = 1
        for i in range(len(coeffs)):
            opts = {(coeffs[i] * x * x % m, lin[i] * x % m) for x in range(m)}
            ndp = [0] * m
            for q in range(m):
                mask = dp[q]
                if not mask:
                    continue
                for dq, dl in opts:
                    nq = (q + dq) % m
                    if dl:
                        rotated = ((mask << dl) & full) | (mask >> (m - dl))
                    else:
                        rotated = mask
                    ndp[nq] |= rotated
            dp = ndp
        out = set()
        for q in range(m):
            if (dp[q] >> target_lin) & 1:
                out.add((K * q + r) % L)
        return out


def make_certificate(table, kind, params):
    return {"schema": "guarded-gap-certificate/1", "kind": kind,
            "table": table, "table_sha256": canonical_sha256(table),
            "params": params}


def _parse_or_none(table):
    try:
        return parse_table(table), None
    except Exception as exc:
        return None, str(exc)[:300]


def search_descent(table, *, primes=None, max_base=720):
    """搜索下降族证书；返回 (certificate 或 None, diagnostics)。"""
    parsed, err = _parse_or_none(table)
    if parsed is None:
        return None, {"status": "unsupported_table", "reason": err,
                      "candidates_tried": 0}
    steps = parsed["steps"]
    B = 1
    for st in steps:
        B = _lcm(B, st["K"])
    if B > max_base:
        return None, {"status": "unsupported_base_too_large", "reason": "lcm(K)=%d" % B,
                      "candidates_tried": 0}
    if primes is None:
        cand = {2, 3, 5}
        for st in steps:
            cand.update(_prime_factors(st["K"]))
        for d in parsed["coeffs"]:
            cand.update(_prime_factors(d))
        primes = sorted(p for p in cand if p <= 13 and _is_prime(p))
    searcher = _Searcher(parsed)
    coeffs = parsed["coeffs"]
    tried = 0
    failures = {}
    for p in primes:
        edesc = None
        for E in (2, 3, 4):
            if p ** E > 4096:
                continue
            if searcher.descent_lemma(p, E):
                edesc = E
                break
        if edesc is None:
            failures["descent_lemma_none:%d" % p] = failures.get("descent_lemma_none:%d" % p, 0) + 1
            continue
        base_e = edesc - 2
        v2p = vp_int(2, p)
        for alpha in range(B):
            for eu in range(1, 5):
                U = p ** eu
                if U > 128:
                    break
                for mu in range(1, U):
                    if gcd(mu, p) != 1:
                        continue
                    tried += 1
                    checks = []
                    required_t = 1
                    fail = None
                    for st in steps:
                        K, r, u, delta = st["K"], st["r"], st["u"], st["delta"]
                        if alpha % K != r:
                            checks.append({"mode": "inactive"})
                            continue
                        C = (alpha - r) // K
                        Bi = B // K
                        v0 = vp_int(Bi, p)
                        if all(ui == 0 for ui in u) and delta != 0:
                            checks.append({"mode": "dead"})
                            continue
                        if C != 0:
                            found = None
                            E = 1
                            while p ** E <= _MAX_RESIDUE_MOD:
                                if not searcher.exists(
                                        st["index"], [2 * ui for ui in u],
                                        {C % (p ** E)}, delta, p ** E):
                                    found = E
                                    break
                                E += 1
                            if found is None:
                                fail = "constant_no_modulus"
                                break
                            checks.append({"mode": "constant_modulus",
                                           "exponent": found})
                            required_t = max(required_t,
                                             _ceil_div(max(0, found - v0), 2))
                            continue
                        if delta != 0:
                            v_red = base_e + ((v0 - base_e) % 2)
                            offset = (v0 - v_red) // 2
                            need_s = vp_int(delta, p) - v2p + 1
                            required_t = max(required_t, need_s - offset,
                                             _ceil_div(max(0, base_e - v0), 2))
                            checks.append({"mode": "descent_nonzero_delta"})
                            continue
                        if not any(u):
                            fail = "pure_step_active"
                            break
                        v_red = base_e + ((v0 - base_e) % 2)
                        Bi_unit = Bi // (p ** v0)
                        found = None
                        Efin = v_red + 1
                        while p ** Efin <= _MAX_RESIDUE_MOD:
                            m = p ** Efin
                            Lexp = Efin - v_red
                            mod_unit = p ** Lexp
                            if U >= mod_unit:
                                z_residues = {mu % mod_unit}
                            else:
                                z_residues = set(range(mu, mod_unit, U))
                            q_targets = {(p ** v_red) * ((Bi_unit * z) % mod_unit) % m
                                         for z in z_residues}
                            if not searcher.exists(st["index"], list(u),
                                                   q_targets, 0, m):
                                found = Efin
                                break
                            Efin += 1
                        if found is None:
                            fail = "descent_zero_no_final_modulus"
                            break
                        checks.append({"mode": "descent_zero_delta",
                                       "exponent": found})
                        required_t = max(required_t,
                                         _ceil_div(max(0, base_e - v0), 2))
                    if fail is not None:
                        failures[fail] = failures.get(fail, 0) + 1
                        continue
                    params = {"prime": p, "base_factor": B, "alpha": alpha,
                              "t_min": required_t, "unit_modulus": U,
                              "unit_residue": mu, "descent_exponent": edesc,
                              "step_checks": checks}
                    cert = make_certificate(table, "descent_family", params)
                    if verify(table, cert)["status"] == "verified":
                        return cert, {"status": "found", "candidates_tried": tried,
                                      "failures": failures}
                    failures["self_verify_failed"] = failures.get("self_verify_failed", 0) + 1
    return None, {"status": "unknown", "reason": "有界参数内未找到下降族证书",
                  "candidates_tried": tried, "failures": failures}


def _odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n


def search_v_descent(table):
    """构造 v=A w 形式下降证书；参数由表确定性导出，核验失败只报 unknown。

    Lodd = lcm(各 K 的奇部)；q0 为使 Lodd*q0≡7 (mod 8) 的奇数
    （在 1,3,5,7 中选出）；t_min = max(1, ceil(v2(K)/2)（各步）,
    v2(δ)+1（r=1 且 δ≠0）)——阈值严格按“强制 2^s|v 须 v2≥2s+1”
    计：这里至多 s=T−1，故 δ≠0 步须 T≥v2(δ)+1（差一不可省）。
    返回前同样经独立核验器重放；全型模 8 引理或删坐标约化引理
    不成立（对角型未闭合）时返回 None 而不是弱化条件。
    """
    parsed, err = _parse_or_none(table)
    if parsed is None:
        return None, {"status": "unsupported_table", "reason": err}
    steps = parsed["steps"]
    Lodd = 1
    for st in steps:
        odd = _odd_part(st["K"])
        Lodd = Lodd * odd // gcd(Lodd, odd)
    q0 = next((q for q in (1, 3, 5, 7) if (Lodd * q) % 8 == 7), None)
    if q0 is None:
        return None, {"status": "unknown", "reason": "无奇数 q0 使 Lodd*q0≡7 (mod 8)"}
    required_t = 1
    for st in steps:
        required_t = max(required_t, _ceil_div(vp_int(st["K"], 2), 2))
        if st["r"] == 1 and st["delta"] != 0:
            required_t = max(required_t, vp_int(st["delta"], 2) + 1)
    cert = make_certificate(table, "v_descent_gap",
                            {"t_min": required_t, "unit_residue": q0})
    res = verify(table, cert)
    if res["status"] == "verified":
        return cert, {"status": "found", "odd_lcm": Lodd,
                      "required_t_min": required_t}
    return None, {"status": "unknown", "reason": res.get("reason"),
                  "scope": "v 证书不适用于该对角型/步集（引理不成立或结构不符）"}


def finite_certificate_for(table, L, a):
    """定向检查有限模 (L, a)：全步无旧余数解时返回证书，否则 None。"""
    parsed, err = _parse_or_none(table)
    if parsed is None:
        return None, {"status": "unsupported_table", "reason": err}
    if not (type(L) is int and type(a) is int and 0 <= a < L) \
            or any(L % st["K"] for st in parsed["steps"]):
        return None, {"status": "invalid_modulus"}
    searcher = _Searcher(parsed)
    for st in parsed["steps"]:
        K, r = st["K"], st["r"]
        if (a - r) % K:
            continue
        m = L // K
        n0 = ((a - r) // K) % m
        if searcher.exists(st["index"], [2 * ui for ui in st["u"]], {n0},
                           st["delta"], m):
            return None, {"status": "reachable_at_modulus",
                          "blocking_step": st["index"]}
    cert = make_certificate(table, "finite_modulus",
                            {"modulus": L, "residue": a})
    if verify(table, cert)["status"] == "verified":
        return cert, {"status": "found"}
    return None, {"status": "self_verify_failed"}


def search_finite(table, *, max_modulus=512):
    """按递增 L 搜索第一个有限模缺口；返回 (certificate 或 None, diagnostics)。"""
    parsed, err = _parse_or_none(table)
    if parsed is None:
        return None, {"status": "unsupported_table", "reason": err,
                      "candidates_tried": 0}
    steps = parsed["steps"]
    B = 1
    for st in steps:
        B = _lcm(B, st["K"])
    if B > max_modulus:
        return None, {"status": "unsupported_base_too_large",
                      "reason": "lcm(K)=%d" % B, "candidates_tried": 0}
    primes = sorted(set(_prime_factors(B)) | {2, 3, 5})
    cand = {B}
    for p in primes:
        v = B
        while v <= max_modulus:
            cand.add(v)
            if v > max_modulus // p:
                break
            v *= p
    cand = sorted(v for v in cand if v <= max_modulus)
    searcher = _Searcher(parsed)
    tried = 0
    for L in cand:
        tried += 1
        reachable = set()
        for st in steps:
            reachable.update(searcher.reachable_residues(st, L))
        unreachable = sorted(set(range(L)) - reachable)
        if unreachable:
            a = unreachable[0]
            cert = make_certificate(table, "finite_modulus",
                                    {"modulus": L, "residue": a})
            if verify(table, cert)["status"] == "verified":
                return cert, {"status": "found", "moduli_tried": tried,
                              "unreachable_at_found": unreachable}
            # 生成器与核验器不一致时不返回不可靠证书
            return None, {"status": "self_verify_failed", "modulus": L,
                          "residue": a, "moduli_tried": tried}
    return None, {"status": "unknown",
                  "reason": "已试模数 %s 下可达集覆盖全部余数" % cand,
                  "moduli_tried": tried}
