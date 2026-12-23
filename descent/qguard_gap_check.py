"""有限步表“最后一步遗漏”的独立核验器（不导入任何搜索/生成模块）。

被核验的表是有限个规范步

    (K, r, A, c),   2 <= K, 0 <= r < K,

作用于旧表示 w（分量属于问题域），新表示为 A w + c（可先吸收
输出分量的符号与重排到 A、c 中，见 parse_table）。问题目标须是
单个对角正定整系数二次型

    sum_i d_i w_i^2 = n        (d_i 为正整数)

解析复用项目既有语法层（descent.qformula 经 descent.qlift_check
的 _parse_problem），二次型系数由目标等式逐项独立解析，不信任
表中转述。核验端逐项精确验证

    A^T D A = K D

并由此独立推出恒等式

    Q_D(Aw+c) = K Q_D(w) + 2 u.w + Q_D(c),   u = A^T D c。

于是任一步若把旧解 w（Q_D(w)=n）送到新参数 M=K n+r，必有

    2 u.w = delta,   delta := r - Q_D(c)          (*)

（取绝对值不改变各分量平方；输出重排/符号已吸收进 A、c 后
重新验证缩放恒等式，不满足者整表拒绝）。

证书只主张“最后一步遗漏”：对证书给出的无穷参数族中的每个 M，
不存在表中的任何步与任何满足 Q_D(w)=(M-r)/K 且 (*) 的旧 w
（旧 w 只要求属于问题域；有限种子或递归来源无关紧要）。它不
主张 M 无表示、不主张原命题的真伪、也不涉及表外构造。

三种证书：

1. finite_modulus：模数 L 为全部 K 的公倍数，余数类 a mod L。
   逐项有限穷尽旧余数：若对每条活动步都不存在满足
   Q_D(w)、(*) 同余的 w 余数，则该类无穷多 M 均不能由表产生。

2. descent_family：参数 (p, B, alpha, t_min, U, mu, E)。
   族为 M = alpha + B p^{2t} (mu + U j)  (t>=t_min, j>=0)，
   B 为全部 K 的公倍数，故每步的活动性只依赖 alpha mod K；
   U 为 p 的正次幂且 p 不整除 mu。活动步记
   C=(alpha-r)/K, B_i=B/K。前驱 n = C + B_i p^{2t} z。
   逐项处理：
   - inactive：alpha 与 r 模 K 不一致；
   - dead：u=0 且 delta!=0，(*) 无解；
   - constant_modulus：C!=0（或任意情形）时以固定小模
     p^E 穷尽排除（需 2t 足够大使 n 在模 p^E 下恒为 C）；
   - descent_nonzero_delta：C=0 且 delta!=0。先以小模穷尽
     验证下降引理“Q_D(w)=0 (mod p^E) => p 支持全部 w_i”，
     由此当 v_p(n) >= E 时可反复同除 p^2；约化后
     2 p^s (u.w') = delta 的左端赋值随 t 线性增长，
     超过 v_p(delta) 后不可能；
   - descent_zero_delta：C=0、delta=0、u!=0。同样下降到
     w=p^s w'、Q_D(w')=p^{v} * 单位部分（单位部分模
     p^{E'-v} 由 mu、U 与 B_i 的单位部分确定），再以小模
     穷尽排除 u.w'=0 与该单位类的组合。
   任意一条活动步不属于证书声明的情形、阈值 t_min 不足、
   或有限穷尽命中，整张证书被拒绝。

3. v_descent_gap：令 v=A w，则活动步（r=1）的 Q_D(v)=M−1 与 K 的
   具体取值无关。族取 M = 1 + 4^T·Lodd·(q0+8j)，Lodd 为全部 K 的
   奇部之 lcm、Lodd·q0≡7 (mod 8)；T 足够大时只有 r=1 步活动。
   严格阈值：由模 8 下降引理强制 2^s | v 须 v2(Q(v)) ≥ 2s+1，
   这里 v2=2T 故至多 s=T−1。δ≠0 时须 T ≥ v2(δ)+1。δ=0（即
   Q_D(c)=1）时单位权单坐标上 v 必为 0，删坐标后约化型再经
   模 4 引理与模 8 无解穷尽排除——只对实际出现的坐标核验，
   不对未闭合的对角型断言。

域注记：有限同余穷尽只用 Z/mZ 中的全部余数，是自然数域、
正整数域与整数域的共同超集，故对三域都成立（声音但可能
更弱）；下降论证在整数环中进行，同理。仅在自然数域靠
非负性（如 a+b=0 => a=b=0）才成立的障碍不在本核验器内，
生成器找不到证书时只报 UNKNOWN。
"""
from __future__ import annotations

import hashlib
import itertools
import json
from math import gcd

from descent.qlift_check import _parse_problem

_DOMAINS = ("natural", "positive", "integer")
_MAX_COEFF = 10 ** 6
_MAX_ENUM = 2_000_000
_SCHEMA_TABLE = "guarded-gap-table/1"
_SCHEMA_CERT = "guarded-gap-certificate/1"


class _Bad(ValueError):
    pass


def _req(cond, msg):
    if not cond:
        raise _Bad(msg)


def _is_int(v):
    return type(v) is int


def canonical_sha256(data):
    canon = json.dumps(data, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":"))
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


def vp_int(n, p):
    """|n| 的 p 赋值；n 须非零。"""
    _req(n != 0, "零的赋值无定义")
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def _is_prime(p):
    if p < 2:
        return False
    if p % 2 == 0:
        return p == 2
    q = 3
    while q * q <= p:
        if p % q == 0:
            return False
        q += 2
    return True


def _norm_problem(problem):
    _req(isinstance(problem, dict) and set(problem) == {"goal", "given", "domain"},
         "问题规格字段不合法")
    _req(isinstance(problem["goal"], str) and 0 < len(problem["goal"]) <= 512,
         "目标式不合法")
    _req(isinstance(problem["given"], list)
         and all(isinstance(g, str) and len(g) <= 512 for g in problem["given"]),
         "given 须为字符串列表")
    _req(problem["given"] == [],
         "本核验器仅支持无附加前提的对角二次型目标（given 须为空）")
    _req(problem["domain"] in _DOMAINS, "仅支持 natural/positive/integer 域")
    return {"goal": problem["goal"], "given": [], "domain": problem["domain"]}


def _extract_diagonal(parsed):
    """从唯一等式逐项解析对角正定形式 sum d_i w_i^2 - n = 0。"""
    eqs = parsed["eq_polys"]
    _req(len(eqs) == 1, "目标须恰为一条等式")
    eq = eqs[0]
    wits = parsed["witnesses_int"]
    param = parsed["param_int"]
    expected = {}
    for w in wits:
        expected[w + w] = None
    expected[param] = -1
    _req(set(eq) == set(expected), "目标等式不是纯对角二次型减参数形式")
    _req(eq[param] == -1, "参数项系数须为 -1")
    coeffs = []
    for w in wits:
        c = eq[w + w]
        _req(c.denominator == 1 and 0 < int(c) <= _MAX_COEFF,
             "对角系数须为正整数")
        coeffs.append(int(c))
    return tuple(coeffs)


def parse_table(table):
    """严格解析步表并逐项验证缩放结构，返回派生结构（供核验与生成共用解析层）。"""
    _req(isinstance(table, dict) and set(table) == {"schema", "problem", "steps"},
         "步表字段不合法")
    _req(table["schema"] == _SCHEMA_TABLE, "步表 schema 不合法")
    spec = _norm_problem(table["problem"])
    parsed_problem = _parse_problem(spec)
    coeffs = _extract_diagonal(parsed_problem)
    n = len(coeffs)
    _req(1 <= n <= 8, "见证分量数超出上限")
    raw_steps = table["steps"]
    # 步数上限仅为资源限额（2048；集成副本由 1024 提高）：超过即拒绝，
    # 每一步仍在下方逐项精确校验 A^T D A = K D，不因放宽上限而弱化。
    _req(isinstance(raw_steps, list) and 1 <= len(raw_steps) <= 2048,
         "steps 非法或为空")
    steps = []
    for idx, st in enumerate(raw_steps):
        _req(isinstance(st, dict)
             and {"K", "r", "A", "c"} <= set(st)
             <= {"K", "r", "A", "c", "output_signs", "output_permutation"},
             "第 %d 步字段不合法" % idx)
        K, r = st["K"], st["r"]
        _req(_is_int(K) and _is_int(r) and 2 <= K <= _MAX_COEFF and 0 <= r < K,
             "第 %d 步 K/r 不合法（须规范步 2<=K, 0<=r<K）" % idx)
        A, c = st["A"], st["c"]
        _req(isinstance(A, list) and len(A) == n
             and all(isinstance(row, list) and len(row) == n for row in A),
             "第 %d 步 A 尺寸须为 %dx%d" % (idx, n, n))
        _req(all(_is_int(x) and abs(x) <= _MAX_COEFF for row in A for x in row),
             "第 %d 步 A 须为整数矩阵" % idx)
        _req(isinstance(c, list) and len(c) == n
             and all(_is_int(x) and abs(x) <= _MAX_COEFF for x in c),
             "第 %d 步 c 须为整数向量" % idx)
        perm = st.get("output_permutation", list(range(n)))
        signs = st.get("output_signs", [1] * n)
        _req(isinstance(perm, list) and len(perm) == n
             and all(_is_int(x) for x in perm)
             and sorted(perm) == list(range(n)),
             "第 %d 步 output_permutation 不合法" % idx)
        _req(isinstance(signs, list) and len(signs) == n
             and all(_is_int(x) and x in (1, -1) for x in signs),
             "第 %d 步 output_signs 不合法" % idx)
        aeff = [[signs[i] * A[perm[i]][j] for j in range(n)] for i in range(n)]
        ceff = [signs[i] * c[perm[i]] for i in range(n)]
        for a in range(n):
            for b in range(n):
                lhs = sum(aeff[i][a] * coeffs[i] * aeff[i][b] for i in range(n))
                rhs = K * coeffs[a] if a == b else 0
                _req(lhs == rhs,
                     "第 %d 步不满足 A^T D A = K D（等比缩放不成立）" % idx)
        u = tuple(sum(aeff[i][a] * coeffs[i] * ceff[i] for i in range(n))
                  for a in range(n))
        qc = sum(coeffs[i] * ceff[i] * ceff[i] for i in range(n))
        steps.append({"index": idx, "K": K, "r": r, "A": aeff, "c": ceff,
                      "u": u, "delta": r - qc, "q_c": qc})
    return {"spec": spec, "coeffs": coeffs, "domain": spec["domain"],
            "witnesses": list(parsed_problem["witnesses"]),
            "param": parsed_problem["param"], "steps": steps}


def _exists_residue(coeffs, lin, q_targets, lin_target, modulus):
    """是否存在 x in (Z/m)^n 使 sum d_i x_i^2 in q_targets 且 sum lin_i x_i = lin_target (mod m)。

    枚举平分两半的会合（meet-in-the-middle）；规模超限抛 _Bad。
    """
    m = modulus
    _req(m >= 1, "模数须为正")
    q_targets = {q % m for q in q_targets}
    lin_target %= m
    n = len(coeffs)
    if m == 1:
        return 0 in q_targets and lin_target == 0
    half = (n + 1) // 2
    if m ** half > _MAX_ENUM or m ** (n - half) > _MAX_ENUM:
        raise _Bad("有限穷尽规模超限（模数 %d，分量 %d）" % (m, n))
    opts = [[(coeffs[i] * x * x % m, lin[i] * x % m) for x in range(m)]
            for i in range(n)]

    def half_set(idxs):
        out = set()
        for tup in itertools.product(*[opts[i] for i in idxs]):
            q = l = 0
            for dq, dl in tup:
                q = (q + dq) % m
                l = (l + dl) % m
            out.add((q, l))
        return out

    first = half_set(range(half))
    for tup in itertools.product(*[opts[i] for i in range(half, n)]):
        q = l = 0
        for dq, dl in tup:
            q = (q + dq) % m
            l = (l + dl) % m
        for qt in q_targets:
            if ((qt - q) % m, (lin_target - l) % m) in first:
                return True
    return False


def _descent_lemma_holds(coeffs, p, exp):
    """穷尽 (Z/p^exp)^n：Q_D(x)=0 (mod p^exp) 是否蕴含每个 x_i=0 (mod p)。"""
    m = p ** exp
    n = len(coeffs)
    if m ** n > _MAX_ENUM:
        raise _Bad("下降引理穷尽规模超限")
    for tup in itertools.product(range(m), repeat=n):
        if sum(coeffs[i] * x * x for i, x in enumerate(tup)) % m == 0:
            if any(x % p for x in tup):
                return False
    return True


def _ceil_div(a, b):
    return -((-a) // b)


def _odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n


def _all_even_lemma(coeffs, modulus):
    """穷尽 (Z/modulus)^n：Q(x)=0 (mod modulus) 是否蕴含每个 x_i 为偶数。"""
    n = len(coeffs)
    if modulus ** n > _MAX_ENUM:
        raise _Bad("约化引理穷尽规模超限")
    for tup in itertools.product(range(modulus), repeat=n):
        if sum(coeffs[i] * x * x for i, x in enumerate(tup)) % modulus == 0:
            if any(x % 2 for x in tup):
                return False
    return True


def _verify_finite(parsed, params):
    _req(isinstance(params, dict) and set(params) == {"modulus", "residue"},
         "finite_modulus 参数字段不合法")
    L, a = params["modulus"], params["residue"]
    _req(_is_int(L) and _is_int(a) and 1 <= L <= 10 ** 7 and 0 <= a < L,
         "modulus/residue 不合法")
    coeffs = parsed["coeffs"]
    active = []
    for st in parsed["steps"]:
        K, r = st["K"], st["r"]
        _req(L % K == 0, "modulus 须为全部 K 的公倍数")
        if (a - r) % K:
            continue
        active.append(st["index"])
        m = L // K
        n0 = ((a - r) // K) % m
        lin = [2 * ui for ui in st["u"]]
        _req(not _exists_residue(coeffs, lin, {n0}, st["delta"], m),
             "第 %d 步在模 %d 下仍有旧余数解，该余数类可达" % (st["index"], L))
    return {"modulus": L, "residue": a, "active_steps": active,
            "statement": "M = %d (mod %d) 不能由表中任何步产生" % (a, L)}


def _verify_descent(parsed, params):
    _req(isinstance(params, dict)
         and set(params) == {"prime", "base_factor", "alpha", "t_min",
                             "unit_modulus", "unit_residue", "descent_exponent",
                             "step_checks"},
         "descent_family 参数字段不合法")
    p, B = params["prime"], params["base_factor"]
    alpha, t_min = params["alpha"], params["t_min"]
    U, mu, edesc = params["unit_modulus"], params["unit_residue"], params["descent_exponent"]
    checks = params["step_checks"]
    for v in (p, B, alpha, t_min, U, mu, edesc):
        _req(_is_int(v), "descent 参数须为整数（bool 不算）")
    _req(_is_prime(p) and p <= 1000, "prime 须为素数")
    _req(1 <= B <= 10 ** 6, "base_factor 不合法")
    _req(0 <= alpha < B, "alpha 须为 [0,B) 中的规范余数")
    _req(1 <= t_min <= 10 ** 6, "t_min 不合法")
    _req(U >= p and U <= 10 ** 7, "unit_modulus 须至少为 p 的一次幂")
    eu, tmp = 0, U
    while tmp % p == 0:
        tmp //= p
        eu += 1
    _req(tmp == 1 and eu >= 1, "unit_modulus 须为 p 的正次幂")
    _req(0 <= mu < U and gcd(mu, p) == 1, "unit_residue 须与 p 互素")
    _req(2 <= edesc and p ** edesc <= 4096, "descent_exponent 不合法")
    steps = parsed["steps"]
    _req(isinstance(checks, list) and len(checks) == len(steps),
         "step_checks 条数须与步数一致")
    _req(all(B % st["K"] == 0 for st in steps),
         "base_factor 须为全部 K 的公倍数")
    coeffs = parsed["coeffs"]
    _req(_descent_lemma_holds(coeffs, p, edesc),
         "下降引理不成立：Q_D(x)=0 (mod p^%d) 不能推出 p 整除各分量" % edesc)
    v2p = vp_int(2, p)
    required_t = 1
    active = []
    for st, chk in zip(steps, checks):
        idx, K, r, u, delta = st["index"], st["K"], st["r"], st["u"], st["delta"]
        _req(isinstance(chk, dict) and "mode" in chk, "第 %d 步检查项不合法" % idx)
        mode = chk["mode"]
        Bi = B // K
        v0 = vp_int(Bi, p)
        if alpha % K != r:
            _req(set(chk) == {"mode"} and mode == "inactive",
                 "第 %d 步在该族中不活动，检查项须为 inactive" % idx)
            continue
        active.append(idx)
        C = (alpha - r) // K
        if mode == "dead":
            _req(set(chk) == {"mode"} and all(ui == 0 for ui in u) and delta != 0,
                 "第 %d 步标为 dead 但 u/delta 不满足死步条件" % idx)
        elif mode == "constant_modulus":
            _req(set(chk) == {"mode", "exponent"} and _is_int(chk["exponent"])
                 and chk["exponent"] >= 1, "constant_modulus 检查项不合法" % idx)
            E = chk["exponent"]
            need_t = _ceil_div(max(0, E - v0), 2)
            required_t = max(required_t, need_t)
            _req(not _exists_residue(coeffs, [2 * ui for ui in u],
                                     {C % (p ** E)}, delta, p ** E),
                 "第 %d 步固定模 p^%d 下仍有解" % (idx, E))
        elif mode == "descent_nonzero_delta":
            _req(set(chk) == {"mode"} and C == 0 and delta != 0,
                 "descent_nonzero_delta 须 C=0 且 delta!=0（第 %d 步）" % idx)
            base = edesc - 2
            v_red = base + ((v0 - base) % 2)
            offset = (v0 - v_red) // 2
            need_s = vp_int(delta, p) - v2p + 1
            required_t = max(required_t, need_s - offset,
                             _ceil_div(max(0, base - v0), 2))
        elif mode == "descent_zero_delta":
            _req(set(chk) == {"mode", "exponent"} and C == 0 and delta == 0
                 and any(u), "descent_zero_delta 须 C=0、delta=0、u!=0（第 %d 步）" % idx)
            _req(_is_int(chk["exponent"]) and chk["exponent"] >= 1,
                 "descent_zero_delta 指数不合法（第 %d 步）" % idx)
            Efin = chk["exponent"]
            base = edesc - 2
            v_red = base + ((v0 - base) % 2)
            required_t = max(required_t, _ceil_div(max(0, base - v0), 2))
            m = p ** Efin
            Bi_unit = Bi // (p ** v0)
            L = Efin - v_red
            if L <= 0:
                q_targets = {0}
            else:
                mod_unit = p ** L
                if U >= mod_unit:
                    z_residues = {mu % mod_unit}
                else:
                    z_residues = set(range(mu, mod_unit, U))
                _req(len(z_residues) <= 4096, "单位类剩余类过多")
                q_targets = {(p ** v_red) * ((Bi_unit * z) % mod_unit) % m
                             for z in z_residues}
            _req(not _exists_residue(coeffs, list(u), q_targets, 0, m),
                 "第 %d 步约化形式在模 p^%d 下仍可达" % (idx, Efin))
        else:
            raise _Bad("第 %d 步检查模式不合法: %r" % (idx, mode))
    _req(t_min >= required_t,
         "t_min=%d 不足，至少须 %d" % (t_min, required_t))
    return {"prime": p, "base_factor": B, "alpha": alpha, "t_min": t_min,
            "unit_modulus": U, "unit_residue": mu, "descent_exponent": edesc,
            "required_t_min": required_t, "active_steps": active,
            "statement": (f"对一切 t>={t_min}, j>=0，M={alpha}+{B}*{p}^(2t)*"
                          f"({mu}+{U}*j) 不能由表中任何步产生")}


def _verify_v_descent(parsed, params):
    """v=A w 形式下降证书（只处理 r=1 步；其余步在族中不活动）。

    记 v=A w，则 Q_D(v)=K·Q_D(w)=M−1（活动步 r=1），与具体的 K 值
    无关（A 仍依赖步）。族取
        M = 1 + 4^T · Lodd · (q0 + 8j)   (T≥t_min, j≥0)，
    其中 Lodd 为全部 K 的奇数部分之 lcm，q0 为奇数且 Lodd·q0≡7 (mod 8)。
    于是 v2(M−1)=2T 且 (M−1)/4^T ≡ 7 (mod 8)；当 2T ≥ v2(K) 时
    K | M−1 对每步成立，故只有 r=1 的步可能活动。

    严格阈值（差一要点）：模 8 下降引理每用一次需要当前平方和的
    2-赋值 ≥3；要强制 2^s 整除全部 v 分量，必须 v2(Q(v)) ≥ 2s+1。
    这里 v2=2T，故至多强制 s=T−1 次（最后一次前赋值为 4），
    不能误取 s=T（需 2T+1）。据此：
    - r=1 且 δ≠0：2(Dc)·v=δ，左端若非零赋值 ≥ (T−1)+1=T，
      故须 T ≥ v2(δ)+1；核验器逐项计算该下界并要求 t_min 达到。
    - r=1 且 δ=0：Q_D(c)=1 正整数系数下迫使恰一坐标 c_i=±1、
      d_i=1，其余为 0；式 Dc·v=0 给出该坐标 v_i=0。删去该坐标后
      的约化型在模 4 下有“和为 0 ⇒ 全偶”引理（穷尽核验），
      再除以 4 得约化型等于 ≡7 (mod 8) 的单位数——模 8 穷尽
      无解（穷尽核验）。两条约化引理只对证书中实际出现的坐标
      要求，不对未闭合的对角型作空泛断言：任一条不成立整证拒绝。
    """
    _req(isinstance(params, dict) and set(params) == {"t_min", "unit_residue"},
         "v_descent_gap 参数字段不合法")
    T, q0 = params["t_min"], params["unit_residue"]
    _req(_is_int(T) and _is_int(q0) and 1 <= T <= 10 ** 6 and 0 <= q0 < 8,
         "t_min/unit_residue 不合法")
    steps = parsed["steps"]
    coeffs = parsed["coeffs"]
    Lodd = 1
    for st in steps:
        odd = _odd_part(st["K"])
        Lodd = Lodd * odd // gcd(Lodd, odd)
    _req(q0 % 2 == 1 and (Lodd * q0) % 8 == 7,
         "unit_residue 须为奇数且 Lodd*q0 ≡ 7 (mod 8)")
    required_t = 1
    active = []
    needed_coords = set()
    for st in steps:
        idx, K, r, delta = st["index"], st["K"], st["r"], st["delta"]
        required_t = max(required_t, _ceil_div(vp_int(K, 2), 2))
        if r != 1:
            continue
        active.append(idx)
        if delta != 0:
            required_t = max(required_t, vp_int(delta, 2) + 1)
        else:
            coords = [i for i, ci in enumerate(st["c"]) if ci != 0]
            _req(len(coords) == 1 and abs(st["c"][coords[0]]) == 1
                 and coeffs[coords[0]] == 1,
                 "第 %d 步 δ=0 但平移不是单位权单坐标（Q(c)=1 结构不符）" % idx)
            needed_coords.add(coords[0])
    _req(T >= required_t,
         "t_min=%d 不足，至少须 %d（含 2s+1 严格阈值）" % (T, required_t))
    _req(not active or _descent_lemma_holds(coeffs, 2, 3),
         "全型模 8 下降引理不成立：Q(x)=0 (mod 8) 不能推出各分量为偶数")
    target = (Lodd * q0) % 8
    for coord in sorted(needed_coords):
        red = [coeffs[i] for i in range(len(coeffs)) if i != coord]
        _req(_all_even_lemma(red, 4),
             "删坐标 %d 后约化型模 4 引理不成立" % coord)
        _req(not _exists_residue(red, [0] * len(red), {target}, 0, 8),
             "删坐标 %d 后约化型在模 8 下仍可达 ≡%d" % (coord, target))
    return {"t_min": T, "unit_residue": q0, "odd_lcm": Lodd,
            "required_t_min": required_t, "active_steps": active,
            "reduced_coordinates": sorted(needed_coords),
            "statement": (f"对一切 T>={T}, j>=0，M=1+4^T*{Lodd}*({q0}+8*j) "
                          "不能由表中任何步产生")}


def verify(table, certificate):
    """成功返回 verified；任何结构/数学不一致统一返回 unknown（不抛异常）。"""
    try:
        parsed = parse_table(table)
        _req(isinstance(certificate, dict)
             and set(certificate) == {"schema", "kind", "table",
                                      "table_sha256", "params"},
             "证书字段不合法")
        _req(certificate["schema"] == _SCHEMA_CERT, "证书 schema 不合法")
        _req(certificate["table"] == table, "证书内嵌步表与待验步表不一致")
        _req(isinstance(certificate["table_sha256"], str)
             and certificate["table_sha256"] == canonical_sha256(table),
             "证书 table_sha256 与步表不一致")
        if certificate["kind"] == "finite_modulus":
            detail = _verify_finite(parsed, certificate["params"])
            conclusion = "finite_modulus_gap"
        elif certificate["kind"] == "descent_family":
            detail = _verify_descent(parsed, certificate["params"])
            conclusion = "descent_family_gap"
        elif certificate["kind"] == "v_descent_gap":
            detail = _verify_v_descent(parsed, certificate["params"])
            conclusion = "v_descent_gap"
        else:
            raise _Bad("未知证书类型")
        return {"status": "verified", "conclusion": conclusion,
                "scope": ("仅对给定步表作最后一步遗漏结论：族中参数不能由"
                          "表内任一步作用于任一旧表示产生；不主张原命题"
                          "真伪，不涉及表外构造与有限种子"),
                "coeffs": list(parsed["coeffs"]), "domain": parsed["domain"],
                "steps": [{"index": s["index"], "K": s["K"], "r": s["r"],
                           "u": list(s["u"]), "delta": s["delta"]}
                          for s in parsed["steps"]],
                "detail": detail}
    except Exception as exc:
        return {"status": "unknown",
                "reason": str(exc)[:300] or exc.__class__.__name__}
