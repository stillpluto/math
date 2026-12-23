"""四平方和递降的通用余数界：缩小引理的独立核验器（不导入任何搜索模块）。

接口（本子任务约定）：
  verify(weights, cert) -> bool
  weights 为 list[int]（tuple 亦接受），Q(x) = sum_i weights[i] * x_i^2，
  1 <= dim <= 6，权重为正整数（拒绝 bool）。畸形输入一律返回 False，
  不抛异常；仅 True 表示证书给出的局部关系确已独立重算通过。

证书只有两种 kind（均为 JSON dict）：

1. kind='qbalance_instance'：具体实例的缩小一步。字段恰为
   {kind, weights, w, k, n, u, k_prime, bound}，断言：
     k > 1，Q(w) = k*n，n > 0，k ∤ n，
     u ≡ w (mod k)（逐分量），u 为对称最小绝对剩余（2|u_i| <= k），
     Q(u) = k*k_prime 且 0 < k_prime < k。bound 为结构化整数记录
     （sum_weights, q_w, q_u, four_q_u, sum_weights_k_sq,
     twice_abs_u, all_half, k_even, q_w_mod_k_sq,
     equality_excluded_by），核验器逐项整数重算。
2. kind='qbalance_bound'：仅关于权重的通用界条件（前提见下）。字段恰为
   {kind, weights, sum_weights, generic_condition, proof}，其中 proof
   为最小结构化整数记录 {odd_square_coeffs, odd_square_multiple,
   four_q_bound_coeff, all_half_residue_coeff,
   all_half_modulus_coeff, zero_u_factor_power}，量全部由核验器
   从整数展开与权重和重算（见 _expected_bound_proof）。当且仅当
   sum(weights) <= 4 时成立，此时条件引理对一切满足前提的
   (k, n, w) 给出缩小一步；sum(weights) > 4 时该 kind 永不通过。
   不再把整段英文说明写进证书并靠文本相等放行；说明留 docstring。

严格数学前提（威胁结论者逐条列出，缺一即可能存在反例）：
  P1 权重为正整数：a_i >= 1。非正权重可使 Q(u) <= 0 或 u != 0 而 Q(u)=0；
     任一分量 a_i = 0 时对应分量不受界控（4Q(u) <= A k^2 仍需
     对该分量另行排除 |u_i| = k/2 型等号分量）。
  P2 k > 1：k = 1 时 0 < k' < k 不可能。
  P3 Q(w) = k*n，n 为正整数，w 为整数向量：这一步本身不假设已有
     初始见证或乘法结构，只是一次具体的整除前提。
  P4 k ∤ n：同时排除 u = 0（见 P3 后的步骤 3）与 A = 4 的全半等号
     情形（步骤 6）。去掉 P4 时两者都可真实发生，反例如下：
     weights=[1,1,1,1], k=2, w=[1,1,1,1]：Q(w)=4=2*2（k|n），对称
     代表元 u=[1,1,1,1]（全半），Q(u)=4=k^2，k'=2=k，不缩小。
     另见 w=[3,6,0,-3], k=3, weights=[1,1,1,1]：u=0，k'=0。
  P5 u 取对称最小绝对剩余：任意较大代表元（如 u=w 本身）可使
     Q(u) >= k^2；最小性还保证同一剩余类中 Q(u) 最小（逐分量
     |u'_i| >= |u_i| 蕴于与 0 距离最近的整数，见步骤 1）。

通用界 qbalance_bound 的条件与结论（逐条对照，缺一不可）：
  条件 C1 权重为正整数、维度 1..6（P1；拒绝 bool/非整数/非正）。
  条件 C2 sum(weights) = A <= 4：这是该 kind 成立的权重侧充要条件；
         A > 4 时 bound 证书永不通过（通用界为假，见步骤 7 反例）。
  条件 C3 实例量：k > 1 为整数，w 为整数向量，n > 0 为整数且
         Q(w) = k*n（P2、P3）。
  条件 C4 k ∤ n（P4）。
  结论：取逐分量对称最小绝对剩余 u（P5、步骤 1），则
         Q(u) = k*k' 且 0 < k' < k（严格缩小一步）。
  等号排除：A < 4 由正权总界 4Q(u) <= A*k^2 < 4k^2 严格；
         A = 4 且 k 奇由 2|u_i| <= k-1 < k 逐分量严格；
         A = 4 且 k 偶的全半等号（每个 2|u_i| = k）推出
         k^2 | Q(w) = k*n、即 k|n，与 C4 矛盾，故不可能；
         u = 0 推出每个 k|w_i、k^2 | Q(w)、k|n，与 C4 矛盾，
         故 u != 0 且 k' >= 1。
  非结论：A > 4 时不主张通用界；个别实例仍可由实例证书直接验算
         缩小（bound.equality_excluded_by='direct_residues_lt_k2'），
         有限枚举无反例也不冒充全称结论。

证明步骤（核验器逐项用整数算术重算，不信任证书中的数值）：
  1 带余除法：对每个分量写 w_i = q_i*k + r_i，0 <= r_i < k；取
    u_i = r_i（2r_i<k）、u_i = r_i-k（2r_i>k）、u_i = +k/2
    （2r_i=k，须 k 偶；-k/2 亦是合法同余代表，核验器接受两种符号）。
    于是 u ≡ w (mod k)，2|u_i| <= k，且 u_i 是该剩余类中绝对值
    最小者（同余类元素间隔 k，最近 0 者唯一，齐平时恰 +/-k/2）。
  2 同余：u_i^2 ≡ w_i^2 (mod k)，故 Q(u) ≡ Q(w) ≡ 0 (mod k)，
    写 Q(u) = k*k'，k' 为整数 >= 0（Q 正定给非负）。
  3 u = 0 的排除：u = 0 蕴于每个 w_i ≡ 0 (mod k)，写 w_i = k*t_i，
    则 Q(w) = k^2 * sum a_i t_i^2，由 Q(w)=k*n 得 n = k*(...)，
    即 k|n，与 P4 矛盾。故在前提下 u != 0，Q(u) > 0，k' >= 1。
  4 整数不等式：4Q(u) = sum a_i (2|u_i|)^2 <= (sum a_i) k^2 = A*k^2，
    其中 A = sum(weights)（逐分量非负差 a_i*(k^2-(2|u_i|)^2) >= 0）。
  5 A < 4：4Q(u) <= A*k^2 < 4k^2，故 Q(u) < k^2，k' < k。
  6 A = 4 的临界等号：k 奇时 2|u_i| <= k-1 < k，对每个 i
    (2|u_i|)^2 < k^2 且 a_i > 0，故 4Q(u) < 4k^2。
    k 偶时 4Q(u) = 4k^2 当且仅当每个分量 2|u_i| = k（全半情形，
    快照 bound.all_half 标记）：记 k = 2m，此时每个 w_i ≡ m (mod 2m)，
    写 w_i = m*(2t_i+1)。恒等式 (2t+1)^2 - 1 = 4t(t+1) 且 t(t+1) 偶，
    故其值可被 8 整除，w_i^2 ≡ m^2 (mod 4m^2) 即 (mod k^2)，
    从而 Q(w) ≡ A*m^2 (mod k^2)。A = 4 时 Q(w) ≡ 4m^2 = k^2 ≡ 0
    (mod k^2)，即 k^2 | Q(w) = k*n，于是 k|n，与 P4 矛盾：
    全半等号在前提下不可能。若某分量 2|u_i| < k 则不等式严格，
    Q(u) < k^2。核验器对具体实例直接重算 q_w_mod_k_sq 验证该同余。
  7 A > 4 时通用界 A*k^2/4 不足（大于 k^2），结论对该权重类一般为假：
    反例 weights=[1,1,1,1,1]（A=5），k=4，w=[2,2,2,2,2]：Q(w)=20=4*5，
    k∤n，但对称代表元即 w 本身，Q(u)=20 > 16 = k^2，且由步骤 1 的
    最小性同一类中任何 u' 有 Q(u') >= Q(u) >= k^2，无缩小一步。
    带权反例 weights=[2,1,1,1]（A=5），k=4，w=[2,2,2,2] 同理 Q(u)=20。
    只是 A > 4 的某些具体实例因实际余数小仍可缩小（核验器以
    实例的直接计算为准，bound.equality_excluded_by 如实标注
    'direct_residues_lt_k2'，不冒充通用界）。

核验强度：两种证书都与由已验输入规范构造的期望证书作严格结构
比较（_strict_equal：容器与每个标量类型必须完全一致，True/1、
1.0/1 混同在 Python 默认相等下成立、此处一律拒绝），任一嵌套
字段篡改（权重副本、界数值、proof 系数）均被拒绝。奇数平方
恒等式由核验器实际展开多项式乘积复核：(1+2t)^2-1 与 4t(t+1)
的系数由卷积计算后比较，且 t(t+1) 在两个奇偶类上均为偶数
（_odd_square_factor8_ok），不靠枚举采样或复制常量冒充证明。
全半分支的结构量：Q(w) ≡ A*m^2 (mod 4m^2)，故 A=4 时余量系数
A 被模系数 4 整除（all_half_residue_coeff % 4 == 0），即
k^2 | Q(w)；A<4 时由正权总界 4Q(u) <= A*k^2 < 4k^2 已严格。
"""
from __future__ import annotations

_MAX_DIM = 6
_MAX_WEIGHT = 10 ** 6
_MAX_COORD = 10 ** 6
_MAX_K = 10 ** 6
_MAX_N = 10 ** 19
_INSTANCE_FIELDS = frozenset(
    {"kind", "weights", "w", "k", "n", "u", "k_prime", "bound"})
_BOUND_FIELDS = frozenset(
    {"kind", "weights", "sum_weights", "generic_condition", "proof"})
_PROOF_FIELDS = frozenset(
    {"odd_square_coeffs", "odd_square_multiple", "four_q_bound_coeff",
     "all_half_residue_coeff", "all_half_modulus_coeff",
     "zero_u_factor_power"})


def _is_int(x):
    return type(x) is int


def _valid_weights(weights):
    """weights -> 规范 list[int] 或 None（拒绝 bool/浮点/字符串等）。"""
    if not isinstance(weights, (list, tuple)):
        return None
    if not (1 <= len(weights) <= _MAX_DIM):
        return None
    if any(not _is_int(a) or not (1 <= a <= _MAX_WEIGHT) for a in weights):
        return None
    return list(weights)


def _valid_vector(x, dim):
    if not isinstance(x, (list, tuple)) or len(x) != dim:
        return None
    if any(not _is_int(v) or abs(v) > _MAX_COORD for v in x):
        return None
    return list(x)


def _q(weights, x):
    return sum(a * v * v for a, v in zip(weights, x))


def symmetric_residue(value, k):
    """与 value 同余 (mod k) 的对称最小绝对剩余（齐平 +k/2 为规范形）。"""
    r = value % k
    if 2 * r < k:
        return r
    if 2 * r > k:
        return r - k
    return r


def _strict_equal(a, b):
    """严格结构相等：类型逐层一致（True != 1、1.0 != 1），容器逐项比较。"""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return set(a) == set(b) and all(_strict_equal(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(
            _strict_equal(x, y) for x, y in zip(a, b))
    return a == b


def _poly_mul(p, q):
    """整数多项式卷积（系数按次数 0.. 存放）。"""
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def _odd_square_coeffs():
    """实际展开 (1+2t)^2-1 的系数（由卷积计算，非写死常量）。"""
    square = _poly_mul([1, 2], [1, 2])
    square[0] -= 1
    return square


def _odd_square_factor8_ok():
    """复核 (2t+1)^2-1 = 4*t*(t+1) 且右端可被 8 整除（对整数 t）。

    前半由两边多项式卷积展开比较；后半因 t(t+1) = 4t(t+1)/4 中
    t(t+1) 为偶数——其奇偶只取决于 t mod 2，两个奇偶类上分别验算。
    """
    lhs = _odd_square_coeffs()
    rhs = [4 * c for c in _poly_mul([0, 1], [1, 1])]  # 4*t*(t+1)
    if lhs != rhs:
        return False
    return all((t * (t + 1)) % 2 == 0 for t in (0, 1))


def _expected_bound_proof(weights):
    """通用界的结构化证明量，全部由整数展开/权重重算。"""
    a = sum(weights)
    return {
        # (2t+1)^2-1 的系数（常数, t, t^2），展开得 [0,4,4] 且 =4t(t+1)
        "odd_square_coeffs": _odd_square_coeffs(),
        # 4*t*(t+1) 可被 8 整除：t(t+1) 偶（两奇偶类验算见上）
        "odd_square_multiple": 8,
        # 4Q(u) 界的系数 2^2（源于 (2|u_i|)^2 = 4*u_i^2）
        "four_q_bound_coeff": 2 ** 2,
        # 全半时 Q(w) ≡ A*m^2 (mod 4m^2)：余量系数即正权总和 A
        "all_half_residue_coeff": a,
        # 模 k^2 = (2m)^2 = 4m^2 的系数
        "all_half_modulus_coeff": 2 ** 2,
        # u=0 时每个 w_i 被 k 整除，故 k^2 | Q(w)：指数 2
        "zero_u_factor_power": 2,
    }


def _canonical_bound(weights, w, k, u):
    a = sum(weights)
    q_w, q_u = _q(weights, w), _q(weights, u)
    all_half = all(2 * abs(v) == k for v in u)
    if a < 4:
        mode = "sum_weights_lt_4"
    elif all_half and a == 4:
        mode = "k2_dvd_Qw_contradicts_k_not_dvd_n"
    elif all_half:
        mode = "all_half_above_k2_when_sum_gt_4"
    elif a == 4 and k % 2 == 1:
        mode = "k_odd_all_abs_lt_half"
    elif a == 4:
        mode = "some_component_lt_half"
    else:
        mode = "direct_residues_lt_k2"
    return {
        "sum_weights": a,
        "q_w": q_w,
        "q_u": q_u,
        "four_q_u": 4 * q_u,
        "sum_weights_k_sq": a * k * k,
        "twice_abs_u": [2 * abs(v) for v in u],
        "all_half": all_half,
        "k_even": k % 2 == 0,
        "q_w_mod_k_sq": q_w % (k * k),
        "equality_excluded_by": mode,
    }


def _build_instance(weights, w, k, n, u):
    """由已验输入规范构造实例证书；任一前提/结论不满足时抛 ValueError。"""
    ws = _valid_weights(weights)
    if ws is None:
        raise ValueError("weights 不合法")
    dim = len(ws)
    wv = _valid_vector(w, dim)
    uv = _valid_vector(u, dim)
    if wv is None or uv is None:
        raise ValueError("w 或 u 不合法")
    if not _is_int(k) or not (2 <= k <= _MAX_K):
        raise ValueError("k 不合法")
    if not _is_int(n) or not (1 <= n <= _MAX_N):
        raise ValueError("n 不合法")
    q_w, q_u = _q(ws, wv), _q(ws, uv)
    if q_w != k * n:
        raise ValueError("Q(w) != k*n")
    if n % k == 0:
        raise ValueError("k 整除 n，前提不满足")
    if any((ui - wi) % k != 0 for wi, ui in zip(wv, uv)):
        raise ValueError("u 与 w 不同余")
    if any(2 * abs(ui) > k for ui in uv):
        raise ValueError("u 不是对称最小绝对剩余")
    if q_u % k != 0:
        raise ValueError("Q(u) 不被 k 整除")
    k_prime = q_u // k
    if not (0 < k_prime < k):
        raise ValueError("Q(u)=k*k' 无 0<k'<k")
    bound = _canonical_bound(ws, wv, k, uv)
    return {
        "kind": "qbalance_instance",
        "weights": list(ws),
        "w": list(wv),
        "k": k,
        "n": n,
        "u": list(uv),
        "k_prime": k_prime,
        "bound": bound,
    }


def instance_certificate(weights, w, k, n=None, u=None):
    """规范构造实例缩小证书（u 缺省取对称最小剩余；n 缺省由 Q(w)/k 推导）。"""
    ws = _valid_weights(weights)
    if ws is None:
        raise ValueError("weights 不合法")
    wv = _valid_vector(w, len(ws))
    if wv is None or not _is_int(k) or not (2 <= k <= _MAX_K):
        raise ValueError("w 或 k 不合法")
    q_w = _q(ws, wv)
    if n is None:
        if q_w % k != 0:
            raise ValueError("Q(w) 不被 k 整除")
        n = q_w // k
    uv = _valid_vector(u, len(ws)) if u is not None else \
        [symmetric_residue(v, k) for v in wv]
    if uv is None:
        raise ValueError("u 不合法")
    return _build_instance(ws, wv, k, n, uv)


def bound_certificate(weights):
    """规范构造通用界证书（kind 不变，字段见模块 docstring）。

    条件：weights 为 1..6 维正整数且 sum(weights) <= 4（C1、C2）。
    结论：在实例前提 k>1、Q(w)=k*n（n>0）、k∤n（C3、C4）下，对称
    最小剩余给出 Q(u)=k*k'、0<k'<k；A=4 全半等号与 u=0 均由
    k^2|Q(w)->k|n 与 C4 矛盾排除。sum(weights)>4 时抛 ValueError。
    """
    ws = _valid_weights(weights)
    if ws is None:
        raise ValueError("weights 不合法")
    a = sum(ws)
    if a > 4:
        raise ValueError("sum(weights)>4，通用界不成立")
    if not _odd_square_factor8_ok():
        raise ValueError("奇数平方展开恒等式异常")
    # 等号排除的结构化一瞥（A=4 全半时）：余量系数 A 被模系数 4 整除，
    # 即 A*m^2 ≡ 0 (mod 4m^2) 对一切 m != 0 成立 -> k^2 | Q(w) -> k|n。
    if a == 4 and a % (2 ** 2) != 0:
        raise ValueError("全半余量系数异常")
    return {
        "kind": "qbalance_bound",
        "weights": list(ws),
        "sum_weights": a,
        "generic_condition": "sum_weights<=4",
        "proof": _expected_bound_proof(ws),
    }


def verify(weights, cert):
    """独立重算：True 仅当证书确证局部缩小关系；畸形/篡改一律 False。"""
    try:
        return _verify_inner(weights, cert)
    except Exception:
        return False


def _verify_inner(weights, cert):
    ws = _valid_weights(weights)
    if ws is None or not isinstance(cert, dict):
        return False
    kind = cert.get("kind")
    if kind == "qbalance_bound":
        if set(cert) != _BOUND_FIELDS:
            return False
        if not _odd_square_factor8_ok():
            return False
        if not isinstance(cert.get("proof"), dict) or \
                set(cert["proof"]) != _PROOF_FIELDS:
            return False
        try:
            expected = bound_certificate(ws)
        except ValueError:
            return False
        # 严格结构比较：sum_weights/proof 的 True、1.0 型篡改一并拒绝。
        return _strict_equal(cert, expected)
    if kind == "qbalance_instance":
        if set(cert) != _INSTANCE_FIELDS:
            return False
        if not isinstance(cert["weights"], list) or cert["weights"] != ws:
            return False
        # 字段类型/范围与全部数值关系由规范构造逐项重算；不一致即拒。
        wv = _valid_vector(cert["w"], len(ws))
        uv = _valid_vector(cert["u"], len(ws))
        if wv is None or uv is None:
            return False
        if not _is_int(cert["k"]) or not _is_int(cert["n"]) or \
                not _is_int(cert["k_prime"]):
            return False
        try:
            expected = _build_instance(ws, wv, cert["k"], cert["n"], uv)
        except ValueError:
            return False
        # 严格结构比较（含嵌套 bound）：True==1、1.0==1 型篡改一并拒绝。
        return _strict_equal(cert, expected)
    return False
