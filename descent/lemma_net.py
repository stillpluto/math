"""第一代候选引理神经网络排序器（仅排序，绝不作证明）。

接口 ``load_model(path)`` 返回可调用对象 ``ranker(goal_poly, cand_poly, proof)``，
分数越高越优先。特征只从当前目标多项式、单个候选多项式与候选证明提取；
变量重命名（目标与候选同步）与目标/候选各自的正比例缩放尽量不改变特征：
系数按 L1 归一化，单项式只用次数、指数模式（排序后的指数向量）与
同步重命名下保持的集合交叠，不使用变量名本身。

模型是小型前馈 MLP：输入 -> tanh 隐藏层 -> 线性输出（一个分数）。
训练用配对 logistic 损失（组合中正贡献候选优先于同池未选候选；
未选只是相对对照，不是假命题）与 Adam 真梯度更新，见
``train_pairwise``。排序结果不进入核验器，不能代替证明。

模型 JSON 格式 ``lemma-net/1``：feature_names、hidden、weights
（W1 为 hidden 行、每行 len(feature_names)；b1、W2 长度 hidden；b2 标量）。
仅标准库。
"""
from __future__ import annotations

import json
import math
import random
from fractions import Fraction
from operator import mul
from pathlib import Path

FORMAT = "lemma-net/1"

FEATURE_NAMES = (
    # 目标多项式聚合（10）
    "g_nvar_t", "g_nterm_t", "g_pos_mass", "g_neg_mass", "g_deg_mean_t",
    "g_deg_max_t", "g_deg_spread_t", "g_even_mass", "g_pure_mass", "g_const_mass",
    # 候选多项式聚合（12）
    "c_nvar_t", "c_nterm_t", "c_pos_mass", "c_neg_mass", "c_deg_mean_t",
    "c_deg_max_t", "c_deg_spread_t", "c_even_mass", "c_pure_mass", "c_const_mass",
    "c_var_count_ratio_t", "c_var_subset_frac",
    # 目标-候选交叠与对齐（17）
    "ov_pos_mass", "ov_neg_mass", "ov_absent_mass", "ov_signed_mass", "ov_dot",
    "ov_match_pp", "ov_match_nn", "ov_oppose", "ov_exact_term_frac",
    "cand_pos_on_goal_pos_frac", "cand_pos_on_goal_neg_frac",
    "cand_neg_on_goal_neg_frac", "cand_neg_on_goal_pos_frac",
    "pat_pos_mass", "pat_neg_mass", "pat_any_mass", "nearest_exp_sim",
    # 候选证明结构（13）
    "proof_is_sos", "proof_is_wamgm", "proof_is_circuit", "proof_has_multiplier",
    "proof_item_count_t", "proof_item_size_mean_t", "proof_item_size_max_t",
    "proof_weight_min_rel", "proof_weight_max_share", "proof_param_dispersion",
    "proof_pos_coeff_frac", "proof_outer_goal_pos_frac", "proof_cross_goal_neg_frac",
)


def _frac(value):
    """系数转 Fraction：接受 Fraction/int/str/float，其余记 0。"""
    if isinstance(value, Fraction):
        return value
    if isinstance(value, bool):
        return Fraction(int(value))
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str):
        try:
            return Fraction(value)
        except (ValueError, ZeroDivisionError):
            return Fraction(0)
    if isinstance(value, float):
        if not math.isfinite(value):
            return Fraction(0)
        return Fraction(value).limit_denominator(10 ** 6)
    try:
        return Fraction(value)
    except (TypeError, ValueError, ZeroDivisionError):
        return Fraction(0)


def _norm_poly(poly):
    """多项式 dict -> L1 归一化 {term: Fraction}（正比例缩放不变）。"""
    if not isinstance(poly, dict):
        return {}
    out = {}
    for term, coeff in poly.items():
        if not isinstance(term, str):
            continue
        value = _frac(coeff)
        if value:
            key = "".join(sorted(term))
            out[key] = out.get(key, Fraction(0)) + value
    out = {k: v for k, v in out.items() if v}
    total = sum(abs(v) for v in out.values())
    if not total:
        return {}
    return {k: v / total for k, v in out.items()}


def _vars_of(poly):
    out = set()
    for term in poly:
        out.update(term)
    return out


def _exp_pattern(term):
    """排序后的指数向量，如 'aab' -> (2, 1)；变量重命名不变。"""
    counts = {}
    for ch in term:
        counts[ch] = counts.get(ch, 0) + 1
    return tuple(sorted(counts.values(), reverse=True))


def _is_even(term):
    counts = {}
    for ch in term:
        counts[ch] = counts.get(ch, 0) + 1
    return all(v % 2 == 0 for v in counts.values())


def _deg_t(deg):
    return deg / (deg + 2.0) if deg > 0 else 0.0


def _count_t(n):
    return min(math.log1p(n) / 3.0, 1.0) if n > 0 else 0.0


def _poly_agg(poly):
    """已归一化多项式的 10 个聚合特征（顺序与 FEATURE_NAMES 前两组对应）。"""
    if not poly:
        return [0.0] * 10
    terms = list(poly)
    pos_mass = sum(float(v) for v in poly.values() if v > 0)
    neg_mass = sum(float(-v) for v in poly.values() if v < 0)
    degs = [len(t) for t in terms]
    mean_deg = sum(float(abs(poly[t])) * len(t) for t in terms)
    even_mass = sum(float(abs(poly[t])) for t in terms if _is_even(t))
    pure_mass = sum(float(abs(poly[t])) for t in terms if t and len(set(t)) == 1)
    const_mass = float(abs(poly.get("", Fraction(0))))
    max_deg, min_deg = max(degs), min(degs)
    return [
        _count_t(len(_vars_of(poly))),
        _count_t(len(terms)),
        pos_mass,
        neg_mass,
        _deg_t(mean_deg),
        _deg_t(float(max_deg)),
        (max_deg - min_deg) / (max_deg + 2.0),
        even_mass,
        pure_mass,
        const_mass,
    ]


def _decode(encoded):
    """证明内的编码多项式 {term: str} -> {term: Fraction}（不归一化）。"""
    if not isinstance(encoded, dict):
        return {}
    out = {}
    for term, coeff in encoded.items():
        if isinstance(term, str):
            value = _frac(coeff)
            if value:
                out[term] = value
    return out


def _proof_features(proof, goal_norm):
    """13 个证明特征；规则缺失/格式异常时对应项为 0，不抛错。"""
    node = proof if isinstance(proof, dict) else {}
    while isinstance(node, dict) and node.get("rule") == "lemma":
        inner = node.get("lemma_proof")
        node = inner if isinstance(inner, dict) else {}
    rule = node.get("rule") if isinstance(node, dict) else None
    weights = []          # 有效权重（amount 已折入），同组可比
    sizes = []            # 每件的项数
    dispersions = []      # 每件参数离散比 min/max
    pos_coeff = tot_coeff = 0
    outer = []            # (outer 单项式, 权重) 外层项
    cross = []            # (交叉/目标单项式, 权重)
    if rule == "sos":
        for square in node.get("squares") or []:
            if not isinstance(square, dict):
                continue
            weight = _frac(square.get("weight", 0))
            body = _decode(square.get("poly"))
            if weight <= 0 or not body:
                continue
            weights.append(float(weight))
            sizes.append(len(body))
            vals = [abs(float(v)) for v in body.values()]
            dispersions.append(min(vals) / max(vals) if vals and max(vals) > 0 else 0.0)
            for term, coeff in body.items():
                tot_coeff += 1
                if coeff > 0:
                    pos_coeff += 1
                outer.append(("".join(sorted(term + term)), float(weight * coeff * coeff)))
            terms = list(body)
            for i in range(len(terms)):
                for j in range(i + 1, len(terms)):
                    a, b = terms[i], terms[j]
                    cross.append(("".join(sorted(a + b)),
                                  abs(float(weight * 2 * body[a] * body[b]))))
    elif rule == "wamgm":
        for group in node.get("groups") or []:
            if not isinstance(group, dict):
                continue
            monos = [m for m in (group.get("monos") or []) if isinstance(m, str)]
            gweights = [_frac(w) for w in (group.get("weights") or [])]
            amount = _frac(group.get("amount", 0))
            if not monos or len(monos) != len(gweights) or amount <= 0 \
                    or any(w <= 0 for w in gweights):
                continue
            sizes.append(len(monos))
            eff = [float(amount * w) for w in gweights]
            weights.extend(eff)
            dispersions.append(min(eff) / max(eff) if eff and max(eff) > 0 else 0.0)
            pos_coeff += len(eff)
            tot_coeff += len(eff)
            for mono_str, w in zip(monos, eff):
                outer.append(("".join(sorted(mono_str)), w))
            target = group.get("target")
            if isinstance(target, str):
                cross.append(("".join(sorted(target)), float(amount)))
    elif rule == "circuit":
        for circ in node.get("circuits") or []:
            if not isinstance(circ, dict):
                continue
            amount = _frac(circ.get("amount", 0))
            a, b = circ.get("a"), circ.get("b")
            if amount <= 0 or not isinstance(a, str) or not isinstance(b, str):
                continue
            weights.append(float(amount))
            sizes.append(2)
            dispersions.append(1.0)
            pos_coeff += 1
            tot_coeff += 1
            outer.append(("".join(sorted(a + a)), float(amount)))
            outer.append(("".join(sorted(b + b)), float(amount)))
            cross.append(("".join(sorted(a + b)), float(amount)))
    total_w = sum(weights)
    outer_total = sum(w for _m, w in outer)
    cross_total = sum(w for _m, w in cross)
    outer_on_pos = (sum(w for m, w in outer if goal_norm.get(m, Fraction(0)) > 0)
                    / outer_total) if outer_total > 0 else 0.0
    cross_on_neg = (sum(w for m, w in cross if goal_norm.get(m, Fraction(0)) < 0)
                    / cross_total) if cross_total > 0 else 0.0
    mean_size = sum(sizes) / len(sizes) if sizes else 0.0
    return [
        1.0 if rule == "sos" else 0.0,
        1.0 if rule == "wamgm" else 0.0,
        1.0 if rule == "circuit" else 0.0,
        1.0 if isinstance(node, dict) and node.get("multiplier") is not None else 0.0,
        _count_t(len(sizes)),
        _deg_t(mean_size),
        _deg_t(float(max(sizes)) if sizes else 0.0),
        min((min(weights) / total_w) * len(weights), 1.0) if weights and total_w > 0 else 0.0,
        (max(weights) / total_w) if weights and total_w > 0 else 0.0,
        (sum(dispersions) / len(dispersions)) if dispersions else 0.0,
        (pos_coeff / tot_coeff) if tot_coeff else 0.0,
        outer_on_pos,
        cross_on_neg,
    ]


def extract_features(goal_poly, cand_poly, proof=None):
    """从目标多项式 + 单个候选多项式/证明提取固定长特征（见 FEATURE_NAMES）。

    系数接受 Fraction/int/str/float 的 dict；proof 为候选证明节点 dict 或 None。
    变量重命名（目标与候选同步）与各自正比例缩放下尽量不变。
    """
    goal = _norm_poly(goal_poly)
    cand = _norm_poly(cand_poly)
    feats = []
    feats.extend(_poly_agg(goal))
    feats.extend(_poly_agg(cand))
    g_vars, c_vars = _vars_of(goal), _vars_of(cand)
    feats.append(min(len(c_vars) / len(g_vars), 2.0) / 2.0 if g_vars
                 else (1.0 if c_vars else 0.0))
    feats.append(len(c_vars & g_vars) / len(c_vars) if c_vars else 0.0)

    ov_pos = ov_neg = ov_absent = signed = dot = 0.0
    match_pp = match_nn = oppose = 0.0
    exact = 0
    for term, coeff in cand.items():
        c = float(coeff)
        g = goal.get(term)
        if g is None:
            ov_absent += abs(c)
        else:
            exact += 1
            gv = float(g)
            dot += c * gv
            signed += abs(c) * (1.0 if gv > 0 else -1.0)
            if gv > 0:
                ov_pos += abs(c)
            else:
                ov_neg += abs(c)
            if c > 0 and gv > 0:
                match_pp += c * gv
            elif c < 0 and gv < 0:
                match_nn += c * gv
            else:
                oppose += c * gv
    c_pos_mass = sum(float(v) for v in cand.values() if v > 0)
    c_neg_mass = sum(float(-v) for v in cand.values() if v < 0)
    pos_on_pos = sum(float(cand[t]) for t in cand
                     if cand[t] > 0 and goal.get(t, Fraction(0)) > 0)
    pos_on_neg = sum(float(cand[t]) for t in cand
                     if cand[t] > 0 and goal.get(t, Fraction(0)) < 0)
    neg_on_neg = sum(float(-cand[t]) for t in cand
                     if cand[t] < 0 and goal.get(t, Fraction(0)) < 0)
    neg_on_pos = sum(float(-cand[t]) for t in cand
                     if cand[t] < 0 and goal.get(t, Fraction(0)) > 0)
    pat_pos_terms = {_exp_pattern(t) for t, v in goal.items() if v > 0}
    pat_neg_terms = {_exp_pattern(t) for t, v in goal.items() if v < 0}
    pat_pos = pat_neg = pat_any = 0.0
    goal_patterns = [_exp_pattern(t) for t in goal]
    nearest_num = 0.0
    for term, coeff in cand.items():
        mass = float(abs(coeff))
        pat = _exp_pattern(term)
        if pat in pat_pos_terms:
            pat_pos += mass
        if pat in pat_neg_terms:
            pat_neg += mass
        if pat_pos_terms and pat in pat_pos_terms or pat in pat_neg_terms:
            pat_any += mass
        if goal_patterns:
            best = None
            for gp in goal_patterns:
                width = max(len(pat), len(gp))
                dist = sum(abs((pat[i] if i < len(pat) else 0)
                               - (gp[i] if i < len(gp) else 0)) for i in range(width))
                if best is None or dist < best:
                    best = dist
            nearest_num += mass / (1.0 + best)
    feats.extend([
        ov_pos, ov_neg, ov_absent, signed, dot, match_pp, match_nn, oppose,
        exact / len(cand) if cand else 0.0,
        pos_on_pos / c_pos_mass if c_pos_mass > 0 else 0.0,
        pos_on_neg / c_pos_mass if c_pos_mass > 0 else 0.0,
        neg_on_neg / c_neg_mass if c_neg_mass > 0 else 0.0,
        neg_on_pos / c_neg_mass if c_neg_mass > 0 else 0.0,
        pat_pos, pat_neg, pat_any, nearest_num,
    ])
    feats.extend(_proof_features(proof, goal))
    return [float(x) for x in feats]


# ---------------------------------------------------------------------------
# MLP 模型：W1 为 hidden 行（每行 len = 输入维度），tanh 隐藏层，线性输出。
# ---------------------------------------------------------------------------

def _zeros_like_nested(value):
    if isinstance(value, list):
        return [_zeros_like_nested(v) for v in value]
    return 0.0


def make_model(n_features, hidden=12, seed=0):
    """随机初始化模型 dict（Xavier 量级的高斯，固定种子可复现）。"""
    if n_features <= 0 or hidden <= 0:
        raise ValueError("输入维度与隐藏层宽度须为正")
    rng = random.Random(seed)
    scale1 = math.sqrt(2.0 / (n_features + hidden))
    scale2 = math.sqrt(2.0 / (hidden + 1))
    return {
        "format": FORMAT,
        "feature_names": list(FEATURE_NAMES[:n_features])
        if n_features == len(FEATURE_NAMES) else [f"f{i}" for i in range(n_features)],
        "hidden": hidden,
        "weights": {
            "W1": [[rng.gauss(0.0, scale1) for _ in range(n_features)]
                   for _ in range(hidden)],
            "b1": [0.0] * hidden,
            "W2": [rng.gauss(0.0, scale2) for _ in range(hidden)],
            "b2": 0.0,
        },
    }


def _forward(model, x):
    weights = model["weights"]
    hidden_act = []
    for row, bias in zip(weights["W1"], weights["b1"]):
        hidden_act.append(math.tanh(bias + sum(map(mul, x, row))))
    score = float(weights["b2"]) + sum(map(mul, hidden_act, weights["W2"]))
    return hidden_act, score


def score_features(model, x):
    """对已提取的特征向量打分（分数高 = 优先）。"""
    values = [float(v) for v in x]
    if len(values) != len(model["weights"]["W1"][0]):
        raise ValueError("特征维度与模型不符")
    return _forward(model, values)[1]


def _sigmoid(z):
    if z >= 0:
        return 1.0 / (1.0 + math.exp(-z))
    e = math.exp(z)
    return e / (1.0 + e)


def _pair_loss_term(diff):
    if diff >= 0:
        return math.log1p(math.exp(-diff))
    return -diff + math.log1p(math.exp(diff))


def pairwise_loss(model, groups):
    """配对 logistic 损失均值：groups 为 [(正特征列表, 负特征列表), ...]。"""
    total, count = 0.0, 0
    for positives, negatives in groups:
        if not positives or not negatives:
            continue
        pos_scores = [score_features(model, x) for x in positives]
        neg_scores = [score_features(model, x) for x in negatives]
        for ps in pos_scores:
            for ns in neg_scores:
                total += _pair_loss_term(ps - ns)
                count += 1
    return total / count if count else 0.0


def train_pairwise(groups, *, hidden=12, epochs=18, seed=0, learning_rate=0.02,
                   l2=1e-4, batch_groups=8):
    """配对偏好训练（真实梯度更新，Adam）。返回 (model, history)。

    history 为 [(epoch, 该轮小批量平均配对损失), ...]，epoch 0 为初始全量损失。
    负样本只是同池相对对照，不是假命题；分组须由调用方按题预先切分。
    """
    clean = []
    dim = None
    for positives, negatives in groups:
        pos = [[float(v) for v in x] for x in positives]
        neg = [[float(v) for v in x] for x in negatives]
        if not pos or not neg:
            continue
        for x in pos + neg:
            if dim is None:
                dim = len(x)
            elif len(x) != dim:
                raise ValueError("同一次训练的特征维度须一致")
        clean.append((pos, neg))
    if not clean or dim is None:
        raise ValueError("训练组须至少一组同时含正、负样本")
    model = make_model(dim, hidden=hidden, seed=seed)
    weights = model["weights"]
    mom = {k: _zeros_like_nested(v) for k, v in weights.items()}
    vel = {k: _zeros_like_nested(v) for k, v in weights.items()}
    rng = random.Random(seed + 7919)
    history = [(0, pairwise_loss(model, clean))]
    step = 0
    beta1, beta2, eps = 0.9, 0.999, 1e-8
    for epoch in range(1, epochs + 1):
        order = list(range(len(clean)))
        rng.shuffle(order)
        epoch_loss, epoch_pairs = 0.0, 0
        for start in range(0, len(order), batch_groups):
            batch_idx = order[start:start + batch_groups]
            samples, group_pos, group_neg = [], [], []
            for gi in batch_idx:
                pos, neg = clean[gi]
                p_idx = list(range(len(samples), len(samples) + len(pos)))
                samples.extend(pos)
                n_idx = list(range(len(samples), len(samples) + len(neg)))
                samples.extend(neg)
                group_pos.append(p_idx)
                group_neg.append(n_idx)
            acts, scores = [], []
            for x in samples:
                act, score = _forward(model, x)
                acts.append(act)
                scores.append(score)
            dscore = [0.0] * len(samples)
            pairs = 0
            for p_idx, n_idx in zip(group_pos, group_neg):
                for pi in p_idx:
                    for ni in n_idx:
                        diff = scores[pi] - scores[ni]
                        epoch_loss += _pair_loss_term(diff)
                        pairs += 1
                        delta = _sigmoid(diff) - 1.0
                        dscore[pi] += delta
                        dscore[ni] -= delta
            epoch_pairs += pairs
            if not pairs:
                continue
            inv = 1.0 / pairs
            gW1 = [[0.0] * dim for _ in range(hidden)]
            gb1 = [0.0] * hidden
            gW2 = [0.0] * hidden
            gb2 = 0.0
            W2 = weights["W2"]
            for si, x in enumerate(samples):
                ds = dscore[si] * inv
                if ds == 0.0:
                    continue
                act = acts[si]
                gb2 += ds
                for j in range(hidden):
                    gW2[j] += ds * act[j]
                    dz = ds * W2[j] * (1.0 - act[j] * act[j])
                    gb1[j] += dz
                    grow = gW1[j]
                    for i, xi in enumerate(x):
                        grow[i] += dz * xi
            for j in range(hidden):
                gW2[j] += l2 * W2[j]
                grow, wrow = gW1[j], weights["W1"][j]
                for i in range(dim):
                    grow[i] += l2 * wrow[i]
            step += 1
            bc1 = 1.0 - beta1 ** step
            bc2 = 1.0 - beta2 ** step
            for j in range(hidden):
                for i in range(dim):
                    _adam_scalar(weights["W1"][j], mom["W1"][j], vel["W1"][j],
                                 gW1[j][i], i, learning_rate, beta1, beta2, eps, bc1, bc2)
                _adam_scalar(weights["b1"], mom["b1"], vel["b1"], gb1[j], j,
                             learning_rate, beta1, beta2, eps, bc1, bc2)
                _adam_scalar(weights["W2"], mom["W2"], vel["W2"], gW2[j], j,
                             learning_rate, beta1, beta2, eps, bc1, bc2)
            weights["b2"], mom["b2"], vel["b2"] = _adam_value(
                float(weights["b2"]), mom["b2"], vel["b2"], gb2,
                learning_rate, beta1, beta2, eps, bc1, bc2)
        history.append((epoch, epoch_loss / epoch_pairs if epoch_pairs else 0.0))
    return model, history


def _adam_scalar(param, mom, vel, grad, idx, lr, b1, b2, eps, bc1, bc2):
    mom[idx] = b1 * mom[idx] + (1 - b1) * grad
    vel[idx] = b2 * vel[idx] + (1 - b2) * grad * grad
    param[idx] -= lr * (mom[idx] / bc1) / (math.sqrt(vel[idx] / bc2) + eps)


def _adam_value(param, mom, vel, grad, lr, b1, b2, eps, bc1, bc2):
    new_mom = b1 * mom + (1 - b1) * grad
    new_vel = b2 * vel + (1 - b2) * grad * grad
    new_param = param - lr * (new_mom / bc1) / (math.sqrt(new_vel / bc2) + eps)
    return new_param, new_mom, new_vel


class LemmaRanker:
    """可调用排序器：ranker(goal_poly, cand_poly, proof) -> float（高分优先）。

    仅供搜索排序，绝不作证明；被排序候选仍须经原核验器独立重放。
    """

    def __init__(self, model):
        self.model = model
        self.feature_names = tuple(model.get("feature_names") or FEATURE_NAMES)

    def score_features(self, features):
        return score_features(self.model, features)

    def __call__(self, poly, p, proof=None):
        return self.score_features(extract_features(poly, p, proof))

    def to_dict(self):
        return json.loads(json.dumps(self.model))


def _validate_model(data):
    if not isinstance(data, dict) or data.get("format") != FORMAT:
        raise ValueError(f"模型文件格式须为 {FORMAT}")
    names = data.get("feature_names")
    weights = data.get("weights")
    hidden = data.get("hidden")
    if not isinstance(names, list) or not names \
            or not all(isinstance(n, str) for n in names):
        raise ValueError("模型 feature_names 不合法")
    if type(hidden) is not int or hidden <= 0 or not isinstance(weights, dict):
        raise ValueError("模型 hidden/weights 不合法")
    W1, b1, W2, b2 = weights.get("W1"), weights.get("b1"), weights.get("W2"), weights.get("b2")
    dim = len(names)
    if not (isinstance(W1, list) and len(W1) == hidden
            and all(isinstance(r, list) and len(r) == dim for r in W1)
            and isinstance(b1, list) and len(b1) == hidden
            and isinstance(W2, list) and len(W2) == hidden
            and isinstance(b2, (int, float)) and not isinstance(b2, bool)):
        raise ValueError("模型权重形状与 feature_names 不符")

    def finite(value):
        return isinstance(value, (int, float)) and not isinstance(value, bool) \
            and math.isfinite(float(value))

    flat = [v for r in W1 for v in r] + list(b1) + list(W2) + [b2]
    if not all(finite(v) for v in flat):
        raise ValueError("模型权重含非有限数")
    return {
        "format": FORMAT,
        "feature_names": list(names),
        "hidden": hidden,
        "weights": {
            "W1": [[float(v) for v in r] for r in W1],
            "b1": [float(v) for v in b1],
            "W2": [float(v) for v in W2],
            "b2": float(b2),
        },
    }


def load_model(path):
    """从 JSON 模型文件加载排序器，返回可调用对象 ranker(poly, p, proof)。

    poly 为目标多项式、p 为候选多项式（均 dict：单项式串 -> 系数，
    系数可为 Fraction/int/str），proof 为候选证明节点 dict 或 None。
    返回 float 分数，高分优先；仅排序，不作证明。
    """
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    return LemmaRanker(_validate_model(data))


def save_model(model, path):
    """把模型 dict 或 LemmaRanker 写为模型 JSON（权重保留完整 float）。"""
    data = model.to_dict() if isinstance(model, LemmaRanker) else model
    checked = _validate_model(data)
    Path(path).write_text(
        json.dumps(checked, ensure_ascii=False, separators=(",", ":")) + "\n",
        encoding="utf-8")
    return checked
