"""第一代神经网络候选引理排序器：可复现训练与验证（仅标准库）。

命令（仓库根目录）：
    python3 train_lemma_net.py

数据：固定种子合成多种结构的真不等式题（构造即为 AM-GM/平方和/等式
推论组合），加 results/phase15-bank.json 的原题（只取 goal/given/domain）。
每题用空引理库真实冷发现 ``lemma_search.search(mode='discover',
lemma_trace=trace)``，最终证书经 ``proofcheck.verify`` 独立核验后，才从
组合的正贡献候选提取偏好；同池未选项仅作相对排序对照，不是假命题。
按题的规范群（变量重命名 + 每条事实正缩放下同构）整组切分训练/内部
验证，避免同构泄漏；本脚本不读取任何 holdout/盲测文件。

产物：results/phase17-net.json（MLP 权重，仅排序、不作证明）与
results/phase17-training.json（生成参数、训练/验证题目原文清单、样本量、
种子、初末损失、内部验证与原排序的 top-k 召回等指标）。
"""
import hashlib
import json
import random
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, groupby, permutations
from pathlib import Path

from descent.lemma_bank import LemmaBank
from descent.lemma_net import (FEATURE_NAMES, extract_features, load_model,
                               pairwise_loss, save_model, train_pairwise)
from descent.lemma_search import search as discover_search
from descent.proofcheck import decode_poly, verify
from descent.statement import parse_problem

SEED = 20261222
ROOT = Path(__file__).resolve().parent
BANK_PATH = ROOT / "results" / "phase15-bank.json"
MODEL_PATH = ROOT / "results" / "phase17-net.json"
REPORT_PATH = ROOT / "results" / "phase17-training.json"

DISCOVERY_DEADLINE_S = 0.8
VAL_FRACTION = 0.25
NEG_CAP = 16
HIDDEN = 12
EPOCHS = 18
LEARNING_RATE = 0.02
L2 = 1e-4
BATCH_GROUPS = 8

FAMILY_COUNTS = {
    "muirhead2": 55,
    "muirhead_cyclic": 55,
    "amgm_general": 65,
    "sos_mix": 65,
    "sos_amgm_mix": 40,
    "equality_sum": 35,
    "equality_special": 25,
    "templates": 25,
}
FAMILY_DESCRIPTIONS = {
    "muirhead2": "两变量齐次 Muirhead 型: 纯幂之和 >= 混合单项式(WAMGM 构造)",
    "muirhead_cyclic": "三/四变量循环或全对纯幂 AM-GM 组合",
    "amgm_general": "随机外层单项式与简单有理权的加权 AM-GM 组合 + 松弛正项",
    "sos_mix": "二至六次二/三项平方组合 + 松弛正项, 展开为 >=0",
    "sos_amgm_mix": "四次平方与二项 AM-GM 混合组合 + 松弛正项",
    "equality_sum": "等式和给定下纯幂和下界 (等值点取下界)",
    "equality_special": "xy=常数或平方和=1 的等式下纯幂和下界",
    "templates": "加权和幂 >= 常数*变量积等经典模板的随机系数/变量版本",
    "phase15_bank": "results/phase15-bank.json 原题, 只取 goal/given/domain 冷发现",
}

LETTERS = "abcdefgh"
AMOUNTS = [Fraction(1), Fraction(1), Fraction(2), Fraction(3),
           Fraction(1, 2), Fraction(3, 2)]


# ---------------------------------------------------------------------------
# 多项式构造与渲染（内部 dict: mono 串 -> Fraction；渲染为项目解析语言）
# ---------------------------------------------------------------------------

def _add(poly, mono, coeff):
    if coeff:
        poly[mono] = poly.get(mono, Fraction(0)) + coeff
        if not poly[mono]:
            del poly[mono]


def _mono(vars_, exps):
    return "".join(sorted("".join(v * e for v, e in zip(vars_, exps))))


def _all_exps(n, degree):
    out = []
    for combo in combinations_with_replacement(range(n), degree):
        exps = [0] * n
        for idx in combo:
            exps[idx] += 1
        out.append(tuple(exps))
    return out


def _fmt_mono(mono):
    if not mono:
        return "1"
    parts = []
    for ch, group in groupby(sorted(mono)):
        e = len(list(group))
        parts.append(ch if e == 1 else f"{ch}^{e}")
    return "*".join(parts)


def _term_text(coeff, mono):
    """coeff 为正的 Fraction，渲染一项。"""
    c = str(coeff)
    if not mono:
        return c
    body = _fmt_mono(mono)
    return body if coeff == 1 else f"{c}*{body}"


def _render_goal(poly):
    pos = sorted((t for t, v in poly.items() if v > 0), key=lambda t: (-len(t), t))
    neg = sorted((t for t, v in poly.items() if v < 0), key=lambda t: (-len(t), t))
    lhs = "+".join(_term_text(poly[t], t) for t in pos) or "0"
    rhs = "+".join(_term_text(-poly[t], t) for t in neg) or "0"
    return f"{lhs}>={rhs}"


def _pick_vars(rng, n):
    return rng.sample(LETTERS, n)


def _given_nonneg(vars_):
    return ",".join(f"{v}>=0" for v in vars_)


def _add_pair_amgm(poly, mono_a, mono_b, target, w_a, w_b, amount):
    _add(poly, mono_a, amount * w_a)
    _add(poly, mono_b, amount * w_b)
    _add(poly, target, -amount)


def _add_slack(rng, poly, monos, count=1):
    for mono in rng.sample(monos, min(count, len(monos))):
        _add(poly, mono, rng.choice([Fraction(1, 2), Fraction(1), Fraction(2)]))


def _square_add(poly, body, amount):
    for a, ca in body.items():
        for b, cb in body.items():
            _add(poly, "".join(sorted(a + b)), amount * ca * cb)


def _random_body(rng, vars_, root_degree):
    all_monos = [_mono(vars_, e) for e in _all_exps(len(vars_), root_degree)]
    size = min(rng.choice([2, 2, 3]), len(all_monos))
    roots = rng.sample(all_monos, size)
    coeffs = [Fraction(1)] + [rng.choice([Fraction(1), Fraction(-1), Fraction(2),
                                          Fraction(-2), Fraction(1, 2),
                                          Fraction(-1, 2), Fraction(3), Fraction(-3)])
                              for _ in range(size - 1)]
    return dict(zip(roots, coeffs))


def _problem(goal, given, family):
    return {"goal": goal, "given": given, "domain": "real", "family": family}


# ---------------------------------------------------------------------------
# 合成题族（构造保证为真；仍须经冷发现 + 独立核验才入训练偏好）
# ---------------------------------------------------------------------------

def _gen_muirhead2(rng):
    vars_ = _pick_vars(rng, 2)
    d = rng.choice([2, 3, 4, 5, 6])
    poly = {}
    pure = [_mono(vars_, (d, 0)), _mono(vars_, (0, d))]
    splits = [t for t in range(1, d) if rng.random() < 0.65] or [rng.randrange(1, d)]
    for t in splits:
        _add_pair_amgm(poly, pure[0], pure[1], _mono(vars_, (d - t, t)),
                       Fraction(d - t, d), Fraction(t, d), rng.choice(AMOUNTS))
    slack = [rng.choice([Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1)])
             for _ in pure]
    if len(splits) < 2 and not any(slack):
        slack[0] = Fraction(1)
    for mono, s in zip(pure, slack):
        _add(poly, mono, s)
    return _problem(_render_goal(poly), _given_nonneg(vars_), "muirhead2")


def _gen_muirhead_cyclic(rng):
    vars_ = _pick_vars(rng, rng.choice([3, 3, 4]))
    n = len(vars_)
    d = rng.choice([2, 3, 4])
    pure = [_mono(vars_, tuple(d if j == i else 0 for j in range(n))) for i in range(n)]
    if rng.random() < 0.7:
        pairs = [(i, (i + 1) % n) for i in range(n)]
    else:
        pairs = list(combinations(range(n), 2))
    poly = {}
    for i, j in pairs:
        t = rng.randrange(1, d)
        exps = [0] * n
        exps[i], exps[j] = d - t, t
        _add_pair_amgm(poly, pure[i], pure[j], _mono(vars_, exps),
                       Fraction(d - t, d), Fraction(t, d), rng.choice(AMOUNTS))
    _add_slack(rng, poly, pure, count=rng.choice([1, 2]))
    return _problem(_render_goal(poly), _given_nonneg(vars_), "muirhead_cyclic")


_W2 = [(Fraction(1, 2), Fraction(1, 2)), (Fraction(2, 3), Fraction(1, 3)),
       (Fraction(1, 3), Fraction(2, 3)), (Fraction(3, 4), Fraction(1, 4)),
       (Fraction(1, 4), Fraction(3, 4)), (Fraction(2, 5), Fraction(3, 5)),
       (Fraction(3, 5), Fraction(2, 5))]
_W3 = [(Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
       (Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)),
       (Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)),
       (Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)),
       (Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)),
       (Fraction(1, 5), Fraction(3, 5), Fraction(1, 5)),
       (Fraction(1, 5), Fraction(1, 5), Fraction(3, 5))]


def _gen_amgm_general(rng):
    vars_ = _pick_vars(rng, rng.choice([3, 4]))
    n = len(vars_)
    d = rng.choice([2, 3, 4, 4])
    all_exps = _all_exps(n, d)
    all_monos = [_mono(vars_, e) for e in all_exps]
    exp_of = dict(zip(all_monos, all_exps))
    want = rng.choice([2, 3, 3, 4])
    lemmas, seen = [], set()
    for _ in range(80):
        if len(lemmas) >= want:
            break
        size = rng.choice([2, 2, 3])
        outer = rng.sample(all_monos, size)
        weights = rng.choice(_W2 if size == 2 else _W3)
        target_exps = []
        for coord in range(n):
            value = sum(w * exp_of[m][coord] for w, m in zip(weights, outer))
            if value.denominator != 1:
                break
            target_exps.append(int(value))
        if len(target_exps) != n:
            continue
        target = _mono(vars_, target_exps)
        if target in outer:
            continue
        key = (tuple(sorted(outer)), target, weights)
        if key in seen:
            continue
        seen.add(key)
        lemmas.append((outer, weights, target))
    poly = {}
    for outer, weights, target in lemmas:
        amount = rng.choice(AMOUNTS)
        for mono, w in zip(outer, weights):
            _add(poly, mono, amount * w)
        _add(poly, target, -amount)
    if not lemmas:
        pure0 = _mono(vars_, tuple(d if j == 0 else 0 for j in range(n)))
        pure1 = _mono(vars_, tuple(d if j == n - 1 else 0 for j in range(n)))
        if d % 2 == 0:
            _add_pair_amgm(poly, pure0, pure1, _mono(vars_, tuple(
                d // 2 if j in (0, n - 1) else 0 for j in range(n))),
                Fraction(1, 2), Fraction(1, 2), Fraction(1))
        else:
            _add(poly, pure0, Fraction(1))
            _add(poly, pure1, Fraction(1))
    _add_slack(rng, poly, all_monos, count=rng.choice([1, 2]))
    return _problem(_render_goal(poly), _given_nonneg(vars_), "amgm_general")


def _gen_sos(rng):
    degree = rng.choice([2, 2, 4, 4, 6])
    n = 2 if degree == 6 else rng.choice([2, 3, 3, 4])
    vars_ = _pick_vars(rng, n)
    slack_monos = [_mono(vars_, e) for e in _all_exps(n, degree)]
    best = None
    for _attempt in range(20):
        poly = {}
        for _i in range(rng.choice([1, 2, 2, 3])):
            _square_add(poly, _random_body(rng, vars_, degree // 2), rng.choice(AMOUNTS))
        _add_slack(rng, poly, slack_monos, count=rng.choice([1, 2]))
        best = poly
        if len(poly) >= 3 and any(v < 0 for v in poly.values()):
            break
    return _problem(_render_goal(best), "", "sos_mix")


def _gen_sos_amgm(rng):
    vars_ = _pick_vars(rng, rng.choice([3, 4]))
    n = len(vars_)
    degree = 4
    all_exps = _all_exps(n, degree)
    all_monos = [_mono(vars_, e) for e in all_exps]
    pure = [_mono(vars_, tuple(degree if j == i else 0 for j in range(n)))
            for i in range(n)]
    poly = {}
    for _i in range(rng.choice([1, 2])):
        _square_add(poly, _random_body(rng, vars_, 2), rng.choice(AMOUNTS))
    for _i in range(rng.choice([1, 2])):
        i, j = rng.sample(range(n), 2)
        t = rng.randrange(1, degree)
        exps = [0] * n
        exps[i], exps[j] = degree - t, t
        _add_pair_amgm(poly, pure[i], pure[j], _mono(vars_, exps),
                       Fraction(degree - t, degree), Fraction(t, degree),
                       rng.choice(AMOUNTS))
    _add_slack(rng, poly, all_monos, count=1)
    return _problem(_render_goal(poly), _given_nonneg(vars_), "sos_amgm_mix")


def _gen_equality_sum(rng):
    n = rng.choice([2, 2, 3, 3, 4])
    d = rng.choice([2, 3, 4, 5] if n == 2 else [2, 3])
    s = rng.choice([1, 2, 3, 4, 6, 8, 10, 12])
    vars_ = _pick_vars(rng, n)
    lhs = "+".join(f"{v}^{d}" for v in vars_)
    rhs = str(Fraction(s ** d, n ** (d - 1)))
    given = [f"{'+'.join(vars_)}={s}"]
    if rng.random() < 0.75:
        given.extend(f"{v}>=0" for v in vars_)
    return _problem(f"{lhs}>={rhs}", ",".join(given), "equality_sum")


def _gen_equality_special(rng):
    kind = rng.choice(["xy_even", "xy_odd", "sumsq1"])
    vars_ = _pick_vars(rng, 2)
    nonneg = ",".join(f"{v}>=0" for v in vars_)
    if kind == "sumsq1":
        n = rng.choice([2, 2, 3])
        vs = _pick_vars(rng, n)
        nn = ",".join(f"{v}>=0" for v in vs)
        given = f"{'+'.join(f'{v}^2' for v in vs)}=1,{nn}"
        power = rng.choice([4, 6])
        lhs = "+".join(f"{v}^{power}" for v in vs)
        # 下界: sum v^4 >= 1/n; sum v^6 >= (sum v^2)^3/n^2 = 1/n^2
        rhs = str(Fraction(1, n * n) if power == 6 else Fraction(1, n))
        return _problem(f"{lhs}>={rhs}", given, "equality_special")
    if kind == "xy_odd":
        root = rng.choice([1, 2, 3])
        c = root * root
        lhs = f"{vars_[0]}^3+{vars_[1]}^3"
        return _problem(f"{lhs}>={2 * root ** 3}",
                        f"{vars_[0]}*{vars_[1]}={c},{nonneg}", "equality_special")
    e = rng.choice([2, 4, 6])
    c = rng.choice([1, 2, 4, 9])
    lhs = f"{vars_[0]}^{e}+{vars_[1]}^{e}"
    rhs = 2 * c ** (e // 2)
    return _problem(f"{lhs}>={rhs}", f"{vars_[0]}*{vars_[1]}={c},{nonneg}",
                    "equality_special")


def _gen_template(rng):
    kind = rng.choice(["weighted_amgm", "weighted_amgm", "square3", "prod3"])
    if kind == "weighted_amgm":
        # n=2 时目标恰是单个平方的正倍式，会被阶段16的候选射线去重排除，故不用
        n = rng.choice([3, 3, 4])
        vars_ = _pick_vars(rng, n)
        weights = [rng.choice([1, 1, 2, 3]) for _ in range(n)]
        inside = "+".join(v if w == 1 else f"{w}*{v}" for v, w in zip(vars_, weights))
        coeff = n ** n
        for w in weights:
            coeff *= w
        rhs_mono = "*".join(vars_)
        return _problem(f"({inside})^{n}>={coeff}*{rhs_mono}",
                        _given_nonneg(vars_), "templates")
    vars3 = _pick_vars(rng, 3)
    a, b, c = vars3
    if kind == "square3":
        scale = rng.choice([1, 1, 2])
        goal = (f"({a}+{b}+{c})^2>=3*({a}*{b}+{b}*{c}+{c}*{a})" if scale == 1
                else f"2*(({a}+{b}+{c})^2)>=6*({a}*{b}+{b}*{c}+{c}*{a})")
        return _problem(goal, "", "templates")
    return _problem(f"({a}+{b})*({b}+{c})*({c}+{a})>=8*{a}*{b}*{c}",
                    _given_nonneg(vars3), "templates")


_GENERATORS = {
    "muirhead2": _gen_muirhead2,
    "muirhead_cyclic": _gen_muirhead_cyclic,
    "amgm_general": _gen_amgm_general,
    "sos_mix": _gen_sos,
    "sos_amgm_mix": _gen_sos_amgm,
    "equality_sum": _gen_equality_sum,
    "equality_special": _gen_equality_special,
    "templates": _gen_template,
}


def _bank_problems():
    records = json.loads(BANK_PATH.read_text(encoding="utf-8"))
    out = []
    for record in records:
        given = record.get("given", "")
        if isinstance(given, (list, tuple)):
            given = ",".join(str(g) for g in given)
        out.append({"goal": record["goal"], "given": given,
                    "domain": record.get("domain", "real"),
                    "family": "phase15_bank"})
    return out


def _generate_problems():
    rng = random.Random(SEED)
    problems = []
    for family, count in FAMILY_COUNTS.items():
        for _i in range(count):
            problems.append(_GENERATORS[family](rng))
    problems.extend(_bank_problems())
    seen, unique = set(), []
    for problem in problems:
        key = (problem["goal"], problem["given"], problem["domain"])
        if key not in seen:
            seen.add(key)
            unique.append(problem)
    return problems, unique


# ---------------------------------------------------------------------------
# 规范群：变量重命名与每条事实正缩放下同构的问题归入同一群
# ---------------------------------------------------------------------------

def _canon_poly(poly, perm, names):
    n = len(names)
    placeholder = "abcdefghij"[:n]
    out = {}
    for term, coeff in poly.items():
        counts = [term.count(v) for v in names]
        new_counts = [0] * n
        for old_idx, count in enumerate(counts):
            new_counts[perm[old_idx]] += count
        new_term = "".join(placeholder[i] * new_counts[i] for i in range(n))
        out[new_term] = out.get(new_term, Fraction(0)) + Fraction(coeff)
    out = {k: v for k, v in out.items() if v}
    total = sum(abs(v) for v in out.values())
    if total:
        out = {k: v / total for k, v in out.items()}
    return tuple(sorted((k, str(v)) for k, v in out.items()))


def _canonical_group(problem):
    names = list(problem.names)
    candidates = []
    for perm in permutations(range(len(names))):
        goal = _canon_poly(problem.goal.fact.p, perm, names)
        givens = []
        for statement in problem.given:
            fact = statement.fact
            poly = _canon_poly(fact.p, perm, names)
            if fact.op == "=" and poly and poly[0][1].startswith("-"):
                poly = tuple(sorted((k, str(-Fraction(v))) for k, v in poly))
            givens.append((fact.op, poly))
        candidates.append(repr((problem.domain, problem.goal.fact.op, goal,
                                tuple(sorted(givens)))))
    return hashlib.sha256(min(candidates).encode("utf-8")).hexdigest()[:16]


def _split_problems(problems):
    """按规范群整组切分：群键用固定种子洗牌，累积到内部验证目标占比。"""
    groups = {}
    for idx, problem in enumerate(problems):
        groups.setdefault(problem["group"], []).append(idx)
    keys = sorted(groups)
    random.Random(SEED + 101).shuffle(keys)
    target = round(len(problems) * VAL_FRACTION)
    val_groups, val_count = set(), 0
    for key in keys:
        if val_count >= target:
            break
        val_groups.add(key)
        val_count += len(groups[key])
    for problem in problems:
        problem["split"] = "validation" if problem["group"] in val_groups else "train"
    return val_groups


# ---------------------------------------------------------------------------
# 真实冷发现 + 核验 + 偏好提取
# ---------------------------------------------------------------------------

def _discover(problems):
    records = []
    by_family = {}
    finish_results = Counter()
    total_candidates = total_positive = 0
    started = time.monotonic()
    for idx, item in enumerate(problems):
        entry = {"index": idx, "family": item["family"], "split": item["split"],
                 "status": "failed", "candidates": 0, "positives": 0,
                 "features": [], "positive_ids": set()}
        fam = by_family.setdefault(item["family"],
                                   {"attempted": 0, "verified": 0, "failed": 0})
        fam["attempted"] += 1
        records.append(entry)
        try:
            problem = parse_problem(item["goal"], item["given"], item["domain"])
        except Exception:
            finish_results["parse_error"] += 1
            fam["failed"] += 1
            continue
        trace = []
        found = discover_search(problem, LemmaBank(), mode="discover",
                                deadline=time.monotonic() + DISCOVERY_DEADLINE_S,
                                lemma_trace=trace)
        for event in trace:
            if event.get("event") == "finished":
                finish_results[str(event.get("result"))] += 1
        if not found:
            fam["failed"] += 1
            continue
        node, _evidence = found
        cert = {"goal": problem.goal.source,
                "given": problem.header()["given"],
                "domain": problem.domain,
                "proof": json.loads(json.dumps(node))}
        try:
            verify(item["goal"], cert, item["given"], item["domain"])
        except Exception:
            finish_results["verify_failed"] += 1
            fam["failed"] += 1
            continue
        combos = [e for e in trace if e.get("event") == "combination"
                  and e.get("result") == "combined"]
        cand_events = [e for e in trace if e.get("event") == "candidate"]
        if not combos or not cand_events:
            fam["failed"] += 1
            continue
        positive_ids = {int(cid) for cid, coeff in combos[-1]["contributions"]
                        if Fraction(coeff) > 0}
        if not positive_ids:
            fam["failed"] += 1
            continue
        goal_poly = {t: Fraction(v) for t, v in problem.goal.fact.p.items()}
        entry["features"] = [extract_features(goal_poly, decode_poly(e["poly"]),
                                              e.get("proof")) for e in cand_events]
        entry["positive_ids"] = positive_ids
        entry["candidates"] = len(cand_events)
        entry["positives"] = len(positive_ids)
        entry["status"] = "verified" if len(positive_ids) < len(cand_events) \
            else "verified_no_contrast"
        fam["verified"] += 1
        total_candidates += len(cand_events)
        total_positive += len(positive_ids)
    elapsed = time.monotonic() - started
    return records, by_family, finish_results, total_candidates, total_positive, elapsed


def _capped_groups(records):
    groups, rows, pairs = [], 0, 0
    for entry in records:
        if entry["split"] != "train" or entry["status"] != "verified":
            continue
        pos = [entry["features"][i] for i in sorted(entry["positive_ids"])]
        neg_ids = [i for i in range(entry["candidates"])
                   if i not in entry["positive_ids"]]
        rng = random.Random(SEED + 100000 + entry["index"])
        sampled = sorted(rng.sample(neg_ids, min(NEG_CAP, len(neg_ids))))
        neg = [entry["features"][i] for i in sampled]
        groups.append((pos, neg))
        rows += len(pos) + len(neg)
        pairs += len(pos) * len(neg)
    return groups, rows, pairs


def _full_groups(records, split):
    groups = []
    for entry in records:
        if entry["split"] != split or entry["status"] != "verified":
            continue
        pos = [entry["features"][i] for i in sorted(entry["positive_ids"])]
        neg = [entry["features"][i] for i in range(entry["candidates"])
               if i not in entry["positive_ids"]]
        groups.append((pos, neg))
    return groups


def _evaluate(ranker, records, split):
    """top-k 召回（宏平均）与配对准确率（微平均）；基线为原候选顺序。"""
    evaluated = [e for e in records if e["split"] == split
                 and e["status"] == "verified"]
    sums = Counter()
    pair_win = pair_total = base_pair_win = 0.0
    cand_total = pos_total = 0
    for entry in evaluated:
        scores = [ranker.score_features(x) for x in entry["features"]]
        positives = entry["positive_ids"]
        order = sorted(range(entry["candidates"]),
                       key=lambda i: (-scores[i], i))
        for name, k in (("recall_at_pos_count", len(positives)),
                        ("recall_at_5", 5), ("recall_at_10", 10)):
            hits = len(set(order[:k]) & positives)
            base_hits = len(set(range(k)) & positives)
            sums[name] += hits / len(positives) if positives else 0.0
            sums["base_" + name] += base_hits / len(positives) if positives else 0.0
        for p in positives:
            for q in range(entry["candidates"]):
                if q in positives:
                    continue
                pair_total += 1
                pair_win += 1.0 if scores[p] > scores[q] else (0.5 if scores[p] == scores[q] else 0.0)
                base_pair_win += 1.0 if p < q else 0.0
        cand_total += entry["candidates"]
        pos_total += len(positives)
    n = len(evaluated)
    def mean(key):
        return round(sums[key] / n, 6) if n else 0.0
    return {
        "problems_evaluated": n,
        "candidates": cand_total,
        "positives": pos_total,
        "pairs": int(pair_total),
        "pairwise_accuracy": round(pair_win / pair_total, 6) if pair_total else 0.0,
        "baseline_pairwise_accuracy": round(base_pair_win / pair_total, 6)
        if pair_total else 0.0,
        "recall_at_pos_count": mean("recall_at_pos_count"),
        "baseline_recall_at_pos_count": mean("base_recall_at_pos_count"),
        "recall_at_5": mean("recall_at_5"),
        "baseline_recall_at_5": mean("base_recall_at_5"),
        "recall_at_10": mean("recall_at_10"),
        "baseline_recall_at_10": mean("base_recall_at_10"),
    }


def _rounded_history(history):
    return [round(float(loss), 6) for _epoch, loss in history]


def main():
    started = time.monotonic()
    generated, problems = _generate_problems()
    for item in problems:
        item["group"] = _canonical_group(
            parse_problem(item["goal"], item["given"], item["domain"]))
    _split_problems(problems)
    records, by_family, finish_results, total_candidates, total_positive, \
        discovery_elapsed = _discover(problems)

    capped, capped_rows, capped_pairs = _capped_groups(records)
    if not capped:
        raise RuntimeError("冷发现后无可训练的配对组，停止（不伪造数据）")
    train_started = time.monotonic()
    model, history = train_pairwise(
        capped, hidden=HIDDEN, epochs=EPOCHS, seed=SEED,
        learning_rate=LEARNING_RATE, l2=L2, batch_groups=BATCH_GROUPS)
    final_loss = pairwise_loss(model, capped)
    train_elapsed = time.monotonic() - train_started

    save_model(model, MODEL_PATH)
    ranker = load_model(MODEL_PATH)
    n_params = (len(FEATURE_NAMES) * HIDDEN + HIDDEN) + HIDDEN + 1

    def listed(split):
        return [{"goal": p["goal"], "given": p["given"], "domain": p["domain"],
                 "family": p["family"], "group": p["group"]}
                for p in problems if p["split"] == split]

    verified = sum(1 for e in records if e["status"].startswith("verified"))
    val_groups = _full_groups(records, "validation")
    train_neg_total = sum(e["candidates"] - e["positives"] for e in records
                          if e["split"] == "train" and e["status"] == "verified")
    report = {
        "schema": "phase17-training/1",
        "note": "仅搜索排序、绝不作证明；未选候选仅相对对照，非假命题。"
                "内部验证按规范群分组，不是外部盲测，未读取任何 holdout 文件。",
        "command": "python3 train_lemma_net.py",
        "seed": SEED,
        "model_file": "results/phase17-net.json",
        "feature_names": list(FEATURE_NAMES),
        "architecture": {
            "type": "前馈 MLP: 输入 -> tanh 隐藏层 -> 线性输出",
            "input_dim": len(FEATURE_NAMES),
            "hidden": HIDDEN,
            "output_dim": 1,
            "parameters": n_params,
        },
        "generation": {
            "deadline_seconds_per_problem": DISCOVERY_DEADLINE_S,
            "target_counts_by_family": FAMILY_COUNTS,
            "family_descriptions": FAMILY_DESCRIPTIONS,
            "bank_problems_read": sum(1 for p in problems
                                      if p["family"] == "phase15_bank"),
            "attempted_before_dedup": len(generated),
            "attempted_total": len(problems),
        },
        "split": {
            "method": "规范群 = 变量重命名与每条事实正缩放下同构类(目标与给定"
                      "多项式、系数相对值、域与算子)；整群用种子洗牌后累积至"
                      "目标验证占比，同一规范群不会跨训练/验证。",
            "validation_fraction_target": VAL_FRACTION,
            "canonical_groups_total": len({p["group"] for p in problems}),
            "train_attempted": sum(1 for p in problems if p["split"] == "train"),
            "validation_attempted": sum(1 for p in problems
                                        if p["split"] == "validation"),
            "train_problems": listed("train"),
            "validation_problems": listed("validation"),
        },
        "discovery": {
            "attempted": len(records),
            "verified_success": verified,
            "failed_or_unverified": len(records) - verified,
            "successful_without_contrast": sum(
                1 for e in records if e["status"] == "verified_no_contrast"),
            "finish_results": dict(sorted(finish_results.items())),
            "by_family": by_family,
            "candidate_total_in_verified_pools": total_candidates,
            "positive_total": total_positive,
            "negative_total_full_pools": total_candidates - total_positive,
            "elapsed_seconds": round(discovery_elapsed, 3),
        },
        "samples": {
            "train_groups_capped": len(capped),
            "train_candidate_rows_capped": capped_rows,
            "train_pairs_capped": capped_pairs,
            "train_positive_total": sum(len(p) for p, _n in capped),
            "train_negative_rows_capped": capped_rows - sum(len(p) for p, _n in capped),
            "train_negative_total_full_pools": train_neg_total,
            "negative_cap_per_train_problem": NEG_CAP,
            "negative_sampling": "逐题固定种子无放回抽样(上限 NEG_CAP)，恢复原候选序",
            "validation_groups_full": len(val_groups),
            "validation_pairs_full": sum(len(p) * len(n) for p, n in val_groups),
        },
        "training": {
            "seed": SEED,
            "hidden": HIDDEN,
            "epochs": EPOCHS,
            "learning_rate": LEARNING_RATE,
            "l2": L2,
            "batch_groups": BATCH_GROUPS,
            "optimizer": "Adam + 配对 logistic 损失(真梯度更新)",
            "initial_loss": round(float(history[0][1]), 6),
            "final_loss": round(float(final_loss), 6),
            "epoch_losses_incl_initial": _rounded_history(history),
            "elapsed_seconds": round(train_elapsed, 3),
        },
        "metrics": {
            "definitions": "recall@k 为宏平均(每题命中正贡献数/正贡献数)；"
                           "recall_at_pos_count 的 k 为该题正贡献个数；"
                           "基线为候选原顺序(candidate_id 升序)；"
                           "pairwise_accuracy 为全部正-负对中正分更高占比(平局记 0.5)。",
            "train_full_pools": _evaluate(ranker, records, "train"),
            "validation_internal": _evaluate(ranker, records, "validation"),
        },
        "elapsed_seconds_total": round(time.monotonic() - started, 3),
        "risks": [
            "内部验证按规范群分组，未用外部盲测；规范群之外的近似同构"
            "(仅系数相对值不同的同模板题)仍可能跨集，验证指标会偏乐观。",
            "候选池来自阶段16现有生成器分布，迁移到生成器外的新结构未验证。",
            "发现使用墙钟 deadline：固定种子下生成器计数封顶的题目可复现，"
            "触及 deadline 的大题在慢机器上可能结果不同，见 finish_results。",
            "分数仅改变搜索顺序；排序靠前绝不等于命题为真，接入方必须保留"
            "原核验器对候选与最终证书的独立重放。",
        ],
    }
    REPORT_PATH.write_text(
        json.dumps(report, ensure_ascii=False, separators=(",", ":")) + "\n",
        encoding="utf-8")
    val = report["metrics"]["validation_internal"]
    print(f"attempted={len(problems)} verified={verified} "
          f"train_groups={len(capped)} pairs_capped={capped_pairs}")
    print(f"loss initial={report['training']['initial_loss']} "
          f"final={report['training']['final_loss']}")
    print(f"validation problems={val['problems_evaluated']} pairs={val['pairs']} "
          f"pairwise={val['pairwise_accuracy']} (baseline {val['baseline_pairwise_accuracy']}) "
          f"recall@pos={val['recall_at_pos_count']} (baseline {val['baseline_recall_at_pos_count']}) "
          f"recall@5={val['recall_at_5']} (baseline {val['baseline_recall_at_5']})")
    print(f"wrote {MODEL_PATH.relative_to(ROOT)} and {REPORT_PATH.relative_to(ROOT)} "
          f"in {report['elapsed_seconds_total']}s")


if __name__ == "__main__":
    main()
