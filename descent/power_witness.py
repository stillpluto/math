"""自主搜索正整数幂见证的线性形式分解。

从来源等式出发，枚举原有变量乘积以及降幂底数上的短整数线性形式，
在小分母下筛选能证明为正整数且两两互素的因子，再寻找其乘积等于
某个单项式 k 次幂（模来源多项式）的恒等式。搜索端只提出 JSON 证据，
不添加状态事实；可信性完全由独立核验端的重放决定。
"""
from fractions import Fraction
from itertools import combinations, product
from math import gcd

from .algebra import fresh
from .power_check import _MAX_COEFF, _canonical, _int_root, valuation_problem
from .valuation_search import build
from .facts import Coprime, InvalidProof, Parity


def _is_perfect_ratio(value, k):
    return (max(value.numerator, value.denominator) <= _MAX_COEFF
            and _int_root(value.numerator, k) is not None
            and _int_root(value.denominator, k) is not None)


class _Search:
    def __init__(self, state, eq):
        self.state = state
        self.eq = eq
        self.names = sorted(eq.names)
        self.pos = {name: j for j, name in enumerate(self.names)}
        self.peq = self._to_exp_poly(eq.polynomial())
        self.pivot = max(self.peq, key=lambda m: (sum(m), m))
        self._pair_cache = {}
        self._nf_cache = {}

    # ----- 多项式（指数元组表示）基本运算 -----
    def _mono(self, factors):
        out = [0] * len(self.names)
        for name, exp in factors:
            out[self.pos[name]] += exp
        return tuple(out)

    def _to_exp_poly(self, poly):
        return {self._mono(factors): coeff for factors, coeff in poly.items()}

    @staticmethod
    def _mul(a, b):
        out = {}
        for ma, ca in a.items():
            for mb, cb in b.items():
                key = tuple(x + y for x, y in zip(ma, mb))
                out[key] = out.get(key, 0) + ca * cb
        return {k: v for k, v in out.items() if v}

    @staticmethod
    def _add(a, b, scale=1):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, 0) + scale * v
            if not out[k]:
                del out[k]
        return out

    def _reduce(self, poly):
        """除以来源多项式，返回 (余式, 商)，恒有 poly = 余式 + 商*Peq。"""
        key = tuple(sorted((m, str(c)) for m, c in poly.items()))
        if key in self._nf_cache:
            return self._nf_cache[key]
        current = {m: Fraction(c) for m, c in poly.items()}
        quotient = {}
        pivot_coeff = Fraction(self.peq[self.pivot])
        for _ in range(4096):
            divisible = [m for m in current
                         if all(x >= y for x, y in zip(m, self.pivot))]
            if not divisible:
                break
            term = max(divisible, key=lambda m: (sum(m), m))
            ratio = current[term] / pivot_coeff
            qmono = tuple(x - y for x, y in zip(term, self.pivot))
            quotient[qmono] = quotient.get(qmono, Fraction(0)) + ratio
            for mono, coeff in self.peq.items():
                target = tuple(x + y for x, y in zip(qmono, mono))
                current[target] = current.get(target, Fraction(0)) - ratio * coeff
                if not current[target]:
                    del current[target]
        result = ({m: c for m, c in current.items() if c},
                  {m: c for m, c in quotient.items() if c})
        self._nf_cache[key] = result
        return result

    def _monomials(self, max_degree):
        out = []

        def rec(idx, left, cur):
            if idx == len(self.names) - 1:
                for e in range(left + 1):
                    out.append(tuple(cur + [e]))
                return
            for e in range(left + 1):
                rec(idx + 1, left - e, cur + [e])

        for degree in range(max_degree + 1):
            rec(0, degree, [])
        return out

    # ----- 候选因子 -----
    def _bases(self):
        if self.eq.powers:
            exps = [e for _n, e in self.eq.powers]
            g = exps[0]
            for e in exps[1:]:
                g = gcd(g, e)
            bases, seen = [], set()
            for name, e in self.eq.powers:
                mono = self._mono(((name, e // g),))
                if mono not in seen:
                    seen.add(mono)
                    bases.append(mono)
            return bases
        return []

    def _candidates(self, max_coeff=2):
        found = {}

        def offer(poly, den):
            if not poly:
                return
            found.setdefault((tuple(sorted(poly.items())), den), (dict(poly), den))

        for name in self.names:
            for den in (1, 2):
                offer({self._mono(((name, 1),)): 1}, den)
        bases = self._bases()
        if 1 <= len(bases) <= 4:
            for coeffs in product(range(-max_coeff, max_coeff + 1), repeat=len(bases)):
                if not any(coeffs):
                    continue
                g = 0
                for c in coeffs:
                    g = gcd(g, abs(c))
                if g != 1:
                    continue
                poly = {}
                for c, mono in zip(coeffs, bases):
                    if c:
                        poly = self._add(poly, {mono: c})
                for den in (1, 2):
                    offer(poly, den)
        candidates = list(found.values())
        candidates.sort(key=lambda pd: (pd[1], sum(abs(c) for c in pd[0].values()),
                                        len(pd[0]), tuple(sorted(pd[0].items()))))
        return candidates, bases

    def _integrality_refs(self, poly, den):
        if den == 1:
            return ()
        if den != 2 or not {'DIV', 'MOD'} <= set(self.state.rules):
            return None
        names = sorted({self.names[j] for mono in poly for j, e in enumerate(mono) if e})
        bits = {}
        refs = []
        for name in names:
            bit = self.state.parity(name)
            if bit is None:
                return None
            bits[name] = bit
            try:
                refs.append(self.state.ref(Parity(name, bit)))
            except InvalidProof:
                return None
        value = 0
        for mono, coeff in poly.items():
            term = int(coeff) % 2
            for j, e in enumerate(mono):
                if e:
                    term = term * bits[self.names[j]] % 2
            value = (value + term) % 2
        return tuple(sorted(refs)) if value == 0 else None

    def _positivity(self, poly, bases):
        # 系数全正时乘子取 1、倍式取 0 即可，绝大多数候选在此结束。
        if all(c > 0 for c in poly.values()):
            zero = tuple([0] * len(self.names))
            return {zero: 1}, {}, dict(poly)
        zero = tuple([0] * len(self.names))
        pool = bases if bases else [self._mono(((n, 1),)) for n in self.names]
        q_candidates = [{m: abs(c) for m, c in poly.items()}]
        if pool:
            q_candidates.append({m: 1 for m in pool})
            for mono in pool:
                q_candidates.append({mono: 1})
        # 倍式只取常数与单项式乘子，并预先算好乘来源多项式的结果。
        if getattr(self, '_pos_multiples', None) is None:
            multiples = [({}, {})]
            seen_m = {()}
            offsets = [(zero, -1), (zero, 1), (zero, -2), (zero, 2)]
            for mono in pool:
                offsets += [(mono, 1), (mono, -1)]
            for mono, c in offsets:
                mult = {mono: c}
                key = tuple(sorted(mult.items()))
                if key in seen_m:
                    continue
                seen_m.add(key)
                multiples.append((mult, self._mul(mult, self.peq)))
            self._pos_multiples = multiples
        seen_q, uniq_q = set(), []
        for q in q_candidates:
            key = tuple(sorted(q.items()))
            if key not in seen_q and q:
                seen_q.add(key)
                uniq_q.append(q)
        for q in uniq_q:
            qp = self._mul(q, poly)
            for mult, mult_peq in self._pos_multiples:
                target = self._add(qp, mult_peq, -1) if mult else dict(qp)
                if target and all(v > 0 for v in target.values()):
                    return q, mult, target
        return None

    # ----- 两两互素证书 -----
    def _factor_tuple(self, mono):
        return tuple((self.names[j], e) for j, e in enumerate(mono) if e)

    def _pair_proof(self, idx_a, idx_b, cand_a, cand_b):
        (pa, da), (pb, db) = cand_a, cand_b
        key = (tuple(sorted(pa.items())), da, tuple(sorted(pb.items())), db)
        if key in self._pair_cache:
            return self._pair_cache[key]
        # 用整数标量 combo_scaled = alpha*db*P_a + beta*da*P_b，
        # 其值等于 (da*db) * (alpha*v_a + beta*v_b)，避免逐项有理数运算。
        scale = da * db
        entries = []
        for alpha, beta in product(range(-2, 3), repeat=2):
            if not alpha and not beta:
                continue
            combo = {}
            for mono, coeff in pa.items():
                value = alpha * db * coeff
                if value:
                    combo[mono] = combo.get(mono, 0) + value
            for mono, coeff in pb.items():
                value = beta * da * coeff
                if value:
                    combo[mono] = combo.get(mono, 0) + value
            combo = {m: c for m, c in combo.items() if c}
            if len(combo) != 1:
                continue
            mono, coeff = next(iter(combo.items()))
            if abs(coeff) != scale:
                continue
            factors = self._factor_tuple(mono)
            if coeff < 0:
                alpha, beta = -alpha, -beta
            if not factors or len(factors) == 1:
                entries.append((alpha, beta, factors))
        result = None
        chosen = None
        const = [e for e in entries if not e[2]]
        if const:
            second = next((e for e in entries if e[2]), const[0])
            chosen = [const[0], second]
        else:
            for x in entries:
                for y in entries:
                    if x[2][0][0] != y[2][0][0] and \
                            Coprime(x[2][0][0], y[2][0][0]) in self.state.index:
                        chosen = [x, y]
                        break
                if chosen:
                    break
        if chosen:
            result = {
                'pair': [idx_a, idx_b],
                'combinations': [[e[0], e[1]] for e in chosen],
                'values': [{'coeff': 1, 'factors': [[n, e] for n, e in mono]}
                           for _a, _b, mono in chosen],
            }
        self._pair_cache[key] = result
        return result

    def _factor_facts(self, subset, roots, k):
        facts = []
        for (poly, den), root in zip(subset, roots):
            expr = {}
            for mono, coeff in poly.items():
                factors = self._factor_tuple(mono)
                expr[factors] = expr.get(factors, Fraction(0)) + coeff
            expr[((root, k),)] = expr.get(((root, k),), Fraction(0)) - den
            expr = {m: c for m, c in expr.items() if c}
            fact = _canonical(expr)
            if fact is None:
                return None
            facts.append(fact)
        return facts

    # ----- 证据编码 -----
    def _encode_poly(self, poly):
        terms = []
        converted = []
        for mono, coeff in poly.items():
            converted.append((self._factor_tuple(mono), Fraction(coeff)))
        for factors, coeff in sorted(converted):
            encoded = int(coeff) if coeff.denominator == 1 else [coeff.numerator, coeff.denominator]
            terms.append([[[n, e] for n, e in factors], encoded])
        return {'terms': terms}

    @staticmethod
    def _encode_term(factors, coeff):
        return {'coeff': int(coeff), 'factors': [[n, e] for n, e in factors]}

    def _build_evidence(self, i, subset, certs, pair_proofs, k, w_mono, ratio, mid, roots):
        factors = []
        for (poly, den), root in zip(subset, roots):
            coeffs = []
            for mono, coeff in sorted(poly.items(), key=lambda kv: self._factor_tuple(kv[0])):
                factors_tuple = self._factor_tuple(mono)
                require_single = len(factors_tuple) == 1
                if not require_single:
                    return None
                coeffs.append([factors_tuple[0][0], factors_tuple[0][1], int(coeff)])
            factors.append({'coeffs': coeffs, 'denominator': den, 'root': root})
        integrality, positivity = [], []
        for j, ((poly, den), (refs, cert)) in enumerate(zip(subset, certs)):
            integrality.append({'factor': j, 'divisor': den, 'refs': list(refs)})
            q, mult, target = cert
            positivity.append({'factor': j,
                               'multiplier': self._encode_poly(q),
                               'multiple': self._encode_poly(mult),
                               'target': self._encode_poly(target)})
        recoveries = self._recoveries(subset, roots, k)
        if recoveries is None:
            return None
        # 证据中的系数是既约分数 R = L / prod(dens)，不是 prod(P_j) 的系数 L。
        den_product = 1
        for _poly2, den2 in subset:
            den_product *= den2
        ratio_r = ratio / den_product
        problem = valuation_problem(
            roots, k, _int_root(ratio_r.numerator, k), _int_root(ratio_r.denominator, k),
            1, self._factor_tuple(w_mono), [pair['pair'] for pair in pair_proofs])
        valuations = build(*problem)
        if valuations is None:
            return None
        return {
            'version': 1,
            'source': i,
            'exponent': k,
            'factors': factors,
            'integrality': integrality,
            'positivity': positivity,
            'identity': {
                'value': [ratio_r.numerator, ratio_r.denominator],
                'resultant_term': self._encode_term(self._factor_tuple(w_mono), 1),
                'multiple': self._encode_poly(mid),
            },
            'coprime_pairs': pair_proofs,
            'valuations': valuations,
            'recoveries': recoveries,
        }

    def _recoveries(self, subset, roots, k):
        n = len(subset)
        span = range(-2, 3) if n == 2 else range(-1, 2)
        factor_facts = self._factor_facts(subset, roots, k)
        if factor_facts is None:
            return None
        known = set(factor_facts)
        found = []
        for coeffs in product(span, repeat=n):
            if not any(coeffs):
                continue
            g = 0
            for c in coeffs:
                g = gcd(g, abs(c))
            if g != 1:
                continue
            value = {}
            for c, (poly, den) in zip(coeffs, subset):
                if c:
                    for mono, coeff in poly.items():
                        value[mono] = value.get(mono, Fraction(0)) + Fraction(c * coeff, den)
            value = {m: c for m, c in value.items() if c}
            if len(value) != 1:
                continue
            mono, coeff = next(iter(value.items()))
            if coeff <= 0 or coeff.denominator != 1:
                continue
            expr = {}
            for c, root in zip(coeffs, roots):
                if c:
                    expr[((root, k),)] = Fraction(c)
            expr[self._factor_tuple(mono)] = expr.get(self._factor_tuple(mono), Fraction(0)) - coeff
            expr = {m: c for m, c in expr.items() if c}
            fact = _canonical(expr)
            if fact is None or fact in known or fact in self.state.index:
                continue
            known.add(fact)
            found.append((sum(abs(c) for c in coeffs), coeffs,
                          {'coeffs': list(coeffs),
                           'value': self._encode_term(self._factor_tuple(mono), int(coeff))}))
        found.sort(key=lambda item: (item[0], item[1]))
        return [item[2] for item in found[:8]]

    def _try_identity(self, subset):
        prod = {tuple([0] * len(self.names)): 1}
        for poly, _den in subset:
            prod = self._mul(prod, poly)
        if not prod:
            return None
        nf_prod, quot_prod = self._reduce(prod)
        prod_degree = max(sum(m) for m in prod)
        w_candidates = self._monomials(4)
        w_candidates.sort(key=lambda w: (abs(2 * sum(w) - prod_degree), sum(w), w))
        for k in (2, 3):
            ordered = sorted(w_candidates,
                             key=lambda w: (abs(k * sum(w) - prod_degree), sum(w), w))
            for w in ordered:
                wk = {tuple(k * e for e in w): 1}
                nf_w, quot_w = self._reduce(wk)
                if not nf_w:
                    if nf_prod:
                        continue
                    ratio = Fraction(1)
                else:
                    if not nf_prod:
                        continue
                    term = next(m for m in nf_w if m in nf_prod) \
                        if any(m in nf_prod for m in nf_w) else None
                    if term is None:
                        continue
                    ratio = nf_prod[term] / nf_w[term]
                    if ratio <= 0 or {m: ratio * c for m, c in nf_w.items()} != nf_prod:
                        continue
                # 必须用既约分数 R = L / prod(dens) 判断：仅 L 或仅分母乘积
                # 是 k 次幂都不够，R 的分子分母须同时为完整 k 次幂。
                den_product = 1
                for _poly2, den2 in subset:
                    den_product *= den2
                if not _is_perfect_ratio(ratio / den_product, k):
                    continue
                mid = dict(quot_prod)
                for mono, coeff in quot_w.items():
                    mid[mono] = mid.get(mono, Fraction(0)) - ratio * coeff
                    if not mid[mono]:
                        del mid[mono]
                # 纯恒等式只会给已知幂另起名字，未使用来源等式。
                if mid:
                    return k, w, ratio, mid
        return None

    def _usable(self, candidates, bases, cache):
        usable = []
        for poly, den in candidates:
            # 因子系数的每个单项必须只含一个变量（证据格式与降幂底数要求）。
            if any(sum(1 for e in mono if e) != 1 for mono in poly):
                continue
            key = (tuple(sorted(poly.items())), den)
            if key in cache:
                cached = cache[key]
                if cached is not None:
                    usable.append((poly, den, cached[0], cached[1]))
                continue
            refs = self._integrality_refs(poly, den)
            cert = self._positivity(poly, bases) if refs is not None else None
            cache[key] = (refs, cert) if cert is not None else None
            if cert is not None:
                usable.append((poly, den, refs, cert))
        return usable

    def run(self, i):
        # 先按系数界 1 搜索（覆盖半和差等常见情形，单步可控），
        # 未找到再放宽到系数界 2；候选证书按 (多项式, 分母) 缓存复用。
        cache = {}
        for max_coeff in (1, 2):
            evidence = self._run_tier(i, max_coeff, cache)
            if evidence is not None:
                return evidence
        return None

    def _run_tier(self, i, max_coeff, cache):
        candidates, bases = self._candidates(max_coeff)
        usable = self._usable(candidates, bases, cache)
        if len(usable) < 2:
            return None
        max_size = 3 if len(usable) > 12 else 4
        for size in range(2, max_size + 1):
            for idxs in combinations(range(len(usable)), size):
                subset = [(usable[j][0], usable[j][1]) for j in idxs]
                proofs = []
                ok = True
                for a, b in combinations(idxs, 2):
                    proof = self._pair_proof(a, b, subset[idxs.index(a)], subset[idxs.index(b)])
                    if proof is None:
                        ok = False
                        break
                    local = dict(proof)
                    local['pair'] = [idxs.index(a), idxs.index(b)]
                    proofs.append(local)
                if not ok:
                    continue
                found = self._try_identity(subset)
                if not found:
                    continue
                k, w_mono, ratio, mid = found
                roots = list(fresh(self.state.names, size))
                if self._factor_facts(subset, roots, k) is None:
                    continue
                evidence = self._build_evidence(
                    i, subset, [(usable[j][2], usable[j][3]) for j in idxs],
                    proofs, k, w_mono, ratio, mid, roots)
                if evidence is not None:
                    return evidence
        return None


def discover(state, i):
    """搜索来源等式 i 的幂见证证据；找不到返回 None，不修改状态。"""
    try:
        if type(i) is not int:
            return None
        eq = state.at(i)
        state.needs('EQ', 'COP', 'POW', 'ORD')
    except InvalidProof:
        return None
    if not eq.polynomial() or len(eq.names) > 6:
        return None
    return _Search(state, eq).run(i)
