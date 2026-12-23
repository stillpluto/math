"""生成可供搜索尝试的见证，独立管理两类联合见证缓存。"""
from fractions import Fraction
from itertools import combinations

from .qformula import And, Atom, Exists, Predicate, children, poly_vars
from .qjoint import joint_witnesses
from .statement import add, mono, mul, power, scale


class WitnessTimeout(Exception):
    pass


class WitnessPool:
    def __init__(self, domain, clock, deadline):
        self.domain = domain
        self._clock = clock
        self.deadline = deadline
        self._qjoint_cache = {}
        self._linjoint_cache = {}

    def _expired(self):
        return self._clock() > self.deadline

    def collect_atoms(self, f, out):
        if isinstance(f, Atom):
            out.append(f)
        for c in children(f):
            self.collect_atoms(c, out)

    def linear_witnesses(self, body, var, params):
        atoms = []
        self.collect_atoms(body, atoms)
        out = []
        for a in atoms:
            if a.op != '=':
                continue
            coeff, rest = Fraction(0), {}
            ok = True
            for mono_key, c in a.p.items():
                if var in mono_key:
                    if mono_key != var:
                        ok = False
                        break
                    coeff += c
                else:
                    rest[mono_key] = c
            if not ok or coeff == 0:
                continue
            w = {k: -v / coeff for k, v in rest.items() if v}
            if self.term_usable(w, params):
                out.append(w)
        return out

    def term_usable(self, w, params):
        return set(poly_vars(w)) <= set(params)

    @staticmethod
    def _peel_exists(var, body, limit=3):
        bound, cur = [var], body
        while isinstance(cur, Exists) and len(bound) < limit:
            bound.append(cur.var)
            cur = cur.body
        return bound, cur

    @staticmethod
    def _eq_atoms_of(f, out):
        if isinstance(f, And):
            WitnessPool._eq_atoms_of(f.left, out)
            WitnessPool._eq_atoms_of(f.right, out)
        elif isinstance(f, Atom) and f.op == '=' and f.modulus == 0:
            out.append(f)

    def solve_sparse(self, rows, rhs, ncols):
        """稀疏精确 Gauss-Jordan（自由变量取零）。不一致返回 None。"""
        m = len(rows)
        aug = [dict(r) for r in rows]
        b = list(rhs)
        piv = {}
        r = 0
        # 多趟 RREF：后续消元可能在先前自由列回填条目，直至无新主元
        while r < m:
            progress = False
            for c in range(ncols):
                if c in piv:
                    continue
                if c % 16 == 0 and self._expired():
                    raise WitnessTimeout()
                piv_i = None
                for i in range(r, m):
                    if c in aug[i] and (piv_i is None or len(aug[i]) < len(aug[piv_i])):
                        piv_i = i
                if piv_i is None:
                    continue
                aug[r], aug[piv_i] = aug[piv_i], aug[r]
                b[r], b[piv_i] = b[piv_i], b[r]
                pv = aug[r][c]
                if pv != 1:
                    aug[r] = {k: v / pv for k, v in aug[r].items()}
                    b[r] = b[r] / pv
                row_r = aug[r]
                for i in range(m):
                    if i != r and c in aug[i]:
                        fac = aug[i][c]
                        ri = aug[i]
                        for k, v in row_r.items():
                            nv = ri.get(k, Fraction(0)) - fac * v
                            if nv:
                                ri[k] = nv
                            elif k in ri:
                                del ri[k]
                        b[i] -= fac * b[r]
                piv[c] = r
                r += 1
                progress = True
                if r >= m:
                    break
            if not progress:
                break
        for i in range(m):
            if not aug[i] and b[i]:
                return None
        sol = [Fraction(0)] * ncols
        for c, i in piv.items():
            sol[c] = b[i]
        return sol

    def joint_witnesses(self, gamma, params, body, var):
        """嵌套 ∃ 等式体的联合线性见证（系数匹配，模 gamma 等式理想）。

        未知量是每个见证多项式在参数单项式基上的系数，以及每个等式
        对应的 gamma 等式乘子；代入后逐项系数方程用精确线性求解。
        只产生候选：实例由后续 exists_intro/atom 重放核验，整数域要求
        见证整系数。无 gamma 等式且只有一个见证变量时不做（已有线性
        见证覆盖），避免无谓开销。
        """
        key = (gamma, params, body, var)
        if key in self._linjoint_cache:
            return self._linjoint_cache[key]
        result = self._joint_witnesses_inner(gamma, params, body, var)
        self._linjoint_cache[key] = result
        return result

    def _joint_witnesses_inner(self, gamma, params, body, var):
        if self._expired():
            raise WitnessTimeout()
        bound, cur = self._peel_exists(var, body)
        if isinstance(cur, Exists):
            return None
        eqs_gamma = [g.p for g in gamma if isinstance(g, Atom) and g.op == '='
                     and g.modulus == 0 and set(poly_vars(g.p)) <= set(params)][:6]
        if len(bound) < 2 and not eqs_gamma:
            return None
        atoms = []
        self._eq_atoms_of(cur, atoms)
        if not atoms or len(atoms) > 3:
            return None
        infos = []
        for a in atoms:
            coeffs = [dict() for _ in bound]
            const = {}
            ok = True
            for mn, c in a.p.items():
                hits = [(i, mn.count(v)) for i, v in enumerate(bound) if v in mn]
                if not hits:
                    const[mn] = c
                elif len(hits) == 1 and hits[0][1] == 1:
                    i = hits[0][0]
                    rest = mn.replace(bound[i], '')
                    coeffs[i][rest] = coeffs[i].get(rest, Fraction(0)) + c
                else:
                    ok = False
                    break
            if not ok:
                return None
            infos.append((coeffs, {k: v for k, v in const.items() if v}))
        plist = list(dict.fromkeys(params))
        # 相关等式闭包：从目标原子的非绑定变量出发，迭代纳入共享变量的等式
        seed = {ch for a in atoms for mn in a.p for ch in mn if ch not in bound}
        frontier = set(seed)
        remaining = [(i, g.p) for i, g in enumerate(gamma)
                     if isinstance(g, Atom) and g.op == '='
                     and g.modulus == 0
                     and set(poly_vars(g.p)) <= set(params)]
        relevant = []
        changed = True
        while changed:
            changed = False
            for item in list(remaining):
                if set(poly_vars(item[1])) & frontier:
                    relevant.append(item)
                    frontier |= set(poly_vars(item[1]))
                    remaining.remove(item)
                    changed = True
        # 上限内优先最新等式（行约化事实在 gamma 末尾追加）
        relevant.sort(key=lambda it: -it[0])
        eqs_gamma = [p for _i, p in relevant[:6]]
        frontier = set(seed)
        for e in eqs_gamma:
            frontier |= set(poly_vars(e))
        if len(bound) < 2 and not eqs_gamma:
            return None
        if not eqs_gamma:
            # 纯仿射恒等情形（无相关 gamma 等式介入）与 qjoint 的仿射路线
            # 重叠：正文为纯等式合取且规模在 qjoint 门限内时复用共享缓存
            # 的联合见证组，不再以本求解器重复求解同一恒等系统。qjoint
            # 门限外或正文含非等式成分时仍走下方模 gamma 等式求解。
            def _pure_eq_conj(f):
                if isinstance(f, And):
                    return _pure_eq_conj(f.left) and _pure_eq_conj(f.right)
                return isinstance(f, Atom) and f.op == '=' and f.modulus == 0

            if _pure_eq_conj(cur) and len(params) <= 6 \
                    and sum(len(a.p) for a in atoms) <= 64:
                tuples = self.qjoint_tuples(params, tuple(bound), cur)
                # 调用方以 joint[0] 取单个见证多项式：只回首个联合见证
                # 元组（多组共用同一首见证时天然去重），不得按组展开。
                return list(tuples[0]) if tuples else None

        def deg_basis(varlist, degree):
            out = ['']
            if degree >= 1:
                out += list(varlist)
            if degree >= 2:
                for i in range(len(varlist)):
                    for j in range(i, len(varlist)):
                        out.append(''.join(sorted(varlist[i] + varlist[j])))
            return out

        def attempt(wbasis, mbasis):
            nx = len(bound) * len(wbasis)
            nm = len(atoms) * len(eqs_gamma) * len(mbasis)
            if nx + nm > 400:
                return None
            xcols = [[mul(coeffs_i, mono(b)) for b in wbasis]
                     for coeffs, _ in infos for coeffs_i in coeffs]
            mcols = [[mul(e, mono(b)) for b in mbasis] for e in eqs_gamma]
            rows, rhs = [], []
            for ai, (coeffs, const) in enumerate(infos):
                universe = set(const)
                for ci in range(len(bound)):
                    for p in xcols[ai * len(bound) + ci]:
                        universe.update(p)
                for p in mcols:
                    for q in p:
                        universe.update(q)
                for u in sorted(universe):
                    row = {}
                    for ci in range(len(bound)):
                        base_i = ci * len(wbasis)
                        for bi, p in enumerate(xcols[ai * len(bound) + ci]):
                            v = p.get(u)
                            if v:
                                row[base_i + bi] = v
                    moff = nx + ai * len(eqs_gamma) * len(mbasis)
                    for ei, p in enumerate(mcols):
                        for bi, q in enumerate(p):
                            v = q.get(u)
                            if v:
                                row[moff + ei * len(mbasis) + bi] = -v
                    rows.append(row)
                    rhs.append(-const.get(u, Fraction(0)))
                if len(rows) > 700:
                    return None
            if self._expired():
                raise WitnessTimeout()
            sol = self.solve_sparse(rows, rhs, nx + nm)
            if sol is None:
                return None
            witnesses = []
            for ci in range(len(bound)):
                w = {}
                for bi, b in enumerate(wbasis):
                    v = sol[ci * len(wbasis) + bi]
                    if v:
                        w[b] = v
                witnesses.append({k: v for k, v in w.items() if v})
            if self.domain != 'real' and any(v.denominator != 1
                                             for w in witnesses for v in w.values()):
                return None
            # 直接代入复核（防线性求解装配错误）
            for ai, (coeffs, const) in enumerate(infos):
                total = dict(const)
                for ci in range(len(bound)):
                    total = add(total, mul(coeffs[ci], witnesses[ci]))
                moff = nx + ai * len(eqs_gamma) * len(mbasis)
                for ei, e in enumerate(eqs_gamma):
                    mw = {}
                    for bi, b in enumerate(mbasis):
                        v = sol[moff + ei * len(mbasis) + bi]
                        if v:
                            mw[b] = v
                    total = add(total, mul(e, mw), -1)
                if total:
                    return None
            if not all(self.term_usable(w, params) for w in witnesses):
                return None
            return witnesses

        got = attempt(deg_basis(plist, 2 if len(plist) <= 6 else 1),
                      deg_basis(plist, 1))
        if got is not None:
            return got
        # 第二层基：相关等式间共享变量的跨等式乘积（支持 s*l 型见证）
        rvars = sorted(frontier)
        if eqs_gamma and 0 < len(rvars) <= 16:
            evars = [set(poly_vars(e)) for e in eqs_gamma]
            cross = set()
            for i in range(len(evars)):
                for j in range(i + 1, len(evars)):
                    if evars[i] & evars[j]:
                        for p in evars[i] & set(rvars):
                            for q in evars[j] & set(rvars):
                                cross.add(''.join(sorted(p + q)))
            wbasis_b = deg_basis(rvars, 1) + sorted(
                cross - set(deg_basis(rvars, 1)))
            return attempt(wbasis_b, deg_basis(rvars, 1))
        return None

    def _const_witnesses(self, body, var):
        """常系数嵌套 ∃ 单等式的扩展欧几里得整数解候选（搜索侧提议）。"""
        bound, cur = self._peel_exists(var, body, limit=4)
        if isinstance(cur, Exists) or not isinstance(cur, Atom) \
                or cur.op != '=' or cur.modulus != 0:
            return []
        coeffs = [Fraction(0)] * len(bound)
        const = Fraction(0)
        for mn, c in cur.p.items():
            hits = [(i, mn.count(v)) for i, v in enumerate(bound) if v in mn]
            if not hits:
                if mn:
                    return []
                const += c
            elif len(hits) == 1 and hits[0][1] == 1 and mn == bound[hits[0][0]]:
                coeffs[hits[0][0]] += c
            else:
                return []
        if any(c.denominator != 1 for c in coeffs) or const.denominator != 1:
            return []

        def egcd(a, b):
            orr, r, os_, s, ot, t = a, b, 1, 0, 0, 1
            while r:
                q = orr // r
                orr, r = r, orr - q * r
                os_, s = s, os_ - q * s
                ot, t = t, ot - q * t
            if orr < 0:
                orr, os_, ot = -orr, -os_, -ot
            return orr, os_, ot

        g, vec = 0, [0] * len(bound)
        for idx, c in enumerate(coeffs):
            g, x, y = egcd(g, int(c))
            vec = [v * x for v in vec]
            vec[idx] = y
        rhs = -int(const)
        if g == 0:
            return [{}] if rhs == 0 else []
        if rhs % g:
            return []
        sol0 = vec[0] * (rhs // g)
        return [{'': Fraction(sol0)}] if sol0 else [{}]

    def simple_terms(self, params, extra_atoms=()):
        terms, seen = [], set()

        def push(p):
            p = {k: Fraction(v) for k, v in p.items() if v}
            key = tuple(sorted(p.items()))
            if key not in seen and len(terms) < 48:
                seen.add(key)
                terms.append(p)

        for c in (0, 1, -1, 2, -2, 3):
            push({'': Fraction(c)} if c else {})
        for v in params:
            push(mono(v))
        for v in params:
            push(add(mono(v), {'': Fraction(1)}))
            push(add(mono(v), {'': Fraction(1)}, -1))
            push(scale(mono(v), -1))
            push(scale(mono(v), 2))
            push(power(mono(v), 2))
        for a, b in combinations(params, 2):
            push(add(mono(a), mono(b)))
            push(add(mono(a), mono(b), -1))
        for a in extra_atoms:
            if isinstance(a, Atom):
                for k, c in a.p.items():
                    if c.denominator == 1 and abs(c) <= 5:
                        push({'': Fraction(c)})
                        push({'': Fraction(-c)})
        return [t for t in terms if self.term_usable(t, params)]

    def witness_candidates(self, body, var, params, gamma=()):
        atoms = []
        self.collect_atoms(body, atoms)
        out, seen = [], set()
        extra = []
        if gamma:
            joint = self.joint_witnesses(gamma, params, body, var)
            if joint:
                extra.append(joint[0])
        extra += self._const_witnesses(body, var)
        # gamma 谓词参数中的单项式参数优先作候选：与结论体中同名谓词
        # 同一参数位置的单项式参数先行（如 gcd 的第三个参数），其余次之
        def _preds_of(f, out):
            if isinstance(f, Predicate):
                out.append(f)
            for c in children(f):
                _preds_of(c, out)

        body_preds = []
        _preds_of(body, body_preds)
        positional = []
        for bp in body_preds:
            for idx, p in enumerate(bp.polys):
                if p == mono(var) and idx < 3:
                    for g0 in gamma:
                        if isinstance(g0, Predicate) and g0.name == bp.name \
                                and len(g0.polys) > idx:
                            gp = g0.polys[idx]
                            if len(gp) == 1:
                                (mn, cc), = gp.items()
                                if cc == 1 and len(mn) == 1 and mn in params:
                                    positional.append(mono(mn))
        extra += positional
        for g0 in gamma:
            if isinstance(g0, Predicate):
                for p in g0.polys:
                    if len(p) == 1:
                        (mn, cc), = p.items()
                        if cc == 1 and len(mn) == 1 and mn in params:
                            extra.append(mono(mn))
        # 精确线性见证（变量单独出现时由等式直接解出）优先于 extra 中的
        # 猜测参数（位置/谓词单项式等）：后者先行会耗尽全局候选预算，
        # 使预算为 1 时精确见证不可达。失败仍按序回溯到 extra 与简单项。
        for w in self.linear_witnesses(body, var, params) + extra + self.simple_terms(params, atoms):
            key = tuple(sorted(w.items()))
            if key not in seen:
                seen.add(key)
                out.append(w)
        return out

    def qjoint_tuples(self, params, chain, body):
        """qjoint 纯恒等联合见证组的共享缓存入口：同 (params, chain, body)
        在回溯中至多实际求解一次（空结果同样缓存）。纯仿射恒等情形下
        线性稿的联合候选与 _joint_proof 共用此入口，不重复求解。"""
        jkey = (params, chain, body)
        if jkey in self._qjoint_cache:
            return self._qjoint_cache[jkey]
        try:
            tuples = joint_witnesses(params, chain, body, self.domain,
                                     deadline=self.deadline)
        except (ValueError, TypeError, RecursionError):
            tuples = []
        self._qjoint_cache[jkey] = tuples
        return tuples
