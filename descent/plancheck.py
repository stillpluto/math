"""按原题上下文重放规划树；不加载规划器、前向或双向搜索。"""
from fractions import Fraction

from . import ntcheck
from .ntfacts import _canon, _normalize_fact
from .proofcheck import decode_poly, encode_poly
from .statement import mono


def _key(fact):
    return _canon(_normalize_fact(fact))


def _poly_of(fact, key='poly'):
    return decode_poly(fact[key])


def _is_posint_coeff_nonzero(poly, domains):
    if not poly or any(c < 0 for c in poly.values()):
        return False
    return all(domains.get(v) in ('posint', 'pos') for t in poly for v in set(t))


_INT_DOMAIN_KINDS = ('int', 'nnint', 'posint')
_POLY_FACT_KEYS = ('poly', 'expr', 'a', 'b', 'c', 'd', 'bound', 'divisor', 'value', 'modpoly')


def _fact_vars(fact):
    """事实中实际出现的变量（只看多项式字段与约束子事实，不把
    kind 名或字符串值当变量）"""
    out = set()
    if not isinstance(fact, dict):
        return out
    for key, val in fact.items():
        if key in _POLY_FACT_KEYS and isinstance(val, dict):
            out.update(ch for term in val for ch in term)
        elif key in ('factors', 'exprs') and isinstance(val, list):
            for item in val:
                if isinstance(item, dict):
                    out.update(ch for term in item for ch in term)
        elif key == 'constraints' and isinstance(val, list):
            for item in val:
                out.update(_fact_vars(item))
    return out


def _is_integer_valued(poly, domains):
    """多项式在给定域上恒为整数：系数整数且每个变量均为整数类域。
    数学依据：整数系数组合整数变量仍为整数；反例 x/2(x=1) 或
    实数域 0<x<1 不为整数。"""
    return (all(c.denominator == 1 for c in poly.values())
            and all(domains.get(v) in _INT_DOMAIN_KINDS
                    for term in poly for v in set(term)))


def _rename_fact(fact, perm):
    """按单字符变量置换重命名事实的多项式字段（递归 constraints）"""
    if not isinstance(fact, dict):
        return fact
    out = {}
    for key, val in fact.items():
        if key in _POLY_FACT_KEYS and isinstance(val, dict):
            out[key] = {''.join(perm.get(ch, ch) for ch in term): c
                        for term, c in val.items()}
        elif key in ('factors', 'exprs') and isinstance(val, list):
            out[key] = [{''.join(perm.get(ch, ch) for ch in term): c
                         for term, c in item.items()}
                        if isinstance(item, dict) else item for item in val]
        elif key == 'constraints' and isinstance(val, list):
            out[key] = [_rename_fact(item, perm) if isinstance(item, dict)
                        else item for item in val]
        else:
            out[key] = val
    return out


def _perm_invariant(perm, domains, context, goal):
    """对称置换合法性：双射（键域=值域、单射）且保持变量域、
    父上下文集合与目标。数学依据：置换重命名原分支证明后，
    前提集合与待证目标不变、域赋值不变时像分支同理成立。"""
    if not isinstance(perm, dict) or not perm:
        return False
    if any(not isinstance(k, str) or not isinstance(v, str)
           or len(k) != 1 or len(v) != 1 for k, v in perm.items()):
        return False
    if set(perm) != set(perm.values()):
        return False
    if any(k not in domains for k in perm):
        return False
    if any(domains.get(perm.get(v, v)) != d for v, d in domains.items()):
        return False
    if _key(_rename_fact(goal, perm)) != _key(goal):
        return False
    return sorted(_key(_rename_fact(f, perm)) for f in context) \
        == sorted(_key(f) for f in context)


def _expected_branches(split_kind, aux, context, domains):
    """返回 (期望分支假设列表, 错误信息)；覆盖由构造保证，验证器复核集合。"""
    if split_kind == 'divides_split':
        p, expr = aux['prime'], aux['expr']
        return [
            {'kind': 'divides', 'divisor': encode_poly({'': Fraction(p)}), 'expr': expr},
            {'kind': 'not_divides', 'divisor': encode_poly({'': Fraction(p)}), 'expr': expr},
        ], None
    if split_kind == 'valuation_mod_split':
        p, expr, k = aux['prime'], aux['expr'], int(aux['modulus'])
        if k < 1:
            return None, 'valuation_mod 分类模数必须为正'
        # 非零前提：上下文已有或正系数域可导出
        nz_fact = {'kind': 'nonzero', 'poly': expr}
        if _key(nz_fact) not in {_key(f) for f in context}:
            poly = decode_poly(expr)
            if not _is_posint_coeff_nonzero(poly, domains):
                derived = ntcheck.derive('nonzero_of_posint_coeff', [],
                                         {'poly': expr}, domains)
                if derived is None:
                    return None, 'valuation_mod 分类缺少非零前提'
        return [{'kind': 'valuation_mod', 'prime': p, 'expr': expr,
                 'modulus': k, 'residue': r} for r in range(k)], None
    if split_kind == 'gcd_split':
        bound = int(aux['bound'])
        if not any(f['kind'] == 'gcd_dvd' and f['a'] == aux['a'] and f['b'] == aux['b']
                   and decode_poly(f['bound']) == {'': Fraction(bound)}
                   for f in context):
            return None, 'gcd 分类缺少 gcd 界前提'
        divisors = [d for d in range(1, bound + 1) if bound % d == 0]
        return [{'kind': 'gcd_eq', 'a': aux['a'], 'b': aux['b'],
                 'value': encode_poly({'': Fraction(d)})} for d in divisors], None
    if split_kind == 'residue_split':
        expr, m = aux['expr'], int(aux['modulus'])
        if m < 1:
            return None, 'residue 分类模数必须为正'
        return [{'kind': 'congruent', 'expr': expr, 'modulus': m, 'residue': r}
                for r in range(m)], None
    if split_kind == 'sign_split':
        expr = decode_poly(aux['expr'])
        # 覆盖条件：expr 须整值（整系数+整数类域变量），此时
        # expr>=1 / expr=0 / expr<=-1 穷尽全部整数取值；实数域或
        # 分数系数时 0<expr<1 落空，分类不合法（数学依据同上）
        if not _is_integer_valued(expr, domains):
            return None, 'sign_split 表达式非整值，分支不覆盖全部取值'
        from .statement import add as _add
        ge1 = _add(expr, {'': Fraction(-1)})
        ge2 = _add({t: -c for t, c in expr.items()}, {'': Fraction(-1)})
        return [
            {'kind': 'ge', 'poly': encode_poly(ge1)},
            {'kind': 'eq', 'poly': aux['expr']},
            {'kind': 'ge', 'poly': encode_poly(ge2)},
        ], None
    return None, f'未知分类种类 {split_kind}'


def verify_tree(tree):
    """独立复核证明树（第十一阶段补充第 2 项重构）。

    原则：禁止仅凭 status 接受证明。根节点必须与原始命题
    （givens/target/domains）逐字绑定；每个节点的上下文必须是
    父上下文的前缀扩展，局部假设只能由分支包装节点引入；
    父子目标（goal）必须一致（本原约化/递降内部节点除外并有
    各自的绑定规则）；非递降子树的变量域必须与父节点一致；
    所有声称 proved 的叶子必须有经 ntcheck 重放的证书，
    introduce_vars/symmetry_reuse 必须有可核对的构造依据。
    返回 (结构合法, 全部闭合, 错误列表)：结构合法指绑定与依据
    无矛盾（部分树可结构合法但未闭合）；任一节点声称 proved
    而依据缺失/不符即记错误，fully_proved 必为 False。"""
    errors = []
    try:
        nodes_list = tree['nodes']
        givens = [_normalize_fact(f) for f in tree['givens']]
        target_key = _key(_normalize_fact(tree['target']))
        domains0 = dict(tree['domains'])
    except Exception as exc:
        return False, False, [f'证明树字段不完整: {exc}']
    nodes = {}
    for node in nodes_list:
        if node.get('id') in nodes:
            errors.append(f"节点 id 重复: {node.get('id')}")
        nodes[node.get('id')] = node
    root = nodes.get(tree.get('root'))
    if root is None:
        return False, False, errors + ['根节点缺失']

    def context_of(node):
        return [_normalize_fact(f) for f in node.get('context', [])]

    def keys_of(facts):
        return [_key(f) for f in facts]

    def check_leaf(node):
        cert = node.get('certificate')
        if cert is None:
            return False
        try:
            idx = ntcheck.verify(
                cert, expected_domains=dict(node.get('domains', {})))
        except Exception as exc:
            errors.append(f"节点 {node['id']} 叶子证书核验失败: {exc}")
            return False
        if keys_of(cert['givens']) != keys_of(context_of(node)):
            errors.append(f"节点 {node['id']} 叶子 givens 与作用域不一致")
            return False
        facts = list(cert['givens']) + [s['fact'] for s in cert['steps']]
        if _key(facts[idx]) != _key(node['goal']):
            errors.append(f"节点 {node['id']} 叶子目标与节点目标不一致")
            return False
        return True

    def gate(node, basis_ok, basis_desc):
        """status=proved 必须有依据；返回是否闭合。"""
        if node.get('status') == 'proved' and not basis_ok:
            errors.append(f"节点 {node['id']} 声称 proved 但{basis_desc}")
        return bool(basis_ok and node.get('status') == 'proved')

    visiting = set()

    def walk_children(node, parent_ctx, parent_goal_key, parent_domains,
                      in_descent=False, child_allowed=None):
        results = []
        for cid in node.get('children', []):
            child = nodes.get(cid)
            if child is None:
                errors.append(f"节点 {node['id']} 子节点 {cid} 缺失")
                results.append(False)
                continue
            allowed = (child_allowed or {}).get(cid, frozenset())
            results.append(walk(child, parent_ctx, parent_goal_key,
                                parent_domains, in_descent=in_descent,
                                allowed_extra_keys=allowed))
        return results

    def walk(node, parent_ctx, parent_goal_key, parent_domains,
             in_descent=False, allowed_extra_keys=frozenset()):
        nid = node.get('id')
        kind = node.get('kind')
        if nid in visiting:
            errors.append(f"节点 {nid} 存在循环引用")
            return False
        visiting.add(nid)
        try:
            return _walk_inner(node, parent_ctx, parent_goal_key,
                               parent_domains, in_descent, allowed_extra_keys)
        finally:
            visiting.discard(nid)

    def _walk_inner(node, parent_ctx, parent_goal_key, parent_domains,
                    in_descent=False, allowed_extra_keys=frozenset()):
        nid = node.get('id')
        kind = node.get('kind')
        ctx = context_of(node)
        if not ctx:
            ctx = list(parent_ctx)
        domains = dict(node.get('domains', {}))
        # 上下文前缀绑定：本节点上下文 = 父上下文 + 本地新增假设
        if keys_of(ctx)[:len(parent_ctx)] != keys_of(parent_ctx):
            errors.append(f"节点 {nid} 上下文不是父上下文的扩展")
            return False
        extra = ctx[len(parent_ctx):]
        # 上下文新增事实只能由分支包装/最小假设/递降链接等机制引入，
        # 不得在普通父子边上凭空加入（尤其不得把目标本身加入 givens 自证）
        if {_key(f) for f in extra} - set(allowed_extra_keys):
            errors.append(f"节点 {nid} 上下文新增事实未经合法引入机制")
            return False
        goal_key = _key(_normalize_fact(node.get('goal', {})))
        # 父子目标绑定（本原约化、derive、introduce 与递降内部除外）
        if kind not in ('primitive_reduction', 'derive', 'introduce_vars') \
                and not in_descent and goal_key != parent_goal_key:
            errors.append(f"节点 {nid} 目标与父节点目标不一致")
            return False
        # 变量域绑定（递降子树用期望扩展域，见 descent_close）
        if not in_descent and kind != 'descent_close' \
                and domains != parent_domains and parent_domains is not None:
            errors.append(f"节点 {nid} 变量域与父节点不一致")
            return False
        if kind == 'leaf':
            ok = check_leaf(node)
            if node.get('certificate') is None and node.get('status') == 'proved':
                errors.append(f"节点 {nid} 声称 proved 但无证书")
                return False
            return gate(node, ok, '证书不可重放')
        if kind == 'derive':
            ok = check_leaf(node)
            if node.get('certificate') is None and node.get('status') == 'proved':
                errors.append(f"节点 {nid} 声称 proved 但无证书")
                return False
            return gate(node, ok, '证书不可重放')
        if kind == 'introduce_vars':
            aux = node.get('aux', {})
            vars_ = list(aux.get('vars', []))
            image_vars = list(aux.get('image_vars', []))
            ctx_vars = {v for f in parent_ctx for v in _fact_vars(f)}
            basis = (len(vars_) == len(image_vars) and len(image_vars) >= 1
                     and all(domains.get(iv) == 'posint' for iv in image_vars)
                     and not (set(image_vars) & ctx_vars)
                     and goal_key == _key({'kind': 'ge',
                                           'poly': encode_poly(mono(image_vars[0]))})
                     if image_vars else False)
            if not basis:
                errors.append(f"节点 {nid} 引入变量构造依据不成立")
                return False
            return gate(node, True, '依据不成立')
        if kind == 'primitive_reduction':
            results = []
            for cid in node.get('children', []):
                child = nodes.get(cid)
                if child is None:
                    errors.append(f"节点 {nid} 子节点 {cid} 缺失")
                    results.append(False)
                    continue
                if child.get('kind') != 'derive':
                    errors.append(f"节点 {cid} 不是本原约化派生节点")
                    results.append(False)
                    continue
                results.append(walk(child, ctx, goal_key, domains))
            basis = bool(results) and all(results)
            return gate(node, basis, '无全部闭合的派生叶子')
        if kind == 'minimal_counterexample':
            aux = node.get('aux', {})
            # 最小声明绑定：aux 多项式须为父上下文中的主方程，其变量
            # 恰为方程变量且全为正整数（良序最小元只对正整数成立，
            # 正实数域无最小元），度量为变量和
            try:
                aux_poly = decode_poly(aux.get('poly') or {})
            except Exception:
                aux_poly = None
            eq_matches = []
            if aux_poly:
                for f in parent_ctx:
                    if f.get('kind') != 'eq':
                        continue
                    try:
                        if decode_poly(f.get('poly') or {}) == aux_poly:
                            eq_matches.append(f)
                    except Exception:
                        continue
            if not eq_matches:
                errors.append(f"节点 {nid} 最小解方程与上下文不一致")
                return False
            eq_key = _key(eq_matches[0])
            aux_vars = list(aux.get('vars') or [])
            poly_vars = {ch for t in aux_poly for ch in t}
            if set(aux_vars) != poly_vars \
                    or len(aux_vars) != len(set(aux_vars)) \
                    or not all(domains.get(v) == 'posint' for v in aux_vars) \
                    or aux.get('measure', 'sum') != 'sum':
                errors.append(f"节点 {nid} 最小解变量/度量/域绑定不一致")
                return False
            # 最小性约束绑定：子上下文中的 minimal_solution 声明须与
            # "主方程之外的全部父上下文事实"一致（缺省 constraints=[]
            # 为旧格式的全局最小语义，与仅有主方程时一致）
            expected_constraints = []
            skipped_eq = False
            for fact in parent_ctx:
                if not skipped_eq and _key(fact) == eq_key:
                    skipped_eq = True
                    continue
                expected_constraints.append(_key(fact))

            def _min_binding(child):
                """返回 (合法, min 事实键)：子上下文在最小节点上下文
                之后须恰以同一 minimal_solution（多项式=主方程、约束=
                预期集合）开头，新增引理只能在其后"""
                child_ctx = context_of(child)
                if keys_of(child_ctx)[:len(ctx)] != keys_of(ctx):
                    return False, None
                extras = child_ctx[len(ctx):]
                min_facts = [f for f in extras
                             if f.get('kind') == 'minimal_solution']
                if len(min_facts) != 1 or not extras \
                        or _key(extras[0]) != _key(min_facts[0]):
                    return False, None
                try:
                    if decode_poly(min_facts[0].get('poly') or {}) != aux_poly:
                        return False, None
                except Exception:
                    return False, None
                constraints = min_facts[0].get('constraints') or []
                if not isinstance(constraints, (list, tuple)) \
                        or any(not isinstance(c, dict) for c in constraints):
                    return False, None
                actual = sorted(_key(_normalize_fact(c)) for c in constraints)
                if sorted(expected_constraints) != actual:
                    return False, None
                return True, _key(min_facts[0])

            main_results = []
            proved_lemmas = set()
            child_ids = list(node.get('children', []))
            for cid in child_ids:
                if cid not in nodes:
                    errors.append(f"节点 {nid} 子节点 {cid} 缺失")
                    main_results.append(False)
            # 先行复核本原约化：其派生引理只有在该子树真正闭合时
            # 才可进入主分支上下文（未证引理不得污染主分支）
            for cid in child_ids:
                child = nodes.get(cid)
                if child is None or child.get('kind') != 'primitive_reduction':
                    continue
                ok_min, min_key = _min_binding(child)
                if not ok_min:
                    errors.append(
                        f"节点 {cid} 最小解假设与父上下文约束不一致")
                    continue
                prim_closed = walk(child, ctx, goal_key, domains,
                                   allowed_extra_keys=frozenset({min_key}))
                if prim_closed:
                    for _dcid in child.get('children', []):
                        _dchild = nodes.get(_dcid)
                        if _dchild is not None \
                                and _dchild.get('kind') == 'derive':
                            proved_lemmas.add(_key(_normalize_fact(
                                _dchild.get('goal', {}))))
            for cid in child_ids:
                child = nodes.get(cid)
                if child is None or child.get('kind') == 'primitive_reduction':
                    continue
                ok_min, min_key = _min_binding(child)
                if not ok_min:
                    errors.append(
                        f"节点 {cid} 最小解假设与父上下文约束不一致")
                    main_results.append(False)
                    continue
                result = walk(child, ctx, goal_key, domains,
                              allowed_extra_keys=frozenset(
                                  {min_key} | proved_lemmas))
                main_results.append(result)
            basis = bool(main_results) and all(main_results)
            return gate(node, basis, '最小反例子树未全部闭合（不得 discharge）')
        if kind == 'descent_close':
            aux = node.get('aux', {})
            # 像变量新鲜性：须为未在父域中出现的单个字符变量（不得把
            # 父作用域已有变量覆写为 posint），且与原变量不交、无重复
            if not isinstance(aux.get('image_vars'), list) \
                    or not isinstance(aux.get('vars'), list) \
                    or any(not isinstance(v, str) or len(v) != 1
                           for v in aux.get('image_vars') + aux.get('vars')) \
                    or len(set(aux['image_vars'])) != len(aux['image_vars']) \
                    or set(aux['image_vars']) & set(aux['vars']) \
                    or set(aux['image_vars']) & set(parent_domains or {}):
                errors.append(f"节点 {nid} 像变量不新鲜或与原变量/父域重名")
                return False
            image_vars = list(aux.get('image_vars', []))
            expected_domains = dict(parent_domains)
            for iv in image_vars:
                expected_domains[iv] = 'posint'
            if domains != expected_domains:
                errors.append(f"节点 {nid} 递降域不是父域加像变量正整数域")
                return False
            premises = list(ctx)
            derive_results = []
            intro_results = []
            # 顺序依赖：derive 子节点只能假设排在它之前的 derive 目标
            # （生成器 ext_ctx 逐条追加已导出链接）；假设自身/后续节点
            # 即循环引用，allowed_extra_keys 不包含之而被拒绝。
            # 缺失子节点、孙节点冒充前提一律记错，不静默跳过。
            preceding_keys = []
            # 像变量绑定跟踪：同一像变量只能被一个 derive 子节点作为
            # 新见证引入（_INTRODUCING_RULES 给出 ∃iv∈ℤ）；此后任何
            # 子节点都必须在自身 domains 中显式声明该变量（进入
            # ntcheck 外层域），禁止在另一子节点以同名再次引入出
            # 互不相关的局部见证（shadowing）。introduce_vars 只是
            # 递降作用域声明，不算绑定。
            bound_image_vars = set()
            _introducing = ('extract_root', 'quotient_substitute',
                            'substitute_mod', 'extract_alloc_root')

            def _note_bound(child):
                goal = child.get('goal', {})
                bound_image_vars.update(
                    _fact_vars(goal) & set(image_vars))
                cert = child.get('certificate') or {}
                for step in cert.get('steps') or []:
                    if isinstance(step, dict) \
                            and step.get('rule') in _introducing:
                        new_var = (step.get('aux') or {}).get('new_var')
                        if new_var in image_vars:
                            bound_image_vars.add(new_var)

            for cid in node.get('children', []):
                if cid not in nodes:
                    errors.append(f"节点 {nid} 子节点 {cid} 缺失")
                    derive_results.append(False)
                    continue
                child = nodes[cid]
                # 子节点域绑定：原变量域须与递降域一致；未绑定的像
                # 变量可省略（由该子节点首次引入）或弱化为 int；已绑
                # 定像变量必须显式出现，不得再次作为新见证被引入
                _cdom = dict(child.get('domains', {}))
                _missing_bound = {v for v in bound_image_vars if v not in _cdom}
                _dom_ok = set(_cdom) <= set(domains) and all(
                    _cdom.get(v) in (None, d, 'int') if v in image_vars
                    else _cdom.get(v) == d for v, d in domains.items())
                if not _dom_ok or _missing_bound:
                    errors.append(f"节点 {cid} 递降子节点变量域与递降域不一致")
                    if _missing_bound:
                        errors.append(
                            f"节点 {cid} 未显式绑定先前引入的像变量 "
                            f"{sorted(_missing_bound)}（禁止同名重复引入）")
                    derive_results.append(False)
                    if child.get('kind') == 'derive':
                        preceding_keys.append(
                            _key(_normalize_fact(child.get('goal', {}))))
                        premises.append(_normalize_fact(child.get('goal', {})))
                        _note_bound(child)
                    continue
                if child.get('kind') == 'derive':
                    result = walk(child, ctx, goal_key, domains,
                                  in_descent=True,
                                  allowed_extra_keys=frozenset(preceding_keys))
                    derive_results.append(result)
                    child_goal = _normalize_fact(child.get('goal', {}))
                    premises.append(child_goal)
                    preceding_keys.append(_key(child_goal))
                    _note_bound(child)
                elif child.get('kind') == 'introduce_vars':
                    _iaux = child.get('aux', {})
                    if list(_iaux.get('vars', [])) != list(aux.get('vars', [])) \
                            or list(_iaux.get('image_vars', [])) != image_vars:
                        errors.append(f"节点 {cid} 引入变量与递降像变量不一致")
                        intro_results.append(False)
                        continue
                    intro_results.append(
                        walk(child, ctx, goal_key, domains, in_descent=True))
                else:
                    errors.append(f"节点 {cid} 不是递降子节点")
                    derive_results.append(False)
            intro_ok = bool(intro_results) and all(intro_results)
            # 像变量正整数性：局部引入只给出 ∃iv∈ℤ，不能升格为
            # posint。进入良序闭合前，每个像变量须有前提证据：
            # 链接等式 v=k*iv（v 为父域正整数变量、整数 k>=1，
            # 故 iv=v/k 为正整数），或显式 ge(iv-1) 类事实
            def _image_positive(iv):
                for _f in premises:
                    if _f.get('kind') not in ('eq', 'ge'):
                        continue
                    try:
                        _p = decode_poly(_f.get('poly') or {})
                    except Exception:
                        continue
                    if _f['kind'] == 'eq' and len(_p) == 2 and iv in _p:
                        _other = next(t for t in _p if t != iv)
                        if len(_other) == 1 \
                                and (parent_domains or {}).get(_other) == 'posint' \
                                and _p[_other] > 0 and _p[iv] < 0:
                            _k = -_p[iv] / _p[_other]
                            if _k >= 1 and _k.denominator == 1:
                                return True
                    elif _f['kind'] == 'ge' and set(_p) <= {iv, ''} \
                            and _p.get(iv, Fraction(0)) > 0 \
                            and _p.get('', Fraction(0)) <= -_p[iv]:
                        return True
                return False

            _unproved_pos = [iv for iv in image_vars
                             if not _image_positive(iv)]
            if _unproved_pos:
                errors.append(
                    f"节点 {nid} 像变量 {_unproved_pos} 缺少正整数性依据"
                    f"（链接 v=k*iv 或 ge(iv-1)）")
            derive_ok = False
            try:
                derived = ntcheck.derive('contradiction_minimal_smaller',
                                         premises, aux, domains)
                derive_ok = derived == {'kind': 'false'}
            except Exception as exc:
                errors.append(f"节点 {nid} 递降复核异常: {exc}")
            if not derive_ok:
                errors.append(f"节点 {nid} 递降闭合未通过核验器")
            basis = derive_ok and not _unproved_pos and intro_ok \
                and bool(derive_results) and all(derive_results)
            return gate(node, basis, '递降闭合依据不完整')
        if kind in ('split', 'descent_root'):
            split = node.get('split') or {}
            coverage_ok = True
            if kind == 'split':
                expected, err = _expected_branches(
                    split.get('kind'), split.get('aux', {}), ctx, domains)
                if err:
                    errors.append(f"节点 {nid} 分类覆盖错误: {err}")
                    return False
                branch_facts = []
                for cid in node.get('children', []):
                    child = nodes.get(cid)
                    if child is None:
                        errors.append(f"节点 {nid} 分支 {cid} 缺失")
                        coverage_ok = False
                        continue
                    if child.get('kind') in ('branch', 'symmetry_reuse'):
                        branch_facts.append(
                            _normalize_fact(child.get('assumption', {})))
                        # symmetry_reuse 的置换双射/域/目标/上下文不变性
                        # 由其自身走访复核（见下方 symmetry_reuse 分支）
                    else:
                        extra_child = [f for f in context_of(child)
                                       if _key(f) not in set(keys_of(ctx))]
                        branch_facts.extend(extra_child[:1])
                if sorted(keys_of(branch_facts)) != sorted(keys_of(expected)):
                    errors.append(f"节点 {nid} 分类分支与期望覆盖不一致")
                    return False
            child_allowed = {}
            for _cid in node.get('children', []):
                _child = nodes.get(_cid)
                if _child is not None and _child.get('kind') in (
                        'branch', 'symmetry_reuse') and _child.get('assumption') is not None:
                    child_allowed[_cid] = {
                        _key(_normalize_fact(_child['assumption']))}
            results = walk_children(node, ctx, goal_key, domains,
                                    child_allowed=child_allowed)
            basis = coverage_ok and bool(results) and all(results)
            if kind == 'descent_root':
                basis = basis and any(
                    nodes[c].get('kind') == 'descent_close'
                    for c in node.get('children', []) if c in nodes)
            return gate(node, basis, '子分支未全部闭合')
        if kind == 'goal':
            if node.get('certificate') is not None:
                ok = check_leaf(node)
                return gate(node, ok, '证书不可重放')
            if node.get('children'):
                results = walk_children(node, ctx, goal_key, domains,
                                        in_descent=in_descent)
                return gate(node, bool(results) and all(results),
                            '子证明未全部闭合')
            if node.get('status') == 'proved':
                errors.append(f"节点 {nid} 声称 proved 但无证书且无子证明")
            return False
        if kind == 'branch':
            assumption = node.get('assumption')
            if assumption is not None:
                if len(extra) != 1 or _key(extra[0]) != \
                        _key(_normalize_fact(assumption)):
                    errors.append(f"节点 {nid} 分支假设与上下文新增事实不一致")
                    return False
            if not node.get('children'):
                if node.get('status') == 'proved':
                    errors.append(f"节点 {nid} 分支无子证明却声称 proved")
                return False
            results = walk_children(node, ctx, goal_key, domains,
                                    in_descent=in_descent)
            return gate(node, bool(results) and all(results),
                        '分支子证明未全部闭合')
        if kind == 'symmetry_reuse':
            aux = node.get('aux', {})
            perm = aux.get('perm') or {}
            reused = nodes.get(aux.get('reuse_of'))
            if reused is None or not perm:
                errors.append(f"节点 {nid} 对称复用缺少被复用节点或置换")
                return False
            if reused.get('kind') not in ('branch', 'symmetry_reuse'):
                errors.append(f"节点 {nid} 对称复用目标不是已解分支")
                return False
            # 双射与不变性：perm 须为变量域上的双射、保持各变量域种类、
            # 父上下文集合与目标事实（重命名证明的前提/目标不变才可复用）
            if not _perm_invariant(perm, domains, parent_ctx,
                                   _normalize_fact(node.get('goal', {}))):
                errors.append(
                    f"节点 {nid} 对称置换非双射或不保持域/目标/父上下文")
                return False
            if _key(_rename_fact(reused.get('assumption', {}), perm)) != \
                    _key(_normalize_fact(node.get('assumption', {}))):
                errors.append(f"节点 {nid} 对称置换不映射分支假设")
                return False
            reused_closed = walk(
                reused, parent_ctx, parent_goal_key, parent_domains,
                in_descent=in_descent,
                allowed_extra_keys={
                    _key(_normalize_fact(reused.get('assumption', {})))}
                if reused.get('assumption') is not None else frozenset())
            return gate(node, reused_closed, '被复用分支未闭合')
        if kind == 'root':
            results = walk_children(node, ctx, goal_key, domains,
                                    in_descent=in_descent)
            return gate(node, bool(results) and all(results),
                        '子证明未全部闭合')
        errors.append(f"节点 {nid} 未知种类 {kind}")
        return False

    # 根绑定：上下文 = 原始 givens，目标 = 原始 target，域 = 原始 domains
    root_ctx = context_of(root)
    if keys_of(root_ctx) != keys_of(givens):
        errors.append('根节点上下文与原始命题 givens 不一致')
    if _key(_normalize_fact(root.get('goal', {}))) != target_key:
        errors.append('根节点目标与原始命题 target 不一致')
    if dict(root.get('domains', {})) != domains0:
        errors.append('根节点变量域与原始命题 domains 不一致')
    fully = walk(root, givens, target_key, domains0)
    structure_ok = not errors
    if root.get('status') == 'proved' and not fully:
        if '根节点' not in ' '.join(errors):
            errors.append('根状态为 proved 但子树未全部闭合')
        structure_ok = False
    return structure_ok, bool(fully and structure_ok), errors
