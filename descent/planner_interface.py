"""开放标准 Planner 会话接口（第十一阶段补充）。

外部 Planner 通过 PlannerSession 与证明规划器交互，只能：
- 读取当前证明状态（state()，返回深拷贝）；
- 枚举合法候选动作（candidates()）；
- 对候选动作排序（set_preferences，仅影响枚举顺序）；
- 单步执行一个已枚举的动作（step(action_id)）；
- 快照/恢复（snapshot()/restore()，HMAC 完整性校验）；
- 分支回溯（backtrack()/backtrack_to(node_id)）；
- 导出证明树（export_tree()/export_tree_to(path)）；
- 独立核验（verify()，调用 proofplan.verify_tree，不改核验器）；
- 读取搜索成本统计（stats()）。

接口不提供任何修改数学事实、核验器或推理规则的入口：
givens/target/domains 在会话构造时固定，state()/snapshot 返回
深拷贝，step() 只接受当前 candidates() 枚举出的动作编号，
restore() 校验 HMAC 后才接受快照，伪造/篡改快照会被拒绝。
叶子求解模式（F/C/bidir）是构造参数，属于搜索策略而非数学规则。
"""
import copy
import hashlib
import hmac
import json
import secrets
import time
from itertools import combinations

from .proofplan import _Planner, dump_tree, verify_tree
from .proofcheck import encode_poly
from .statement import mono

INTERFACE_VERSION = 'planner-session/1.1'


def _canon(payload):
    return json.dumps(payload, sort_keys=True, ensure_ascii=False, default=str)


class PlannerSession:
    def __init__(self, givens, target, domains, time_budget=60.0,
                 leaf_mode='C', probe_share=0.25, max_split_depth=3,
                 max_nodes=140):
        self._secret = secrets.token_bytes(32)
        deadline = time.monotonic() + float(time_budget)
        # 硬截止时间：快照恢复/回溯不得延长总预算（补充第 8 项）
        self._hard_deadline = deadline
        self._cumulative_steps = 0
        self._planner = _Planner(givens, target, domains, deadline,
                                 max_split_depth=max_split_depth,
                                 max_nodes=max_nodes, leaf_mode=leaf_mode,
                                 probe_share=probe_share)
        self._frames = []
        self._history = []
        self._steps = 0
        self._preferences = []
        self._root_id = None
        self._minimal_id = None
        self._setup()

    # ---------- 初始化（根动作只建节点；求解由 step 逐步执行） ----------
    def _setup(self):
        planner = self._planner
        ctx = list(planner.givens)
        self._main_ctx = ctx
        if planner.target['kind'] == 'false':
            wrapped = self._setup_minimal()
            if wrapped is not None:
                return
        self._activate_main_goal(ctx, parent_id=None)
        if self._root_id is None:
            self._root_id = self._frames[-1]['node_id']

    def _minimal_applicable(self):
        planner = self._planner
        eq_fact = next((f for f in planner.givens if f['kind'] == 'eq'), None)
        if eq_fact is None:
            return None
        from .proofplan import _poly_of
        poly = _poly_of(eq_fact)
        eq_vars = sorted({ch for t in poly for ch in t})
        if not eq_vars or not all(planner.base_domains.get(v) == 'posint'
                                  for v in eq_vars):
            return None
        return eq_fact, poly, eq_vars

    def _setup_minimal(self):
        planner = self._planner
        found = self._minimal_applicable()
        if found is None:
            return None
        eq_fact, _poly, eq_vars = found
        constraints = [copy.deepcopy(g) for g in planner.givens if g is not eq_fact]
        minimal_fact = {'kind': 'minimal_solution', 'poly': eq_fact['poly'],
                        'constraints': constraints}
        node = planner._new_node('minimal_counterexample', planner.target,
                                 list(planner.givens), planner.base_domains,
                                 aux={'poly': eq_fact['poly'], 'vars': eq_vars,
                                      'measure': 'sum'})
        self._minimal_id = node['id']
        self._root_id = node['id']
        sub_ctx = list(planner.givens) + [minimal_fact]
        self._main_ctx = sub_ctx
        prim_goal = {'kind': 'coprime', 'a': encode_poly(mono(eq_vars[0])),
                     'b': encode_poly(mono(eq_vars[1] if len(eq_vars) > 1 else eq_vars[0]))}
        prim = planner._new_node('primitive_reduction', prim_goal, sub_ctx,
                                 planner.base_domains, aux={'attempts': []},
                                 status='open')
        node['children'].append(prim['id'])
        frame = {'ftype': 'primitive', 'node_id': prim['id'],
                 'context': copy.deepcopy(sub_ctx),
                 'domains': dict(planner.base_domains),
                 'pairs': [list(pair) for pair in combinations(eq_vars, 2)],
                 'tried': [], 'lemmas': []}
        self._frames.append(frame)
        return node

    def _activate_main_goal(self, ctx, parent_id=None):
        planner = self._planner
        node = planner._new_node('goal', planner.target, list(ctx),
                                 planner.base_domains, status='unknown')
        if self._minimal_id is not None:
            planner.nodes[self._minimal_id]['children'].append(node['id'])
        frame = {'ftype': 'goal', 'node_id': node['id'],
                 'context': copy.deepcopy(list(ctx)),
                 'domains': dict(planner.base_domains),
                 'goal': copy.deepcopy(planner.target), 'depth': 0,
                 'stage': 'leaf', 'derived': [], 'leaf_status': None,
                 'candidates': None, 'descent_tried': False,
                 'parent_branch': None, 'branch_index': -1,
                 'siblings': [], 'perm': None, 'assumption': None,
                 'pending_wrappers': [], 'done_wrappers': []}
        self._frames.append(frame)
        if self._root_id is None:
            self._root_id = node['id']
        return frame

    # ---------- 状态读取（深拷贝，外部修改不影响内部） ----------
    @property
    def done(self):
        return not self._frames

    def stats(self):
        out = dict(self._planner.stats())
        out.update({'interface': INTERFACE_VERSION, 'steps': self._steps,
                    'cumulative_steps': self._cumulative_steps,
                    'open_frames': len(self._frames), 'done': self.done})
        return out

    def state(self):
        return {'interface': INTERFACE_VERSION, 'done': self.done,
                'givens': copy.deepcopy(self._planner.givens),
                'target': copy.deepcopy(self._planner.target),
                'domains': dict(self._planner.base_domains),
                'root': self._root_id,
                'nodes': copy.deepcopy(self._planner.nodes),
                'frames': copy.deepcopy(self._frames),
                'preferences': list(self._preferences),
                'current_actions': [a['id'] for a in self.candidates()],
                'stats': self.stats()}

    # ---------- 合法动作枚举（纯函数：不执行求解、不改状态） ----------
    def _descent_applicable(self, frame):
        return (frame['depth'] == 0 and frame['goal']['kind'] == 'false'
                and not frame['descent_tried']
                and any(f['kind'] == 'minimal_solution' for f in frame['context']))

    def _symmetry_reuse_target(self, frame):
        perm = frame.get('perm')
        if not perm or frame.get('assumption') is None:
            return None
        planner = self._planner
        for sibling_id in frame.get('siblings', []):
            if sibling_id == frame.get('parent_branch'):
                continue
            sibling = planner.nodes[sibling_id]
            first_fact = sibling.get('assumption')
            if first_fact is None or sibling['status'] != 'proved':
                continue
            if planner._key(planner._apply_perm_fact(first_fact, perm)) == \
                    planner._key(frame['assumption']):
                return sibling_id
        return None

    def _raw_actions(self):
        if not self._frames:
            return []
        frame = self._frames[-1]
        planner = self._planner
        if frame['ftype'] == 'primitive':
            actions = []
            tried = {tuple(pair) for pair in frame['tried']}
            for pair in frame['pairs']:
                if tuple(pair) not in tried:
                    actions.append({'id': f"primitive_try:{pair[0]}:{pair[1]}",
                                    'kind': 'primitive_try', 'node_id': frame['node_id'],
                                    'pair': list(pair)})
            actions.append({'id': 'finish_primitive', 'kind': 'finish_primitive',
                            'node_id': frame['node_id']})
            return actions
        node_id = frame['node_id']
        if frame['stage'] == 'leaf':
            actions = []
            reuse_of = self._symmetry_reuse_target(frame)
            if reuse_of is not None:
                actions.append({'id': 'reuse_symmetric', 'kind': 'reuse_symmetric',
                                'node_id': node_id, 'reuse_of': reuse_of})
            actions.append({'id': 'prove_leaf', 'kind': 'prove_leaf',
                            'node_id': node_id})
            return actions
        if frame['stage'] == 'decide':
            if frame['candidates'] is None:
                frame['candidates'] = planner._candidate_splits(
                    frame['context'], frame['domains'], frame['derived'])
            actions = []
            if self._descent_applicable(frame):
                actions.append({'id': 'attempt_descent', 'kind': 'attempt_descent',
                                'node_id': node_id})
            actions.append({'id': 'auto_split', 'kind': 'auto_split',
                            'node_id': node_id})
            for index, cand in enumerate(frame['candidates']):
                actions.append({'id': f"split:{index}:{cand['kind']}",
                                'kind': 'split', 'node_id': node_id,
                                'candidate_index': index, 'split_kind': cand['kind']})
            actions.append({'id': 'give_up', 'kind': 'give_up', 'node_id': node_id})
            return actions
        return []

    def candidates(self):
        actions = [copy.deepcopy(a) for a in self._raw_actions()]

        def rank(action):
            for position, preference in enumerate(self._preferences):
                if preference in action['id']:
                    return position
            return len(self._preferences)

        return sorted(actions, key=rank)

    def set_preferences(self, preferences):
        """外部动作排序：仅影响 candidates() 的返回顺序，不改变合法集合。"""
        if not isinstance(preferences, (list, tuple)) \
                or not all(isinstance(p, str) for p in preferences):
            raise ValueError('preferences 须为字符串列表')
        self._preferences = list(preferences)

    # ---------- 单步执行 ----------
    def step(self, action_id=None):
        actions = self.candidates()
        if not actions:
            raise ValueError('会话已完成：无合法候选动作')
        by_id = {a['id']: a for a in actions}
        if action_id is None:
            action = actions[0]
        elif action_id in by_id:
            action = by_id[action_id]
        else:
            raise ValueError(f'非法动作 {action_id!r}；合法动作: {sorted(by_id)}')
        before = self._payload()
        before_len = len(self._planner.nodes)
        self._execute(action)
        self._steps += 1
        self._cumulative_steps += 1
        created = list(range(before_len, len(self._planner.nodes)))
        self._history.append({'action': action['id'], 'before': before,
                              'created': created})
        return copy.deepcopy(action)

    def solve(self, max_steps=400):
        """默认策略自动执行到完成（外部排序经 set_preferences 影响选择）。"""
        while not self.done and self._steps < max_steps:
            self.step()
        return self.export_tree()

    def _execute(self, action):
        frame = self._frames[-1]
        kind = action['kind']
        if kind == 'primitive_try':
            self._exec_primitive_try(frame, action['pair'])
        elif kind == 'finish_primitive':
            self._exec_finish_primitive(frame)
        elif kind == 'prove_leaf':
            self._exec_prove_leaf(frame)
        elif kind == 'reuse_symmetric':
            self._exec_reuse_symmetric(frame, action['reuse_of'])
        elif kind == 'attempt_descent':
            self._exec_descent(frame)
        elif kind == 'auto_split':
            self._exec_auto_split(frame)
        elif kind == 'split':
            cand = frame['candidates'][action['candidate_index']]
            self._apply_split(frame, cand, probe_closed=0, probe_score=cand['score'])
        elif kind == 'give_up':
            node = self._planner.nodes[frame['node_id']]
            node['status'] = frame['leaf_status'] or 'unknown'
            node['reason'] = '外部 Planner 选择停止搜索'
            self._finish_frame(frame)
        else:  # pragma: no cover - candidates() 只产生上述 kind
            raise ValueError(f'未知动作种类 {kind}')

    def _exec_primitive_try(self, frame, pair):
        planner = self._planner
        a_var, b_var = pair
        goal = {'kind': 'coprime', 'a': encode_poly(mono(a_var)),
                'b': encode_poly(mono(b_var))}
        out = planner._leaf(frame['context'], frame['domains'], goal,
                            min(6.0, max(1.0, planner._remaining() * 0.15)))
        prim = planner.nodes[frame['node_id']]
        prim['aux']['attempts'].append({'pair': [a_var, b_var],
                                        'status': out['status']})
        frame['tried'].append([a_var, b_var])
        if out['status'] == 'proved':
            child = planner._new_node('derive', goal, frame['context'],
                                      frame['domains'], status='proved',
                                      certificate=out['certificate'],
                                      derived=out['derived'])
            prim['children'].append(child['id'])
            frame['lemmas'].append(copy.deepcopy(goal))

    def _exec_finish_primitive(self, frame):
        planner = self._planner
        prim = planner.nodes[frame['node_id']]
        if frame['lemmas']:
            prim['status'] = 'proved'
        ctx = list(frame['context']) + [copy.deepcopy(g) for g in frame['lemmas']]
        self._frames.pop()
        self._activate_main_goal(ctx)

    def _exec_prove_leaf(self, frame):
        planner = self._planner
        node = planner.nodes[frame['node_id']]
        if len(planner.nodes) >= planner.max_nodes:
            node['status'] = 'unknown'
            node['reason'] = '节点预算耗尽'
            self._finish_frame(frame)
            return
        budget = min(6.0, max(0.8, planner._remaining() * 0.15))
        out = planner._leaf(frame['context'], frame['domains'], frame['goal'],
                            budget, purpose='formal')
        node['status'] = out['status']
        node['certificate'] = out.get('certificate')
        node['derived'] = out.get('derived', [])
        node['stats'] = out.get('stats', {})
        if out.get('error'):
            node['error'] = out['error']
        frame['derived'] = out.get('derived', [])
        frame['leaf_status'] = out['status']
        if out['status'] == 'proved':
            node['kind'] = 'leaf'
            self._finish_frame(frame)
            return
        if planner._remaining() <= 0.3 or frame['depth'] >= planner.max_split_depth:
            node['reason'] = ('达到最大分类深度'
                              if frame['depth'] >= planner.max_split_depth
                              else '时间预算耗尽')
            self._finish_frame(frame)
            return
        frame['stage'] = 'decide'
        frame['candidates'] = None

    def _exec_reuse_symmetric(self, frame, reuse_of):
        planner = self._planner
        node = planner.nodes[frame['node_id']]
        wrapper = planner.nodes[frame['parent_branch']]
        reused = planner.nodes[reuse_of]
        node['status'] = reused['status']
        node['reason'] = '对称复用（外部选择 reuse_symmetric 动作）'
        wrapper['kind'] = 'symmetry_reuse'
        wrapper['status'] = reused['status']
        wrapper['aux'] = {'perm': frame.get('perm'), 'reuse_of': reuse_of}
        self._finish_frame(frame)

    def _exec_descent(self, frame):
        planner = self._planner
        node = planner.nodes[frame['node_id']]
        frame['descent_tried'] = True
        descent_node = planner._try_descent(frame['context'], frame['domains'],
                                            frame['derived'], node)
        if descent_node is not None and descent_node['status'] == 'proved':
            node['status'] = 'proved'
            node['kind'] = 'descent_root'
            self._finish_frame(frame)

    def _exec_auto_split(self, frame):
        """与 _Planner._solve_node 相同的探测选择（探测额度受 probe_share 约束）。"""
        planner = self._planner
        candidates = frame['candidates'] or []
        if not candidates:
            node = planner.nodes[frame['node_id']]
            node['reason'] = '无可用分类候选'
            self._finish_frame(frame)
            return
        probe_allowance = planner.probe_share * planner.total_budget \
            - planner.probe_spent_s
        best = None
        best_key = None
        if probe_allowance > 0.4 and planner._remaining() > 0.5:
            probe_total = min(12.0, max(1.0, planner._remaining() * 0.25),
                              probe_allowance)
            for cand in candidates[:4]:
                if planner._remaining() <= 0.5:
                    break
                allow_left = planner.probe_share * planner.total_budget \
                    - planner.probe_spent_s
                if allow_left <= 0.3:
                    break
                closed, _results, progress = planner._probe_split(
                    cand, frame['context'], frame['domains'], frame['goal'],
                    min(probe_total / 4.0, allow_left))
                key = (closed + progress, closed, -len(cand['branches']),
                       cand['score'])
                if best_key is None or key > best_key:
                    best_key = key
                    best = cand
        if best is None:
            best = candidates[0]
            best_key = (0, 0, -len(best['branches']), best['score'])
        self._apply_split(frame, best, probe_closed=best_key[1],
                          probe_score=best_key[0])

    def _apply_split(self, frame, cand, probe_closed, probe_score):
        planner = self._planner
        node = planner.nodes[frame['node_id']]
        node['kind'] = 'split'
        node['status'] = 'partial'
        node['split'] = {'kind': cand['kind'], 'aux': cand['aux'],
                         'probe_closed': probe_closed, 'probe_score': probe_score}
        perm = planner._symmetry_perm(frame['context'], frame['goal'])
        frame['stage'] = 'waiting'
        child_frames = []
        wrappers = []
        for branch_fact in cand['branches']:
            wrapper = planner._new_node(
                'branch', frame['goal'],
                list(frame['context']) + [branch_fact], frame['domains'],
                assumption=copy.deepcopy(branch_fact))
            node['children'].append(wrapper['id'])
            wrappers.append(wrapper['id'])
            if len(planner.nodes) >= planner.max_nodes or planner._remaining() <= 0.3:
                wrapper['status'] = ('timeout' if planner._remaining() <= 0.3
                                     else 'unknown')
                wrapper['reason'] = '未展开（预算/节点上限）'
                frame['done_wrappers'].append(wrapper['id'])
                continue
            child = planner._new_node(
                'goal', frame['goal'],
                list(frame['context']) + [branch_fact], frame['domains'],
                status='unknown')
            wrapper['children'].append(child['id'])
            child_frame = {'ftype': 'goal', 'node_id': child['id'],
                           'context': copy.deepcopy(list(frame['context'])
                                                    + [branch_fact]),
                           'domains': dict(frame['domains']),
                           'goal': copy.deepcopy(frame['goal']),
                           'depth': frame['depth'] + 1, 'stage': 'leaf',
                           'derived': [], 'leaf_status': None,
                           'candidates': None, 'descent_tried': False,
                           'parent_branch': wrapper['id'],
                           'branch_index': len(wrappers) - 1,
                           'siblings': list(wrappers), 'perm': perm,
                           'assumption': copy.deepcopy(branch_fact),
                           'pending_wrappers': [], 'done_wrappers': []}
            # siblings 须包含全部包装节点：分支全部建完后回填
            child_frames.append(child_frame)
        all_wrappers = list(wrappers)
        frame['pending_wrappers'] = all_wrappers
        for child_frame in child_frames:
            child_frame['siblings'] = list(all_wrappers)
        for child_frame in reversed(child_frames):
            self._frames.append(child_frame)
        if not child_frames:
            self._finish_frame(frame)

    # ---------- 帧完成与状态传播 ----------
    def _finish_frame(self, frame):
        planner = self._planner
        node = planner.nodes[frame['node_id']]
        if self._frames and self._frames[-1] is frame:
            self._frames.pop()
        elif frame in self._frames:
            self._frames.remove(frame)
        if frame.get('parent_branch') is not None:
            wrapper = planner.nodes[frame['parent_branch']]
            wrapper['status'] = node['status']
            wrapper['reason'] = node.get('reason')
            parent_frame = next((f for f in self._frames
                                 if f['ftype'] == 'goal'
                                 and wrapper['id'] in f.get('pending_wrappers', [])),
                                None)
            if parent_frame is not None \
                    and wrapper['id'] not in parent_frame['done_wrappers']:
                parent_frame['done_wrappers'].append(wrapper['id'])
        # 父 split 帧全部子分支完成后收尾（级联）
        while self._frames:
            top = self._frames[-1]
            if top['ftype'] != 'goal' or top['stage'] != 'waiting':
                break
            if set(top['done_wrappers']) != set(top['pending_wrappers']):
                break
            parent_node = planner.nodes[top['node_id']]
            if all(planner.nodes[w]['status'] == 'proved'
                   for w in top['pending_wrappers']):
                parent_node['status'] = 'proved'
            else:
                parent_node['status'] = 'partial'
            self._frames.pop()
            self._propagate_to_branch(top, parent_node)
        if not self._frames and self._minimal_id is not None:
            minimal = planner.nodes[self._minimal_id]
            main = next((n for n in planner.nodes
                         if n['id'] in minimal['children']
                         and n['kind'] != 'primitive_reduction'), None)
            if main is not None:
                minimal['status'] = 'proved' if main['status'] == 'proved' \
                    else 'partial'

    def _propagate_to_branch(self, frame, node):
        if frame.get('parent_branch') is None:
            return
        wrapper = self._planner.nodes[frame['parent_branch']]
        wrapper['status'] = node['status']
        wrapper['reason'] = node.get('reason')
        for other in self._frames:
            if other['ftype'] == 'goal' \
                    and wrapper['id'] in other.get('pending_wrappers', []) \
                    and wrapper['id'] not in other['done_wrappers']:
                other['done_wrappers'].append(wrapper['id'])

    # ---------- 快照 / 恢复 / 回溯 ----------
    def _payload(self):
        planner = self._planner
        # 叶子缓存键含元组，序列化为列表形式以保证 JSON 可表示
        cache_items = [[list(key[0]), key[1], [list(pair) for pair in key[2]],
                        key[3], copy.deepcopy(value)]
                       for key, value in planner._cache.items()]
        return {'nodes': copy.deepcopy(planner.nodes),
                'cache': cache_items,
                'frames': copy.deepcopy(self._frames),
                'steps': self._steps,
                'preferences': list(self._preferences),
                'counters': {'probe_spent_s': planner.probe_spent_s,
                             'formal_spent_s': planner.formal_spent_s,
                             'leaf_calls': planner.leaf_calls,
                             'leaf_timeouts': planner.leaf_timeouts,
                             'max_overrun_s': planner.max_overrun_s},
                'remaining_s': planner._remaining(),
                'root_id': self._root_id,
                'minimal_id': self._minimal_id,
                'main_ctx': copy.deepcopy(self._main_ctx)}

    def _apply_payload(self, payload):
        planner = self._planner
        planner.nodes = copy.deepcopy(payload['nodes'])
        planner._cache = {}
        for ctx_keys, goal_key, domain_items, budget_key, value in payload['cache']:
            planner._cache[(tuple(ctx_keys), goal_key,
                            tuple(tuple(pair) for pair in domain_items),
                            budget_key)] = copy.deepcopy(value)
        # 累计资源消耗不可回退（补充第 8 项）：计数器与硬截止时间
        # 在 restore/backtrack 后只增不减；可回滚的只是数学状态
        # （节点、帧、缓存、路径步数）。started/total_budget 不变。
        counters = payload['counters']
        planner.probe_spent_s = max(planner.probe_spent_s, counters['probe_spent_s'])
        planner.formal_spent_s = max(planner.formal_spent_s, counters['formal_spent_s'])
        planner.leaf_calls = max(planner.leaf_calls, counters['leaf_calls'])
        planner.leaf_timeouts = max(planner.leaf_timeouts, counters['leaf_timeouts'])
        planner.max_overrun_s = max(planner.max_overrun_s, counters['max_overrun_s'])
        planner.deadline = min(self._hard_deadline,
                                time.monotonic() + float(payload['remaining_s']))
        self._frames = copy.deepcopy(payload['frames'])
        self._steps = payload['steps']
        self._preferences = list(payload['preferences'])
        self._root_id = payload['root_id']
        self._minimal_id = payload['minimal_id']
        self._main_ctx = copy.deepcopy(payload['main_ctx'])

    def snapshot(self):
        payload = self._payload()
        mac = hmac.new(self._secret, _canon(payload).encode('utf-8'),
                       hashlib.sha256).hexdigest()
        return {'version': 1, 'payload': payload, 'mac': mac}

    def restore(self, snap):
        if not isinstance(snap, dict) or snap.get('version') != 1 \
                or 'payload' not in snap or 'mac' not in snap:
            raise ValueError('快照格式不合法')
        expected = hmac.new(self._secret, _canon(snap['payload']).encode('utf-8'),
                            hashlib.sha256).hexdigest()
        if not hmac.compare_digest(expected, str(snap['mac'])):
            raise ValueError('快照完整性校验失败（可能被篡改）')
        # 历史保留：restore 本身也是状态点，backtrack 可再回到恢复前状态
        self._apply_payload(snap['payload'])

    def backtrack(self, steps=1):
        if steps < 1 or steps > len(self._history):
            raise ValueError('超出可回溯步数')
        entry = self._history[-steps]
        self._apply_payload(entry['before'])
        del self._history[-steps:]

    def backtrack_to(self, node_id):
        for index in range(len(self._history) - 1, -1, -1):
            if node_id in self._history[index]['created']:
                self._apply_payload(self._history[index]['before'])
                del self._history[index:]
                return
        raise ValueError(f'节点 {node_id} 不在当前会话的动作历史中')

    # ---------- 树导出与独立核验 ----------
    def export_tree(self):
        planner = self._planner
        tree = {'kind': 'root', 'givens': copy.deepcopy(planner.givens),
                'target': copy.deepcopy(planner.target),
                'domains': dict(planner.base_domains), 'root': self._root_id,
                'nodes': copy.deepcopy(planner.nodes),
                'search_stats': self.stats(), 'status': 'partial'}
        ok, fully, errors = verify_tree(copy.deepcopy(tree))
        tree['verified_structure'] = ok
        tree['fully_proved'] = bool(ok and fully)
        tree['verify_errors'] = errors
        # 部分树永不标 proved（与 prove_tree.solve() 同一口径）
        tree['status'] = 'proved' if tree['fully_proved'] else 'partial'
        return tree

    def export_tree_to(self, path):
        tree = self.export_tree()
        dump_tree(tree, path)
        return tree

    def verify(self):
        """对当前导出的树做独立核验（不改变任何内部状态）。"""
        return verify_tree(self.export_tree())


def verify_exported_tree(tree):
    """独立核验接口：对任意导出的证明树运行 verify_tree。"""
    return verify_tree(copy.deepcopy(tree))
