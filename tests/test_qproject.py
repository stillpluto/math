"""qproject 内层必要条件调度测试（自拟小例，不依赖外部路径）。

覆盖：嵌套链候选挤占在同一 witness 预算下由不解变证明、witness/
node/quantifier/exists 显式小预算边界（含窄节点损失如实记录；
无 env 的无收益调度跳过与直达成本估计门控 skipped_no_env/
skipped_budget 及其阈值对照、预算容纳时通过候选仍真实付费）、
discovery=False 行为不变、内层局部见证与分类增益保留、改名/缩放、
真假前提、无参数、多存在量、无关约束、形状跳过、无可行点时保留
旧搜索（含前提不可满足与前提可行但无确认 env 两种）、窄量词预算
下 _tick 实际节点差记账，以及 qproject 地面（代回、联立消元、
界、域）单元逻辑。所有证明均以 qcheck.verify(..., qrep=False)
对原题复验。
"""
import time
import unittest
from fractions import Fraction

from descent import qcheck, qproject, qsearch
from descent.qformula import Exists, atom as make_atom, parse_formula, subst
from descent.statement import mono


def prove(goal, given='', domain='integer', **kw):
    return qsearch.prove(goal, given, domain, 5.0, qrep=False, **kw)


def disc(r):
    return r['stats']['discovery']


def proj(r):
    return disc(r)['project']


def assert_verified(case, goal, given, domain, r):
    case.assertEqual(r['status'], 'proved', r['stats'].get('reason'))
    case.assertIs(qcheck.verify(goal, r['certificate'], given=given,
                                 domain=domain, qrep=False), True)


CHAIN = 'exists x. exists y. x*y=a*b and x-y=a-b and x*x=a*a'
STRUCT = 'exists x. (exists y. x*y=a*b and x-y=a-b) and x*x=a*a'


class CrowdingTests(unittest.TestCase):
    def test_chain_crowding_fixed_same_budget(self):
        off = prove(CHAIN, discovery=False)
        self.assertEqual(off['status'], 'unknown')
        self.assertEqual(off['stats']['reason'], 'witness_budget')
        self.assertEqual(off['stats']['candidates'], 96)
        self.assertEqual(proj(off)['started'], 0)
        on = prove(CHAIN, discovery=True)
        assert_verified(self, CHAIN, '', 'integer', on)
        self.assertEqual(on['stats']['candidates'], 8)
        p = proj(on)
        self.assertEqual((p['started'], p['rejected'], p['passed']), (7, 6, 1))
        self.assertEqual(p['nodes'], 7)
        self.assertEqual(sum(p['reasons'].values()), 6)

    def test_witness_budget_boundary(self):
        self.assertEqual(
            prove(CHAIN, discovery=True, witness_budget=7)['status'],
            'unknown')
        on = prove(CHAIN, discovery=True, witness_budget=8)
        assert_verified(self, CHAIN, '', 'integer', on)
        self.assertEqual(on['stats']['candidates'], 8)

    def test_structured_candidate_single_tick(self):
        off = prove(STRUCT, discovery=False)
        on = prove(STRUCT, discovery=True)
        assert_verified(self, STRUCT, '', 'integer', off)
        assert_verified(self, STRUCT, '', 'integer', on)
        self.assertEqual(on['stats']['candidates'],
                         off['stats']['candidates'])
        # 仅正确外层候选通过必要条件检查并真实消耗 1 个原 node。
        self.assertEqual(on['stats']['nodes'] - off['stats']['nodes'],
                         proj(on)['nodes'])
        self.assertEqual(proj(on)['nodes'], 1)
        self.assertEqual(proj(on)['passed'], 1)

    def test_ground_no_params(self):
        goal = 'exists x. exists y. x*y=6 and x-y=-1 and x*x=4'
        off = prove(goal, discovery=False)
        assert_verified(self, goal, '', 'integer', off)
        self.assertEqual(off['stats']['candidates'], 29)
        on = prove(goal, discovery=True)
        assert_verified(self, goal, '', 'integer', on)
        self.assertEqual(on['stats']['candidates'], 5)
        self.assertEqual(proj(on)['rejected'], 3)
        self.assertEqual(
            prove(goal, discovery=True, witness_budget=4)['status'],
            'unknown')

    def test_chain_three_pruned_and_disproved(self):
        goal = 'exists x. exists y. exists z. x*y=a and z=x and z=y'
        on = prove(goal, discovery=True)
        self.assertEqual(on['status'], 'disproved')
        self.assertIs(qcheck.verify(goal, on['certificate'],
                                     domain='integer', qrep=False), True)
        self.assertEqual(proj(on)['rejected'], proj(on)['started'])
        self.assertGreaterEqual(proj(on)['rejected'], 1)
        off = prove(goal, discovery=False)
        self.assertEqual(off['status'], 'disproved')
        self.assertLess(on['stats']['candidates'],
                        off['stats']['candidates'])

    def test_rename_scale_and_irrelevant(self):
        goal = 'exists u. exists v. 2*u*v=2*c*d and u-v=c-d and u*u=c*c'
        on = prove(goal, discovery=True)
        assert_verified(self, goal, '', 'integer', on)
        self.assertEqual(proj(on)['rejected'], 6)
        goal2 = CHAIN.replace('x*x=a*a', 'x*x=a*a and y>=y')
        on2 = prove(goal2, discovery=True)
        assert_verified(self, goal2, '', 'integer', on2)
        self.assertEqual(proj(on2)['rejected'], 6)
        on3 = prove(CHAIN, 'a>=a', discovery=True)
        assert_verified(self, CHAIN, 'a>=a', 'integer', on3)

    def test_four_params_corner_envs(self):
        goal = ('exists x. exists y. x*y=a*b and x-y=a-b '
                'and x*x=a*a and c*c>=0 and d*d>=0')
        off = prove(goal, discovery=False)
        self.assertEqual(off['status'], 'unknown')
        on = prove(goal, discovery=True)
        assert_verified(self, goal, '', 'integer', on)
        self.assertEqual(proj(on)['rejected'], 6)

    def test_simultaneous_three_layer_ground_gain(self):
        # 内层等式无单变量等式：须联立消元（RREF 不一致）才排除错误
        # 外层候选；E3/E4 同左端而右端随 x 变化给出必要条件。
        goal = ('exists x. exists y. exists z. exists w. '
                'y+z=a and z+w=b and y+z+w=a+b and y+z+w=x '
                'and 2*y+2*z=2*a')
        off = prove(goal, discovery=False)
        self.assertEqual(off['status'], 'unknown')
        self.assertEqual(off['stats']['candidates'], 96)
        on = prove(goal, discovery=True)
        assert_verified(self, goal, '', 'integer', on)
        self.assertEqual(on['stats']['candidates'], 28)
        self.assertEqual(proj(on)['reasons'],
                         {'ground_eq_inconsistent': 24})

    def test_pure_bounds_ground_gain(self):
        goal = 'exists x. exists y. y<=a and y>=x+b'
        off = prove(goal, discovery=False)
        self.assertEqual(off['status'], 'unknown')
        self.assertEqual(off['stats']['candidates'], 96)
        on = prove(goal, discovery=True)
        assert_verified(self, goal, '', 'integer', on)
        self.assertEqual(on['stats']['candidates'], 27)
        self.assertEqual(proj(on)['reasons'], {'ground_bounds': 19})
        self.assertEqual(proj(on)['passed'], 1)

    def test_natural_positive_domains(self):
        for domain in ('natural', 'positive'):
            with self.subTest(domain=domain):
                on = prove(CHAIN, '', domain, discovery=True)
                assert_verified(self, CHAIN, '', domain, on)
                self.assertGreaterEqual(proj(on)['rejected'], 1)


class PreservationTests(unittest.TestCase):
    def test_inner_local_witness_preserved(self):
        goal = 'exists x. (exists y. y>a and y<b) and x=a'
        on = prove(goal, 'a<b', 'real', discovery=True)
        assert_verified(self, goal, 'a<b', 'real', on)
        self.assertGreaterEqual(disc(on)['local_used_in_final'], 1)
        self.assertEqual(proj(on)['passed'], 1)
        self.assertEqual(proj(on)['rejected'], 0)
        self.assertEqual(prove(goal, 'a<b', 'real',
                               discovery=False)['status'], 'unknown')

    def test_inner_branch_preserved(self):
        goal = 'exists x. (exists y. y>=0 and y*y=x*x) and x=t'
        on = prove(goal, '', 'real', discovery=True)
        assert_verified(self, goal, '', 'real', on)
        self.assertGreaterEqual(disc(on)['branch_callbacks'], 2)
        self.assertEqual(proj(on)['passed'], 1)
        self.assertEqual(proj(on)['rejected'], 0)
        self.assertEqual(prove(goal, '', 'real',
                               discovery=False)['status'], 'unknown')

    def test_counterexample_preserved(self):
        goal = 'exists y. y*y=-1'
        on = prove(goal, '', 'real', discovery=True)
        self.assertEqual(on['status'], 'disproved')
        self.assertIs(qcheck.verify(goal, on['certificate'], domain='real',
                                     qrep=False), True)
        self.assertEqual(proj(on)['started'], 0)

    def test_hard_no_solution_not_proved(self):
        goal = 'exists x. exists y. x*x+y*y=3'
        on = prove(goal, '', 'integer', discovery=True)
        self.assertNotEqual(on['status'], 'proved')
        if on['certificate'] is not None:
            self.assertIs(qcheck.verify(goal, on['certificate'],
                                         domain='integer', qrep=False), True)
        # 非线性内层正文无可用必要条件: 全部通过、保留原搜索。
        self.assertEqual(proj(on)['rejected'], 0)
        self.assertGreaterEqual(proj(on)['passed'], 1)

    def test_contradictory_bounds_premise_prunes_only(self):
        goal = 'exists x. (exists y. y>a and y<b) and x=a'
        on = prove(goal, 'b<=a', 'real', discovery=True)
        off = prove(goal, 'b<=a', 'real', discovery=False)
        self.assertNotEqual(on['status'], 'proved')
        self.assertNotEqual(off['status'], 'proved')
        self.assertGreaterEqual(proj(on)['rejected'], 1)
        self.assertLess(on['stats']['candidates'],
                        off['stats']['candidates'])

    def test_unsatisfiable_premise_not_pruned(self):
        # 独立审查回归：前提无可行点（a>=0,b>=0,a+b<0）时不得做任何
        # 无确认点的剪枝；旧版 2 候选可证，新版必须同样可证。
        goal = 'exists x. exists y. x=0 and y=x and a+b>=0'
        given = 'a>=0\nb>=0\na+b<0'
        off = prove(goal, given, 'real', discovery=False)
        assert_verified(self, goal, given, 'real', off)
        self.assertEqual(off['stats']['candidates'], 2)
        on = prove(goal, given, 'real', discovery=True)
        assert_verified(self, goal, given, 'real', on)
        self.assertEqual(on['stats']['candidates'], 2)
        p = proj(on)
        # 无确认 env 时地面检查恒 pass: 不启动检查、不付 node
        # (skipped_no_env), 保留原搜索; 判定与关闭时一致。
        self.assertEqual((p['started'], p['rejected'], p['passed']),
                         (0, 0, 0))
        self.assertEqual(p['skipped_no_env'], 1)
        self.assertEqual(p['nodes'], 0)
        self.assertEqual(on['stats']['nodes'] - off['stats']['nodes'],
                         p['nodes'])

    def test_no_feasible_point_but_feasible_premise_retained(self):
        # 前提 a>=5 可行，但确认 env 池内无满足点：无精确可行点，
        # 不得排除任何候选，保留原搜索（结果与关闭时同样未解）。
        on = prove(CHAIN, 'a>=5', discovery=True)
        self.assertEqual(on['status'], 'unknown')
        self.assertEqual(proj(on)['rejected'], 0)
        # 无确认 env: 不启动检查、不付 node (skipped_no_env), 结果不变。
        self.assertEqual(proj(on)['started'], 0)
        self.assertGreaterEqual(proj(on)['skipped_no_env'], 1)
        self.assertEqual(proj(on)['nodes'], 0)

    def test_no_params_unsatisfiable_closed_premise_retained(self):
        goal = 'exists x. exists y. x*y=6 and x-y=-1 and x*x=4'
        off = prove(goal, '0>=1', discovery=False)
        assert_verified(self, goal, '0>=1', 'integer', off)
        on = prove(goal, '0>=1', discovery=True)
        assert_verified(self, goal, '0>=1', 'integer', on)
        self.assertEqual(proj(on)['rejected'], 0)
        self.assertEqual(on['stats']['candidates'],
                         off['stats']['candidates'])

    def test_clash_premise_still_proved(self):
        on = prove(CHAIN, 'a>=0\na<0', discovery=True)
        assert_verified(self, CHAIN, 'a>=0\na<0', 'integer', on)
        self.assertEqual(on['stats']['candidates'], 0)
        self.assertEqual(proj(on)['started'], 0)

    def test_neq_leaf_ignored_subset_still_prunes(self):
        goal = CHAIN + ' and y!=0'
        on = prove(goal, discovery=True)
        off = prove(goal, discovery=False)
        self.assertNotEqual(on['status'], 'proved')
        self.assertGreaterEqual(proj(on)['rejected'], 1)
        self.assertLess(on['stats']['candidates'],
                        off['stats']['candidates'])

    def test_or_body_skipped_shape(self):
        goal = 'exists x. exists y. (x*y=a*b or x=a)'
        on = prove(goal, discovery=True)
        off = prove(goal, discovery=False)
        assert_verified(self, goal, '', 'integer', on)
        assert_verified(self, goal, '', 'integer', off)
        self.assertEqual(on['stats']['candidates'],
                         off['stats']['candidates'])
        self.assertEqual(proj(on)['skipped_shape'], 1)
        self.assertEqual(proj(on)['started'], 0)
        self.assertEqual(proj(on)['nodes'], 0)


class BudgetEdgeTests(unittest.TestCase):
    def test_explicit_small_exists_budget(self):
        on = prove(CHAIN, discovery=True, exists_budget=1)
        off = prove(CHAIN, discovery=False, exists_budget=1)
        self.assertEqual(on['status'], 'unknown')
        self.assertEqual(off['status'], 'unknown')
        self.assertEqual(proj(on)['started'], 1)
        self.assertEqual(proj(on)['rejected'], 1)

    def test_narrow_node_budget_loss_is_recorded(self):
        # 剩余不足以容纳检查+直达估计(1+6)时跳过后继检查, 前 3 次
        # 拒绝仍真实付费; =12 仍纯窄耗尽 unknown, 成功阈值由 16
        # 改善为 15 (正确候选检查被跳过), =16 时全部检查照常付费。
        narrow = prove(CHAIN, discovery=True, node_budget=12)
        self.assertEqual(narrow['status'], 'unknown')
        self.assertEqual(narrow['stats']['reason'], 'node_budget')
        p = proj(narrow)
        self.assertEqual((p['started'], p['rejected'], p['passed'],
                          p['skipped_budget'], p['nodes']),
                         (3, 3, 0, 1, 3))
        edge = prove(CHAIN, discovery=True, node_budget=15)
        assert_verified(self, CHAIN, '', 'integer', edge)
        self.assertEqual(proj(edge)['passed'], 0)
        self.assertEqual(proj(edge)['skipped_budget'], 1)
        wide = prove(CHAIN, discovery=True, node_budget=16)
        assert_verified(self, CHAIN, '', 'integer', wide)
        self.assertEqual(proj(wide)['nodes'], 7)

    def test_narrow_quantifier_budget_loss_is_recorded(self):
        # 量词帧口径同上: qb=10 仍 unknown (前 2 次拒绝真实付费,
        # 其后跳过), qb=14 起可证, qb=16 全部检查照常付费不变。
        narrow = prove(CHAIN, discovery=True, quantifier_budget=10)
        self.assertEqual(narrow['status'], 'unknown')
        p = proj(narrow)
        self.assertEqual((p['started'], p['rejected'], p['passed'],
                          p['skipped_budget'], p['nodes']),
                         (2, 2, 0, 1, 2))
        edge = prove(CHAIN, discovery=True, quantifier_budget=14)
        assert_verified(self, CHAIN, '', 'integer', edge)
        wide = prove(CHAIN, discovery=True, quantifier_budget=16)
        assert_verified(self, CHAIN, '', 'integer', wide)
        self.assertEqual(proj(wide)['nodes'], 7)

    def test_quantifier_last_tick_skips_scheduling_tick(self):
        # 量词帧仅剩最后一 tick 时调度检查跳过 (skipped_budget):
        # 调度 tick 不再消耗可证路径的最后一槽、也不再以子树超限
        # 剪掉整个 Exists 节点; 结果仍 unknown (预算本身不变)。
        r = prove(CHAIN, discovery=True, quantifier_budget=2,
                  witness_budget=12)
        self.assertEqual(r['status'], 'unknown')
        self.assertEqual(proj(r)['started'], 0)
        self.assertGreaterEqual(proj(r)['skipped_budget'], 1)
        self.assertEqual(proj(r)['nodes'], 0)
        self.assertEqual(proj(r)['rejected'], 0)

    def test_tick_interruption_node_accounting(self):
        # 真实检查的 _tick 已扣全局节点后被总截止中断时，
        # project.nodes 按实际节点差记账（started=1 时 nodes=1，
        # 不得记 0）。白盒构造: params 为空走 {} env 路径。
        prover = qsearch._Prover('integer', time.monotonic() - 1)
        inst = parse_formula('exists y. y>=0')
        with self.assertRaises(qsearch._Timeout):
            prover._project_reject((), (), inst)
        self.assertEqual(prover._proj['started'], 1)
        self.assertEqual(prover._proj['nodes'], 1)
        self.assertEqual(prover._proj['rejected'], 0)

    def test_prescreen_timeout_time_accounted_once(self):
        # 预筛中断不得漏计已花时间: 四参数首次算角点 envs 时
        # _proj_envs 在截止检查处超时, project.time 须含从预筛
        # 开始到中断的全部耗时; 无 env 跳过返回同理只记一次
        # (不重复计时)。可控时钟: 每调用前进 0.25, 断言
        # time == (调用次数-1)*步长 (含 _t0 本身那次)。
        class _Clock:
            def __init__(self, start):
                self.t = start
                self.calls = 0

            def __call__(self):
                self.calls += 1
                v = self.t
                self.t += 0.25
                return v

        from unittest import mock
        inst = parse_formula('exists y. y>=a')
        prover = qsearch._Prover('integer', 10 ** 9)
        prover.deadline = 100.0
        clock = _Clock(100.0)
        with mock.patch.object(qsearch.time, 'monotonic', clock):
            with self.assertRaises(qsearch._Timeout):
                prover._project_reject((), ('a', 'b', 'c', 'd'), inst)
        self.assertEqual(prover._proj['started'], 0)
        self.assertEqual(prover._proj['nodes'], 0)
        self.assertEqual(prover._proj['time'], (clock.calls - 1) * 0.25)
        self.assertGreater(prover._proj['time'], 0)

        prover2 = qsearch._Prover('integer', 10 ** 9)
        prover2.deadline = 1200.0
        clock2 = _Clock(200.0)
        gamma2 = (parse_formula('a>=5'),)
        with mock.patch.object(qsearch.time, 'monotonic', clock2):
            kept = prover2._project_reject(gamma2, ('a', 'b'), inst)
        self.assertFalse(kept)
        self.assertEqual(prover2._proj['skipped_no_env'], 1)
        self.assertEqual(prover2._proj['time'], (clock2.calls - 1) * 0.25)
        self.assertGreater(prover2._proj['time'], 0)

    def test_discovery_off_never_starts(self):
        r = prove(CHAIN, discovery=False)
        p = proj(r)
        self.assertEqual((p['started'], p['rejected'], p['passed'],
                          p['skipped_shape'], p['nodes'],
                          p['skipped_no_env'], p['skipped_budget']),
                         (0, 0, 0, 0, 0, 0, 0))
        self.assertEqual(disc(r)['status'], 'disabled')

    def test_no_env_skip_matches_omit_at_threshold(self):
        # 无确认 env 的恒 pass 检查不再付 node: node_budget=7 时开启
        # 恢复与 omit 同额可达 (旧实现需 8); =6 时仍 unknown,
        # 不凭空创造预算。
        goal, given = ('exists x. exists y. x=0 and y=x and a+b>=0',
                       'a>=0\nb>=0\na+b<0')
        on = prove(goal, given, 'real', discovery=True, node_budget=7)
        assert_verified(self, goal, given, 'real', on)
        self.assertEqual(proj(on)['skipped_no_env'], 1)
        self.assertEqual(proj(on)['nodes'], 0)
        omit = prove(goal, given, 'real', discovery=True,
                     discovery_omit='project', node_budget=7)
        assert_verified(self, goal, given, 'real', omit)
        narrow = prove(goal, given, 'real', discovery=True, node_budget=6)
        self.assertEqual(narrow['status'], 'unknown')
        self.assertEqual(narrow['stats']['reason'], 'node_budget')

    def test_last_global_tick_skips_scheduling(self):
        # 全局仅剩最后一 tick 时跳过调度检查: 不再由调度 tick 触发
        # node_budget 全局中止, 交回原搜索; 预算不足仍 unknown。
        r = prove(CHAIN, discovery=True, node_budget=4)
        self.assertEqual(r['status'], 'unknown')
        self.assertEqual(r['stats']['reason'], 'node_budget')
        self.assertGreaterEqual(proj(r)['skipped_budget'], 1)
        self.assertEqual(proj(r)['nodes'], 0)

    def test_straight_est_skip_and_real_charge(self):
        # 仅正确候选达内层检查时拒绝恒 0: 剩余预算不足以同时容纳
        # 检查与直达估计 (1+6) 时跳过检查 (skipped_budget), =9 恢复
        # 与 omit 同额可达 (旧实现此处纯阈值丢失); =8 两臂仍
        # unknown, 不凭空创造预算。预算容纳时检查照常真实付 1 node
        # (不退款): =10 时 passed=1/nodes=1 且 cert 可重放。
        narrow = prove(STRUCT, discovery=True, node_budget=8)
        self.assertEqual(narrow['status'], 'unknown')
        self.assertEqual(narrow['stats']['reason'], 'node_budget')
        edge = prove(STRUCT, discovery=True, node_budget=9)
        assert_verified(self, STRUCT, '', 'integer', edge)
        p = proj(edge)
        self.assertEqual((p['started'], p['rejected'], p['passed'],
                          p['skipped_budget'], p['nodes']),
                         (0, 0, 0, 1, 0))
        omit = prove(STRUCT, discovery=True, discovery_omit='project',
                     node_budget=9)
        assert_verified(self, STRUCT, '', 'integer', omit)
        wide = prove(STRUCT, discovery=True, node_budget=10)
        assert_verified(self, STRUCT, '', 'integer', wide)
        p = proj(wide)
        self.assertEqual((p['started'], p['rejected'], p['passed'],
                          p['nodes']), (1, 0, 1, 1))
        # 同型可行前提例 (内层局部见证): 直达估计同为 6,
        # node_budget=7 跳过后可证, =6 两臂仍 unknown。
        goal, given = 'exists x. (exists y. y>a and y<b) and x=a', 'a<b'
        edge = prove(goal, given, 'real', discovery=True, node_budget=7)
        assert_verified(self, goal, given, 'real', edge)
        narrow = prove(goal, given, 'real', discovery=True, node_budget=6)
        self.assertEqual(narrow['status'], 'unknown')


def _units(text, var=None, w=None, params=()):
    f = parse_formula(text)
    inst = subst(f, var, w) if var else f
    return qproject.collect_units(inst, params)


def _reject(gamma, params, units, domain='integer', envs=(), deadline=None):
    return qproject.necessary_reject_units(
        gamma, params, units, domain,
        time.monotonic() + 5 if deadline is None else deadline, envs)


class ProjectUnitTests(unittest.TestCase):
    def test_ground_no_poly_false_at_env(self):
        units = _units('exists y. x*y=a*b and x-y=a-b and x*x=a*a',
                       'x', {'': Fraction(1)}, ('a', 'b'))
        reject, reason = _reject((), ('a', 'b'), units,
                                 envs=({'a': Fraction(0), 'b': Fraction(0)},))
        self.assertTrue(reject)
        self.assertEqual(reason, 'ground_const_false')

    def test_ground_forced_value_into_nonlinear(self):
        units = _units('exists y. x*y=a and y*y=b', 'x',
                       {'': Fraction(1)}, ('a', 'b'))
        # y=a 被 eq1 强制; env a=2,b=3 时 y*y-b = 4-3 != 0。
        reject, _ = _reject((), ('a', 'b'), units,
                            envs=({'a': Fraction(2), 'b': Fraction(3)},))
        self.assertTrue(reject)

    def test_ground_bounds_and_domain(self):
        units = _units('exists y. y>=a and y<=b', params=('a', 'b'))
        reject, reason = _reject((), ('a', 'b'), units,
                                 envs=({'a': Fraction(2), 'b': Fraction(1)},))
        self.assertTrue(reject)
        self.assertEqual(reason, 'ground_bounds')
        units2 = _units('exists y. y+1=0')
        reject2, reason2 = _reject((), (), units2, domain='natural',
                                   envs=({},))
        self.assertTrue(reject2)
        self.assertEqual(reason2, 'ground_forced_domain')

    def test_no_env_never_prunes(self):
        # 无确认可行 env 时永不排除：不以样本不存在、也不以单个
        # 前提原子/两两不矛盾推断整组可行（符号层已删）。
        cases = (
            ('exists y. y=a and a=0', ('a',),
             (make_atom({'a': Fraction(1)}, '>'),)),
            ('exists y. y=a and y*y=a', ('a',),
             (make_atom({'aa': Fraction(1), 'a': Fraction(-1)}, '>'),)),
            ('exists y. y>=a and y<=b', ('a', 'b'),
             (make_atom({'a': Fraction(1), 'b': Fraction(-1)}, '>'),)),
            ('exists y. y=a and a=0', ('a',),
             (make_atom({'a': Fraction(1)}, '>'),
              make_atom({'a': Fraction(-1)}, '>'))),
        )
        for text, params, gamma in cases:
            with self.subTest(text=text, gamma=len(gamma)):
                units = _units(text, params=params)
                reject, reason = _reject(gamma, params, units, envs=())
                self.assertFalse(reject)
                self.assertEqual(reason, 'pass')

    def test_correct_candidate_passes_all_envs(self):
        units = _units('exists y. x*y=a*b and x-y=a-b and x*x=a*a',
                       'x', mono('a'), ('a', 'b'))
        envs = tuple({'a': Fraction(a), 'b': Fraction(b)}
                     for a in (0, 1, 2) for b in (0, 1, 2))
        reject, reason = _reject((), ('a', 'b'), units, envs=envs)
        self.assertFalse(reject)
        self.assertEqual(reason, 'pass')

    def test_shape_skips(self):
        for text in ('exists y. y=a or y=b', 'exists y. y!=a'):
            with self.subTest(text=text):
                f = parse_formula(text)
                self.assertTrue(qproject.has_exists_conjunct(f))
                self.assertEqual(qproject.collect_units(f, ('a', 'b')), [])
        dup = Exists('y', Exists('y', make_atom({'y': Fraction(1)})))
        self.assertEqual(qproject.collect_units(dup, ()), [])

    def test_expired_deadline_skips(self):
        units = _units('exists y. y=a', params=('a',))
        reject, reason = _reject((), ('a',), units, envs=({},), deadline=0.0)
        self.assertFalse(reject)
        self.assertEqual(reason, 'skip:deadline')


if __name__ == '__main__':
    unittest.main()
