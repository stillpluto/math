# projcost：qproject 窄预算下 discovery=True 对 omit='project' 的得失

## 基线与边界

- 工作树 `/Users/pluto/math-projcost`，分支 `pluto/feat/projcost`，
  基线 `main@b3f6d42`（开工时主树干净，已核对）。改动未提交、未暂存、
  未合并；主树只读未动。未读封存题库（L/P 类），未改 STATE、
  冻结档案与核验规则，未使用预设 qrep（全部 `qrep=False`）。
- 范围仅 `descent/qsearch.py` 的 `_project_reject` 调度与
  `tests/test_qproject.py` 预期/回归；新增实验脚本
  `results/projcost/check.py`。`descent/qproject.py` 地面逻辑、
  证书生成与核验器未动。

## 假设核实（改前，b3f6d42 上同矩阵实测）

原假设部分成立：存在真实丢解，但与「纯预算耗尽」须三分。

| 类别 | 例（同额预算） | 改前结果 | 归因 |
|---|---|---|---|
| 真实丢失（可行前提） | STRUCT `node_budget=9`、`quantifier_budget=8`；LOCAL `node_budget=7` | on=unknown，omit/off=proved | 仅正确候选达内层检查，拒绝=0，该检查的 1 tick 纯成本使总量恰超预算 |
| 真实丢失（无 env） | 前提无确认点例 `node_budget=7`（a≥0,b≥0,a+b<0） | on=unknown（需 8），omit/off=proved（7） | 无确认 env 时检查对一切候选恒 pass，却仍先付 1 tick |
| 纯预算耗尽（非丢失） | CHAIN `node_budget=12`、`quantifier_budget=10`（旧测试已记录） | on 与 omit 均 unknown | on 需 16（含 7 次检查）、omit 需 196（节点口径），同额下无人能证；on 严格更接近 |

另注：改前 `_project_reject` 在算 envs **之前** `_tick()`，该 tick
本身可抛 `_Budget`（全局中止整题）或 `_SubtreeBudget`（剪掉整个
Exists 子树、含后续候选与联合/分类回退），不只是「拒绝当前候选」。
全部丢失例的证书在可证预算下均经 `qcheck.verify(qrep=False)`
重放通过，无误剪：地面必要条件只排除候选本身，问题纯在调度付费。

## 考虑过的替代方案（模拟实测后否决）

- **固定预留 reserve**（剩余 ≤R 跳过检查）：R≤2 对矩阵零翻转
  （检查发生在预算充裕处，如 STRUCT 在 nodes=3 时检查、剩余 6）；
  R=6 虽修复 STRUCT/LOCAL/NOPARAM 阈值并改善 CHAIN 15，却使
  BOUNDS `node_budget=27` 由 proved 翻为 unknown（后期检查被跳过
  后内层枚举反噬）。固定常数不可迁移，否决。
- **首个达检候选跳过**（每 Exists 节点首候选走基线）：修复
  STRUCT/LOCAL，但 CHAIN `node=16/20`、`qb=16`、NOPARAM、BOUNDS
  与 SIMUL 默认预算全部退步（SIMUL 默认由 proved 变 unknown）。
  否决。

## 实现：两类无收益检查跳过（保持真实收费）

`descent/qsearch.py:_project_reject` 改为先预筛、后付费：

1. **无 env 跳过 `skipped_no_env`**：先（不 tick）按原口径算确认
   envs（覆盖 gamma 自由变量、域内）。无 env 时
   `necessary_reject_units` 对一切候选恒 pass，原实现却先付
   1 tick；现直接保留原搜索，不启动、不计 `started`。
2. **直达成本门控 `skipped_budget`**：新增 `_straight_est(inst)`，
   按实例语法树估计直达证明成本（启发式，非严格界）：`search`
   每层必 `_tick` 一次，And 累计两侧、Or 取小、Imp 只右支、
   Not 计 2、Exists/ForAll 穿透正文、叶子计 1。门控阈值
   `need = 1 + est(inst)`（检查 1 tick + 直达估计）；全局剩余或
   任一活动量词帧剩余 `< need` 时跳过检查、保留原搜索。该式
   涵盖「仅剩最后一 tick」情形（need≥2）：调度 tick 不再吃掉
   可证路径的最后一槽，也不再因自身触发 `_SubtreeBudget`
   剪掉整个 Exists 节点。

计费不变的部分：其余情形仍真实 `_tick` 后做地面检查，无退款、
不提高任何预算上限；预算容纳时通过候选照常付费（STRUCT
`node=10` 仍 started=1/passed=1/nodes=1）。预筛耗时（envs 计算 +
成本估计，含跳过路径）计入 `stats.discovery.project.time`；
新增统计键 `skipped_no_env`/`skipped_budget`（旧键语义不变，
跳过不计 started/passed）。`discovery=False` 与
`discovery_omit='project'` 路径逐项不变。

审查修正（计时）：预筛在真实检查的 try/finally 之外，首次计算
角点 envs 时若在截止检查处超时，已花预筛时间原全部漏计。
现预筛与检查共用一个外层 finally 统一记 `project.time`
（只加一次，内层 finally 只记 nodes 差），跳过返回与预筛中断
同口径；新增可控时钟白盒回归覆盖角点超时与无 env 跳过两路。

## 改后同额对照（`results/projcost/check.py`，每证独立重放）

关键行（on 臂；omit/off 见脚本全表）：

| 情形 | 改前 on | 改后 on | omit（同额） |
|---|---|---|---|
| STRUCT node=9 / qb=8 | unknown | **proved**（bud 1） | proved |
| LOCAL node=7 | unknown | **proved**（bud 1） | proved |
| NOPARAM node=10 | unknown | **proved**（rej 3 后 bud 1） | unknown（off proved） |
| CHAIN node=15 / qb=14 | unknown | **proved**（rej 6 后 bud 1） | unknown |
| CHAIN node=16 / qb=16 | proved (16) | proved (16，检查全付费 7) | unknown |
| BOUNDS node=26 / 27 | U(26) / P(27) | **P(26)** / P(27) | unknown |
| 无 env 例 node=7 | unknown（需 8） | **proved**（noenv 1） | proved |
| CHAIN node=12 / qb=10 | unknown | unknown（仍纯耗尽） | unknown |

得：6 类阈值由败转证（STRUCT/LOCAL/NOPARAM/CHAIN15/无 env 例，
BOUNDS 阈值 27→26）；CHAIN 既有成功阈值（node=16、qb=16）与全部
检查付费保留，成功下界改善 1（15）；SIMUL/三层例默认预算
节点数不变（42 / 14）。失：无状态翻转退步（矩阵内）；代价见残余项。

公开样本同额对照（`benchmarks/dir_development.json` 22 题，默认
预算、5s/题）：改前 on=16证/5否/1未知、总节点 376（proj 3）；
改后 on=16/5/1、总节点 373（proj 0），与 omit 完全一致，无翻转；
off 不变（13/5/4，234 节点）。唯一变化 dev-15：unknown 不变、
节点 288→285（3 次 pass 检查实为无 env，改后 skipped_no_env=3）。

## 残余退化与风险（如实记录）

- **估计低估废候选枚举**：直达成本假定首候选成功。门控触发后
  被跳过候选转入内层枚举，在次阈值预算下消耗更多 witness：
  CHAIN node=12 候选 28（改前 8）、BOUNDS qb=24 候选 41（改前 27）、
  NOPARAM node=9 候选 11（改前 5），状态均仍 unknown。门控只看
  node/量词帧剩余：若 witness 先于 node 耗尽（节点预算宽松、
  witness 极窄），门控不触发，无此问题；两预算同时窄时以
  node 耗尽为主导，矩阵内无翻转。
- **估计高估捷径证明**：顶层 clash/假设直达、联合合成等可在
  远少于估计的 tick 内完成，门控可能在边缘跳过一次本可负担的
  检查；后果仅失去该候选的一次剪枝机会，不影响正确性。
- **嵌套检查未计入估计**：三层以上嵌套时下游正确候选可能再付
  内层检查 tick，估计低估该部分，恰在阈值处仍可丢失 1–2 tick。
- 预筛时间：CHAIN 默认全程 proj.time ≈0.75 ms（改前 ≈0.8 ms，
  同量级）；dev-15 跳过路径预筛 3 次共 0.34 ms。env 计算经缓存
  与 `_quick_reject` 共享，新增成本仅语法树遍历（O(|inst|)）。
- 统计新增两键：按既有键读取的消费方（方向基准测试）全绿；
  严格整字典比对的外部消费方需知晓新键（本仓内无）。

## 旧测试预期更新说明（无弱化）

语义变更使 5 处旧预期与新调度冲突，均改为断言新行为且保留
状态/重放断言：无 env 例 started/passed 1→0 且新增
skipped_no_env=1（仍 proved、候选数不变）；a≥5 例同理；
CHAIN 窄预算两例的 proj 计数（node=12 nodes 7→3、qb=10
passed 1→0，并断言 15/qb=14 新可证、16/qb=16 全付费）；
qb=2 记账例改测「调度不再以子树超限中断」
（started=0/skipped_budget≥1），并新增白盒用例守住真实检查
被总截止中断时的 nodes 差记账。新增回归：无 env 阈值对称
（7 可证/6 不可证）、STRUCT/LOCAL 直达估计跳过与预算容纳时
真实付费、CHAIN 全局最后一 tick 跳过。

## 验证命令与结果

- `python3 -B results/projcost/check.py` → OK（16 矩阵行三臂
  同额对照 + 13 条阈值断言 + 公开 22 题三臂对照，全部证书
  独立重放通过，normal 预算无 on/omit 翻转）。脚本同时落盘
  `results/projcost/summary.json`（改后矩阵与公开样本原始计数）。
- `python3 -B -m unittest tests.test_qproject tests.test_discovery_conflict tests.test_qdiscovery tests.test_direction_fallback tests.test_order_cover tests.test_qbranch tests.test_qcombine tests.test_discovery_cli`
  → 238 OK（含可控时钟计时回归；`tests.test_qproject` 单套 38 项）。
- `python3 -B -m unittest tests.test_quantified tests.test_qjoint tests.test_qrefute tests.test_qpromotion tests.test_qspecialize tests.test_qspecialize_kernel tests.test_direction_benchmark tests.test_direction_reference`
  → 226 OK。未跑整库。

缺口：估计式在 Or 分支排序、联合合成与深层嵌套下的误差未做
大样本统计；次阈值区 witness 额外消耗未设独立上限。本次不扩展。
