# 联合条件矛盾搜索（dirconflict）

## 结论与更正记录

已实现默认关闭的 `conflict` 补救路线：多约束构造失败后，用精确锥组合
自主选出真正使用的合取项子集，并在必要时加入平方事实，构造
`counterexample(env + tree)`，最终由原题 `qcheck.verify(qrep=False)`
独立重放后才返回 `disproved`。未修改核验器、旧测试或可信规则。

对抗审查后已修复五类缺陷，旧开发矩阵 `matrix.json`（v1）与
`matrix-v2.json` 原样保留仅作历史证据；本报告增益数字来自校准后
`matrix-v3.json`（15 例 × 5 模式 = 75 条全部复核，与 v2 状态逐条
一致）。盲测前公平性校准见下文“公平性校准（v3）”节：

1. 平方基与域事实不按臂分别计算：两臂共用同一有序无条件工具子池
   序列（逐叶局部池在前、全局池在后）与全局域事实（见校准节）。
   v2 的“每尝试按子集来源计算作用域”使 joint=True 额外获得全域
   特征/平方、joint=False 只给某叶的一小部分，已被本校准取代。
2. `env_attempts` 在通过 given 与蕴含前件并进入树组合后才计数，
   与 `combos_seen`（环境池每次考察）分开；假前件 env 不再消耗树预算。
3. 锥诊断按类型留痕：`limit_reasons` 保存全部资源限制真值，
   单次 `pivot_limit` 只置位续试其余合法额度，`deadline` 立即退出，
   最终 reason 不再被 `not_found` 掩蔽；`TooLarge` 在实例构造、
   列生成与节点自检处均上抛，由调用方记 `resource_limit:TooLarge`。
4. 冲突参数拒绝改为显式前置校验（严格 bool、不与 qrep 混用），
   置于 `time_budget` 校验之前，不再靠错误信息子串猜测；
   `time_budget=0` 与 `conflict=1` 同传时也记 `rejected`。
5. 补 `single_no_squares` 对照组与单条件多参数例（见下表），
   五组增益可干净分离。P3 重复代码抽取按指示暂不做。

## 实现

- 新增 `descent/qconflict.py`：
  - 每条原子前提为一列：等式正负双向、序系数非负；另有域事实列、
    非负常数列，平方阶段再加输入支撑平方列（叶子所及特征变量单项式、
    叶子偶单项式之根、支撑内变量和/差、`e±1`、短单项式，上限 20，
    函数内层同样限定为叶子变量；子池构成见校准节）。
  - 用既有 `lemma_cone.solve_cone` 求零多项式组合；严格来源
    （严序原子、正域事实、正常数）各加独立标记行，总严格权重由
    标记目标规范为 1。标记不写入证据，最终为 `0>0` 型矛盾。
  - 先试线性列，失败后才试平方列；只为非零使用的合取项编译 cut，
    逐个复验 cut 证明、末端 atom、包装后的假证明与整棵树。
  - 适用范围：至少一层 ∃（至多 6）、至多 3 个原域参数、合取体为
    `=/>=/>` 原子（至多 8 条）；总枢轴 ≤512、单次 ≤128、组合枚举
    ≤1024、进入树尝试的 env ≤48，生成元/单项式/系数位数均设上限。
    谓词、析取、否定、整除、`!=` 体等保守记 `inapplicable:*`。
- `descent/qsearch.py` 增加
  `prove(..., conflict=False, conflict_joint=True, conflict_squares=True)`，
  仅在主证明、legacy env 与旧树反例均未成功、仍有总时间且非显式
  小预算时追加至多 2 秒，不抢占旧路径、不重置原计数。精简
  `stats.conflict` 记录实际开销（含 `limit_reasons`），且
  `used_conditions/domain/squares_used/joint_used/stage` 只在最终
  原题核验通过后写入；未验证候选不计入。

## 公平性校准（v3，盲测前冻结项）

审查缺陷：旧臂比较多条件反证时 joint=True 拿到额外全域特征/平方，
joint=False 只给某叶一小部分，无法隔离“同时使用多条条件列”本身的
贡献。校准后机制（`_tool_pools`，两臂同调同一函数）：

- 同一已地面化实例、同一参数候选顺序与合法 env（`combos_seen`/
  `env_attempts` 口径不变）、同一特征来源。域事实按全部特征变量
  全局生成（与合取项真值无关，原核验器只要求变量在 params 内），
  两臂共用；非负常数列亦共用。
- 同一有序无条件平方子池序列：逐叶局部池（仅该叶作用域内生成、
  按叶序在前，防止无关合取项的变量对/支撑单项式挤掉本叶简单平方
  基）+ 全局池（全部叶、全部特征变量）在后，去重保序；两臂子池
  顺序与每池内容逐项一致，并经 `tool_pool_sequences`（每抵达 env
  的一序摘要）与成功时 `meta.tool_pools` 留痕可查。
- 两臂仅叶列不同：joint 取全部合取项列，single 每次只取一条叶列。
  单条件结果不得把其它合取项作前提、等式、乘子假设或 cut 切入
  （测试以 cut 数=1、证据 ref 去重=1 核对；联合线性例 cut=2）。
  平方与域事实是独立可核验事实、由原式支撑的同一组，故可共用，
  不构成跨叶条件输入。
- 去重：线性阶段与池无关，每子集只解一次；空平方池跳过；同 gens
  的尝试以 gens 签名跳过并计 `duplicate_attempts_skipped`。
  失败探针（4 叶可满足例，两臂均穷尽）：池序同为
  local:0/local:2/global，抵达 env 同为 `[{}]`，cone 调用联合
  1+3=4、单条件 4×(1+3)=16，恰为结构公式，无按池重复线性求解；
  `generator_counts`（每调用生成元数，≤64）长度与 cone 调用一致。
- 记账新增：`envs_reached`（真实抵达 env 的精简键 `{名: 值串}`，
  与 `env_attempts` 一一对应）、`generator_counts`、
  `duplicate_attempts_skipped`、`tool_pool_sequences`，成功时另有
  `pool/pool_index/domain_eigens/generator_count/env_key`。
  共用同一总量上限（总枢轴 512、单次 128、每 env 末端尝试与
  env 池上限不变）；不声称两臂计算量相同。
- 语义变更说明：旧单测 `test_tool_scope_unit_only_leaf_vars` 锁死
  “域事实只见本叶变量”，正是上述偏小缺陷本身，已改名为
  `test_tool_scope_unit_local_bases_and_global_domain`：局部平方底
  生成仍按叶作用域过滤（该函数语义不变），但生产路径域事实全局
  共用、池序两臂一致；隔离改由更严的无跨叶 cut/证据测试核对，
  其余旧检查（严格/弱序、分数、域、参数计费、相容不误否、旧臂
  优先、篡改拒绝、显式小预算、pivot/deadline 真值）未弱化。
- 共同抵达局限（v3 `fairness` 字段：on 与 ablation_single_squares
  对照）：15 例中所有有共同 env 的例在共同 env 上池序列全等；
  但计算消耗不同——单条件臂每 env 的子集数更多。参数放宽例
  单条件臂抵达 35 个 env 后耗尽总枢轴（512，`pivot_limit`+
  `pivot_budget`），联合臂在第 1 个 env 即成功退出，故该例仅首
  env 为共同抵达、其余 env 不可比，此为预算未共同抵达而非池
  差异。显式全称例单条件臂穷尽 48 次树尝试、联合臂首 env 成功，
  同理。`compatible_no_disproof`（旧路线已 proved）、
  `non_atom_body`（inapplicable）、`old_priority_modulus`（旧反例
  优先）三例两臂均未进入冲突搜索，共同 env 为 0，池相等空真，
  不作增益证据。

## 增益分离（自拟 15 例 × 5 模式，v3 矩阵，与 v2 状态一致）

| 模式 | disproved | proved | unknown |
|---|---:|---:|---:|
| off（旧路线） | 1 | 1 | 13 |
| single_no_squares | 2 | 1 | 12 |
| ablation 单条件+平方 | 5 | 1 | 9 |
| local 多条件无平方 | 10 | 1 | 4 |
| on 全开 | 13 | 1 | 1 |

- 单条件无平方基础增益（single_no_squares − off = +1）：正域
  单存在量例靠单叶+域事实成立，隔离“放宽到单层 ∃/参数 + 域事实”。
- 平方增益（ablation − single_no_squares = +3）：单原子需平方例、
  无关合取项例、多参数单条件例仅加平方后成立。
- 多条件合成增益（local − single_no_squares = +8）：两条弱序
  （分数、严格/弱混合）、子集选择、显式全称、参数放宽与两组蕴含
  前件例仅联合后成立；子集例实际只用第 0、2 条。
- 全开（on − local = +3）补齐全部平方例；唯一仍未知为谓词合取体
  （记 `inapplicable:body_shape`）。相容例五模式均 `proved`，无误否。

## 验证证据

- `python3 -B -m unittest tests.test_qconflict -v`
  → 28 tests OK（原 17 项 + 审查回归 8 项 + 校准 3 项：两臂池序列/
  抵达 env 相同且线性每子集一次、成功时两臂工具池与全局域作用域
  一致且单条件无跨叶 cut/证据、域事实全局共用；另含伪 env 与
  引用/系数/平方/offset/cut/given 篡改拒绝、显式小预算、旧反例
  优先、新进程 prove+verify）。
- `python3 -B -m unittest tests.test_qrefute tests.test_default_search`
  → 25 tests OK（旧树反例、CLI 与默认搜索兼容）。
- 开发矩阵 v3：`results/directions/conflict-dev/matrix-v3.json`
  （75 条记录，每条含状态、实际开销、`limit_reasons`、
  `envs_reached/generator_counts/tool_pool_sequences` 与
  `verified_qrep_false` 复核，另有逐例 `fairness` 对照字段；
  状态与 v2 逐条一致：off 1/1/13、single_no_squares 2/1/12、
  ablation 5/1/9、local 10/1/4、on 13/1/1）；
  v1 `matrix.json`、v2 `matrix-v2.json` 原样保留备查、不覆盖。

## 哈希与重放

- 基线 HEAD：`bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`
- `descent/qsearch.py` sha256 `d45dfba9991683d7d9d0d29e96a7a4d2bc70f7f074819f9a10de4b687f27eb9c`
- `descent/qconflict.py` sha256 `8c6f3d01661a64665512c42e59f65841fb4c7acc50de6a40caea4d8d04a97577`
- `tests/test_qconflict.py` sha256 `e676c759e02828ef8dcce0eee560a96a2a5bf465d0a220cd46b2b64a364de948`
- `results/directions/conflict-dev/matrix.json`（v1 保留）sha256 `fada395c0aa8162841d0931d08609bce61ea9af3d0ca6010147ece2da61e26eb`
- `results/directions/conflict-dev/matrix-v2.json`（保留）sha256 `66c1605f15c4a4ad531319c5726b378f8db8c8fbd220c0aa1064b785f8dd8d0a`
- `results/directions/conflict-dev/matrix-v3.json` sha256 `efdbfac4fb77243643ef4489516ca85c1a8b2fc704deeeb80ff049a2f648e2e9`
- 重放：`python3 -B -m unittest tests.test_qconflict tests.test_qrefute tests.test_default_search`

## 风险与局限

- 默认关闭：旧行为除新增 `stats.conflict` 字段外不变；开启且失败时
  至多追加 2 秒/512 枢轴（总截止内），属显式 opt-in 成本。
  两臂共用同一池序列后单条件臂的子集乘积（池数×子集数）使锥调用
  多于联合臂，仍受共用总量上限约束；预算未共同抵达的局限见校准节。
- 仅常数系数锥组合，无非常数乘子等式组合、无一般 SOS 比例发现；
  平方底仅限上述输入支撑基础形，所需乘积型见证会漏检（记未知）。
- 参数池为各域小值有限枚举，矛盾点在池外时会漏检；不把未找到
  当作否定或肯定。单次 pivot_limit 置位后若其余尝试均不可行，
  最终 reason 保留该限制真值，全部限制见 `limit_reasons`。
