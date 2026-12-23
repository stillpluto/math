# 联合合成参数见证与可重放依据（direction-construct，整改后）

分支 `pluto/feat/dirconstruct`，基线 `bb901e2`，本轮为 #5 审查整改
（assignment #6），未提交。改动仅：`descent/qconstruct.py`（新增）、
`descent/qsearch.py`（constructive 接入）、`tests/test_qconstruct.py`、
`results/directions/construct-dev/`、本报告。未改可信规则与旧测试，
未新增 kernel 规则，未联网/加依赖，未跑全库测试。

历史标注：整改前对照保留在 `results/directions/construct-dev/
summary-before-rework.json`（旧口径：`products_used`、逐项强制
严格、多量 `in_pool` 按首见证猜测、按见证值集合归因）。下文与新
`summary.json` 为整改后口径，两者不可混读。

## 结论（先行）

- 单量池外增益仍在：`∃y. y>=a+2*b & y<=a+2*b` 旧入口 unknown、
  联合臂得 `a+2b`（单量精确判定 `in_pool=False`）；消融臂逐步池
  路径 20 次尝试全部被 quick 前筛否证（池候选在该例确假），unknown。
- 跨条件非恒等增益（新增）：给定 `b>=a`，
  `∃y. 2*y>=a+5*b & y<=3*b & y>=a+2*b` 须用 gamma 序事实正系数
  支撑（`evidence_kind=combination`，`ineq:0:>=`），非双向紧界
  恒等钉死；联合臂成功、off/消融 unknown（消融 23 次逐步尝试均
  被前筛否证）。旧自拟正例多为双向不等式恒等形，此例与附加平方
  列例为非恒等支撑的补充。
- 多量：联合臂在预算内得见证组而 off 耗尽预算 unknown；但多量
  `in_pool=None`（未知，不再按首见证+简单项猜测），只记来源
  `joint_synthesis`，不宣称池外新增。
- 严格：多次严格与极小有理尺度（等式钉 `y=a+1/1000`）一次齐次
  求解成功；旧“强制系数=1、只处理首条坏条件”在多严格例上
  `strict_missing` 漏检（整改前已复现），已删除该路径。

## 方法（整改后）

入口 `qsearch.prove(..., constructive=False, constructive_joint=True,
constructive_products=True)` 不变，三开关严格 `bool`，与 `qrep`
混用拒绝；所有核验路径显式 `qrep=False`；`prove` 参数名未改。

合成（`descent/qconstruct.py`）：连续 `Exists` 链 + `And` 原子，
条件对存在量仿射；见证为参数支撑单项式基底的有理线性组合
（核心基底：常数/参数/真实余项；全二次单项式仅核心未超限且有
空间时填充，4/5 参数例不再必超限）；每条件块键识别、见证列
共享、证据列独立，证据只用真实 gamma 等式/序事实、域事实、
平方、非负偏移，`products` 时附加平方列（以单项式为底的平方，
标签区分交叉 `ab:cross` 与重复 `aa:repeat`），不称一般乘积事实。

严格齐次法：有严格条件时统一引入 `t=1+s>=1`，每块
`A z=b` 改为 `A z'-b s=b`，每严格条件加独立标记行
“严格来源系数和 - r_i = 1, r_i>=0”（含正常数偏移等实际严格源），
一次锥求解后全体除回 `t`；标记行不入证书，解后仍逐条件精确
回代并经 `_Verifier(qrep=False)`。固定见证臂见证值不缩放、
只缩放证据系数，公式相同。删除逐项强制重试，每合成恰 1 次
锥调用。原严格和皆正的可行分解必可取足够大 `t` 满足标记行，
故在此锥表达内无旧强制的尺度漏检（pivot 等硬顶仍可拒绝）。

归因（对象身份）：每条局部成功保留其真实证明节点对象强引用
（上限 32 条，含缓存命中副本）；最终证书核验成功后，按节点
对象 `id` 与成功记录取交集才写 `used_*/final_verified/proved`，
多条相交记录分别保留贡献（见证展平、事实并集、模式/来源列表、
`proved=intersected 数`）。同见证值不同对象、被丢弃分支不计：
复现 `((∃u∃v…a…) & (∃w. w>a & w<a)) ∨ (∃z. z=a)` 得
`local=1, intersected=0, discarded=1, used=[]`；合取双成功例
得 `intersected=2, proved=2` 两见证分别保留。

计量（全题共享、两臂同限）：原 node/witness/exists 预算与总
截止不变；另共享锥预算 `MAX_TOTAL_CONE_CALLS=16`、
`MAX_TOTAL_PIVOTS=1536`、累计构造截止（起始后 ≤2 秒且不越总
截止），每次调用按剩余 pivot 份额传入、昂贵操作前 `_tick()`，
不再按回调重置放大。联合臂仍要求局部/全局各留 1 份回落额度
（`exists_budget=1` 时 `budget_reserve` 让位原候选）。
消融臂在原候选循环逐步代入路径中（最内层即完整路径）以同一
证据联立、沿用原计数，并对 degree/quick/identity/整性/域等
前筛失败逐项计量 `path_tries/prefilter_rejects`；整性与域检查
在合成内始终重做（已删 `prechecked_witnesses` 跳检开关）。

规模硬顶：参数 ≤5、存在量 ≤3、条件 ≤6、基底 ≤12、平方底 ≤18
（优先级截断）、非零列 ≤96、行 ≤192（含标记行）、每锥 pivot
≤192、每合成 1 次锥调用、局部片 ≤1 秒。非法变量/重复/捕获
参数集、非有限 deadline、开关类型错误明确抛错，不折叠为
UNKNOWN；形状/规模/求解拒绝经 `stats` 有限原因回落原搜索。

## 四臂对照（整改后 summary.json，28 行）

`off` 旧入口；`ablation`（joint=False，逐步池路径）；`local`
（products=False，无附加平方列）；`on` 三开。摘录：

| 用例 | off | ablation | local | on |
|---|---|---|---|---|
| 池外单量 a+2b | unknown | unknown（path=20 全前筛否证） | proved/in_pool=False | proved |
| 池外多量 | unknown（预算耗尽） | unknown（path=96） | proved/in_pool=None | proved |
| 附加平方列证据 | unknown | proved（池见证+附加平方列） | unknown（锥不可行） | proved |
| 给定池见证 b | proved | proved（stepwise_pool） | proved | proved |
| 跨条件非恒等 | unknown | unknown（path=23） | proved/combination | proved |
| 多严格齐次 | unknown | unknown（path=12） | proved（1 次锥） | proved |
| 整数分数负例 | unknown | unknown | unknown（fractional_witness） | unknown |

in_pool 口径：单量精确判定；多量联合=None（未知）；
消融恒 `stepwise_pool` 来源。故“新增”强主张仅单量池外与
跨条件例；多量仅主张预算内可达性差异。

## 瓶颈与未支持

- 附加平方列仅单项式底平方，非一般乘积序事实（一般乘积需
  额外 cut + 乘积规则证书链，未做）。
- gamma 等式对不等式目标仅常数系数；多项式倍式等式中间事实
  （eq_combination 切入）未实现，仍为主要表达瓶颈。
- 仅仿射条件；基底/平方底超限截断损完备性；锥 BFS 任选基本解，
  pivot 硬顶可致漏检（齐次化消除的是严格尺度漏检，不是求解器
  完备性）。
- 消融锥尝试只发生在通过原前筛的逐步候选上；前筛否证的路径
  只计量不调锥（前筛可证伪时通用证据亦不存在，计量已补）。

## 验证（仅相关测试，未跑全库）

- `python3 -B -m unittest tests.test_qconstruct`：21 测试通过。
  覆盖池外/多量/跨条件、附加平方列、消融单量与多量逐步路径、
  严格齐次多条与极小尺度、身份归因两回归、整数/域拒绝、
  非仿射、小预算保留、改名/篡改、严格 bool、qrep 混用、
  非法变量/非有限 deadline 抛错、固定见证不跳检、4/5 参数基底。
  所有 proved 均另以 `qcheck.verify(..., qrep=False)` 原题重放。
- `python3 -B -m unittest tests.test_default_search
  tests.test_qjoint tests.test_quantified`：65 测试通过（off 兼容）。
- `python3 -B results/directions/construct-dev/run_arms.py`：
  28 行输出并重写 `summary.json`，proved 行重放断言通过。

## #11 计量整改（仅实验计量，不改变候选/规则/接线/开关）

- 真实用尽原因：`_tick` 前置于每次锥合成与池判定昂贵操作；
  `_SubtreeBudget/_Timeout/_Budget` 分别记 `quantifier_budget/
  timeout/node_budget|witness_budget|exists_budget` 后照常上抛
  （旧池判定处三者曾一律误记量词预算）；合成内异常在
  `qconstruct` 先把已耗锥调用/pivot 与精确类别记入 stats 再
  上抛，调用方计量后继续上抛，不吞没。
- 多量消融前缀：正文仍为嵌套 Exists 的外层逐步代入不再误记
  `unsupported_shape`（旧 summary 多量臂曾如此）；该层只计
  `path_tries/prefilter_rejects`，抵达最内层正文才进入锥尝试，
  两者可区分（多量池外例：path=96、quick_reject=91、reasons 无
  unsupported）。
- 有限强引用截断可追溯：成功记录上限 32 不变（不无界保留）；
  淘汰时计 `success_records_dropped` 并置
  `success_records_truncated=True`，快照另报 `retained`；
  `discarded` 只计保留记录中未交集者，不与淘汰混记。缓存命中
  每命中为独立副本对象并单独记录；超过上限的终局贡献可能
  少计，但截断标志与丢弃数使该少计可追溯（未证实边界不引入
  复杂逻辑）。
- 形状统计口径：`columns/rows/basis/conditions/ops` 为末次合成
  形状，新增 `peak_columns/peak_rows/peak_basis/peak_conditions`
  为全题峰值。
- 直接 API：参数/存在量须单个 ASCII 字母（非 ASCII 如 `é`
  明确抛 ValueError）；固定见证须 dict、排序 ASCII 单项式键、
  int/Fraction/有理数字符串系数（浮点/bool/未排序键抛错）；
  固定见证一次性迭代器只消费一次（旧实现预备物化后二次消费
  误判为锥拒绝，已复现并修正）。未重建核验器，仍用既有
  `_Verifier(qrep=False)` 与原题重放。
- 四臂同预算复核（新增测试）：同一 `time_budget=3` 下
  off/ablation=unknown、local/on=proved，与整改前正常状态一致，
  proved 行独立重放通过。本轮未重写旧 `summary.json` 证据文件。

剩余局限（不变）：附加平方列非一般乘积事实；gamma 等式对
不等式仅常数系数；仿射/规模硬顶与锥 BFS 不完备；成功记录
32 上限截断可能少计终局贡献（现可追溯）；消融锥尝试仅通过
原前筛的候选，前筛否证路径只计量不调锥。

## 风险

默认关闭路径逐字不变；开启臂风险限共享锥预算与累计截止
（最坏约 2 秒构造片，受总截止与每次 pivot 份额约束）及
缓存命中副本的身份记录（强引用上限 32）。无终局交集不写
used/final，误报面已按审查复现收敛；结论仍须原题独立重放。

## 盲测前校准（联合见证对照，历史口径保留在上）

上文两节为整改前口径（逐步代入消融、附加平方先行占槽）；本节
为本轮校准口径，与 `summary.json`/`summary-before-rework.json`
不可混读。新复现记录：`results/directions/construct-dev/
run_calibration.py` + `summary-calibration.json`（28 行四臂，
proved 行全部以 `qcheck.verify(qrep=False)` 原题重放）。

1. 平方基本池一致+容量回退：`_square_bases` 改为同一有序基本池
   （参数、v±1）恒居首，附加平方仅填其后槽位；4/5 参数时
   v±1 不再被挤掉（旧序分别缺 4/10 列，已复现）。`_run` 按
   联合形状（含见证列与严格标记行）试建实际列/行，超硬顶逐个
   去掉最末附加候选直至可行或仅剩基本池；基本池本身超限仍
   统一拒绝（两臂同口径）。试建与正式列池均报
   `square_basic_labels/count`、`square_add_labels/considered/
   skipped_capacity`（末次合成口径）。近上限例（5 条件×4 参数）：
   on 臂 cols=94（硬顶 96）、skip=9（considered 10、选中 1），
   local 臂 cols=89 skip=0，两臂基本标签逐字相等；many5 例
   skip=12（considered 15）。真实支撑例（附加平方证据）仍由
   交叉附加平方闭合并 replay 通过，无收益时不以 skip 计数
   冒充能力（skip 仅表示被容量跳过的候选数）。
2. 固定整组见证臂（`constructive=True, constructive_joint=False`）：
   删除旧逐步单层入口 `_constructive_for_witness`，改为在原
   候选循环中轻量收集帧：各层候选经原前筛（degree/整性/
   identity/quick/域）到达最内层时，当前递归路径上各层实际
   选中候选构成完整元组（`fixed_tuples_reached` 计量），以同一
   gamma/params/原存在链/未代换正文/同一选定平方池/域/截止/
   硬顶经 `_run(fixed_witnesses=...)` 整组固定验证（不缩放
   见证值）。组件已由原循环按 witness/exists 预算计数，固定
   臂不重复计数、不预展开笛卡尔积、不使用 qjoint/旧路径解
   作提示（`in_pool` 口径限定直接逐步枚举池；联合臂多量仍
   None，固定臂多量 True 仅指该直接可达构造）；每上下文锥
   尝试 ≤12 且受全题共享锥/pivot/截止门约束，失败后原候选
   循环照常继续（不先耗空、不饿死原路径）。这是两个有界
   策略的共同抵达比较：`reached=0`（池外单量例，全部候选
   前筛否证）只说明固定臂未抵达完整元组，unknown 不作否定，
   也不证明池外发明或池内不可能。

校准对照摘录（summary-calibration.json）：

| 用例 | off | ablation（固定整组） | local（无附加平方） | on |
|---|---|---|---|---|
| 池外单量 a+2b | unknown | unknown（reached=0） | proved/in_pool=False | proved |
| 给定池见证 b | proved | proved（reached=1, in_pool=True） | proved | proved |
| 多量逐步池 | proved | proved（reached=1，两见证） | proved/in_pool=None | proved |
| 附加平方证据 | unknown | proved（固定池见证+附加平方） | unknown（锥不可行） | proved |
| 4/5 参数恒等 | unknown | unknown（reached=42/48，cap=12 锥拒绝） | proved | proved（skip=4/12） |
| 近上限 5×4 | unknown | unknown（reached=43，skip=9 与 on 一致） | proved（cols=89） | proved（cols=94, skip=9） |

同题平方池：有锥尝试的臂间 `square_basic_labels` 与
`square_add_labels` 逐字相等由脚本断言（联合形状选池，
固定臂不因实际列更少多留附加列）。`columns` 两臂仍可不同
（联合臂含见证列、固定臂不含），不以列数相等冒充列池一致。

验证（仅相关，未跑全仓）：`python3 -B -m unittest
tests.test_qconstruct` 24 测试通过（新增基本池一致、近上限
回退、同题同池+整组可达/共同抵达负向）；`tests.
test_default_search tests.test_qjoint tests.test_quantified`
65 测试通过（off 兼容）。未改正常 API、资源硬顶、严格性、
变量域/整性与 `qcheck.verify(qrep=False)` 独立重放；未提交。

剩余局限（不变并收窄）：附加平方仍仅单项式底平方；固定臂
只比较经原前筛实际抵达的直接枚举元组，未抵达≠池内无解；
多量联合 `in_pool` 仍 None；锥 BFS 与 pivot 硬顶不完备。

### 共同容量边界小修（Astra 复核后）

复核发现选池落点与正式检查口径不完全一致：附加列耗尽时
试建循环直接跳出，正式检查只看各臂实际矩阵。边界例（四
参数负平方下界、重复前两项共六条件，real）联合形状
102 列超硬顶 96 而固定形状 78 列，旧口径下联合臂锥调用
0 回落、固定臂却命中验证，两臂最终虽同为 proved 但机制
归因不同。现修为：附加列耗尽后若联合形状试建仍超列/行
上限，两臂按同一联合形状共同拒绝本机制，并把试建行/列
（`columns`/`rows`）与真实原因（`too_large:columns|rows`）
记入 stats 后回落原普通求证；实际求解前仍正式检查各臂
实际形状（硬顶/系数不变）。无误证迹象，纯实验容量归因。

新增定向测试 `test_common_capacity_reject_and_near_threshold_
control`：六条件例两臂均 `cone_calls=0, columns=102,
rows=72, proved=0, final_verified=False`（重放仍 proved，
归因于原路径回落）；删去第六条件的正向控制联合形状为
94 列（近硬顶在限内），两臂均命中验证（固定实际 70 列）、
平方池与 skip 一致。`git diff --check` 通过；`tests.
test_qconstruct` 25 测试、`test_default_search+
test_qjoint+test_quantified` 65 测试通过。旧自拟记录
`summary.json`/`summary-before-rework.json`/
`summary-calibration.json` 的 SHA 前后一致，未覆盖未改写。
