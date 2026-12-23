# construct-v1 缺陷复现与修复（constructfix，隔离原型）

结论：两处缺陷均已在隔离原型内定位并修复，N 组同预算重测无状态回归。
(1) 固定见证消融的跨上下文帧泄漏（sn-19/sn-28 异常截短）已消除，
改为正常 witness 预算耗尽；(2) 原子同乘缩放不稳定（sn-07 ×2 丢失）
已消除，×2/×3 与改名/换序在 N 上全部保持。全部 proved 证书经同树与
主干交叉双独立重放通过。未改主干源码、STATE、冻结档案与核验规则；
修复以增量补丁形式隔离交付，不直接集成。

## 复原（按 reports/directions-replay.md）

基线 `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae` 干净归档后应用
`results/directions/repro/construct-v1.patch`，得 construct-v1 树：
`qconstruct.py` SHA-256 `532b6bce…`、`qsearch.py` `8feae0e1…`，
与 replay 文档一致，`verify_frozen('.') == []`。修复补丁
`results/constructfix/constructfix-v1.patch`（13530 字节，SHA-256
`d603ddd58e445b9df169cef83cd2096e3508809fe60bce11f0d60571518b749b`）
叠加其上后三文件与开发树逐字节一致（`qconstruct.py` `21e1a04c…`、
`qsearch.py` `f390fbef…`、`tests/test_qconstruct.py` `53999f1e…`）；
可信文件 `qcheck.py`/`whitelist.py`/`frozen.py` 与 v1 逐字节相同。

## 缺陷 1：固定见证跨上下文泄漏（sn-19、sn-28）

复现（v1，N 原题，ablation 臂）：status=unknown 但 reason=
“固定见证含有参数作用域外变量”，nodes/candidates/attempts 分别为
322/63/21 与 311/74/21，同题 off 为 467/96、381/96，属异常截短而非
正常耗尽（与 directions-n-portfolio #211 记录一致）。

根因（v1 行号）：`qsearch._intros` 的 Exists 分支为每次调用建
`_abl_frame` 并放入全局 `_abl_frames`；候选循环把 `(goal.var, w)`
无条件追加到**全部**帧（1922-1925）。搜索 ∃x∃y∃z 时，
`_exists_elims` 先于 `_intros` 展开整除前提的商存在式，引入新鲜
参数 f（params 由 (a,b,d) 变为 (a,b,d,f)），随后在该旁路上下文的
候选循环中 z 的候选 `{f:1}` 被写入外层 (a,b,d) 帧。追踪证据：
外层帧 prefix 变为 `[(x,{}),(y,{}),(z,{f:1})]`。内层
`_constructive_fixed_try` 取首个链匹配帧（外层）调用
`synthesize_for_witness`，`qconstruct.py:334` 抛 ValueError，
`qsearch.prove:2693-2694` 将其折为整题 UNKNOWN，中止搜索。

修复（仅原型 qsearch）：追加帧须同时满足帧 gamma/params 与当前
候选循环 gamma/params 完全相等、且该变量正是帧链的下一变量；
`_pushed` 只含实际追加帧（与 finally 弹出对称）。选择帧时另要求
见证变量 ⊆ 帧 params，不合规帧跳过（纵深防御，不改变
qconstruct 直接 API 的报错契约）。

## 缺陷 2：缩放不稳定（sn-07 原子同乘 ×2）

复现（v1，诊断器同口径两边同乘）：orig local/on PROVED，
scale2 后 UNKNOWN，attempts=4（fractional_witness 1 +
cone_phase1_optimum_positive_artificial 3），与冻结诊断一致；
其余三题（sn-11/16/20）×2 保持。

根因：`qconstruct._run` 每合成恰一次锥求解。原子同乘使条件与
gamma 多项式×2，但平方/偏移/域证据列不缩放，锥矩阵不是整行
等比缩放，`lemma_cone` 的 Bland 基本解顶点改变：整数域返回分数
见证被整性关口拒绝且设计上不重试，后续内层尝试锥不可行。

修复（仅原型 qconstruct）：条件原子与 gamma 等式/序事实分别作
本原规范化（正内容约简；等式另作首项符号规范），内部锥一律在
规范化世界构造；证书系数按 alpha/beta 回转（alpha=条件因子、
beta=事实因子，平方/偏移 beta=1），分解核对在规范化世界进行，
终局仍经原题 `_Verifier(qrep=False)` 与调用方 qcheck 重放。
无新核验规则。原子整体正倍式（等式另含负倍式）后锥问题与原题
同构，故 ×2/×3 结果与原题一致。

## 重测数据（N 30 题，5s/题，qrep=False，独立子进程）

脚本 `results/constructfix/reproduce.py`（每题新进程 prove，
证书新进程 qcheck 同树+主干交叉重放，PYTHONHASHSEED=0）：

| 运行 | off | ablation | local | on |
|---|---|---|---|---|
| v1 原题 | 0/30 | 0/30 | 4/30 | 4/30 |
| 修复 原题 | 0/30 | 0/30 | 4/30 | 4/30 |

- v1/修复原题逐行比较：120 行中状态差 0；仅 sn-19/sn-28 ablation
  的 reason 由作用域错误变为 witness_budget（candidates 63→96、
  74→96，attempts 21→24 正常触顶）。其余仅 22 行末次 pivot 计数与
  sn-17/sn-27 ablation 两行预检 reasons 记录变化（attempts 均为
  0、状态均为 unknown），无结果变化。
- 已解题恒为 sn-07/11/16/20（local/on），8 条 proved 行同树重放
  8/8、主干交叉重放 8/8（两树相同）。
- 等价改写：v1 在已解四题上 rename/reorder 4/4、scale2 3/4
  （仅 sn-07 local/on 丢失）；修复后全 N 30 题 local/on 的
  rename、reorder、scale2 各 4 proved/26 unknown（与原题同集），
  已解四题 scale3 local/on 4/4、ablation 0/4（与原题同）。全部
  proved 行双重放通过（变体 24/24、scale3 8/8）。scale2 中含整除
  原子的 8 题标记 incomplete 已单列，不计入等价结论。

明细：`results-v1-n.json`、`results-fixed-n.json`、
`results-v1-variants.json`、`results-fixed-variants.json`、
`results-fixed-scale3.json`（结论摘要见各文件 summary 字段）。

## 测试

- 修复树 `tests.test_qconstruct` 28 例 OK（原 25 + 新增 3：
  本原规范化单元、缩放×2/×3/仅目标/仅前提整数闭合与重放、
  消融帧隔离合成例）；`test_default_search+test_qjoint+
  test_quantified` 65 例 OK。新增测试在 v1 上为 2 FAIL + 1 ERROR
  （缺失辅助函数），确为回归测试。
- 补丁独立重建（bb901 归档 → construct-v1 → constructfix-v1）
  三文件逐字节一致，28 例 OK，`verify_frozen == []`，sn-19/28/07
  冒烟结果与修复树相同。

## 未解决问题与边界

- 帧隔离门控以 (gamma, params)+下一变量识别上下文；与外层
  gamma/params 完全相同且链变量相同的旁路在原理上不可区分，
  此时至多一次错误固定尝试（经原题核验必被拒并回落），但不会
  再中止整题。此残余风险靠选择处的变量子集关口兜底。
- 缩放不变性仅覆盖原子整体倍式（正倍、等式负倍）；更一般的
  等价改写（拆分原子、增删冗余前提）未测。单次锥基本解在整数域
  仍可能为分数见证（sn-08/sn-26 两树均有 fractional_witness
  记录），属既有表达边界，未在本轮改重试策略。
- 补丁基于 bb901 的 construct-v1 树；与主干 b3f6d42 的集成需
  另行适配，未做。全库测试未跑（仅相关 93 例）。
- sn-19/sn-28 本身仍 UNKNOWN：本轮只消除异常截短，不主张新证明。

## 交付文件（专属树 /Users/pluto/math-constructfix，分支 pluto/feat/constructfix）

- `results/constructfix/constructfix-v1.patch`：增量补丁（qsearch 帧隔离、qconstruct 本原规范化、新增测试）
- `results/constructfix/reproduce.py`：复现/重测脚本（四臂+改写+双重放）
- `results/constructfix/results-*.json`：上述五组原始结果
- `reports/constructfix.md`：本报告
