# 精确分离反馈与自生平方事实：复核 #4 后的冻结版

## 复核结论（先行，撤回旧归因）

- **原主例反证保留**：原自拟量化例中 `2x-y` 与归一化简单比例底
  `(1,-1/2)` 同射线（`(2x-y)^2 = 4(1-y/2)^2` 的射线相同）。复核 #4
  按旧池去重口径指出它位于未截断静态枚举第 24 项；我方可复算的
  不变量是该射线必在简单比例枚举 `{1,-1,2,-2,1/2,-1/2}` 内
  （脚本 `legacy_check` 输出 `simple_ratio_ray_present=true`）。
  因此旧报告“动态生成超越静态生成”的表述**撤回**：当时成功主要
  来自小向量筛选恰好选中该简单比例、且静态臂 9 个名额全被常数
  配对占用的不公平对照，不是池外新方向的证据。
- 强化共享池后，原主例由基础池（残差/比例候选）直接闭合，两臂
  均在第 1 次锥求解成功、`dynamic_used=[]`。普通静态工具即可解，
  本报告如实记录，不保留旧的“反馈独有成功”结论。

## 方法（修订后）

1. **分离泛函导出**（`descent/lemma_cone.py`，旧 API 与旧 `diag`
   字段不变）：`solve_cone(..., sep=dict)` 仅在 Phase I 最优不可行
   或单项式缺失时，逐行记录缩放/反号/删重后映射回原单项式，
   本原化并独立精确回代 `L(target)<0`、每个旧生成元 `>=0`；
   超时、枢轴限额、回代失败均不导出（导出后 `qseparate` 再次复核）。
2. **真动态生成**（`descent/qseparate.py`）：只保留有理合同对角化
   方向（支持零对角非零交叉项的精确处理），**删除固定小比例筛选**，
   不再把共享池可生成的比值标为动态。基为目标/前提导出的有限单项式
   基，矩阵 `M[i][j]=L(m_i*m_j)`；生成须满足 `L(p^2)<0`、射线去重、
   位宽与次数上限。系数位限 64 位（平方展开约 ≤135 位，远低于
   核验器 `checked` 的 1024 位上限），合同中间量 256 位熔断，
   过大输入保守回退；每步检查真实截止。
3. **共享强池与公平静态臂**：两臂共用 `static_square_bases`
   （参数/前提信息 + `lemma_squares.discover` + 残差单平方候选 +
   目标系数比例反解），类别配额保证常数配对底至多 3 个、非恒定
   根对优先。静态臂与反馈臂同构分批：基础池先解、每轮至多 3 个、
   至多 3 轮、总枢轴共享 256、同子截止，解出早停并记录实际
   `cone_solves/pivots_total`，不空转补次数。固定简单比例只存在于
   共享池与静态拓展的非恒定配对前列。
4. **量化入口**（`descent/qsearch.py` 的 `prove`）：参数
   `separation=False, separation_feedback=True`，严格 bool、默认关；
   置于既有证明与反例路线之后（不抢占反例），显式小预算/超时/
   先前异常不启动，子截止至多 2 秒且不超过全局截止，证书以
   `qrep=False` 经 `qcheck.verify` 对原题重放。窄化异常捕获：
   只处理 `ValueError/TypeError/KeyError/IndexError/AttributeError/
   ArithmeticError/RecursionError` 等已知拒绝与资源约束，
   `RuntimeError` 等照常暴露；自检返回 `False` 或抛已知异常均
   失败关闭并清除 `dynamic_used/static_used`，不残留成功状态。
   `stats['separation']` 记录真实 `diag_reason`、真正进入生成的
   最后一个 `L`（`functional_used`）、实际消耗、每轮轨迹、最终
   非零使用项与内层特征变量映射 `eigen_map`；失败仅为 UNKNOWN
   侧信息，不等于无解。

## 证据（自拟合成例与三域覆盖，无题库）

复现命令（仓库根）：

```sh
python3 -B results/directions/separation-dev/run_dev.py
python3 -B -m unittest tests.test_qseparate tests.test_lemma_cone tests.test_phase18_rank tests.test_quantified
```

结果写入 `results/directions/separation-dev/results.json`，本次运行摘要：

- **Tier B 机制层**（共享池仅单项式平方 + 简单比例二项平方，两臂相同）：
  `(x+y/3)^2` 静态未解、反馈解（使用合同生成的 `3x+y`，射线不在共享/静态池）；
  `(3x+2y)^2` 静态未解、反馈解（使用 `3x+2y`）；
  `(x+3y)^2` 两臂均未解（反馈 3 轮耗尽）。汇总：反馈 2/3、静态 0/3。
  此层只证明机制能产生池外方向，不证明超越已有比例猜测工具。
- **Tier A 强共享池**（原主例锥形，27 个基础生成元）：两臂均在第 1 次
  求解成功（`static_solved_without_new` / `solved_without_new`），
  无动态使用。
- **量化入口三域**：`real_eq`（原主例）、`real_nogiven` 与
  `natural_nogiven` 的 `(3x+y)^2` 例均为：默认关 `unknown`，
  静态/反馈两臂 `proved` 且 `diag_reason=success, cone_solves=1,
  dynamic_used=[]`，即强化基础池的贡献，不是反馈增益。
- 测试覆盖：缺单项式、重复行、非整数系数、零对角交叉、无负方向、
  超时与 `max_candidates=0`/零轮口径、位宽 5000 允许与超限拒绝、
  静态分批早停实际消耗、常数配额、简单比例射线必在静态枚举、
  自检 `False` 失败关闭、`RuntimeError` 暴露、跨域
  （real/integer/natural/positive）冒烟与形状拒绝、全称变量捕获
  拒绝、蕴含前缀、篡改拒绝、显式小预算不启动。

结论（收窄）：在完整强共享池下，分离反馈未显示超出静态生成的
增益（所测量化例均由基础池先行闭合）；仅在受限机制层对照中，
合同方向仍能产生共享池外新事实并解开部分合成例。因此假设在本
次范围内**不被支持为端到端增益**，旧正例结论不予保留。

## 剩余风险

- 合同方向每轮至多由当次对偶顶点决定，`(x+3y)^2` 型 3 轮未命中
  仍会出现；这只是搜索失败，不是不可行证明。
- 强共享池有时先行闭合，此时 `dynamic_used` 为空、统计如实记录。
- 入口只处理小规模普通 `>=` 原子与简单全称/蕴含前缀，超出门控
  即保守回退为 UNKNOWN 侧。
- 分离层置于既有路线之后，可能无剩余时间；这是不抢占反例的取舍。

## 勘误（#8，仅可观测性，算法/预算/对照不变）

1. 异常口径：生成来源与自检、量化入口的分离块只捕获
   `ValueError`（核验拒绝/`TooLarge`）/`ArithmeticError`/
   `RecursionError`；`TypeError/KeyError/IndexError/AttributeError/
   RuntimeError` 等实现错误照常暴露，不再降级为搜索失败/UNKNOWN。
2. 失败状态：`qcheck.verify` 返回 `False`（或抛已知拒绝）时，
   `stats['separation'].reason` 统一记 `verify_failed:*`，
   清空 `dynamic_used/static_used` 及计数、`functional_used=False`，
   不残留 `proved_by_*`。基础池直接闭合时内部与入口
   `proof_source` 改记 `proved_by_shared_base`/
   `separation_shared_base`，不再声称动态功劳。
3. 零尝试口径：`per_round=0`（`max_candidates_zero`）无实际生成，
   `functional_used=False` 且 `functional=None`；只有真正产出
   新事实的轮次才记为已使用反馈。新增测试类
   `ObservabilityRegressionTests` 覆盖三者；开发对照结果文件
   未因本勘误改动而重跑。

## 文件散列（SHA-256）

见提交记录 `patch_summary`（运行后重新计算，以提交时为准）。
