# 方向抽象原型（无预置全称引理）开发报告

## 结论（有界）

在默认关闭、严格布尔开关下，`qsearch.prove(..., abstractions=True)` 能在部分自拟
多元展开式上自主构造低维 `U`、全称引理 `F(t)>=0` 与残差 `R`，并经既有
`cut/forall_intro/forall_elim/atom` 与 `qnonneg` 规则对量化原题以 `qrep=False`
独立重放。任意多项式上的泛化仍为 UNKNOWN：搜索空间与成本有明确边界（见失败与风险）。

## API、归因与预算（修订后口径）

- `descent/qabstract.py`: `discover(gamma, params, goal, domain, deadline, *,
  guidance=True, max_solves=4000, residual_max=2, stats=None)`；
  `iter_units(P, params, domain, guidance)` 为同一并集池的公开惰性遍历；
  `build_certificate(...)` 只以既有规则拼装节点。
- `descent/qsearch.py` 仅薄接线：严格布尔 `abstractions/abstraction_guidance`
  （关闭时行为与旧版相同）；`node_budget<64` 或 `witness_budget<16` 时显式极小
  预算门禁直接不启动（0 求解）。`stats['abstractions']` 含
  candidates/effective/solves（含 positive 子证的 lemma_solves）/池产出计数/
  截断/失败原因/耗时。
- **归因**：每个候选节点对象保留真实引用；只有整题经 `qcheck.verify(qrep=False)`
  成功后，才把引用与证书树节点求交写入 `used/used_list`（多子目标逐个记录，
  首项同时回填旧字段 `used_U/F/...`）。失败分支探索过但不在最终证书中的候选、
  整题 unknown/disproved 一律 used=0。单变量 `U`（±v±常数）加残差仅记普通组合
  并跳过，不计复合抽象；多字符变量在 stats 中以 `*` 分隔无损表达（如 `alpha*alpha`）。

## 方法（不预置 F、不按次数猜固定命题）

1. **同一并集、两种遍历**：候选池 = 导引生成 ∪ 朴素生成（按 `(U,d)` 去重）。
   导引生成由原式最高次齐次部精确幂单项式的系数比例构造 `U` 最高次部
   （可得非单位权，如比例 1:4 得权重 1:2），低次项只取使 `root^(d-1)*mu`
   出现在原式中的 `mu`；朴素生成枚举次数≤2 单项式基上的稀疏符号池。
   `guidance=True` 先遍历导引来源（各残差规模穷尽后才进入朴素来源），
   `False` 反之；两序最终同一并集，仅排名不同。全部惰性生成、按需计算列，
   成功即止，不触及后行阶段生成器。
2. **系数方程定 F 与 R**：`F` 系数与至多 `residual_max` 个残差系数一起由
   `qlinear` 精确求解并逐项复核（残差须非负；无重复常数 1 列，秩仅对已通过
   符号筛选的候选按需计算）。引理只以既有规则自证：natural/integer 的
   `qnonneg`、positive 的 `atom` 锥；每次线性求解（含子证）都计入顶层共享的
   `stats['solves']`，达 `max_solves` 或截止即截断退出，所有目标/分支共用。
3. **门禁**：`gamma` 非空、非 `>=` 原子、变量数（2..4）、总次数（<=8）、项数（<=48）、
   系数界、单变/未全支撑均廉价拒绝；`F` 单项式或次数<2 记 trivial；
   `R=0` 记 `identity_R0`、非零记 `combination_Rnonzero`，与普通组合分列。

## 开发对比（同一 5s、同一共享上限 4000；原始结果 results/directions/abstract-dev/dev_results.json）

池规模为开发 runner 物化（仅报告用）同一并集的大小；「排名」为被用单位在各遍历序中的位置。

| 案例 | off | naive_order | guided_order |
|---|---|---|---|
| C01 natural 四次 | unknown | proved, 271 解, 排名157 | proved, 8 解, 排名3/380, U=a²+b, F=t²−t, R=(a−b)² |
| C02 integer 四次 | unknown | proved, 1545 解 | proved, 157 解, 排名13（该单位朴素排名193）, U=ab−b, F=t²−3t+2 |
| C03 natural 六次三变 | unknown | unknown（4000 截断） | proved, 71 解, 排名7/1654（朴素1382）, U=a²+b²+c, F=t³−2t²+t |
| C04 integer 四次 | unknown | proved, 67 解 | proved, 7 解, 排名13（朴素145）, R=0 |
| C10 positive（同 C01 式） | unknown | proved, 355 解（含子证52） | proved, 60 解（含子证52）, 引理走 positive atom 锥 |
| X01 调权 U=2a+b | unknown | proved, 2761 解, 排名215 | proved, 1 解, 排名1/220（比例得权重2:1）, R=0 |
| X02 四项 U | unknown | unknown（截断） | proved, 139 解, 排名139/625（朴素498）, R=0 |
| G4 四变量 | unknown | unknown（截断） | proved, 99 解, 排名11/5268（朴素2985）, 朴素池产出=0 |
| C06 一元旧题 | proved（旧 qnonneg） | proved, used=0 | proved, used=0（抽象未触发，不冒充） |

控制项（dev_results.controls）：双子目标合取题在 integer 域 proved 且
`used=2/used_list` 两项（共享额度下共 18 解）；含假合取支的失败分支题
unknown 且 used=0（effective=1 只表示探索期生成）；`node_budget=4` 时
explicit_budget_small、0 解；`time_budget=0.01` 时墙钟约 0.011s、0 解。
R=0 内部控制：C01 限定 `residual_max=0` 无候选、放开后得组合型；C04 在 R=0
限定下即得恒等型。C01/C02/C04 的 `F` 在半整数点取负值，不是实数 SOS。

## 域适用性

- **natural**：引理用 `poly_nonneg_nat`；`U` 必须全体系数非负才可显见实例化。
  C03 同式改 integer 域后两序均 unknown（截断，`F` 负半轴不成立）。
- **integer**：引理用 `poly_nonneg_int`（双半轴）；`U` 任意整系数。
- **positive**：无 `qnonneg` 规则，原型仅以 `atom` 锥自证部分 `F`
  （如 t²−t=(t−1)²+(t−1)，子证次数不可达时直接放弃不投机），属部分覆盖。
- **real**：直接拒绝（0 求解）。C04 同式在实数域为假（半整数点 F=−1/4），
  开启抽象仅返回 unknown，未错误外推整数引理；基线亦未给出反例证书。

## 失败、成本与界外例

- C05 普通 SOS 对照（需三平方+域项，超出残差上限）：off/两序均 unknown（截断）。
  手给三平方 atom 证据可重放（MANUAL，见下），属表达力而非发现。
- C07 奇指数单项式和、X03 `F` 四次：两序均 unknown（截断），符合搜索界。
- C08 假题 (a−b)²−1：代数猜测的引理在域点为假被拒，effective=0，不产生伪证明。
- 成本：成功案例 guided_order 求解量 1–157、耗时约 0.01–0.04s，且朴素池产出为 0
  （惰性未触及）；失败案例至多触及共享 4000 解上限（约 0.2–0.5s，为两种遍历各计）。
- 已知缺口：`gamma` 非空前提不支持；`U` 低次项系数仅 ±1（顶权可由比例得非单位权）、
  低次项至多 2 项、`F` 次数至多 3、残差至多 2 项；欠定系统只取自由变量=0 特解；
  变量数上限 4，朴素池随变量数组合增长（靠惰性与门禁控制）。

## 人工手搭（与自主发现严格分列）

开发 runner 的 manual 节：手给 `U=2a+b,F=t²−t`（X01）与手给 C05 三平方 atom
证据均经 `qcheck.verify(..., qrep=False)` 重放（`verified=true`）。它们只证明
证书表达力覆盖搜索边界外情形，不计自主发现成绩（自主结果见上表两序行）。

## 可证伪实验（下一步预注册，非本原型结论）

预注册随机 20 例（界内/越界各半，生成与发现分离、仅公开展开式）加同式四域翻转，
在同一并集双序下预测：导引序排名/求解量显著优于朴素序、越界近零命中、实数域零证明。
若界外在当前界内被大量发现、或排名收益不成立、或任一域翻转误证，即推翻相应主张。

## 复现

```bash
python3 -B -m unittest tests.test_qabstract tests.test_default_search tests.test_arithmetic_entry
python3 -B results/directions/abstract-dev/run_abstract_dev.py
```

第二条命令在仓库内重跑 off/naive_order/guided_order 对比、控制项、R=0 控制与
人工检查，并刷新 `results/directions/abstract-dev/dev_results.json`，不依赖临时文件。
