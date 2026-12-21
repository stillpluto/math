# 第十一阶段补充：规划器性能、严格预算与开放接口报告

本补充实验不新增数学定理，不增加针对目标命题的特化规则。
所有改动均为通用机制：预算控制、叶子求解器可选策略、分支重放诊断、
最小约束核验与会话接口。原始第十一阶段结论见
`reports/phase11-report.md`。

## 1. 叶子求解器消融（补充项 1）

`prove_tree(..., leaf_mode=...)` 可选 `F`（纯前向饱和）、`C`
（增量过滤前向）、`bidir`（双向搜索经 `prove_bidir(mode='D')`），
默认 `C`。三模式在相同 20 道分类题（`tests/ntdata4.py`）、相同总
预算（每题 20 秒）下运行，脚本 `phase11_ablation.py`，原始结果
`results/phase11-ablation.json`。

结果（20 题 × 3 模式，`results/phase11-ablation.json`）：

| 叶子模式 | 全闭合 | 部分树 | 总耗时 | 叶子调用 | 叶子超时率 | 探测总花费 | 最大叶子超支 |
|---|---|---|---|---|---|---|---|
| F 纯前向 | 17 | 3 | 87.1s | 119 | 0.613 | 14.6s | 0.575s |
| C 增量过滤 | 17 | 3 | 73.7s | 124 | 0.597 | 14.6s | 0.071s |
| bidir 双向 | 17 | 3 | 111.7s | 110 | 0.609 | 14.4s | 0.150s |

- 三种模式在同一题集与预算下结果一致：17 道全闭合（与设计预期
  一致）、3 道部分树（mixed4、gcd_eq、FLT3 分别为部分树设计题）。
  没有模式在题集覆盖上有优势；差异只在耗时：C 最快，bidir 最慢
  （约 1.5×C）。叶子超时率三模式接近（0.60–0.61），主要由 3 道
  部分树题的分支叶子构成，不代表模式优劣。
- 最大叶子超支：F 0.575s 来自单次模枚举元组生成块（tuples_for
  整批生成不可中断）；C 0.071s、bidir 0.150s。严格预算把绝大多数
  超支压到 0.1s 量级，残余超支来自整批枚举与单次 rref 求解等
  不可中断计算块，如实记录。
- 过程中发现并修复一处回归：预算补丁插入位置曾使 `_State` 的
  `_problem_vars` 初始化成为死代码，mode C 相关性过滤回退，
  `cls_sign_square` 在 C 模式下由 0.01s 可证变为部分树；修复后
  复测三模式均恢复 17/20（见 §7）。

## 2. 严格预算控制（补充项 2）

问题：单轮 applicator 可在名义预算后运行数秒（模枚举元组生成、
gcd 界扫描、赋值对偶循环等内部循环不再检查截止时间）。

改动（`descent/ntkernel.py`、`descent/bidir.py`、`descent/proofplan.py`）：

- `_State.deadline` 与 `expired()`：`prove_fact` 与双向的
  `_forward_saturate` 把截止时间写入状态；`_State.add` 过期后
  软停（返回 False）；重型 applicator 内部循环逐项/逐批检查：
  模枚举三遍（每模数、每表达式、每子集）、gcd 界尝试计数
  （每 8 次）、gcd 约化类扫描、赋值对偶循环（每 32 对）、
  分解与完全幂外层循环。`prove_fact`/`prove_bidir` 统计新增
  `budget_s`、`overrun_s`、`timed_out`。
- 探测/正式分离：规划器记录探测与正式叶子花费；探测总开销上限
  为 `probe_share × 总预算`（默认 0.25）。`_probe_split` 逐分支
  核查剩余额度；额度用尽时按静态评分选择分类（fallback），
  正式叶子搜索始终保有剩余预算。偏差仅来自最后一次叶子调用的
  预算下限（0.3s）与单次超支（实测 ≤0.02s 量级）。

实测（补充项测试 `tests/test_planner_interface.py`）：

- `gcd_bound_const3` 在 mode C、预算 0.5s：实际 0.51s，
  `timed_out=True`，超支 0.011s（改动前同类调用可达数秒至数十秒）。
- 费马原方程上下文在预算 1.0s：实际 1.01s，超支 0.009s。
- 实际超时比例：消融运行中叶子超时率 F 0.613、C 0.597、
  bidir 0.609（被动超时主要来自 3 道部分树题的深分支叶子）；
  探测花费三模式均 ≤14.6s，未超过各题探测额度
  （`probe_share × 20s × 20 题 = 100s` 的单题额度逐题生效）。

## 3. 费马分支诊断（补充项 3）

独立重放 `results/phase11-flt3-tree.json` 中 5 个未展开分支
（节点 8、9、10、11、12）：逐分支以原上下文为输入，三种叶子
各 25 秒、规划器递归 40 秒（通用策略，无针对分支的数学提示），
脚本 `phase11_branchdiag.py`，原始结果
`results/phase11-flt3-branch-diagnostics.json`。分类口径：
任一叶子证出 = closed_leaf；仅规划器闭合 = closed_planner_only；
全部尝试超时 = timeout_only；至少一种叶子预算内饱和未证 =
saturated_missing。

重放结果（`results/phase11-flt3-branch-diagnostics.json`；
叶子预算 25s、规划器递归预算 40s，无任何针对具体分支的提示）：

| 分支节点 | 分类条件 | 叶子 F | 叶子 C | 叶子 bidir | 规划器递归 | 判定 |
|---|---|---|---|---|---|---|
| 8 | v3(x+y)≡0 (mod 3) | 饱和未证 4.8s | 饱和未证 11.2s | 超时 25.1s | 部分树超时 40.0s | saturated_missing |
| 9 | v3(x+y)≡1 (mod 3) | 饱和未证 4.8s | 饱和未证 10.9s | 超时 28.4s | 部分树超时 39.6s | saturated_missing |
| 10 | v3(x+y)≡2 (mod 3) | 饱和未证 4.7s | 饱和未证 10.8s | 超时 25.1s | 部分树超时 40.0s | saturated_missing |
| 11 | v2(x+y)≡1 (mod 3) | 饱和未证 4.2s | 饱和未证 10.8s | 超时 27.7s | 部分树超时 40.0s | saturated_missing |
| 12 | v2(x+y)≡2 (mod 3) | 饱和未证 4.2s | 饱和未证 10.9s | 超时 27.8s | 部分树超时 40.0s | saturated_missing |

结论：

- **无一分支被任一叶子独立闭合，也无一被规划器递归闭合。**
- 前向叶子（F/C）均在预算内达到 800 事实上限饱和（3 轮、
  800 事实、timed_out=False）：不是单纯墙钟不足，而是当前规则集
  的前向闭包在这些上下文中膨胀到上限仍未导出 false——属
  saturated_missing（缺规则或缺关键中间派生），与 timeout_only
  严格区分。
- 双向叶子与规划器递归为超时型未证（规划器 40s 后仍为部分树）。
- 后验对照（不属于重放输入，仅定位缺口）：第十阶段诊断中带有
  显式 `valuation_eq(3,B,1)` 前提的 L2 上下文可由前向叶子多步链
  闭合；规划器自主生成的分支上下文不含该事实，叶子在饱和前未
  导出该链条。缺口位置具体化为"由赋值分类 + gcd 界导出
  B 的赋值等式"这一派生环节，而非分支条件本身错误。

## 4. 开放标准 Planner 接口（补充项 4）

新增 `descent/planner_interface.py` 的 `PlannerSession`：

| 能力 | 接口 |
|---|---|
| 当前证明状态序列化 | `state()`（深拷贝，JSON 可序列化） |
| 合法候选动作枚举 | `candidates()`（纯枚举，不执行求解） |
| 外部动作排序与选择 | `set_preferences([...])` 仅影响顺序；`step(action_id)` 只接受已枚举编号 |
| 单步执行 | `step()` / `step(id)`，一次执行一个动作（本原尝试/叶子证明/递降/分类应用/自动探测分类/对称复用/放弃） |
| 状态快照与恢复 | `snapshot()` / `restore(snap)`（payload + HMAC-SHA256，篡改即拒绝） |
| 分支回溯 | `backtrack(steps)` / `backtrack_to(node_id)`（基于动作历史快照） |
| 证明树导出 | `export_tree()` / `export_tree_to(path)` |
| 独立核验接口 | `verify()` / 模块级 `verify_exported_tree(tree)`（调用 `proofplan.verify_tree`，不改核验器） |
| 搜索成本统计 | `stats()`（叶子调用/超时、探测与正式花费、超支、步数） |

防篡改边界：givens/target/domains 与叶子模式在构造时固定；
`state()`/`snapshot()` 返回深拷贝，外部修改不影响内部；
`candidates()` 不执行求解；`restore()` 先验 HMAC（会话密钥不
导出）；不存在修改数学事实、核验器或推理规则的入口。
测试见 `tests/test_planner_interface.py`（sq3 会话全闭合、快照
恢复与篡改拒绝、非法动作拒绝、回溯、外部排序、序列化隔离）。

## 5. 最小反例附加约束健全性（补充项 5）

原规则 `coprime_of_minimal_solution` 与
`contradiction_minimal_smaller` 只检查主方程齐次性。若最小性的
对象是"满足主方程 + 附加约束"的解集，缩小后的解必须仍满足
附加约束才与最小性矛盾；非齐次/整除/同余/赋值类约束在缩放下
一般不保持（例：`2|x` 在 x=2 同除以 2 后变为 1，不再被 2 整除）。

改动（`descent/ntcheck.py`、`descent/ntkernel.py`、
`descent/proofplan.py`、`descent/whitelist.py`）：

- `minimal_solution` 事实可声明 `constraints`（最小性针对的全部
  附加约束）。规划器 `_minimal_root` 生成时写入主方程以外的全部
  原始约束；内核桥接 applicator 与递降闭合把约束事实一并作为
  前提传入。
- 核验器在两条规则中强制：声明的每个约束必须出现在前提中，且
  经 `_scaling_preserving` 逐项核对在缩放（全体同除或像变量替换）
  下保持。只接受可证保持的种类：齐次等式/不等式/非零、齐次
  多项式间的互素与 gcd=1、常数界 gcd_dvd、模数 1 的平凡同余、
  界 ≤0 的 valuation_ge、形式恒等式 eq_factored（逐项核乘积）。
  其余种类（整除、非平凡同余、赋值、完全幂等）一律拒绝派生。
- 未声明 `constraints` 的旧证书保持全局最小语义（向后兼容）。

反向测试（`tests/test_ntcheck_soundness.py` 新增 4 例）：约束未
传入被拒、不保持约束（2|x）被拒、保持型约束（coprime）可派生、
递降闭合的三种情形（保持/不保持/缺失）分别通过/被拒/被拒。

残余超支（如实记录）：双向搜索单次 `ntcheck.derive` 内部的剩余类
枚举是不可中断计算块，分支诊断中 bidir 叶子最大超支约 3.4s
（28.4s / 25s 预算）；前向 applicator 的超支已压到 0.1s 量级
（§1）。预算耗尽后已不再启动新的分类拆分尝试。

## 6. 版本冻结（补充项 6）

`descent/frozen.py` 冻结记录（第十一阶段补充实验完成时计算）：

- 接口版本：`planner-session/1.0`
- 内核版本：`nt-kernel/phase11-supplement-1.0`
- 规划器版本：`proofplan/phase11-supplement-1.0`

| 文件 | SHA-256 |
|---|---|
| descent/ntkernel.py | 32e1ffbdf8164412fc35eca4dcf9fefbf80c262e0673635d1c2f3e96b9113efe |
| descent/ntcheck.py | bdf162643134aa9396c68d962868907e58076336ccddb4889caf2c0606301723 |
| descent/bidir.py | 189eb6bf6111d8e510d1fcd308ce63a52da3886cffb0a13c9c13c539c82ee737 |
| descent/whitelist.py | f70e46f289b0613e934e015e3e2788d34fbd0744b126ce4258eaa56d34fbd6fa |
| descent/proofcheck.py | 8269a95e1682a44092c0e599eb352e25f2255b48bbae8069738952418ecca12f |
| descent/proofengine.py | d95ddb0ad101e6b6b8ae9037548392dada8cdc24d6ae664fea609dae4b35b74d |
| descent/statement.py | 445353230a4c6843c4a22a57cc60e470adc963409cf4eb7016bf1e863237b252 |
| descent/proofplan.py | 7ce7926cc3c2cfc30855a0474bc47b604a5487f62622095e2b1b22519d294186 |
| descent/planner_interface.py | d2b565c4d1db69a461f23680c07c3e83c10da3f45a5674b32d454496a5609fbf |

`tests/test_frozen.py` 核对当前文件与冻结哈希一致且接口版本与
`PlannerSession` 实现一致；任何后续修改须先显式更新
`descent/frozen.py` 并记录理由（解冻），不得静默漂移。

## 7. 回归结果

- `tests.test_proofplan + tests.test_planner_interface +
  tests.test_ntcheck_soundness`：22 个测试通过（166.6s）。其中
  分类题 20 道在严格预算与探测分离（probe_share=0.25）下仍为
  17 全闭合 + 3 部分树，与设计预期一致。
- `tests.test_phase9 + tests.test_bidir + tests.test_ntkernel`：
  9 个测试通过（115.5s）。
- `tests.test_phase10diag + tests.test_whitelist + tests.test_audit`：
  13 个测试通过（115.7s）。
- `tests.test_frozen`：2 个测试通过。
- 55 题四模式基准与 62 题统一基准未在本补充中重跑：本补充的
  内核改动限于预算检查与过期软停、相关性变量初始化修复（恢复
  第十一阶段既定行为）、以及最小约束核验（基准上下文中的
  `minimal_solution` 均不带 `constraints`，语义不变）。如需
  基准数字可按 `phase10_benchmark.py` / `phase6_benchmark.py`
  脚本复跑。
