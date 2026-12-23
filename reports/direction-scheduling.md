# 第二版发现模式：嵌套候选调度（地面必要条件剪枝）

## 基线与边界

- 工作树 `/Users/pluto/math-dirportfolio`，分支 `pluto/feat/dirportfolio`，
  基线 `main@8e7ebda59e489cab8f50604bdd6e88010f3e5e87`，开工时工作树干净。
- 补丁 SHA256 `1302128a…b47f71a` 先校验后应用；原 8 文件 SHA 全部一致。
  之后仅改补丁中的 `descent/qsearch.py`（调度绑定），其余 7 个源码文件
  SHA 复核仍一致，未改旧测试、可信核验器、白名单与冻结表。新增仅
  `descent/qproject.py`、`tests/test_qproject.py`、本报告与
  `results/directions/schedule-dev/{check-repro.py,summary.json}`。
- 未读取任何题单、正式记录、其它研究树代码或外部资料；全部小例自拟。
  `qrep=False`；所有正式结论由原题经 `qcheck.verify(..., qrep=False)`
  重放。未提交、未合并、未推送。

## 独立审查 #7 的退化与修正（本版重点）

1. **高严重度——无可行点符号剪枝**：旧版符号层在 gamma 无任何可行赋值时
   仍剪枝。复现：实数域 `a>=0, b>=0, a+b<0` 下
   `∃x∃y. x=0 ∧ y=x ∧ a+b>=0`，改动前开启为 UNKNOWN（20 个外层候选
   被 `symbolic_*` 误剪），关闭时 2 候选已证。**修正：整层删除符号检查**
   及其专属函数（`_gamma_atoms/_gamma_pairwise_clash/_necessary_symbolic/
   _split_single/_subst_var/_symbolic_unit`）；两两不矛盾预判不再需要，
   一并去除。
2. **中严重度——节点记账**：`quantifier_budget=2` 时 `_tick` 已扣全局
   节点后抛子树超限，旧记账 started=1、nodes=0。**修正：`project.nodes`
   按 `_tick` 前后实际差记账**，同一情形现记 nodes=1。
3. **对照口径**：`check-repro.py` 改为基线（临时还原的 v1、
   `discovery=True`）与候选同开对照，可 `--baseline DIR` 或
   `--rebuild-baseline <patch>` 在系统临时目录重建，不再以关闭整个
   discovery 推断增益；无绝对临时路径写死在脚本中。

## 机制（`descent/qproject.py` + `qsearch._project_reject`）

仅 `discovery=True`、已计费的 `_try_witness` 内执行（候选已付 1 份
witness 计数，之后真实消耗 1 个原 node）；
`discovery=False` 完全不进入。

- **先有可行点，后谈剪枝**：只在调用方已确认的 env 上检查——值在原
  变量域内、覆盖 gamma 全部前提自由变量、并以既有 `_truth`
  只肯定证成口径逐个确认满足全部前提（`_quick_envs` 池、gamma 为闭式时
  的 `{}`、params 4–6 时 `_proj_envs` 角点赋值 ≤64）。严格或不可判定
  前提得不到 `_truth=True` 时该 env 不可用；**没有任何确认 env 时
  永不排除候选**，保留旧搜索（不以样本不存在或两两不矛盾推断可行）。
- 地面检查（保留实测有效的部分）：在确认 env 上对内层受支持合取原子
  子集做仿射等式系统一致性（RREF 联立消元）、唯一确定变量代回其余
  义务（含非线性）与域、单变量上下界（含域下界）。矛盾只排除该候选，
  不作原命题否证，不把 ∃ 当 ∀。
- 形状不符（无受支持原子、越界、超限、超时）保留原搜索。`qproject`
  不生成证书、不调用核验器、无新受信规则。

## 预算记账

- witness/exists/quantifier 预算与计费不变，无退款；不在未计费候选上
  运行。`project.nodes` 按实际 `_tick` 差（含中断本次已扣节点）。
- `stats['discovery']['project']` 记录 started/rejected/passed/
  skipped_shape/nodes/time/reasons 与预算快照，不冒充发现或引理。

## 同开对照：v1（临时还原，discovery=True）→ 候选

| 情形 | v1 开启 | 候选开启 |
|---|---|---|
| 链式 `x*y=a*b ∧ x−y=a−b ∧ x²=a²` | unknown，cand 96，nodes 196 | proved，cand 8，拒绝 6 |
| 三层联立（内层无单变量等式） | unknown，cand 96，nodes 167 | proved，cand 28，拒绝 24 |
| 纯界 `y≤a ∧ y≥x+b` | unknown，cand 96，nodes 148 | proved，cand 27，拒绝 19 |
| 内层局部见证保持 | proved，nodes 7 | proved，nodes 8（+1），cand 同 |
| 内层分类保持 | proved，nodes 37 | proved，nodes 38（+1），cand 同 |
| 审查回归（前提不可满足） | proved，cand 2 | proved，cand 2，拒绝 0 |
| 无参数不可满足闭前提 | proved，cand 29 | proved，cand 29，拒绝 0 |
| 反例 / 疑难无解 | disproved 同 | disproved 同（疑难例拒绝 0） |
| qb=2 记账例 | unknown，cand 1 | unknown，cand 1，started=1/nodes=1 |

候选侧另测：`given a>=5`（前提可行但无确认 env）拒绝 0、保留旧搜索；
7 参数超角点上限拒绝 0；窄 `node_budget=12`/`quantifier_budget=10`
仍可能退化（分别需 16），如实记录于测试。

## 验证命令与结果

- `python3 -B results/directions/schedule-dev/check-repro.py
  --rebuild-baseline <discovery-v1.patch>` → ok（上表即其输出；
  临时基线用后删除，`--keep-baseline` 可保留）。
- `python3 -B -m unittest tests.test_qproject` → 33 OK
  （含审查回归、无点保留、无参数、窄预算记账、三层联立、纯界）。
- `python3 -B -m unittest tests.test_qdiscovery
  tests.test_direction_fallback tests.test_order_cover
  tests.test_qbranch tests.test_qcombine tests.test_discovery_cli`
  → 174 OK。
- `python3 -B -m unittest tests.test_quantified tests.test_qjoint
  tests.test_qrefute tests.test_qpromotion tests.test_qspecialize
  tests.test_qspecialize_kernel` → 123 OK。未跑整库。

## 局限与风险

- 无确认 env（池外前提、params>6、不可判定前提）时不剪枝：
  挤占与基线相同。这是按审查要求以可靠性换覆盖。
- 纯非线性正文、仅靠 gamma 多原子组合的矛盾不在地面子集内，
  保留原搜索。
- 每候选 1 node 在极窄 node/quantifier 预算下仍可能造成损失
  （已实测记录）；漏剪只导致 UNKNOWN，不产生假证明——最终证书
  一律经原题独立重放。
