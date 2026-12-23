# diounify：discover 模推理丢解修复（第3题失配）

工作树：`/Users/pluto/math-diounify`（分支 `pluto/feat/diounify`，自本地 `main` 518dd25 创建；
Swarx 自动树仅作跳板，主树只读未改）。本轮仅显式 `--discover`/`discovery=True` 行为变化，
默认行为不变；未改核验器、可信规则与白名单，未用预设 qrep 或特例，未读封存题。

## 根因

- 例：`x^2+y^2!=n`，given `4|n-3`，integer。默认 CLI 能 PROVED 是因
  `try_arithmetic` 返回 None 后回退旧证明器；`--discover` 直走
  `qsearch.prove(discovery=True, qrep=False)` 则 UNKNOWN。
- `prepare` 把自由变量包成 ∀，叶目标是 `Atom(p,'!=')`（非 `Not(Atom '=')`）。
  `_intros` 无 `!=` 原子分支，`_atom_proof_inner` 也不能用模推理；
  `_Prover.search` 只对不含等式假设的 gamma 做 `_residue_analyze`，
  永远到不了 `gamma+(p=0)` 的模矛盾点，搜索在叶节点直接耗尽（nodes=3）。
- 核验器口径：`residue_clash` 只能证 `FalseF`，`not_intro` 只能证 `Not` 目标——
  两者都不能直接证 `Atom '!='`，须用既有规则组合桥接。

## 修复（descent/qsearch.py `_Prover._intros` 新增 != 分支，+44 行）

门控与边界（按 lead 10 号意见）：

- 仅 `self.discovery` 时进入；`_disc_branch_depth>0`（分类回调临时局部截止）内不进入，
  与 `_discovery_atom` 同口径，避免截断结果污染同 gamma 缓存。`discovery=False` 路径逐项不变。
- 仅整数类域（integer/natural/positive）、`goal.modulus==0`、`goal.p` 非空、
  且目标变量 ⊆ 当前 params（作用域检查）时尝试。
- 冲突由既有 `_residue_analyze(gamma+(p=0,))` 给出：复用同 gamma 缓存、总截止
  `self.deadline` 与 `ANALYZE_MAX_TOTAL_ASSIGNMENTS` 赋值上限，不另开预算。
- 桥接树只用既有规则：`order_cover` 三分 `Or(p=0, Or(p>0, -p>0))`（嵌套 or_elim）；
  等式支 `false_elim(residue_clash)`；两个严格支用单前提 `atom` 组合
  （证据操作 `>` 蕴含 `!=`）。组合树先经 `_false_ok`（qcheck._Verifier）自检，
  通过后复查总截止：迟到抛 `_Timeout()` 不产出候选。
- 搜索顺序不变：`_direct/_special`、原子组合仍先行，本桥接只在 `_intros` 阶段补缺口，
  既有 `!=` 符号证明不受影响。无冲突（实数域返回 `(None,())`、可满足）时不产出。

## 验证（tests/test_diounify_residue.py，9 测试全过，约 11s）

- 目标：`discovery=True` proved 且 `qcheck.verify(..., qrep=False)` 通过，
  证书含 `residue_clash`+`order_cover`；`qsearch.prove(discovery=False)` 对照仍
  `unknown`——须区分：默认 CLI 可证（旧入口回退）≠ 默认 qsearch API 可证，
  本轮门控后后者不变。
- 迁移：`8|n-3`（模8）、`x^2!=n` given `3|n-2`（模3）、显式 `forall x:` 前缀均 proved；
  非恒真 RHS `x^2+y^2!=n*m` given `4|n-3,4|m-1` proved。
- 负例：`4|n-1` 可满足（得经核验反例，不冒充 proved）；非恒真选型不 proved；
  real 域同例 `unknown`；篡改 `residue_clash.enum_modulus` 被 qcheck 拒绝；
  紧预算（0.2s/1.0s）discover 返回 `unknown/超时` 不崩溃。
- CLI：`prove --discover` 退出 0 且输出“已证明并核验”；其证书 `--discover verify`
  往返通过；默认 CLI 仍退出 0（旧入口回退，未变）。
- 回归：`test_kernel_residues`+`test_qrefute` 57、`test_discovery*`/
  `test_qdiscovery`/`test_kernel_route` 117 全过。

## 得失与未解决

- 得：失配消除——默认 CLI 本可证（旧入口回退）而 `--discover` 不可证，
  修后 discover API 与 CLI 均可证；默认 qsearch API（`discovery=False`）仍 UNKNOWN，本轮未改，
  且不新增信任——证书每步仍由 qcheck 独立重放。
- 失/限：本桥接继承搜索既有顺序——叶节点若先有可切事实且子树失败，
  非 And/Or 目标会提前返回而到不了 `_intros`（既有行为，本轮未改）；
  每个新 `gamma+(p=0)` 仍付一次有界模枚举（有缓存与总截止封顶）。
- 未解决：与另两棵树（poly/split）的整合按 lead 后续指示；第2/5/6 题留待
  冻结后主验收，本轮开发未使用。

## 最终整合结论（#57，冻结算法未改）

- 冻结散列：`descent/qsearch.py=2febd46675591903642a65a91afb9e472effb95b0a3cad2c992e13aafd06a151`，
  `descent/qwitness_poly.py=f8bd2d5d4580cab577915a36e85cf5af5e1ce339e1ce5c5d4c3d8de8f561f561`
  （整合后复核与 #41 一致）。已收 dioval 的 `after/`、`controlled/` 与
  diotransfer 的 `results/diotransfer/` 及两报告至本树（无缓存、
  未覆盖验收首跑 `summary.json`）。
- 十题：默认 4/10 不变；discover 3→4，只恢复第 3 题；第 2/5/6 仍未决，
  第 5 题仅单步（见 [dioval.md](dioval.md)）。12 题迁移：7→10，新增 3 题
  均为本次显式 discovery 模桥接。更正 diotransfer 报告措辞（原文保留作
  历史）：`not_triggered` 只跟踪行动集合，模桥接非行动记录，不能据此
  归因为基础路径；`changed` 应为 3 而非 0。
- 受控公开开发对照 0→8（非盲测）；I/K/N 102 为 39 证、16 否、47 未决，
  新增 si-12，55 条非未决重放全过。si-12 单独诊断（不改首跑分）：
  主干 UNKNOWN、本树 PROVED（证书 `results/dioval/si12/cert.json`，
  见证为 `a²+ab+b²` 型多项式见证，`qcheck(qrep=False)` 通过，
  明细 `results/dioval/si12/diagnosis.json`）。
- 预算口径更正（README 与 STATE 已同步）：共享发现时间帽（35%）只
  约束原子组合/分类/多项式见证生成；合取复用与模桥接不走该帽，
  受总截止与各自上限约束，按代码实现为准。
