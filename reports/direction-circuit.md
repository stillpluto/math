# 普通统一入口组合枚举截止与电路残差修复简报

## 基线与定位

- 工作树 `/Users/pluto/math-dirlimit`，分支 `pluto/fix/dirlimit`，
  基线 `main@8e7ebda59e489cab8f50604bdd6e88010f3e5e87`。
- 调用链：非量化公开入口 `prove_proposition` → `_Engine._try_leaf` →
  `_try_circuit`（依次枚举乘子）→ `_circuit_on`（200 轮内枚举 alpha/beta）。
- 两个独立根因：组合枚举越过统一时限仍继续启动新乘子；以及
  `_circuit_on` 第 390 行残差更新符号错误，使搜索永不向无负项残差收敛。

## 时限修复（保留已验证的 deadline 变更）

- `_try_circuit`：生成器产出乘子后查截止；每次 `_circuit_on` 返回后
  无条件再查，越时不推进生成器构造下一乘子，迟到节点丢弃。
- `_circuit_on`：每轮、每个负项前、应用单个最佳电路前、拟成功返回前
  各查一次；最内层 beta 枚举每 64 次查一次（第 360 行）。
- 签名、缺省预算 20.0 与原有路径不变（不新增 `None` 语义）；越时回退
  原有 `UNKNOWN`。本项只止损，不产生新证明。

## 符号修复（本轮一行）

- 第 390 行：`add(residual, mul_unchecked(diff, m_poly), amount)` 改为
  `-amount`。`statement.add`（37–40 行）以 `weight` 乘被加多项式；
  核验器在 `proofcheck.py:445–450` 累计 `total` 后校验
  `effective-total` 系数非负。修复后搜索维护不变量
  `R = effective − Σ amount·m·(a−b)^2`，与核验端严格一致。
- 一轮多负项兼容性：快照依次处理；端点量取自当前残差且要求为正，
  本项量不超过 `−coeff/2`。单个电路的扣除只降低两个端点的系数；
  当前交叉项收到 `+2·amount` 的贡献，其负系数向零上升；其余待处理
  负项系数不变，故不会被误扣、也不会变成可选端点；端点扣后仍非负。
  端点余量有限时本项可留负量，下一轮再处理。
- 原来非空电路未被正常验收的原因：误加使交叉项每轮更负、端点余量膨胀
  （小例权重 1,2,4,8,…），200 轮耗尽仍有负项；只有有效多项式初始无负项
  时才返回空电路列表。这仅说明旧版该叶内非空 circuit 路径失效，
  不等于普通入口的其它策略不能证明——coeff、SOS、贪心平方和、
  乘积分解与顺序分类等仍可能给出证明（诊断中的公开例旧版即靠
  product 兜底成立）。200 轮上限不变：测试例 1–2 轮完成，它仍约束
  无解或不收敛搜索。

## 冻结同步

- `descent/frozen.py`：`KERNEL_VERSION` 由 `nt-kernel/quantified-1.7`
  更新为 `nt-kernel/quantified-1.7.1` 并记录理由；`KERNEL_HASHES` 仅
  `descent/proofengine.py` 一项更新为
  `1053d8227101a7b52ff21f9df064570cb6816dd19868dd3516b07c53178e2234`
  （含已归档的 deadline-only 版 `fbf30c92…` 再加符号一行）。其余冻结
  文件、哈希、版本与旧规则登记逐字保留；核验器未改、未移出冻结清单。
- `verify_frozen()` 返回 `[]`（`tests/test_frozen.py` 通过）。

## 调用者预算口径（勿混为一谈）

- `prove_proposition` 缺省 20.0 仅省略参数时生效。统一入口缺省 25.0，
  但传显式预算：顶层 `max(1.0, time_budget-5.0)`（A 级全额）、重试
  `max(1.0, 剩余*0.5)`、引理证明截断至统一剩余 `[0.5, 4.0]`；
  C2 组合余项直接用统一绝对截止。本修复只查引擎自身截止。

## 验证（`python3 -B`，可控单调时钟，无墙钟断言）

- `tests/test_circuit_deadline.py` 共 8 项：乘子间/生成器计数、单组合内
  每 64 beta 截止（24 次自拟例第一项 625 beta、1250 次构造，上界
  600/300）、迟到成功丢弃、原预算路径（省略/有限/`inf`/零）；
  非空电路 `m=1` 分数权重、多负项同轮三电路、同一负项跨两轮、
  公开入口实际命中 circuit（`m=a`，权重 1）——均以
  `proofcheck.verify` 对原题重放；无解返回 `None`，权重改大/改负与
  实数域不合法因子 `m=a` 均被核验器拒绝。
- 变异核对（系统临时目录副本，已删）：仅回滚符号为 `+amount` 时
  4 项非空电路测试失败（空乘子节点、公开规则变 product、多负项为
  `None` 等），时限测试仍通过。
- 定向回归：`tests.test_circuit_deadline tests.test_phase5
  tests.test_whitelist tests.test_entry tests.test_frozen
  tests.test_phase117_replay tests.test_descent` 共 47 项全部通过。
  未跑全库或大样本。

## 影响边界与风险

- 仅改 `_circuit_on` 残差权重一行与冻结钉/版本/理由，另更新测试与本简报；
  接口、缺省预算、核验器、其他策略顺序不变，完全由核验器逐项重放。
- 预期结果变化限于电路路径：原先被 200 轮误加耗尽的通用多项式现可在
  叶内以非空 circuit 证明（公开例在无时限压力下原靠兜底策略成立，
  有限预算下结果可不同）；无解仍拒绝。贪心平方和与电路 200 轮上限
  仍为有限边界，不保证完备；截止为协作式软截止（非抢占），只在检查点
  停（额外至多 63 个 beta 与在途构造）。符号修复使电路搜索按残差
  不变量收敛，两项贡献不可互相归因。
