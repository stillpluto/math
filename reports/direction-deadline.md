# 普通统一入口组合枚举截止修复简报

## 基线与定位

- 工作树 `/Users/pluto/math-dirlimit`，分支 `pluto/fix/dirlimit`，
  基线 `main@8e7ebda59e489cab8f50604bdd6e88010f3e5e87`，开工时工作树干净。
- 调用链：非量化公开入口 `prove_proposition` → `_Engine._try_leaf` →
  `_try_circuit`（依次枚举乘子）→ `_circuit_on`（200 轮内枚举 alpha/beta 组合）。
- 根因：`_try_circuit` 与 `_circuit_on` 全程不查 `_time_left`，故首次越时后
  仍在单个组合内继续枚举，且返回后继续启动后续乘子；与作者复现的
  “4.647s 起单个组合、5.559s 才退、其后仍启多个乘子至 10s 以上”一致。

## 修改（仅 `descent/proofengine.py`）

- `_time_left` 与 `prove_proposition` 签名保持原样（含缺省预算 20.0）；
  不新增 `None` 不限时语义，`inf` 仅是原浮点加法与比较的自然结果。
- `_try_circuit`：生成器产出乘子后、调用 `_circuit_on` 前查截止；每次
  `_circuit_on` 返回后无条件再查（无论返回节点与否），越时立即返回，
  不再推进生成器构造下一乘子；未越时才接受节点。
- `_circuit_on`：每轮、每个负项前、应用单个最佳电路前、以及无负项拟返回
  成功前各查一次；最内层 beta 枚举每 64 次查一次（`tick % 64`），避免对
  常数级小操作逐次查时钟。越时回退原有 `UNKNOWN`，算法与证书格式不变。

## 调用者预算口径（勿混为一谈）

- `prove_proposition` 缺省 `time_budget=20.0`，仅调用者省略参数时生效。
- 统一入口 `prove_unified` 缺省 25.0，但调用本引擎时传显式预算：
  顶层 `max(1.0, time_budget-5.0)`（A 级为全额）、重试 `max(1.0, 剩余*0.5)`、
  引理证明取统一截止剩余并截断至 `[0.5, 4.0]`。
- 统一入口 C2 组合余项直接用 `_Engine(deadline)`，其截止是统一入口的
  绝对截止，到该阶段的剩余随已耗时而变，并非顶层或单次调用的总额。
  本修复只查引擎自身截止，不改变任何调用方的预算口径。

## 验证（`python3 -B`，可控单调时钟，无墙钟断言）

- 新增 `tests/test_circuit_deadline.py`（5 项）：乘子间以生成器计数证明
  越时返回（含返回 `None`）后不再产出下一乘子、迟到节点丢弃、
  拟成功返回前越时丢弃、省略参数/显式有限/`inf` 公开入口正常有证并经
  `descent.proofcheck.verify` 独立重放、零时限回退；以及下述两项强化。
- 单组合内层：自拟 24 次多项式在 nn 域的单个负项一轮内有 625 个 beta
  组合（169 个 alpha），单项构造 1250 次；时钟在第 40 次构造时翻转，
  断言实际 `<600` 次构造、`<300` 次 product 产出（正确中止约 126 次
  构造、65 次产出），不只断言调过时钟，无墙钟依赖。
  变异核对：在系统临时目录的副本中仅移除最内层检查（工作区生产文件
  哈希不变），该测试以 `1250 not less than 600` 明确失败，其余 4 项通过；
  临时副本已删除。
- circuit 成功：经最小真实入口（公开解析/初始域 + `_try_circuit`）对
  自拟小例 `a^2-ab+b^2>=0`（自然数域）取得真实 circuit 节点
  （乘子 `sum_power` 1 次，有效多项式 `a^3+b^3`），以原题
  `proofcheck.verify` 独立重放通过。覆盖范围如实记录：公开入口中同一
  乘子先被 coeff 策略接受、且当前搜索可达的 circuit 成功为该形态，
  不宣称公开入口证书为 circuit 或覆盖非空电路列表情形。
- `python3 -B -m unittest tests.test_circuit_deadline tests.test_phase5
  tests.test_whitelist tests.test_entry`：20 项全部通过。
  环境无 pytest，未安装；未跑全库或大样本（按任务范围）。

## 截止边界与风险

- 这是协作式软截止，不是抢占：最坏在本批次越界后执行至多额外 63 次
  beta 迭代与一次在途电路构造；乘子生成器仅在后置检查通过后才推进，
  其乘积构造本身可能越界，随后由产出后检查拦截且不会进入枚举。
  之后即停并返回 `None`/`UNKNOWN`。
- `_circuit_on` 后 `_try_leaf` 仍可能进入 `_try_product`，但其按因子
  检查截止；未越时路径的枚举顺序与可核验结果不变。
- 未改默认时限、测量程序、核验器、其他策略；新测试只用自拟通用输入，
  无真实题面输入。
