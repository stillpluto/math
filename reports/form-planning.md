# 表示事实规划器（第二轮）：多路径搜索、原子拆分与外部原式验题

## 结论

本报告记录预设表示法实验。规划器能回溯选取子形式、基例和局部参数，
直接路线的关键中间目标已由代码指定。当前默认搜索已关闭该实验，
见[默认搜索复测](default-search.md)。整题闭合 3 例（直接路线 1、子形式
嵌入路线 2）、子结论闭合 10 例，严格分开计数；15 项消融反测
全数被核验器拒绝。`[1,1,1,1]` 全称题面直接闭合，`[1,1,1,1,1]`
与 `[2,1,1,1,1]` 经嵌入 `[1,1,1,1]` 子形式闭合——同一规划器在
不同输入上实际改选路线（见下表）。

## 原子规则（每步可单独验证/复用）

结论均为签名 `(名称, 形式权重[, m])`，跨形式混用即被拒：

| 规则 | 前提 | 初等依据 |
|---|---|---|
| `compose_fact(W)` | 无（叶） | qcompose 证书经其核验器重算 Q(B(x,y))=Q(x)Q(y)、B_i(x,x)=λ_iQ(x) |
| `mul_closed(W)` | compose | 双线性→乘法闭合：B(x,y) 整数值且 Q(B(x,y))=Q(x)Q(y) |
| `div_quotient(W)` | compose | 双线性→整除商：重算对角/反对称系数，B(u,w)≡B(w,w)=λQ(w) (mod k)，商式 Q(z)=k′n |
| `balance_fact(W)` | 无（叶） | 仅 `kind=qbalance_bound` 通用界（sum≤4）；`qbalance_instance` 实例冒充一律拒绝 |
| `k_not_dvd_prime` | 无（原子） | 素数定义：正因子恰 1、p，故 1<k<p ⇒ k∤p |
| `strict_descent(W)` | balance+div+k∤p | 缩小+整除商→严格下降：k∤p 满足 balance 前提，1≤k′<k 保持，z 给出 Q(z)=k′p |
| `collision_fact(W)` | 无（叶） | qcollision 全素数 pair 证书重放 |
| `prime_rep(W)` | collision+strict_descent | 起始+严格下降→素数表示：对 k 强归纳，k=1 基例、k>1 步降 |
| `embed_nat/int/prime` | 子形式同目标 | 映射单射、逐项权重相等、维数严格更小；其余坐标置零，Q 大小形式相等 |
| `zero_rep`/`const_rep(W,m)` | 无 | 零向量与小常数见证 Q(w)=m 直接重算（基例） |
| `all_rep_int(W)` | const(0)+const(1)+prime+mul_closed | 正整数强归纳（基例 0/1、素数分支、合数因子严格更小复合）；语义为 ∀n∈N ∃z∈Z^d Q(z)=n：被表示者 n 是自然数，整数向量 z 只是见证（int 指见证域） |
| `sign_return(W)` | all_rep_int | 逐坐标绝对值回域（Q 只依赖平方，权重正） |

归纳模式（prime/all_rep_int）与 `k_not_dvd_prime` 是核验器内置
推理规则：其数学正当性在 `qrep_check` 文档写明，前提签名逐项
核对，但规则本身不由有限实例证明——接入主入口前需 lead 确认
白名单归属（本阶段不签发主入口 PROVED）。

## 多路径与能力开关证据

`benchmarks/form_planning.py`（产物 `results/four/plan-benchmark.json`，
闭合图原件 `plan-1111-full.json`、`plan-11111-embed.json`）：

| 案例 | 路线/结果 |
|---|---|
| full `[1,1,1,1]` | 直接路线闭合（sign_return←all_rep_int←prime+mul_closed），无 embed |
| full `[1,1,1,1,1]` | 直接路线缺通用 balance 界 → 回溯至 `embed_int`（映射 [0,1,2,3]）闭合 |
| 同上禁 `embed` 能力 | 失败 `balance_instance_not_generic`（真实差异） |
| full `[2,1,1,1,1]` | `embed_int` 映射 [1,2,3,4]（自动选坐标置换）闭合 |
| sub `prime_rep_int` `[1]*5` | `embed_prime` 闭合 |
| sub `prime_rep_int` `[1,1,1,1]` 禁 `range_lemma` | 失败 `range_lemma_disabled` |
| sub `rep_const_2` `[2,2]` | `direct` 枚举或 `trivial` 均可；皆禁则失败 |

计数（分开报告，不把子请求报成整题）：**整题 full_closed=3、
full_failed=5**（含同输入禁嵌入的消融案例）；**子结论
sub_closed=10、sub_failed=4**。失败均为模板族内缺叶的信息性
负结果（collision/compose 缺失、instance 不冒充通用界、基例
缺失），不作数学不存在结论。

## 接口

```python
from descent.qrep_search import discover
from descent.qrep_check import verify, verify_goal

# 子结论请求（可独立复用，不作整题主张）
discover(weights, request='prime_rep_int')        # 或 compose/collision_all/
# balance_bound/mul_closed/div_quotient/strict_descent/k_not_dvd_prime/
# all_rep_int/rep_const_<m>；request 亦可为 (name, weights[, m])

# 整题：必须给原式（文本 goal/given，或 goal_ast/given_ast）
discover(weights, goal='forall n exists a b c d. a^2+b^2+c^2+d^2=n')

# 外部原式验整题（强制整题请求；禁止自证题面）
verify_goal(goal_ast, given_asts, domain, cert) -> bool
# goal_ast/given_asts 元素可为 AST 对象或 JSON；与 cert 内嵌原式
# 逐项完全一致、domain 同为 'natural' 才通过；子结论证书降格拒绝。
# 支持主入口全称量词包裹与顶层蕴含 (Imp) 包裹的 AST。

# 预算/能力：capabilities={'compose','collision','balance','embed',
#   'direct','trivial','zero','range_lemma'} 可子集禁用；
# time_budget_s/leaf_time_budget_s/compose_max_nodes/
# collision_max_candidates/balance_max_candidates/max_nodes/
# embed_max_attempts/direct_max_m/direct_max_candidates
# supplied={'compose'|'collision'|'balance_bound': 证书或 {权重tuple: 证书}}
```

`verify(weights, cert)` 仅凭 cert 内嵌原式自检（子结论/内部重放）；
`verify_goal` 是整题的外部验题入口。严格类型：weights/m/version/
映射/依赖 id 的 bool、浮点一律拒绝；version 须为真整数 2。

## 复现

```
PYTHONHASHSEED=0 python3 -B -m benchmarks.form_planning --out "$(mktemp -d)/plan-benchmark.json"
python3 -m unittest tests.test_qrep   # 29 tests OK
```

## 自动搜索与人为预设边界

原报告低估了代码预设的范围。[`_candidates`](../descent/qrep_search.py)
为直接路线指定了先证素数可表示、再用乘法闭合推广的思路，还为素数情形
指定了初始倍数和严格递降。把这些步骤拆成可逐一核验的节点，仍然保留了
解题方向。第 10 题只能计为预设路线下的证明。

程序负责搜索双线性恒等式、碰撞参数和小常数见证，也会枚举嵌入映射。
其他权重通过补零嵌入同一个四平方子形式，只能说明嵌入有效。

## 风险

- 规划失败缓存（同一 discover 内）以首个根因为 reason；叶搜索
  时间片随 deadline 收缩，极端预算下同一输入结果可因时限不同而
  异（均如实返回 None 或经核验的图，不影响核验器）；嵌入尝试以
  `embed_max_attempts` 按结论计，`supplied` 单证书按目标形式逐一
  复验（collision 证书本身不带 weights，靠复验区分形式）。
- 只支持 natural 域 `∀param ∃x Q(x)=param` 形状及参数下界 given；
  整数/正整数域、其他给定前提、多参数题面如实返回 None。
- 六个叶快照（qcompose/qbalance/qcollision 的 search/check）已按
  原相对路径从三棵源树刷新并逐一核对 sha256 一致后冻结在本树；
  本轮未改动这些依赖文件。
