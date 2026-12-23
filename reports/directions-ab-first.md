# 方向实验 A/B 首轮独立正式评分

评分对象：已封存首轮测量 `results/directions/trials/{a,b}/{default,off,ablation,on}`。
A 为一般迁移组、B 为多步压力组，分别评分、分别报告，不合并为一场盲测。
本报告不载题面、系数、键论证或特定结论表达式；逐题状态与签名散列见
`results/directions/trials/{a,b}/score.json`。两批原始记录未作任何修改；
自本轮起 A/B 仅作回归，不得再据此调参或定向补题。

## 1. 冻结口径（评判先于看分）

- 组序：`bb901e2 default`（基线引擎）→ 冻结实现 `off`（directions=False）
  → `ablation`（仅局部动作 directions=True, compose=False）
  → `on`（完整组合 directions=True, compose=True）。每题入口
  `qsearch.prove(..., qrep=False)`，5 秒及原有计数预算，单进程逐题，
  `PYTHONHASHSEED=0`，每组每题一次，不按分数换代码或重选。
- 强增解定义：旧默认/关闭/仅局部均未解、开启已解；最终证书实际使用
  新生成非平凡中间命题（替换干预敏感，排除前提/目标同义与简单重述）；
  差异在单机串行同预算复跑与改名扰动下可复现。预算单独扩大只作补充对照。
- 新增题另核：非平凡性、证书具体依赖、替换干预、改名/正比例缩放/
  无关前提扰动、两轮串行同预算重跑；与开发样例、A/B 之间查重
  （换名、比例缩放、同核心知识）；有无可不用而多写的新步骤。
- 保留为默认的初步门槛：跨至少两种结构、两道以上独立未见题强证据、
  零误判、已解题无可复现退化、开销受控、专项与历史回归及独立审查通过。

## 2. 输入固定与代码来源（独立复算）

| 资产 | SHA-256（复算） | 与授权值 |
|---|---|---|
| A 题面 `math-dirblind/benchmarks/dir_sealed_a.json` | `96e599cc…57c` | 一致 |
| A 键 `math-dirblind/results/directions/sealed_a_key.json` | `57a548a9…580a` | 一致 |
| B 题面 `math-dirtransfer/benchmarks/dir_sealed_b.json` | `8f444a1c…ae65` | 一致 |
| B 键 `math-dirtransfer/results/directions/sealed_b_key.json` | `ff1df1d3…14d9` | 一致 |
| 开发集 `math-dirbench/benchmarks/dir_development.json` | `01c53019…acc9`（22 题） | 记录值 |
| 8 份 `summary.json` | 与任务授权散列表逐一相等 | 一致 |

- 测量器散列与每组 summary 的 code 块一致：
  `direction_benchmark.py=b2a490a0…be0e`、`four_transfer.py=d3697f9c…4344`。
- 代码来源：四组 target head 均为 `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`；
  default 快照（基线 `/Users/pluto/math`）111 个 `descent/*.py`、off/ablation/on
  快照（冻结实验树 `/Users/pluto/math-directions`）112 个（多方向模块），
  逐文件与现树比对 111/111、112/112 全部相等，无缺失、无额外文件。
  即首轮实测代码与现冻结树一致。manifest 环境均为
  `PYTHONHASHSEED=0, PYTHONDONTWRITEBYTECODE=1`，退出码全 0。
- 题面一致性：8 组 summary 内嵌题面（goal/given/domain）与封存题面逐题
  全等，8 组 × 24/24；两批各 24 题、键 id 集合与题面集合相等。

## 3. 证书独立重放与键匹配（基线内核 `qrep=False`）

全部正式证书用基线引擎 `/Users/pluto/math` 的
`descent.qcheck.verify(goal, cert, given=封存题面 given, domain=封存域, qrep=False)`
对原题重放：A 组 14/14/14/16、B 组同构，合计 **116/116 通过**；
无缺证书、无拒绝。重跑中新证 20/20 同样通过。

| 批次 | 组 | PROVED | DISPROVED | UNKNOWN | 与键一致（已解） | 误判 |
|---|---|---|---|---|---|---|
| A | default / off / ablation | 8 | 6 | 10 | 14 | 0 |
| A | **on** | **10** | 6 | 8 | **16** | 0 |
| B | default / off / ablation | 8 | 6 | 10 | 14 | 0 |
| B | **on** | **10** | 6 | 8 | **16** | 0 |

转移形态两批完全同构：8 题四组全 PROVED、6 题四组全 DISPROVED、
8 题四组全 UNKNOWN、2 题仅 on 由 UNKNOWN→PROVED。无已解退化、
无 PROVED 与 DISPROVED 相互矛盾。下面单列这 4 道“仅 on 解出”的题。

## 4. 新增题深核（非平凡依赖、干预、串行复跑与扰动）

每题在冻结实验树单进程串行复跑（`qsearch.prove`，5 秒，`qrep=False`，
`PYTHONHASHSEED=0`）：原题 on 两轮、off、ablation、off-20 秒补充对照、
改名、改名+无关前提、改名+正比例×3、改名+缩放+无关前提（sb-01 另试 ×2、
未改名缩放）。缩放为每 goal 原子多项式同乘正数经重解析验证；无关前提为
一条新变量 `>=0` 前提。证书干预：逐 cut 改公式系数、把 cut 证明替换为
`assumption(0)`、把下游对该 cut 事实的非零引用置零——三类干预对每个
cut 均被基线核验拒绝（共 6/9/9/15 次）。

| 题 | on 实际使用（来源） | 证书 cut | 干预 | 串行两轮 | 改名 | +无关前提 | 正比例缩放 | off(5s/20s)、ablation |
|---|---|---|---|---|---|---|---|---|
| A sa-08 | product_sign ×2 | 2（均 product_order，下游真依赖） | 6/6 拒 | 已解×2 | 已解 | 已解 | 已解×2 | 均未解 |
| A sa-13 | product_sign ×1 | 3（2 普通 And 投影 + 1 product_order，均下游依赖） | 9/9 拒 | 已解×2 | 已解 | 已解 | **未解（×3 改名/未改名）** | 均未解 |
| B sb-01 | product_sign ×1 | 3（2 普通 And 投影 + 1 product_order） | 9/9 拒 | 已解×2 | 已解 | **未解** | **未解（×2、×3）** | 均未解 |
| B sb-15 | eq_multiple ×1 + product_sign ×2 | 5（2 And 投影 + 2 product_order + 1 eq_combination） | 15/15 拒 | 已解×2 | 已解 | 已解 | 结果已解，但仅用 product_sign（eq 步消失） | 均未解 |

要点：

- 非平凡性：全部方向 cut 公式与任一给定前提、与目标均不等式；
  非 `assumption` 直证，下游 `then` 对 cut 事实有非零依赖。
  方向 cut 的 `cuts_tried` 与 `used_count` 逐题相等，最终证书无
  写而不用（死）的方向步骤；其余 And 投影 cut 为普通分解步骤，
  同样被下游依赖与干预拒绝所证实。
- 按冻结强证据定义（消融差异 + 实际非平凡 cut + 干预敏感 +
  两轮串行复跑 + 改名复现）：**4 题均成立**，且 off 扩大至 20 秒
  补充对照仍未解（均在 <0.5 秒内耗尽），不是靠加大预算事后选中。
- 按更严扰动稳健性：sa-08 全维度通过；sb-15 结果通过但机制漂移
  （缩放后找到纯 product 路径，说明 eq 步在原证书中实际被用、
  但对命题本身并非必需）；sa-13 对正比例缩放脆弱、sb-01 对缩放
  与无关前提双脆弱。诊断：sb-01 缩放后候选数由 30 膨胀至 179、
  cuts_tried 15 且全失败；sa-13 缩放后 13 候选全失败。原题计数
  未触发候选用尽式截断，缩放/加噪声前提改变了候选排序与池截断。

## 5. 查重、近迁移与“数量相同”核查

以公式规范形（变量按排序名重编号、每原子多项式按正 gcd 归一，
对换名与正比例缩放不变）与结构形状双签名比对开发集 22 题、A 24、B 24：

- 精确重复、换名重复、换名+缩放重复：跨集与集内均为 **0**；
  4 道新增题与开发集、与另一批均无规范形或形状碰撞，proof 骨架互异。
- 集内仅有非新增题的同形状对（A 一对、B 一对，规范形不同、状态一致），
  属题型形状复用而非同题重复。
- 近迁移判定：sa-13、sb-01 的单 product_sign 组合为近迁移
  （新颖处在量词/蕴含或正域嵌入）；sa-08 为两步 product 组合在
  实数全称-蕴含结构中的新嵌入；sb-15 原证书的 eq+product 双源
  组合为新结构（但见第 4 节缩放下 eq 可替换性）。
- 两批新增数同为 +2：转移分布同构源于两批同为 24 题（键真值 16/8）
  且同含 2 道可由 product_sign 组合命中的未解题；新增题的族标签、
  域、形状、证书骨架两两不同，证书各自独立重放通过。故此为
  **计数层巧合 + 共用机制命中**，非同源复制、非评分错误。
  不能拿更大预算或事后挑选凑数：off-20 与 ablation 对 4 题均为未解。

## 6. 难度、未解粗因与性能开销

- 难度（按键族聚合）：A 的平方型（1/4）与复合逻辑（2/4）最难、
  product_signs 家族基线 0/2→on 1/2；B 多个家族两组同为 0 解
  （含整数因子对、全称平方和下界），仅乘积/序、平方恒等两家族新增。
  不按分数建议定向补题；A/B 此后仅回归。
- 未解粗因（on 组各 8 题）：无超时（stats_time>5 与 timed_out 均为 0，
  最大 stats 时间 B-on 2.06 秒）；节点预算拒绝 0；其中 5 题方向候选
  生成为空（no_candidates）、3 题生成候选但回溯未闭合；节点中位数
  A 26.5 / B 31（off 仅 3 / 4）。即未解主因为搜索耗尽而非预算截断。
- 开销（summary 总耗时）：A default 3.808 / off 4.562 / ablation 4.764 /
  on 6.940（on/default ×1.82）；B 6.978 / 7.140 / 7.187 / 16.175
  （×2.32）。方向候选核验本身仅 0.078 / 0.218 秒，额外时间主要来自
  cut 子树搜索节点扩张。原批开销受控（无超时），但缩放扰动下候选
  膨胀显示开销稳健性未建立。

## 7. 门槛评估与结论（评分方意见，供 lead 决策）

- 数值门槛形式满足：按冻结定义强证据 4 题，跨两种来源
  （product_sign 四例、eq_multiple 一例）与四种结构/族；
  零误判、无可复现退化。严格扰动稳健者仅 sa-08 完全通过、
  sb-15 结果通过（机制漂移）。
- 专项回归：冻结实验树 `tests.test_qdirection` 本次复跑 31/31 通过。
  历史全量回归不在授权资产内，未跑（未验证，不据此宣称通过）。
- 评分意见：**保留为显式 opt-in 实验，不翻转为默认**。理由是
  “实际依赖、消融差异、时间与复现都成立才计强增解”的严格读法下，
  sa-13/sb-01 的正比例（及无关前提）复现不成立，且第二结构仅由
  sb-15 原证书的 eq 步支撑、缩放后消失。须先修复缩放/无关前提下
  候选池膨胀与排序截断，并在新的未见批次（不得用 A/B）复验后，
  再按冻结门槛议默认启用。无收益的失败维度如实记录于
  `score.json` 的 `gate_assessment` 与逐题 `perturbation` 字段。

## 8. 边界与风险

- 扰动复验仅覆盖 4 道新增题（按协议），非全部 on 已解题；
  无关前提与缩放各为单一构型（一条新变量前提、×3 为主）。
- 结论仅适用于本机串行、`bb901e2` 基线 + 冻结实验树、5 秒预算；
  更换机器时序或预算可能改变候选截断行为（sb-01 已示脆弱）。
- 本评分不改原始输出、题目、引擎；交付文件只有本报告与两份
  `score.json`，其余探针在系统临时目录。Git 未提交。

## 9. 可复验命令（概要，评分探针原文在系统临时目录 `scoreab23/`）

```sh
# 1) 散列核对
shasum -a 256 /Users/pluto/math-dirblind/benchmarks/dir_sealed_a.json \
  /Users/pluto/math-dirblind/results/directions/sealed_a_key.json \
  /Users/pluto/math-dirtransfer/benchmarks/dir_sealed_b.json \
  /Users/pluto/math-dirtransfer/results/directions/sealed_b_key.json \
  results/directions/trials/{a,b}/{default,off,ablation,on}/summary.json

# 2) 基线独立重放（在 /Users/pluto/math，逐题以封存题面代入）
PYTHONPATH=/Users/pluto/math PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 \
  python3 -B -c "from descent.qcheck import verify; \
  print(verify(goal, cert, given='; '.join(given), domain=domain, qrep=False))"

# 3) 新增题串行复跑（在 /Users/pluto/math-directions，单进程逐跑）
PYTHONPATH=/Users/pluto/math-directions PYTHONHASHSEED=0 python3 -B runner.py
# runner 内: qsearch.prove(goal, given=given_text, domain=domain,
#   time_budget=5.0, qrep=False, directions=True/False, directions_compose=True/False)
# 证书再以命令 2 的基线核验复核。

# 4) 专项回归
cd /Users/pluto/math-directions && PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 \
  python3 -B -m unittest tests.test_qdirection -v   # 31 tests OK
```

交付：`reports/directions-ab-first.md`（本文件）、
`results/directions/trials/a/score.json`、`results/directions/trials/b/score.json`。
