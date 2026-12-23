# 第10题四平方和：主证书解读与有限规范表边界

> 本报告解读预设路线生成的历史证明。当前默认搜索第 10 题为
> `UNKNOWN`，旧证书核验仍通过。见[本轮复测](default-search.md)。

## 结论（先行）

- **原题成立且证书可重放。** 对原串
  `exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n`
  （`domain=natural`，本项目自然数含 0），主证书
  [`kernel-api.json`](../results/four/kernel-api.json)（CLI 版
  [`kernel-cli.json`](../results/four/kernel-cli.json) 与之字节一致）
  经独立复核通过：屏蔽 5 个搜索模块后仅用核验端重放通过，
  专项检查 88/88、相关测试 138/138。归档文件
  [`kernel-summary.json`](../results/four/kernel-summary.json) 中的
  `status` 是封存时的历史值 `proved_local_pending_independent_review`
  （未改动）；顺序是先封存待验、后独立验收，本报告按已验收状态引用。
- **有限守卫表（逐步生成）不是主证明的替代品。** 旧 66 步表从零递归
  到 500 只达 482/501；扩展 1076 步表达 501/501。但对任何有限规范步表，
  `v_descent_gap` 证书都给出无穷多个“最后一步不可达”目标：旧表族起点
  113、扩展表族起点 1793。扩展改变的是有限界内的递归覆盖与族阈值，
  不消除无穷缺口族。
- **1793 是保证族的起点，不是已证最小缺口。** 定向枚举（17,424 对）
  证明 1793 不能由扩展表任何一步产生；501..1792 之间是否存在其他
  单步/递归缺口，本证书不断言（仅知 ≤500 全部递归可达）。
- **方法来源须如实标注：** 证明路线（素数碰撞→平衡递降→双线性商）
  与可信规则由 LLM 在人工指定问题下提供并登记在白名单；B 矩阵、
  碰撞参数等具体参数由程序在规则界内搜索得到，核验器逐系数独立
  重算。平衡界本身是白名单登记的既定通用规则（`qbalance_bound`：
  权重和 ≤4），由核验端逐项判定，不作程序自主发明的表述。本报告
  不声称发明新定理（四平方和是拉格朗日
  定理、B 是欧拉四平方恒等式的一个符号形式）、不声称从零发现全部
  策略，也不声称 Lean 复核（核验是 Python 精确整数重算）。
- **范围：** 仅正对角型 `sum w_i x_i^2`（维数 1..6 的门禁在
  [`qrep_check.py`](../descent/qrep_check.py)）与子形式嵌入规则；
  主证书直接用于权重 `[1,1,1,1]`。7 维权重经 `validate_weights`
  门禁安全返回 `UNKNOWN`（`weights_not_supported(dim=7)`），不证真伪。

## 1. 原式与主证书

原串取自 [`witness_benchmark.py`](../benchmarks/witness_benchmark.py)
中 `MAIN_PROBLEMS` 的第 10 题（`case_id=main-10`）：

```text
goal   = exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n
given  = []
domain = natural        （自然数含 0）
```

入口经语法层隐含全称化后核验的是“对一切自然数 n”的全称命题，
题面字符串本身未被改写；显式 `forall` 改写版仅另列
[`kernel-explicit-api.json`](../results/four/kernel-explicit-api.json)。
证书内核版本 `nt-kernel/qrep-graph-1.4`，图共 12 个节点
（`n0`..`n11`，根 `n11`），请求签名 `all_rep_nat([1,1,1,1])`；
集成细节见 [`form-kernel.md`](form-kernel.md)。关闭 `qrep` 时：
搜索端 `qsearch.prove` 得 `UNKNOWN`，核验端 `qcheck.verify`
拒绝相应证书并抛 `ValueError`（见
[`test_qrep_kernel.py:315`](../tests/test_qrep_kernel.py)）；
当前 CLI 用 `--experimental-qrep` 显式开启该实验。

## 2. 十二节点解读（数学推理逐步）

记 `Q(a,b,c,d)=a²+b²+c²+d²`，权重恒为 `[1,1,1,1]`，`B` 为证书
`n4` 内嵌的整数双线性型。程序搜索到并经
[`qcompose_check.py`](../descent/qcompose_check.py) 逐系数重算的
实际公式为（`u=(a,b,c,d)`，`v=(e,f,g,h)`）：

```text
B0(u,v) = ae + bf + cg + dh
B1(u,v) = be - af + dg - ch
B2(u,v) = ce - ag + bh - df
B3(u,v) = de + cf - ah - bg
λ = (1, 0, 0, 0)，即 B(u,u) = (Q(u), 0, 0, 0)，且 Q(B(u,v)) = Q(u)Q(v)
```

叶节点：

- `n0 zero_rep`：`(0,0,0,0)` 给出 0 的表示（直接重算）。
- `n1 const_rep`：`(1,0,0,0)` 给出 1 的表示。
- `n2 collision_fact`（嵌套规则 `prime_multiple_collision`，E2）：
  变坐标为 `(a,b)`，固定坐标为 `c=1, d=0`（`fixed=[null,null,1,0]`，
  固定部分 `C0=1>0`），阈值 `P0=2`，`small` 仅含
  `p=2, w=(1,1,0,0), k=1`（`Q(w)=2=1·2`）。
  一般素数 `p>2`：在区间 `[0,(p-1)/2]` 上平方映射模 p 单射
  （差分因式 `(x-y)(x+y)` 与素数整除性），故
  `A={x² mod p}` 与 `B={-1-y² mod p}` 各 `(p+1)/2` 元，
  `|A|+|B|=p+1>p` 相交得到 `x,y` 使 `p | x²+y²+1`；
  又 `Q(w) ≤ 2·((p-1)/2)²+1 < p²`（严格上界，核验器逐项检查
  二次上界在阈值后恒正）且 `Q(w)≥1>0`，故 `Q(w)=kp`，
  `1≤k<p`。细则见 [`qcollision_check.py`](../descent/qcollision_check.py)。
- `n3 balance_fact`（E2，仅通用界证书）：权重和 `A=4` 时的对称
  最小余数界，见下“递降两端等号”。该界是白名单登记的既定通用
  规则，由核验端逐项判定（非程序自主发明的界）；证书仅提交参数
  形式接受重算。
- `n4 compose_fact`（E0）：上面 B 的两条恒等式逐系数重算。

中间节点：

- `n9 mul_closed`（←`n4`）：B 取整值且 `Q(B(u,v))=Q(u)Q(v)`，
  故表示数乘法闭合；证书同时给出 `B(u,u)=(Q(u),0,0,0)`。
- `n5 div_quotient`（←`n4`）：设整数 `k>1`、`u≡w (mod k)`。
  B 双线性且系数整数，故 `B_i(u,w)≡B_i(w,w)=λ_i·Q(w) (mod k)`；
  若 `Q(w)=k·n` 则右边被 k 整除，所以商向量 `z=B(u,w)/k`
  仍是整数向量，且
  `Q(z)=Q(B(u,w))/k²=Q(u)Q(w)/k²=k'·n`（当 `Q(u)=k·k'`）。
- `n6 k_not_dvd_prime`：`1<k<p` 时 `k∤p`（素数定义）。

递降与素数表示：

- `n7 strict_descent`（←`n3,n5,n6`）：对素数 `p` 与 `1<k<p`、
  `Q(w)=kp`，取逐分量对称最小余数 `u≡w (mod k)`、`2|u_i|≤k`。
  则 `Q(u)≡Q(w)≡0 (mod k)`，写 `Q(u)=k·k'`。**两端等号都排除：**
  下端 `k'≥1`——`u=0` 将推出每个 `k|w_i`、`k²|kp`、`k|p`，
  与 `k∤p` 矛盾；上端 `k'<k`——`4Q(u)≤A·k²=4k²` 给出
  `Q(u)≤k²`，等号须权重和恰满且（k 偶时）全半
  `2|u_i|=k`，此时可推出 `k²|Q(w)=kp`、即 `k|p`，同样矛盾；
  k 奇时逐分量 `2|u_i|≤k-1` 直接严格。于是 `1≤k'<k`，
  再经 `n5` 的整除商得整数 `z` 且 `Q(z)=k'·p`。
- `n8 prime_rep`（←`n2,n7`）：对 k 强归纳。碰撞给出某个
  `1≤k<p` 的起点；`k=1` 即碰撞见证本身；`k>1` 用递降得到
  更小的 `k'<k`，对 `k'` 用归纳假设。良序保证有限步停在 1，
  故每个素数 p 都有整数表示。

全称与回域：

- `n10 all_rep_int`（←`n0,n1,n8,n9`）：对自然数 n 强归纳：
  0、1 为基例；n 为素数用 `n8`；n 合数写 `n=a·b`
  （`2≤a,b<n`），归纳见证 `u,v` 经 B 复合得 `Q(B(u,v))=a·b=n`。
  见证为整数向量，被表示的 n 始终是自然数。
- `n11 sign_return`（←`n10`）：逐坐标取绝对值，
  `Q` 只依赖平方且权重为正，整数见证回到自然数域。

## 3. 复现

```sh
tmp=$(mktemp -d)
python3 -B -m descent prove 'exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n' --domain natural --experimental-qrep --proof "$tmp/experimental.json"
python3 -B -m descent verify 'exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n' "$tmp/experimental.json" --domain natural
python3 -B -m unittest tests.test_qrep_kernel tests.test_frozen tests.test_whitelist tests.test_quantified
PYTHONHASHSEED=0 timeout 600 python3 -B -m benchmarks.guarded_comparison --verify results/four/comparison.json
```

## 4. 旧表与扩表：单步与从零递归（同口径对照）

两种“可达”不可混：**单步**问任一旧表示（抽象存在）能否走最后一
步；**递归**问从零解沿表内分支真实生成的见证能否到达。统一入口
[`guarded_comparison.py`](../benchmarks/guarded_comparison.py) 的
紧凑归档为 [`comparison.json`](../results/four/comparison.json)
（含两表完整 `v_descent_gap` 证书、输入哈希与绑定对账）。

| 口径（bound=500） | 旧表 66 步 | 扩展表 1076 步 |
|---|---:|---:|
| 从 0 递归（奇） | 234/250 | 250/250 |
| 从 0 递归（偶） | 248/251 | 251/251 |
| 合计 | 482/501 | 501/501 |
| 其中仅递归失败 | 14（奇 11、偶 3） | 0 |
| 其中单步即失败 | 5（奇数 113,241,369,449,497） | 0 |

扩展表由 [`guarded_feedback.py`](../benchmarks/guarded_feedback.py)
以 `translation_bound=2, bases_per_k=3` 生成（1072 守卫分支 +
4 个基变换：K=2 三个互异 A、K=4 一个 A）：有限界内它补齐了旧表的
单步洞（例如 449 的两个前驱处旧表无分支命中、扩展后有分支命中，
见 [`feedback_summary.md`](../results/four/feedback_summary.md)），
也补齐递归洞。但“到 500 全达”只是有限诊断，不是全称结论。

## 5. 17,424 对为何排除 1793

扩展表的 `v_descent_gap` 证书参数为 `t_min=4, Lodd=1, q0=7`：
`M = 1 + 4^T·(7+8j)`（`T≥4, j≥0`）皆最后一步不可达，首元素
`1+4⁴·7 = 1793`。定向枚举只查这一个整数：

- `(1793-r) mod K ≠ 0` 的 266 步无整数前驱，直接排除；
- 活动步 810 步（`(K,r)=(2,1)` 的 642 步需前驱 `n=896`，
  `(K,r)=(4,1)` 的 168 步需 `n=448`）；
- 非负有序前驱表示共 24 个（n=896）与 12 个（n=448）；
- 逐对检验 `2u·w = δ`（规范步必要条件）与直接计算
  `Q(Aw+c)=1793`，共 `642·24 + 168·12 = 17,424` 对，
  满足者均为 0。

任一步要产生 1793 必须在上述对中出现，故 1793 单步不可达；
证书把同一论证提升为整族（任意 T≥4、j≥0）。**族起点不等于
最小缺口：** 证书只覆盖 `M-1 = 4^T·奇数且奇部 ≡7 (mod 8)` 的数，
1793 之前未被此族覆盖的整数（尤其 501..1792）是否也有单步/
递归缺口未由本证书断言。“到 500 全达”是另一路有限递归证据，
与族起点是两个不同命题。旧表族起点 113 恰落在 500 内首个单步
缺口处是全区间分类的附加事实，不能从证书族本身推出。

## 6. 规范有限表的推导与边界

设有限步表每步为规范步 `(K,r,A,c)`（`2≤K`，`0≤r<K`，整数矩阵
满足 `AᵀA=K·I`；输出符号/重排先吸收进 A、c）。任一步作用于
`Q(w)=n` 若产生 `M=Kn+r`，展开
`Q(Aw+c)=KQ(w)+2u·w+Q(c)`（`u=Aᵀc`）得必要条件
`2u·w = δ := r-Q(c)`。取 `Lodd` 为各 K 奇部之 lcm，
`q0∈{1,3,5,7}` 使 `Lodd·q0≡7 (mod 8)`，
`T0 = max(1, max ceil(v2(K_i)/2), max_{r_i=1,δ_i≠0}(v2(δ_i)+1))`。
则 `M=1+4^T·Lodd·(q0+8j)`（`T≥T0`）不可达：此时只有 `r=1` 步
可能活动；记 `v=Aw` 有 `Q(v)=M-1`（与 K 无关）；
“四平方和 ≡0 (mod 8) ⇒ 各分量偶”的下降引理每用一次需要当前
2-赋值至少 3 且使其降 2，故 `v2=2T` 至多强制 `2^{T-1}|v`
（阈值差一不可省），再由 `T≥v2(δ_i)+1` 与 `δ_i=0` 时的删坐标
三平方模 8 无解分别排除两类步。完整归档与重放见
[`four-gap.md`](four-gap.md) 与 [`gap-old.json`](../results/four/gap-old.json)；
守卫交集/单守卫状态图则见 [`four-closure.md`](four-closure.md)。

边界（本推导明确不覆盖）：

- 只排除**最后一步**从任意旧表示出发的产生；直接表示、表外构造、
  下降存在性证明（§2 的主证书正是非“从基例正向生成有限表”的路线）
  均不受影响；原题真伪不由此判定。
- 对象须能规范化为有限仿射缩放步：非规范 r、非仿射平移、
  非对角目标、多方程组在核验器中直接 `unsupported`；
  仅靠自然数非负性的障碍不在整数环 `v` 论证内。
- 映射依赖 n、守卫含 n 的二次状态、无限状态/随深度变化的映射、
  任意重选旧表示等逃逸口不在定理内（见 four-closure 报告 §5）。
- 程序另有资源限额（如本树步数上限 2048、有限枚举上限），超限
  只报 `UNKNOWN`，不产生证书、也不反向证明无障碍。

## 7. 反馈消融的真实结果

[`feedback_lifts.json`](../results/four/feedback_lifts.json) 的三模式
全量枚举（每模式 120s、平移硬限 8192）给出干净消融：

| 模式 | 分支 | 条件数 | feedback 计分 | 状态 |
|---|---:|---:|---:|---|
| 基线（归档复用） | 64 | 60 | — | complete |
| 扩展无反馈 | 1072 | 886 | 0 | complete |
| 扩展有反馈 | 1072 | 886 | 3692（deferred 0） | complete |

有/无反馈的分支集合完全相同：完整枚举下反馈只是排序信号，
不改变结果集合；14s 截断探针中反馈缓冲反而降低原始产量
（一次运行 118 vs 166）而有限覆盖同为 250/250（墙钟有波动），
故**未证得提速**，截断数据只记 `truncated/deferred`、不作排除。
真正带来变化的是扩展本身（小平移 `translation_bound=2` 与
同倍率多基 `bases_per_k=3`）：实际单步奇数旧 245/250→扩展
250/250；模 128 局部必要条件消除唯一奇数缺口类 113
（[`feedback_summary.md`](../results/four/feedback_summary.md)）；
但同一无穷族现象仍在（族起点 113→1793，T0 由 2 升至 4——
较大平移的 δ 引入更高 2-赋值）。

## 8. 证据索引

- 主证书与摘要：[`kernel-api.json`](../results/four/kernel-api.json)、
  [`kernel-cli.json`](../results/four/kernel-cli.json)（字节一致）、
  [`kernel-summary.json`](../results/four/kernel-summary.json)、
  [`form-kernel.md`](form-kernel.md)（集成与冻结细节）。
- 旧/新表对照与缺口证书：[`comparison.json`](../results/four/comparison.json)、
  [`guarded_comparison.py`](../benchmarks/guarded_comparison.py)、
  [`four-gap.md`](four-gap.md)、[`feedback_summary.md`](../results/four/feedback_summary.md)。
- 核验器与规则登记：[`qrep_check.py`](../descent/qrep_check.py)、
  [`qcompose_check.py`](../descent/qcompose_check.py)、
  [`qcollision_check.py`](../descent/qcollision_check.py)、
  [`qbalance_check.py`](../descent/qbalance_check.py)、
  [`whitelist.py`](../descent/whitelist.py)、
  [`frozen.py`](../descent/frozen.py)。

## 附：第一轮回归与盲测迁移（如实记录）

18 题回归（[`regression/summary.json`](../results/four/regression/summary.json)，
证书在 [`regression/certs/`](../results/four/regression/certs/)）：13 题
`PROVED`（第 1、10 题与 rec/inv 组真题，含第 10 题 API 与 CLI 两份
证书）；第 9 题与 inv-d 为真题但 `UNKNOWN`（见证预算内未决）；
inv-i、inv-j、inv-k 3 道假题同为 `UNKNOWN`（搜索失败不构成反例，
本轮无一被误证）。该归档是在既有冻结基线上的回归复测，不是新能力
的独立证据。

8 题盲测迁移（输入
[`four_holdout.json`](../benchmarks/four_holdout.json)，答案键
[`holdout_key.json`](../results/four/holdout_key.json)，说明
[`four-holdout.md`](four-holdout.md)）：8 题中真 6、假 2。
基线树与最终树结论逐题相同（[`scoring.json`](../results/four/transfer/scoring.json)、
[`transfer/summary.json`](../results/four/transfer/summary.json)）：
均为 **2 PROVED / 0 DISPROVED / 6 UNKNOWN，误判 0**；
`diff` 里每题 `changed=false`。两题 `PROVED`（fh-01、fh-04，
证书见 [`transfer/certs/baseline/`](../results/four/transfer/certs/baseline/)
与 [`transfer/certs/final/`](../results/four/transfer/certs/final/)）
由既有 `recursive_witness` 路线证出，8 题均未进入 `qrep` 适用范围，
故**不能声称盲测增益**：新旧一致正是“本轮方法对这批题无增量”的
直接证据。

**勘误（fh-02 参考说明）：** 根应为 `x` 与 `3yz-x`；参数
`a0=a1=1`，严格递增从 `a1` 开始，递推维持
`1≤a_{k-2}≤a_{k-1}<a_k`。此勘误只修正参考说明文字，不改变题面、
真值与评分（两树对 fh-02 均为 `UNKNOWN`，计分不变）。
