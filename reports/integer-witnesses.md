# 整数见证验收报告：冻结样本四组对照

## 结论

- 集成组：完整题1与迁移真题 5/6 已证（仅 mig-div-3 未证），假目标 1 个被反例否定、1 个未被证出；佩尔题与四平方和题仍 UNKNOWN。
- 增益归因：只开线性模块解题1，只开联合模块解迁移非线性题1，集成后两者同时保留；冻结预算内其余题目与基线相同、无核验失败。小预算调度回归一例已修复并复测通过（见「调度回归小测」）。
- 题1是开发探针，不声称盲测，不外推到未见命题。

## 样本与四组结果

样本共 11 题：主组 3 题（裴蜀定理、佩尔方程、四平方和定理）、迁移真题 6 题（整除/线性组合 3、非线性联合存在 3）、假目标对照 2 题。四组为基线（91ede90）、只开联合与只开线性（开发期消融快照，分别隔离两模块贡献）、集成（两模块同时启用）。括号内为「候选数/节点数」；主组另行运行实际 CLI 入口，结果与 API 逐组相同（集成组题1 CLI 亦 PROVED）。

| 题目 | 基线 | 只开联合 | 只开线性 | 集成（最终） | 集成搜索耗时 |
|---|---|---|---|---|---|
| main-01 裴蜀 | UNKNOWN (96/209) | UNKNOWN (96/209) | PROVED (6/71) | PROVED (6/71) | 5.615s |
| main-09 佩尔 | UNKNOWN (96/1403) | UNKNOWN (96/1371) | UNKNOWN (96/1403) | UNKNOWN (96/1371) | 2.384s |
| main-10 四平方和 | UNKNOWN (96/10) | UNKNOWN (96/10) | UNKNOWN (96/10) | UNKNOWN (96/10) | 0.027s |
| mig-div-1 | PROVED (1/3) | PROVED (1/3) | PROVED (1/9) | PROVED (1/9) | 0.386s |
| mig-div-2 | PROVED (0/3) | PROVED (0/3) | PROVED (0/3) | PROVED (0/3) | 0.023s |
| mig-div-3 | UNKNOWN (96/17) | UNKNOWN (96/17) | UNKNOWN (96/98) | UNKNOWN (96/98) | 0.551s |
| mig-nonlin-1 | UNKNOWN (30/5) | PROVED (2/2) | UNKNOWN (30/5) | PROVED (2/2) | 0.022s |
| mig-nonlin-2 | PROVED (56/11) | PROVED (56/11) | PROVED (56/11) | PROVED (56/11) | 0.029s |
| mig-nonlin-3 | PROVED (30/8) | PROVED (30/8) | PROVED (30/8) | PROVED (30/8) | 0.026s |
| mig-false-1 | DISPROVED (0/1) | DISPROVED (0/1) | DISPROVED (0/1) | DISPROVED (0/1) | 0.037s |
| mig-false-2 | UNKNOWN (13/1) | UNKNOWN (13/1) | UNKNOWN (47/47) | UNKNOWN (47/47) | 0.051s |

搜索耗时为该组结果中 `qsearch.prove` 的进程内计时（stats.time，单次运行样本，不含子进程启动与核验），四组合计依次 3.40s、3.28s、6.40s、9.15s，后两组较高主要来自题1的欧几里得事实构造。紧凑的四组原始数据归档见 [results/integer-witnesses/summary.json](../results/integer-witnesses/summary.json)。
四组 problems 均为空；PROVED/DISPROVED/UNKNOWN 数依次为 4/1/6、5/1/5、5/1/5、6/1/4。UNKNOWN 仅表示当前预算与构造语言内未能确定结论，不表示命题为假。

## 复现与固定预算

```text
PYTHONHASHSEED=0 python3 -B -m benchmarks.witness_benchmark --suite all --out <新建空目录>
```

驱动见 [benchmarks/witness_benchmark.py](../benchmarks/witness_benchmark.py)（输出目录须新建/空，结果写入其 `summary.json` 与 `certs/`）。固定预算为库默认（调用不传参）：时间 10s、节点 2048、见证候选 96、每个存在节点 48、每个量词子树 256。题1核验方式：API 与 CLI 两入口各生成证书，每张以新进程按原公式/给定条件/域调用 CLI verify 重放，仅结论与证书类型配对且 verify 通过才记 PROVED；集成组题1两张证书规则统计相同（euclid_facts 4、divides_intro 2、eq_combination 4、exists_intro 6 等），见证含义见下。归档证书 [results/integer-witnesses/bezout.json](../results/integer-witnesses/bezout.json) 可在仓库根目录直接重放：

```text
PYTHONHASHSEED=0 python3 -B -m descent verify '((exists x: exists y: a*x+b*y=c) => gcd(a,b)|c) ∧ (gcd(a,b)|c => exists x: exists y: a*x+b*y=c)' --given 'a!=0 ∨ b!=0' --domain integer results/integer-witnesses/bezout.json
```

## 机制分工（通用算法、搜索组合、独立核验）

- **开发时由 LLM 实现的通用欧几里得递归算法**（`euclid_facts`，核验实现 `descent/qeuclid.py`）：对任意整数多项式对 (U,V) 引入 g,s,t,h,k 与 gcd(U,V)=g、g=U·s+V·t、U=g·h、V=g·k，按度量 |V| 强归纳（带余除法 u=qv+r 加回代）。模板在开发阶段实现，运行时搜索器只选取并实例化，不存在运行时自主发明模板。
- **整除商构造**：`divides_elim` 由 d|c 提取商存在式（整数域一元商式，自然/正域为差分二元式），
  `divides_intro`/联合求商由搜索侧给出商多项式并经等式重放，供反向缩放（c/g）与前向整除结论使用。
- **证明搜索器的自主组合**：在上述通用规则与候选生成器之上，搜索器在固定预算内自行选择分支、实例化并拼装完整证明树；冻结驱动只提供题目与核验，不含证明路径。
- **独立核验：整常数基例**（`descent/qeuclid.py`，与生成侧不共享答案）：基例定义只准整常数，按符号情形取代表元 (0,0,0)、(1,0,1)、(−1,0,1) 检查 u·s+v·t=g、u=g·h、v=g·k；v=0 时诸式关于 (u,g) 齐次（一次），非零代表元决定常数系数 s、h，故覆盖该符号的一切 u。
- **独立核验：任意形式变量归纳步**：步定义只准依赖商 q 与归纳系数且整系数，再引入与既有字母不交的独立形式变量 A、B、G，代入 r=A−qB 与归纳式逐项检查回代恒等式；形式恒等式特化到任意 (U,V,g) 取值成立。带余除法方程、余数下界、上界除数与度量两端亦逐项绑定。
- **解冻记录**：[descent/frozen.py](../descent/frozen.py) 头部记载解冻理由为新增两条 E2 规则（`divides_elim`、`euclid_facts`）与独立核验模块 `qeuclid.py`，并已登记进核验文件清单与规则白名单。

## 联合见证模块（只开联合组与集成组启用）

- 对连续嵌套的存在链联合求见证、元组内每个分量按一份候选计数，失败回落逐层枚举；
  覆盖仿射联合与可分离幂匹配两类形状，超限或形状不符即放弃该组。
- 其唯一增益为 mig-nonlin-1：联合见证 (0,5) 使候选数 30→2 并经核验；
  集成组中该增益与线性模块对题1的增益同时保留，未互相干扰。
- 集成组题1证书的生成见证含义：欧几里得事实给出 g=a·s+b·t，整除商给出 c=g·q，
  故反向见证取 x=s·q、y=t·q（乘积单项式），前向由同一组事实导出整除结论；
  两张证书规则计数与只开线性组相同，仅内部特征字母分配不同。

## 调度回归小测（基线 91ede90 对集成最新版，各以 qsearch.prove 实测并经同树核验器重放）

- A：`(0=0) ∨ (∃x∃y x²+y²=a)` 与给定 a=b 的 `(a=b) ∨ (∃…)`：修复后默认预算两版均 PROVED 已核验，候选 0、节点 3/2，与基线一致（修复前新版曾先在存在支消耗 12/20 个候选）。
- B：给定 is_prime(p)、目标 `∃x x=p+1`、witness_budget=1：基线 PROVED；修复前新版 UNKNOWN（首候选误为 p 被 quick_reject、正确见证 p+1 排第二，预算耗尽），修复后首候选恢复 p+1，PROVED（1 候选/3 节点）已核验。
- C：给定 gcd(a,b)=d、目标 `∃x x=a+1`、witness_budget=1：两版均 PROVED 已核验；新版节点 3→6、耗时约 0.64s，无状态回归。

## 算法来源与适用边界

上述通用算法（递归模板、度量下降、整除商、联合求解）为开发时由 LLM 实现的通用机制；系统自主完成的是在预算内对具体题目选取 (U,V)、商与见证并拼装证书。题1为开发探针：只开线性快照上的改名并交换线性项次序、合取次序对调、加入无关前提 u>=0 三例均仍可证（候选 6、节点 71 不变；无关前提仅增加耗时），只说明对这组表层改写不敏感，不外推到集成版或未见命题。

## 为什么题9、题10在单一参数多项式见证下做不到

若只允许用原始参数的一组固定多项式构造见证，题9须对无限多个非平方正整数 D 都成立：见证为 D 的多项式对 (X(D),Y(D)) 使 X²−D·Y²≡1，最高次项次数奇偶性（2·degX 与 1+2·degY 不可能相等）决定只能 Y≡0、X≡±1，与 Y 为正整数矛盾（多项式恒等式在无限取值集成立须逐系数成立）。题10同理：Σpᵢ(n)²≡n，若任一 pᵢ 非常数则最高项给出偶次 2m≠1 的矛盾，全常数时和为常数 ≠ n。两者需要的分类/递推构造（如佩尔连分数基本解）不在多项式见证语言内；这不否定命题本身有初等证明。
