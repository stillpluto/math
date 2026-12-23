# 通用全称实例化（qspec）：∀t∃w Q(w)=t 复用到 ∀n∃w Q(w)=P(n)

> 本报告记录第二轮历史实验。现行 `qspec_search.discover` 需要调用方提供
> `base_cert` 或 `base_search`。仅显式启用实验时，系统才会自动规划
> 表示法基引理。独立的非负证明和普通全称代换见[本轮复测](default-search.md)。

## 结论

新增一条可独立重放的通用实例化路线：从原式自动抽取正定整系数对角
二次型 `Q` 与整系数一元多项式 `P`，搜索 `P` 在目标域上非负的完整
证书，并经既有 qrep 规划器搜索基引理后，按全称实例化
（`t := P(n)`）、域包含（整系数 + 非负 ⇒ `P(n) ∈ N`）与等式替换
组装证书。核验器独立重放基图、原式绑定与非负证书三部分，任一
部分损坏/调包/降格即拒绝。旧第 10 题仍走原 `qrep_goal` 路径，
证书与上游快照 `results/four/kernel-api.json` 逐字一致。

## 数学规则与等级（新增可信条件）

| 规则 | 等级 | 初等依据 | 重放位置 |
|---|---|---|---|
| `qspec_goal` | E2（容器，等级由内层决定） | 全称实例化 + 域包含 + 等式替换 | `descent/qcheck.py:273` 分派，`descent/qspec_check.py:312` 核验 |
| `poly_nonneg_nat` | E1 | 有限前缀精确求值（E0）+ 移位二项式展开系数全非负时非负单项和 ≥0（E1） | `descent/qspec_check.py:262` |
| `poly_nonneg_int` | E1 | 正半轴同上；负半轴代入 `P(-m) (m≥0)` 同法，两半轴缺一不可 | 同上 |

非负证书不是有限抽样：移位点 `S` 之前逐点精确求值，前缀长度须恰
等于 `S`；`S` 之后由二项式展开恒等式给出尾部系数，核验器自算展开
逐项比对并要求全非负。截断前缀、截断尾部、改系数、半轴重排均与
重算不一致而被拒。整数域拒绝只有正半轴的证书（例如恒等 `P(n)=n`
在 `Z` 上负半轴取负，搜索与核验均拒绝）。

适用边界（核验端强制）：

- 域只许 `natural`/`integer`；`positive` 见证域拒绝——基引理只给
  自然/整数见证，不能冒充每分量 ≥1 的正见证；
- `P` 系数须为真整数（分母 ≠1、bool、浮点拒绝，次数 ≤8、
  |系数| ≤10⁶）；`Q` 须为正定对角平方项且与见证链逐项对应，
  交叉项/混合项拒绝；
- 基证书须恰为 `all_rep_nat(W)`（自然域）或 `all_rep_int(W)`
  （整数域）并经 `qrep_check.verify` 完整重放，子结论降格拒绝；
- 外部原式经 `verify_goal` 与内嵌 statement 逐项精确一致
  （含规范 JSON 重编码、原文重解析），禁止自证题面。

冻结记录：`KERNEL_VERSION` 升至 `nt-kernel/qrep-graph-1.5`，
`descent/qspec_check.py` 纳入 `KERNEL_FILES` 并登记哈希
（`descent/frozen.py:102,145,189`）；`descent/whitelist.py:47-49`
登记三条新规则。原 12 节点 qrep 规则、禁用条件与旧证书语义未改。

## 程序自主选择与预设边界

自主（搜索端，每题从原式出发）：

- 解析原式抽取 `(W, P)`、参数与见证变量（不按题号/数值查表）；
- 为每条半轴从 `S=0` 逐点增大移位，直到移位展开系数全非负；
  在某点发现 `R(S)<0` 即以诊断终止（该点同时排除当前与更大 `S`，
  见 `descent/qspec_search.py:100`）；
- 基引理路线由 qrep 多路径规划器回溯选择：直接路线、子形式嵌入
  （如五维/异权重形式）、能力禁用后的改路均按其既有逻辑发生，
  本路线只透传 `supplied`/`capabilities` 与剩余时间片。

预设（模型/人定边界）：实例化规则模板与证书模式、`t:=P(n)` 的
代入方向、基引理请求类型、次数/系数/移位搜索界（默认
`max_shift=256`，核验上限 4096），以及权重可支持范围继承 qrep
（维数 1..6 等）。这些边界全部在核验端以拒绝逻辑生效，搜索越界
只产生 UNKNOWN 诊断。

与上游同题（fourstudy 第一轮）比较：上游 qrep 只闭合 `P(n)=n`
的自然域全称表示整题；本轮在此之上把“已证全称表示”从具体题面
解耦为可绑定引理，新增的部分仅是实例化组装与一元多项式非负
子证书。没有把任何目标题的已证结论当作公理：基引理每次由当前
抽取的 `W` 重新规划并在证书内携带完整子证明独立重放；`P` 与其
非负证书从当前原式抽取并逐项绑定，调包即拒。

集成方式：`qsearch.prove` 在 qrep 补救未闭合后以同一 `qrep`
开关运行 qspec 补救（`descent/qsearch.py:1753,2070`，统计记
`stats['qspec']`，与 `stats['qrep']` 分离）；`qrep=False` 同时
消融两条路线。两条补救共用 `qrep_budget` 时间池：qrep 实际启动
时记起点，qspec 切片按已耗扣减并与总截止取小，不各得满额。
恒等代换 `P(n)=n`（自然域）与 qrep 整题请求是同一规划：qrep 已
实际尝试且未证时，本入口以 `duplicate_of_qrep_identity` 跳过
重复搜索（仅限补救入口，`qspec_search.discover` 直调恒等式仍
可用、旧证书不受影响）。`whitelist.rules_used` 对 `qspec_goal`
在合法路径（容器 + `domain`/`poly_cert.domain` 与
`poly_cert.kind` 按域精确对应）定向采集 `poly_nonneg_nat/int`，
伪 kind、错域、非容器路径一律不收。

## 验证（原创开发题，非盲题）

```bash
python3 -m unittest tests.test_qspecialize tests.test_qspecialize_kernel
python3 -m unittest tests.test_qrep tests.test_qrep_kernel tests.test_frozen
python3 -m benchmarks.form_specialize --out "$(mktemp -d)/specialize-summary.json"
```

结果：专有测试 26 项全过（初版 23 项 + 恒等去重/共享预算/白名单
审计回归 3 项）；旧 qrep/冻结测试全过。基准 11 题：
`proved=7`（其中 `qspec_goal` 路线 5 题，另 2 题由主搜索的
forall_intro 路线先行证明——路线按实际发生如实记录）、诚实
UNKNOWN 4 题（前缀负值、负半轴负值、整数域恒等式、positive 域
不适用均给出 qspec 诊断而非误证）。覆盖的开发题面含：不同次数
（2/3/4）、移位前缀（`n^2-4n+5`，S=2）、不同权重
（`[2,1,1,1,1]`）、五维嵌入基引理、正/负半轴与前缀负值的反例型
目标。变异测试覆盖：缺/多半轴、半轴重排、前缀与尾部截断、改多项式
或尾部系数、改权重、错域、缺非负证书、基证书调包/降格、基图叶
损坏、内嵌原式篡改、bool/浮点类型冒充、嵌套容器——全部拒绝。

复现代价：单题最慢为五维嵌入基引理，端到端约 2.2s（受既有
3s 补救切片限制）；其余基准题均 ≤0.22s。

## 未解决风险与边界

- 非负证书只覆盖“移位后系数全非负”这类可由 Taylor 展开在某点
  之后见证的情形；高次差分/SOS 型证书尚未接入（有界拒绝、诚实
  UNKNOWN，不影响正确性）；
- given 只接受参数下界形原子；更复杂前提的题面走 UNKNOWN，
  需要时按同一模式扩展抽取并同步核验；
- 基引理可支持的权重范围完全继承 qrep：存在全称表示但 qrep 无
  路线的形式（如部分三维对角型）仍 UNKNOWN，属基引理缺口而非
  实例化规则缺口。

## 第二轮验收记录（独立复核后补记）

本节为归档补记，不改动上文任何原始结果；代码保持冻结
（当前清单 [specialize_sha256.txt](../results/four/specialize_sha256.txt)，
108 个 `descent/*.py`，自身 SHA256
`648f43c434730d80aca4d76f033504570279ca8b4ef72ff6e2556d6b5d5b51a6`，
内核版本 `nt-kernel/qrep-graph-1.5`；第一轮基线清单与历史内核摘要
分别为 [descent_sha256.txt](../results/four/descent_sha256.txt)
（`02eb584c…`，原存第一轮集成树）与
[kernel-summary.json](../results/four/kernel-summary.json)，
仅作历史快照、可能仍列第一轮版本/散列，不作当前契约）。

- 第 10 题原式仍 `PROVED`，证书与第一轮快照逐字一致
  （[kernel-api.json](../results/four/kernel-api.json)）；本轮复核
  184/184 通过（独立重放时禁 6 个搜索模块）。
- 范围：仅定向迁移，不能外推一般多项式。共享预算按上文时间池
  （qspec 切片按 qrep 已耗扣减、与总截止取小；恒等代换不重复规划）；
  实际禁用效果：`qrep=False` 时核验端拒绝 `qrep_goal`/`qspec_goal`、
  搜索端两路线均 `disabled` 且不证明。
- 首批盲 8 题原始口径 `2→2` 保留；解封后新版回测仅 `2→3`
  （fh-05 `UNKNOWN→PROVED`），为已知开发回测，不得作为盲测提升
  （[transfer-retest/COMPARE.md](../results/four/transfer-retest/COMPARE.md)；
  原始失败 fh-02/06/07/08 `witness_budget`、fh-03 搜索不足均保留）。
  18 题仍 13 PROVED / 5 UNKNOWN、`problems=0`，与第一轮逐题无差异
  （[regression-specialize/COMPARE.md](../results/four/regression-specialize/COMPARE.md)）。
- 第二批结构盲 9 题（[题面](../benchmarks/representation_holdout.json) ·
  [答案键](../results/four/representation_key.json) ·
  [评分](../results/four/structural/scoring.json)）：
  3 证 → 5 证、0 误判、0 反例；适用层 5 题 3→5，旧三证
  rep-04/05/07 与基线逐字相同，多出 rep-02、rep-09；类外真 2、假 2
  全 `UNKNOWN`。两份新证的非负证书处理移位与正负半轴如下：

  | 证书 | 目标多项式（低→高） | 半轴处理 |
  |---|---|---|
  | [rep-02](../results/four/structural/certs/final/rep-02.proof.json)（自然域） | `[1,2,0,1]`（`t^3+2t+1`） | 正半轴 `S=0`、前缀 `[]`、尾部 `[1,2,0,1]` 全非负 |
  | [rep-09](../results/four/structural/certs/final/rep-09.proof.json)（整数域） | `[2,-1,1]`（`t^2-t+2`） | 正半轴 `S=1`、前缀 `[2]`、尾部 `[2,1,1]`；负半轴 `P(-m)=m^2+m+2` 于 `S=0`、尾部 `[2,1,1]` |

- 独立 CLI 核验共 8 张通过（第二批 final 5 证 + 首批回测 3 证，
  verify 记录见各 summary）。一键核验：

  ```bash
  # 在仓库根目录复核当前命令（历史 specialize_sha256.txt 对应第二轮提交，当前清单为 refute_sha256.txt）
  python3 -B -m descent verify 'exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n' results/four/kernel-api.json --domain natural
  python3 -B -m descent verify "$(python3 -B -c "import json;print(json.load(open('results/four/structural/certs/final/rep-02.proof.json'))['goal'])")" results/four/structural/certs/final/rep-02.proof.json --domain natural
  python3 -B -m descent verify "$(python3 -B -c "import json;print(json.load(open('results/four/structural/certs/final/rep-09.proof.json'))['goal'])")" results/four/structural/certs/final/rep-09.proof.json --domain integer
  python3 -B -m unittest tests.test_qspecialize tests.test_qspecialize_kernel tests.test_qrep tests.test_qrep_kernel tests.test_frozen tests.test_quantified tests.test_four_transfer tests.test_guard_feedback
  shasum -a 256 -c results/four/refute_sha256.txt
  ```

- 勘误（第二批归档不改）：
  [structural/summary.json](../results/four/structural/summary.json) 的
  `preregistration.sealed_input_sha256` 残留首轮值 `611b7cf4…`；
  真实输入以其 `input.file_sha256`、scoring 记录、运行命令与独立
  散列核对一致，为 `7016fbda…`。该残留字段当时记为待后续版本修正，后续回测摘要中已一致。
- 下一研究问题：带存在见证的反例（可独立核验的否定证书，严格区分
  搜索失败与已证否定）。归档当时本树所有集成内容尚未提交、未暂存。
