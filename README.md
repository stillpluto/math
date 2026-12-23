# 初等数学证明搜索器

在网页上输入整道题，或分栏填写条件和结论。程序会搜索可以组合的初等推理，逐步核验证明，或给出满足条件却推翻结论的反例。网页和命令行共用同一个内核。

## 当前状态摘要

- 默认搜索的 `discovery` 与预设表示法 `qrep` 均为关。量化题或普通多项式题可用显式实验开关 `--discover`：同一自动入口装入经复核的乘积/组合中间事实、运行时分类与见证、嵌套必要条件检查（`qproject`）和多前提冲突否证（`qconflict`），用户无须预选中间式或证明路线。`--discover` 与 `--experimental-qrep` 互斥。详见[自动发现实验入口](#自动发现实验入口--discover显式开关)。
- 关掉 `--discover` 也不等于旧基线逐项不变：量化搜索的默认反例枚举与回退已含与发现模式分开记账的独立改善，复现须以当前冻结树为准，见[方向实验重放索引](reports/directions-replay.md)。
- 当前可信内核以 [descent/frozen.py](descent/frozen.py) 为准（`nt-kernel/quantified-1.8.1`）。相对 1.7 唯一新增可信叶子是 `order_cover`：同一非零多项式的比例倍序原子符号并集覆盖正、零、负时析取成立，只证覆盖、不宣称互斥；证书仅含规则名，覆盖由核验端从原题重算。隔离研究中的整除覆盖未接入可信内核。
- 普通代数入口的组合（circuit）搜索已修复残差更新符号错误，并补协作式截止检查；独立核验器 `descent/proofcheck.py` 未改，搜索与核验职责分开，计数与时限口径见[里程碑报告](reports/discovery-milestone.md)。
- L、P 两组保持未测；不同批次、不同原型的数字不相加。收尾公开验收复现 I/K/N 三组共 102 条（38 证、16 否、48 未决，非未决 54/54 重放通过），属公开验收、不是新盲测，见[发布候选里程碑复测](reports/directions-milestone-check.md)。第十题原串在默认入口与 `--discover` 下均为 `UNKNOWN`（`witness_budget`，未写证书），未启用预设路线。研究状态与保留决定见 [STATE.md](STATE.md)。

## 打开工作台

在 macOS 上双击 [启动证明搜索器.command](启动证明搜索器.command)。也可以在仓库根目录运行下面的命令。需要 Python 3.10 或更高版本，无须安装第三方依赖。

```sh
python3 -m descent serve --open
```

服务只监听本机的 `127.0.0.1`，默认自动选择空闲端口。可加 `--port 8743` 指定端口。保留终端窗口，按 Control+C 停止服务。

默认打开勾股定理示例。也可以直接把这句话粘贴到“整题输入”。

> 已知三角形 ABC，∠C = 90°，求证 AC² + BC² = AB²

1. 在下方的识别结果里核对直角顶点和结论。切到“分栏输入”即可单独修改条件或结论。输入普通的 `^2` 或点工具栏的平方按钮都可以。
2. 点“开始搜索”或按 ⌘/Ctrl + Enter。打开“完整证明”查看图中新增的垂足、两组相似三角形和逐步推导。图只用于说明构造，搜索和核验不取用图上的测量值。
3. 在“搜索树”里点选节点可以追溯依据，“推理记录”还会列出受阻原因。拖动滑块可以回放所选轮次。“导出结果”可保存 Markdown 报告或能独立重放的 JSON 证据。
4. 试着关闭“相似三角形”再搜索，当前规则将无法完成这个证明。未找到证明并不代表命题为假。恢复默认设置不会清空题目。
5. “选择示例”只填入题目和变量范围。也可以粘贴 `若 a≥b≥0，则 a²≥b²`，再去掉 `≥0` 对比证明和反例。

## 整题输入

网页会在本机预览题意，提交时才运行搜索。可用“已知…求证…”、“若…则…”、`=>`、`⇒` 分隔条件与结论。无提示词的多行输入把最后一行当作结论。没有额外条件时只写结论即可。

- 几何可以写 `AC ⊥ BC ⇒ AC² + BC² = AB²` 或 `已知 AC 垂直于 BC，求证 AC²+BC²=AB²`。在 △ABC 中，小写 a、b、c 分别表示顶点 A、B、C 的对边。预览会展开成边名。请写清直角顶点，单独在代数模式下输入 `AB` 会按两个变量相乘处理。
- 支持如 `设 n 为整数，求证 6 整除 n³-n` 的范围声明。范围不合适时可点提示里的按钮切换。所有自由变量共用一个基本范围。
- 可粘贴常用 LaTeX，如 `\frac{x^{2}}{2}\geq 0`。求和可写 `设 n 为自然数，求证 \sum_{k=1}^{n} k^2=\frac{n(n+1)(2n+1)}{6}`。多项式求和项含加减时请用括号明确范围。
- 支持有限的中文句式。不能识别的条件应改写为公式。切换输入方式可继续编辑，清空后可点“撤销清空”。

## 可以输入的命题

条件可留空，也可用换行、逗号、分号分隔。已知条件支持拆分相邻比较，如 `a >= b >= 0`。一次输入一条待证结论。命题表示在选定范围内，对所有满足条件的变量取值，结论都成立。证明条件命题不保证条件本身有解。

| 变量范围 | 已知条件 | 待证结论 | 可观察到的结果 |
| --- | --- | --- | --- |
| 实数 | `△ABC, ∠C=90°` | `AC²+BC²=AB²` | 作高后寻找对应角和边长关系 |
| 实数 | `△PQR, PQ⊥QR, PQ=3, QR=4` | `PR=5` | 利用边长非负从平方还原长度 |
| 实数 | `x+y=10, xy=21` | `x^2+y^2=58` | 选择乘数并消元 |
| 实数 | `a+b+c=1` | `a^2+b^2+c^2>=1/3` | 消元、配方、组合 |
| 实数 | `u*v=9, u>=0, v>=0` | `u+v>=6` | 先证非负和平方比较 |
| 实数 | `x^2+y^2=0` | `x=0` | 推出平方同时非正与非负 |
| 整数 | 留空 | `6 ∣ n^3-n` | 覆盖模 6 的全部余数 |
| 整数 | 留空 | `n^2>=n` | 用整数余数加强平方下界。改为实数可找到反例 |
| 非负整数 | 留空 | `sum(i,1,n,i^3)=sum(k,1,n,k)^2` | 生成两个求和多项式并证明等式 |
| 正整数 | 留空 | `x^4+y^4!=z^4` | 调用无穷递降搜索 |
| 正整数 | 留空 | `x^2+y^2!=z^2` | 找到勾股数反例 |

- 同一题的自由变量取同一范围。用单个英文字母表示变量，区分大小写。`ab` 表示 `a*b`，`a(b+c)` 表示 `a*(b+c)`。除法支持非零常数，写成 `x/2` 或 `(1/2)*x`；分母为变量非负组合的分式（如 `(a-b)/(b+c)`）会自动通分，须同时给出使分母非负的条件（如变量非负或为正）。小数和分数都按精确有理数计算。
- 支持 `+`、`-`、`*`、`/`、`^`、括号、`=`、`!=`、`<`、`<=`、`>`、`>=`。可用 `**`、数字上标、`≥`、`≤` 和 `≠`。指数为 0 至 100 的整数。多项式的零次幂按常数 1 处理，直接写 `0^0` 会报错。
- 在整数、非负整数、正整数范围，`d | P` 表示正整数常数 d 整除整系数多项式 P。在非负整数和正整数范围，`sum(k,1,n,k^2)` 表示从 1 到 n 的平方和。下限可取 0 或 1，上限为与求和变量不同的字母。被加数可以含其他参数。暂不支持嵌套求和。
- 几何目前限单个非退化平面三角形、直角和边长多项式关系。无法证明时不会随意给三条边赋值当作反例。暂不支持一般几何图形、任意中文叙述、三角函数和变量指数。分式通分后的多项式仍受 131072 项上限约束，变量较多时可能超出。

## 通用命令行

```sh
python3 -m descent prove 'AC²+BC²=AB²' --given '△ABC, ∠C=90°' --proof triangle.json
python3 -m descent verify 'AC²+BC²=AB²' triangle.json --given '△ABC, ∠C=90°'
python3 -m descent prove 'a^2 >= b^2' --given 'a >= b' --given 'b >= 0' --proof proof.json --markdown proof.md
python3 -m descent verify 'a^2>=b^2' proof.json --given 'a>=b>=0'
python3 -m descent prove 'a^2>=b^2' --given 'a>=b'
python3 -m descent prove '6 | n^3-n' --domain integer
python3 -m descent prove 'sum(k,1,n,k^2)=n*(n+1)*(2n+1)/6' --domain natural
python3 -m descent prove 'x^4+y^4!=z^4' --domain positive
python3 -m descent prove 'x^2>=0' --disable SQUARE
```

`--domain` 支持 `real`（默认）、`integer`、`natural`（非负整数）、`positive`（正整数）。可用 `--depth` 控制最长依赖链，默认 11，取值 0 至 30。`--disable` 可重复，`--reverse` 改变候选顺序，`--original-only` 关闭无穷递降中的目标加强。

用 `verify` 核验网页或命令行导出的记录时，按原顺序给出条件、结论和变量范围。允许空格和上标写法不同。核验反例时使用相同命令。退出码 0 表示有经核验的证明或反例，1 表示搜索未解决，2 表示输入或证据无效。

### 存在量词和无预置引理的递降

```sh
python3 -m descent prove '∀x. ∃y. y=x+1 ∧ y>x' --domain integer --proof /tmp/exists.json
python3 -m descent verify '∀x. ∃y. y=x+1 ∧ y>x' /tmp/exists.json --domain integer
python3 -m descent.gdescent 'x^4+y^4=z^4' --constructive --verify results/phase19-flt4.json
```

量词也可写成 `forall x: exists y: y=x+1`。公式中的变量共用指定数域，条件用分号、换行或多个 `--given` 分隔。量化入口使用独立的自然演绎核验，暂不接受旧的深度、反转、定理库和递降选项。通用递降的 `--constructive` 同时禁用 PY、SQ，要求给出根的构造与逐素指数证明。见[阶段 19 的用法、消融和可信边界](reports/phase19.md)。

公式层支持多字符名、链式比较、`gcd(a,b)=d`、`d | c` 和 `is_prime(p)`。量词、逻辑连接词和数论谓词会启用公式层。在这一层，`xy` 是一个变量，乘法请写 `x*y`。旧式普通多项式仍保留隐乘。如果需要明确指定名字，可以写 `∀length,width. length*width=width*length`。

下面的例子只给出一条奇偶相关条件。程序推导缺少的余数，再构造两个参数并核验严格大小关系。见[阶段 20 的规则、预算和限制](reports/phase20.md)。

```sh
goal='∃large,small. a=large^2-small^2 ∧ b=2*large*small ∧ c=large^2+small^2 ∧ large>small>0'
given='a^2+b^2=c^2;gcd(a,b)=1;4|b'
python3 -m descent prove "$goal" --given "$given" --domain positive --disable PY --disable SQ --proof /tmp/pair.json
python3 -m descent verify "$goal" /tmp/pair.json --given "$given" --domain positive --disable PY --disable SQ
```

### 默认搜索与表示法实验

默认搜索不会调用预设的二次型表示路线，也不会读取历史证明。与之相对，
`--discover` 是另一个显式实验开关（运行时自动选择中间事实），两者互斥，见下节。
要复现预设表示法实验，
给 `prove` 加 `--experimental-qrep`，或在 Python 中显式调用
`qsearch.prove(..., qrep=True)`。实验生成的证明单独标记。`verify`
仍可直接核验历史证书。见[第 10 题复测与适用范围](reports/default-search.md)。
收尾复验中，第十题原串在默认入口与 `--discover` 下均为 `UNKNOWN`
（`witness_budget`，未写证书），未启用预设路线，也未据此调整搜索器，
见[发布候选里程碑复测](reports/directions-milestone-check.md)。

一元整系数多项式的非负证明可以单独使用。下面把已核验引理中的 `t`
换为 `n²−n`。系数按常数项到最高次项排列，程序会证明代入项属于自然数域，
并把引理的完整证明放进新证书。

```python
from descent import qcheck, qsearch

lemma = qsearch.prove('forall t. exists x. x=t+1', domain='natural')['certificate']
goal = 'forall n. exists x. x=n^2-n+1'
cert = qsearch.instantiate(lemma, goal, [0, -1, 1], domain='natural')
assert qcheck.verify(goal, cert, domain='natural', qrep=False)
```

### 自动发现实验入口（`--discover`，显式开关）

给量化题或普通多项式题加 `--discover`，即以 `discovery=True, qrep=False`
进入同一自动入口。程序在运行时自己选择中间事实、分类多项式与分支见证，
用户无须预选中间式或证明路线；找到的结果一律按原题、前提与变量范围
经独立核验器重放。输出中真正进入终局证书的中间关系和分类见证会
直接打印，便于对照。默认（不加开关）时 `discovery` 与 `qrep` 均关；
`--discover` 与 `--experimental-qrep` 同时给出会被拒绝，它也不读取
旧定理库，不支持旧入口的搜索选项（沿用量化入口的限制）。

```sh
python3 -m descent prove 's*s>=t*t' --given 's>=t' --given 't>=0' --discover --proof /tmp/discover-proof.json
python3 -m descent verify 's*s>=t*t' /tmp/discover-proof.json --given 's>=t' --given 't>=0' --discover
```

普通代数题用 `--discover` 生成证书后，复验时带上同一个开关。Python 接口：

```python
from descent import qcheck, qsearch

result = qsearch.prove('s*s>=t*t', 's>=t\nt>=0', domain='real',
                       discovery=True, qrep=False)
qcheck.verify('s*s>=t*t', result['certificate'], given='s>=t\nt>=0',
              domain='real', qrep=False)
```

核验器按给定的原题、前提与变量范围，逐步检查证书是否符合允许的推理规则；
`verify --discover` 只调用独立核验（`qcheck`，`qrep=False`），不载入任何搜索模块。

同一入口装入的机制如下，各自仍受既有预算与核验约束：

- **乘积/组合中间事实**：原子失败后在局部子时限内尝试组合证据
  （`descent/qcombine.py`），程序从前提与目标的项中挑选实际用到的中间关系；
  只有进入终局证书的行动才记为发现，探索过但未使用的不计。
- **运行时分类与见证**：常规见证未解时按多项式符号作二分/三分分类
  （`descent/qbranch.py`），逐支搜索见证；分类节点先经独立重放，
  最终仍由原题整体核验按同一口径复验。
- **嵌套必要条件检查（`qproject`）**：仅对调用方已确认可行的赋值
  （逐个前提地面为真）检查内层必要条件（仿射系统一致性、代回与上下界），
  矛盾只排除该候选，不作否证。没有任何确认赋值时永不剪枝、保留旧搜索；
  它不生成证书、不新增可信规则。窄预算调度（projcost）：无确认赋值时
  检查对一切候选恒通过，直接跳过不付费（`skipped_no_env`）；其余情形
  先按语法树估计直达成本，全局或任一活动量词帧剩余不足
  `1+估计` 时跳过检查、保留原搜索（`skipped_budget`），预算容纳时仍
  真实付费检查、无退款、不提高上限。见[调度报告](reports/direction-scheduling.md)
  与 [projcost 报告](reports/projcost.md)。
- **多前提冲突否证（`qconflict`）**：普通证明与旧反例/回退均失败后，
  在总截止与 2 秒子截止的较小者内尝试由多条前提联立推出矛盾构造反例；
  候选须经原题重放并按证书实际使用的条件归因，显式小预算时不运行。
  见[第二版集成报告](reports/direction-integration-v2.md)。
- **多项式见证（`descent/qwitness_poly.py`）**：discovery 时在旧见证池与
  qbranch 局部见证之后追加参数系数线性式（精确整除）与判别式为平方的
  二次式的根候选，共用同一候选计费循环与 `_local_keys` 归因；仅在仍有
  可达额度且共享时间未耗尽时生成，子截止取共享剩余与总截止之小，
  迟到结果整批丢弃。见[diowitness 报告](reports/diowitness.md)。
- **合取子目标复用（and_reuse）**：仅 `discovery` 与 `discovery_compose`
  同开时，常规合取两侧独立搜索失败后，把首次成功的子证明作 cut 前提
  再搜另一侧（纯原子/合取形状且共享自由变量、无常量假侧，全局至多
  4 次）；见证试探期内不启动，拼装后先自检、复查截止。见
  [diosplit 报告](reports/diosplit.md)。
- **模冲突不等式桥接**：叶目标为 `Atom(p,'!=')` 且整数类域时，用既有
  `order_cover` 三分（`p=0 ∨ p>0 ∨ -p>0`）桥接：等式支经
  `ntresidue`/`residue_clash` 得矛盾，严格支由单前提组合证据推出
  `!=`；仅 discovery 启用，不新增核验规则。见[diounify 报告](reports/diounify.md)。

行动配额（单题全局，不重开）：原子行动至多 16 次、分类行动至多 4 次、
分类回调至多 24 次、合取复用至多 4 次。其中原子组合、分类与多项式
见证生成的子时限另受共享发现时间帽（总时间跨度的 35%）约束；
合取复用与模桥接不走该时间帽，分别受总截止与各自上限约束
（复用行动至多 4 次；模桥接走 `_residue_analyze` 的总截止与赋值
枚举上限并按 gamma 缓存）。见证候选与存在量词候选仍共用既有
witness/exists 预算。注意口径区别：
`stats.discovery.status` 只跟踪行动集合（原子、分类、合取复用等行动
节点与局部见证节点同终局证书的对象身份交集）；模冲突桥接不是行动
记录，其使用按证书中实际出现的规则节点 (`residue_clash`/`order_cover`)
统计，不依赖 `triggered` 字段——status 未触发不代表证书未用模推理。

缓存与计数口径：原子缓存只有一个。基础搜索成功或完整失败是确定结论、
可直接复用；基础失败后才试发现层，发现层因子树预算中断时记为待补试
（暂挂），外层帧退出后可恢复补试，分类局部时限截断的结果不写入缓存；
全局节点/时间耗尽记确定失败。原子行动与分类行动的子时限取局部切片、
共享发现时间剩余与总截止三者之小；冲突反证单独按
`min(总截止, 本次开始+2秒)`。协作截止在检查点复查，并非严格墙钟保证：
在检查点检出的迟到候选丢弃、已付计数不退款，在途单步仍受既有容量上限约束。
`qproject` 的节点数按实际 `_tick` 差记账（含中断时已扣节点；跳过路径
计入 `project.time` 预筛耗时，新增统计键 `skipped_no_env`/
`skipped_budget`，旧键语义不变），分类的
见证计数只计真正进入搜索的已付尝试。残余风险：直达估计假定首候选
成功，被跳过候选转入内层枚举后在次阈值预算下可能多耗 witness
（状态仍未决、无翻转退步）；估计未计入深层嵌套检查，所测三层
嵌套案例在阈值处仍可丢失 1–2 tick——这只是所测案例的观测，
不是一般上界；估计高估捷径证明时只失去一次剪枝机会，不影响正确性。
公开验收 I/K/N 102 条在新调度下逐题差异 0（38 证、16 否、48 未决；
见 [统一交付报告](reports/discoverycheck.md)），但不得称调度无损。
（上为旧树调度记录；统一树按 `results/dioval/acceptance/run.py`
复跑为 39 证、16 否、47 未决，逐题差异仅 si-12 由 UNKNOWN 转 PROVED
且新证经逐题重放通过，见 `results/dioval/acceptance/summary.json`。
旧树准备阶段的验证命令与记录——如 projcost/dioval 的
`PREPARATION.md` 与上行旧基线——仅作溯源，不在统一树执行；
统一树命令以 acceptance/run.py 本副本为准，其两项冻结散列已按
集成 #41 实测更新，旧冻结文件未动。）

固定十题脚本为 `benchmarks/diophantine_benchmark.py`（配
`tests/test_diophantine_benchmark.py`）：默认读本树
`benchmarks/diophantine.json`，`--out` 须为不存在或空目录（拒绝覆盖），
`--discover` 使 prove 与独立 verify 同带该旗标，`--timeout` 为每题
外部超时秒数（默认 90），`--only` 可选地限定题号子集（结果如实记录）；
基线副本见 `results/dioval/diophantine_benchmark_baseline_b174665c.py`
与 `results/dioval/CHANGELOG_measurer.md`。公开验收命令：

```sh
TMP=$(mktemp -d)
PYTHONHASHSEED=0 python3 -B results/dioval/acceptance/run.py --out "$TMP/acceptance-summary.json"
```

最终整合结论（冻结树 `qsearch.py=2febd466…`、`qwitness_poly.py=f8bd2d5d…`，
证据见 [dioval 报告](reports/dioval.md) 与 [diotransfer 报告](reports/diotransfer.md)）：

- 固定十题：默认 **4/10 不变**；`--discover` **3→4**，唯一变化是第 3 题
  由 UNKNOWN 转 PROVED（本次显式 discovery 模桥接恢复）；第 2/5/6 题仍
  未决，第 5 题仅单步且未计入完全成功。
- 12 题迁移集（diotransfer，基线 main@518dd25）：7→10，新增 3 题均为
  本次显式 discovery 模桥接。归因已在原报告内直修：新增证书
  `discovery.status=not_triggered` 只说明行动集合未进入终局证书，
  不能归因为“基础路径”——模桥接不在行动记录内，正是在
  `discovery=True` 下触发；状态变化 `changed` 应为 3（新增 3 题），非 0。
- 受控公开开发对照（controlled，非盲测）：主干 0/10 → 集成版 8/10。
- I/K/N 102：39 证、16 否、47 未决（55 条非未决新进程重放全过），
  逐题差异仅新增 si-12（UNKNOWN→PROVED）；si-12 的一次性单独诊断
  （主干 UNKNOWN、本树 PROVED，见证 `a²+ab+b²`）见
  `results/dioval/si12/diagnosis.json` 与 `cert.json`，不改首跑分数。
- 复现一律写新临时路径（`--out` 拒绝覆盖既有文件；已落盘的
  `summary.json` 等是只读历史，不作 `--out` 目标）：

```sh
TMP=$(mktemp -d)
PYTHONHASHSEED=0 python3 -B results/dioval/acceptance/run.py --out "$TMP/acceptance-summary.json"
python3 -B benchmarks/diophantine_benchmark.py --out "$(mktemp -d)/q01" --only 1
python3 -B benchmarks/diophantine_benchmark.py --out "$(mktemp -d)/q02" --only 2
python3 -B benchmarks/diophantine_benchmark.py --out "$(mktemp -d)/q03" --only 3
python3 -B benchmarks/diophantine_benchmark.py --out "$(mktemp -d)/q04" --only 4
python3 -B benchmarks/diophantine_benchmark.py --out "$(mktemp -d)/q05" --only 5
python3 -B benchmarks/diophantine_benchmark.py --out "$(mktemp -d)/q06" --only 6
python3 -B benchmarks/diophantine_benchmark.py --out "$(mktemp -d)/q07" --only 7
python3 -B benchmarks/diophantine_benchmark.py --out "$(mktemp -d)/q08" --only 8
python3 -B benchmarks/diophantine_benchmark.py --out "$(mktemp -d)/q09" --only 9
python3 -B benchmarks/diophantine_benchmark.py --out "$(mktemp -d)/q10" --only 10
```

上行十题命令默认不带 `--discover`；discover 口径逐行加 `--discover`，
其余不变。

关闭 `--discover` 只关闭发现模式，不等于回到旧基线逐项相同。
`qrep` 由另一个独立显式开关（`--experimental-qrep`）开启，两者默认关闭且互斥。
默认反例枚举/回退含独立改善，与发现增益分开记账，
见[方向实验重放索引](reports/directions-replay.md)。各批次同额证书结果
与保留决定见[里程碑报告](reports/discovery-milestone.md)与 [STATE.md](STATE.md)。

## 怎样自己找证明

[输入解析](descent/statement.py)把等式和不等式整理为多项式与零的比较。[搜索器](descent/prover.py)按依赖深度扩充事实，合并重复的结论。一个步骤可用多条前提，深度取其中最大深度加一。两条独立推理可以处在同一深度。得到目标后，只提取实际用到的推理。

人提供以下规则的数学依据和适用条件。[候选生成](descent/strategies.py)从输入的项、系数、变量和已推得的事实中构造中间式。开启定理复用时，还会尝试代入定理库里的已证不等式。示例只提供题目，不附带特定解法。

| 规则 | 搜索内容 |
| --- | --- |
| `IDENTITY` | 展开并合并同类项，检查恒等关系或已知条件 |
| `COMBINE` | 用[有理数系数求解器](descent/coefficients.py)寻找组合。等式系数可正可负，不等式只取非负权重。严格性须有严格前提或正常数支持 |
| `COEFF` | 各项系数均为非负且每个变量已有非负依据时直接成立 |
| `OVERLAY` | 用 $(A-B)^2M$ 型 AM-GM 中点电路覆盖负系数，可先乘 $(y_1+\cdots+y_n)^k$（Pólya 乘子）再覆盖，核验时精确展开复算 |
| `SQUARE` | 从交叉项系数配方，尝试单项式和多项式平方；齐次目标还可在自身置换对称性下参数化 Gram 矩阵，枚举至多三个自由参数寻找精确平方和分解。反向比较平方时，还须核实符号条件 |
| `PRODUCT` | 枚举非负因子对，按目标项生成等式乘数，用多项式除法消元 |
| `RESIDUE` | 选择模数，按等式及整除前提筛选剩余类，逐一验证。也可与平方规则一起推导整数下界 |
| `INDUCTION` | 逐项消去最高次差分，生成部分和多项式 F。核实基点为零及 F(k) − F(k−1) 等于被加数 |
| `DESCENT` | 将符合条件的正整数幂和不等关系交给原无穷递降内核，通用界面的等号始终表示相等 |
| `WITNESS` | 搜索满足全部条件且使目标为假的精确取值。有限次试值只能用于否证 |
| `ALTITUDE` | 枚举三角形的顶点，能证明底边两角为锐角时，作垂线并按垂足分割底边 |
| `SIMILAR` | 枚举非共线三点组和顶点对应顺序，检查是否有两组对应角相等，再生成对应边比例的交叉乘积 |
| `ORDER` | 选择目标中的变量，枚举它们所有从大到小的排列，允许相等 |
| `SYMMETRY` | 同时置换变量，目标和完整条件集合均不变时复用已证分支 |
| `AUX` | 从已知大小关系选择差变量，按代入结果中的负项数和子问题规模尝试不同组合 |
| `LEMMA` | 尝试按非负变量的不同幂分组，把各系数非负作为待证明的辅助命题 |
| `REUSE` | 枚举单项式代换与比较次数，核验被引用的证明及代入后的所有前提 |
| `FACTORIZE` | 结合已知等式消元，搜索有理系数的平方与非负因子分解，精确展开核验 |
| `SCALE_DOWN` | 由相容的剩余类推导公因数，检查正整数解能否同时缩小 |

[几何规则](descent/geometry.py)不预置勾股等式或射影关系。作高、相似和代数规则共用同一事实集合。重放时重新检查垂足位置、角的对应、边的选择与最终消元。

[核验器](descent/logic.py)重新读取指定问题，逐步重建事实，复算乘积、系数、归纳差分、剩余类覆盖或反例代入。它不调用搜索器或系数求解器。核验以程序中实现的数学规则为基础，未经外部形式化系统认证。

搜索有界且不完备。当前限制为 12 个自由变量、16 条条件、每条关系 256 个字符、每个多项式 131072 项、总次数 100。每轮先给 240 条候选事实名额，最近一批中至少十分之一含有目标单项式时可以扩容，最多 480 条。同余法每次最多枚举 32,768 种剩余类，求和差分搜索最高次数为 16。系数求解与反例枚举也设有计算上限。网页单次最多访问 50,000 个状态、运行 30 秒或传输 32 MiB 事件，按搜索事件检查。到达限制、中断或未找到证明都不能用于断言命题为假。可选的 C 加速模块 `descent/_fastpoly.c` 编译后自动启用（`cc -O2 -shared -fPIC -undefined dynamic_lookup $(python3-config --includes) descent/_fastpoly.c -o descent/_fastpoly$(python3-config --extension-suffix)`，Linux 可省去 `-undefined dynamic_lookup`），未编译时整数多项式与贪心电路覆盖走纯 Python 路径，结果相同。

## 三道重测题与定理复用

三题分别用默认规则从原题开始搜索。下列记录包含全部必要证据，核验命令不需要访问定理库。

| 原题 | 自动找到的方法 | 证明记录 |
| --- | --- | --- |
| [莫茨金多项式非负](results/motzkin.md) | 自动代入先前证明的三元均值不等式，再比较两边的立方 | [JSON](results/motzkin.json) |
| [零和三变量的乘积上界](results/zero-sum.md) | 消元后分解为正数乘以三个平方 | [JSON](results/zero-sum.json) |
| [平方和方程无正整数解](results/square-sum.md) | 模 4 得出三个变量全为偶数，利用齐次性递降 | [JSON](results/square-sum.json) |

```sh
python3 -m descent verify 'x^4*y^2+x^2*y^4+1>=3*x^2*y^2' results/motzkin.json
python3 -m descent verify '(a^2+b^2+c^2)^3>=54*a^2*b^2*c^2' results/zero-sum.json --given 'a+b+c=0'
python3 -m descent verify 'x^2+y^2!=3*z^2' results/square-sum.json --domain positive
```

- [定理库](descent/library.py)默认读取本项目 `results/` 目录中的 JSON，命令行 `prove --library 目录` 可以换库，`--disable REUSE` 可禁用。可用 `--proof` 保存新的定理到指定库。候选限单文件 512,000 字节以内、至多四个变量、不含求和的实数多项式非严格不等式。当前搜索从目标中取至多十个单项式，另加入目标单项式的平方根与立方根作为代换候选，每份证据最多尝试 3,000 组映射，比较次数为 1 至 8。核验会重放内嵌的来源证明，禁止再嵌套引用。文件名不参与匹配。
- [多项式分解](descent/factorproof.py)对四次及以上的非负目标尝试反求平方根、试除小系数一次因子。核验从证据恢复完整的乘积与等式校正项，逐项核对系数。并不保证找出所有因子。
- [齐次式递降](descent/scaling.py)针对正整数域中的整系数齐次多项式，按不超过 19 的素数及其幂搜索，模数上限 256。保留全零剩余类。只有证实所有相容解均有同一个大于 1 的公因子，才可缩小全部坐标。
- 统计中的一步表示一次核验规则应用。一次应用可以包含多次试除、整份定理的重放或多轮同余筛选。

## 自主发现和跨题复用辅助引理

在仓库根目录运行以下命令。第一题从展开式中找到平方项，第二题把相同的系数比例用于四次式。两次命令在不同进程运行，默认共用本机知识库。

```sh
python3 -m descent.lemmas '49*x^2+9*y^2+z^2>=42*x*y'
python3 -m descent.lemmas '49*u^4+9*v^4+w^4>=42*u^2*v^2'
python3 -m descent.lemmas --stats
```

程序先读取[阶段 15 的 26 份训练证明](results/phase15-bank.json)，再核验本机新增的证明。新记录保存在 `~/.local/share/descent/lemmas.sqlite3`，包括题面、搜索结果、候选轨迹和可复用的证明来源。只有通过核验的证明能提供引理。网页和原有 `prove` 命令保持原行为。

| 目的 | 给 `python3 -m descent.lemmas '命题'` 追加的参数 |
| --- | --- |
| 单独积累一个实验库 | `--local-db /tmp/experiment.sqlite3` |
| 只用预置训练库，隔离本机历史 | `--frozen` |
| 只用指定的训练库 | `--bank results/phase14-bank.json` |
| 从空库发现引理 | `--empty` |
| 从空库学习并导出到尚不存在的文件 | `--empty --save-bank /tmp/my-lemmas.json` |

盲测使用固定输入库。查看[本机知识库与验收方法](reports/phase16.md)、[阶段 14 盲测](reports/phase14.md)和[阶段 15 盲测](reports/phase15.md)。

### 用残差发现和神经排序尝试难题

对有多个交叉项的多项式，可以开启 `--residual`。程序会从系数反推平方项，扣除已有贡献后再尝试配方。`--neural` 用冻结的小型网络给候选排序。两者都可单独开启，任一开启时先试前 24 项，未成功再尝试全池。默认仍使用原混合策略。

```sh
python3 -m descent.lemmas 'x^4+6*x^3*z+9*x^2*z^2+4*y^4+4*y^3*z-11*y^2*z^2-6*y*z^3+9*z^4>=0' --frozen --residual --neural --seconds 2.4
```

`--frozen` 只使用预置库。去掉它可将本次已核验的引理自动存入日常库。查看[阶段 17 的训练与两轮盲测](reports/phase17.md)，了解哪些题受益、哪些题在相同时间内未能证出。

### 从空库发现引理并跨题复用

`--reduce` 利用已知等式消去干扰项，再寻找辅助引理。`--match` 把库中多项平方的系数比例迁移到新题。两者都可单独启用，搜索仍先试 24 项再试全池。下面的例子在临时目录保存经过核验的源题，不读写日常库。

```sh
demo_dir=$(mktemp -d)
python3 -m descent.lemmas 'u^2+4*v^2+w^2+4*u*v+x^2+2*x*y+y^2>=2*u*w+4*v*w' --residual --empty --save-bank "$demo_dir/bank.json" --seconds 2.4
python3 -m descent.lemmas '6*a^2+6*c^2+4*a*b^2>=4*b^2*c' --given 'b^4=a^2+c^2' --match --reduce --residual --bank "$demo_dir/bank.json" --seconds 2.4
```

第二条命令的 `phase` 为 `transfer`，`lemma_sources` 为 `[0, 0]`，表示两条引理都来自刚才保存的源题。查看[阶段 18 的排序诊断和跨题实验](reports/phase18.md)。

## 自动分类实验

在网页的“选择示例”里任选三元均值不等式或舒尔不等式。两题只给出三个非负条件。示例不传入排序、差变量或中间式。命令行可这样重放。

```sh
python3 -m descent verify '(a+b+c)^3>=27abc' results/amgm3.json --given 'a>=0,b>=0,c>=0'
python3 -m descent verify 'a(a-b)(a-c)+b(b-a)(b-c)+c(c-a)(c-b)>=0' results/schur3.json --given 'a>=0,b>=0,c>=0'
```

| 命题 | 默认访问状态 | 禁用对称复用 | 禁用大小分类 |
| --- | ---: | ---: | --- |
| [三元均值不等式](results/amgm3.md) | 85 | 270，六支均证出 | 未证出 |
| [三次舒尔不等式](results/schur3.md) | 82 | 257，六支均证出 | 未证出 |

[搜索器](descent/case_search.py)在直接推理无果后，为分支生成多种代换与分组方案，也允许不代换或不分组。每个系数子问题都交给原代数搜索器。证明深度按分类、引入差变量、分组各计一层，再加最长子证明的深度。搜索顺序优先尝试减少负项和子目标项数，找到的第一份证明未必最短。

[分类核验](descent/cases.py)从原命题重建全部排列，核对变量双射和前提，逆代差变量并重算每一项系数。复用必须直接指向已证分支。任何分支或系数缺失都会被拒绝。

这些策略目前用于不含求和的多项式非严格不等式，目标整理后次数不超过 10。一次选择至多 9 个变量排序，每个候选最多引入 8 个差变量。辅助问题初始预算为 64 次，每成功证明一个子目标返还一次，最多返还 8192 次；排序达到 6 个变量时先尝试全链间隙代换后系数全非负的批量路径，并行预计算的逐锥证书可用环境变量 `DESCENT_BULK_CHECKPOINT` 落盘以便中断后续算（指纹不一致时作废重算），worker 数可用 `DESCENT_BULK_WORKERS` 指定（缺省为核数减一，续跑时可更改）。开启反例搜索后，先用最多 32 组精确取值检查候选子目标。各系数非负是充分条件，找到子目标反例只淘汰该方案，不能据此判断原命题为假。

## 兼容原无穷递降搜索器

`search` 保留原有含义，输入等式表示要证明它没有正整数解。网页和 `prove` 中的等式则按字面待证。下面是原入口的历史证明和复现方式。

| 原题 | 搜索结果 | 证明记录 |
| --- | --- | --- |
| $x^3+y^3=z^3$ | [奇次幂分解与整数对运算](results/flt3.md) | [重放文件](results/flt3.json) |
| $x^4+y^4=t^4$ | [两次勾股参数化](results/flt4.md) | [重放文件](results/flt4.json) |
| $x^4+y^2=z^4$ | [四次幂之差不能是正平方数](results/mixed-powers.md) | [重放文件](results/mixed-powers.json) |

## 旧版幂和方程的命令行复现

在仓库根目录运行以下命令。

```sh
python3 -m descent search 'x^3+y^3=z^3'
python3 -m descent verify 'x^3+y^3=z^3' results/flt3.json
python3 -m descent search 'x^4+y^4=t^4'
python3 -m descent verify 'x^4+y^4=t^4' results/flt4.json
python3 -m descent search 'x^4+y^2=z^4'
python3 -m descent verify 'x^4+y^2=z^4' results/mixed-powers.json
python3 -m unittest discover -s tests -v
```

`search` 默认逐步加深到 11 步，找到证明后提前停止。可用 `--depth` 改上限，用 `--proof my-proof.json --markdown my-proof.md` 另存结果。`verify` 只核验已有记录，必须指定期望证明的原题。退出码 0 表示核验通过，1 表示搜索未找到证明，2 表示输入、文件或证明记录有误。

## 无穷递降中的规则和搜索

人提供通用引理、适用条件和有限的变换类型。程序枚举目标、模数、因子、坐标替换、分支及其组合，并检查能否回到同一方程的更小正整数解。

- [目标和动作生成](descent/search.py)会枚举右侧指数不小于 2 的因子。对三次方程，唯一候选等价于原题。对四次方程，还能生成右侧为平方的候选。
- [推理规则](descent/rules.py)处理最大公因数、约分、勾股参数化、代入、互素乘积拆幂和大小比较。[分支事实](descent/facts.py)记录各步骤依据。原有平方规则见[设计文档](flt4-proof-search.md)。
- [混合幂约分](descent/algebra.py)在等号两侧寻找同次幂。若两个 $j$ 次幂的底数有公因子 $d$，则 $d^j$ 也整除第三项。若第三项为 $u^k$ 且 $k$ 整除 $j$，可将 $u$ 除以 $d^{j/k}$。
- `CONJ` 在已知等式中寻找 $S=U-V$ 和 $T=U+V$，相乘消去交叉项。核验器用原等式的多项式线性组合复算结果。新解的底数可以是正整数的乘积，必须逐项代回目标方程，并证明下降量严格变小。
- [二元齐次式](descent/forms.py)用整数系数表示带符号的表达式，用有理根定理寻找一次因子。[奇次幂规则](descent/binary.py)检查能否把某个底数选为指定素数的倍数，求因子的公因子范围，比较素因子指数。一般的互素拆幂只在两两互素已证时才可使用。
- `NORM` 是预先提供的整数对引理。它适用于 $Q(u,v)=u^2+tuv+v^2$，其中 $t$ 为 $-1,0,1$ 之一，另有互素、整除和判别式条件。程序从系数计算幂的展开和所有可能分支。引理的初等推导附在[三次方程的证明](results/flt3.md#整数对引理)里。
- [核验器](descent/check.py)从原题重建事实，逐项检查分支、编号、等式和严格下降。它与搜索器共用单步规则，另用配方法枚举整数对系数以检查覆盖范围。核验命令不导入搜索模块。核验以这些数学引理为基础，没有外部形式化证明系统的认证。

## 原递降入口的对照运行

未指定 `--depth` 的实验使用默认上限 11。状态访问次数包含不同深度上限下的重复访问。可重复使用 `--disable` 禁用多条规则。

| 原题 | 额外参数 | 结果 | 状态访问次数 |
| --- | --- | --- | ---: |
| 三次 | 无 | 核验通过，最长分支 10 步 | 127 |
| 三次 | `--original-only --reverse --disable PY --disable SQ` | 核验通过，代入顺序改变 | 113 |
| 三次 | `--depth 9` | 未找到证明 | 94 |
| 三次 | `--disable NORM` | 深度 4 后没有待加深的路径 | 23 |
| 四次 | 无 | 核验通过，最长分支 10 步 | 832 |
| 四次 | `--reverse` | 核验通过，先按奇偶分支 | 608 |
| 四次 | `--depth 9` | 未找到证明 | 590 |
| 四次 | `--original-only --depth 10` | 未找到证明 | 2,012 |
| 四次 | `--disable SQ` | 勾股参数化不可用，未找到证明 | 38 |
| 混合幂 | 无 | 核验通过，最长分支 11 步 | 607 |
| 混合幂 | `--original-only --reverse` | 仅用原方程，先按奇偶分支，核验通过 | 524 |
| 混合幂 | `--depth 10` | 未找到证明 | 244 |
| 混合幂 | `--disable CONJ` | 禁用平方差消项，未找到证明 | 61 |

## 原递降入口的性能与边界

程序缓存模 4 的局部推论，分支内只对新互素事实做增量传播。若一次搜索没有任何未完成节点因深度用尽而停止，就不再加深该目标。

输入形如 `a^j + b^k = c^m`，三个变量互异，均取正整数。指数须写成至少为 2 的整数。变量名以英文字母开头，后面可接英文字母或数字。带符号的坐标只在二元齐次式内部使用。

奇次幂移项目前尝试不超过 13 的相同奇指数，枚举不超过 13 的素数 $p$，检查模 $p^2$ 的剩余类。代入后用不超过 64 的常数系数作局部同余检查。一般奇偶性推理对至多含 4 个变量的单个等式枚举模 4 的剩余类。搜索不完备，未找到证明不能据此断定原方程有解。
