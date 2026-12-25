# 初等数学证明搜索器

Python 搜索候选，Lean 4 核验正式证明和反例。命令行的 `prove` 与 `verify` 共用[重放入口](lean_replay/check.py)。只要 Lean 没有通过编译和公理检查，就不会发布正式结论。当前覆盖范围见 [Lean 重放说明](lean_replay/README.md)。

## 运行

需要 Python 3.10+。正式核验另需 Lean 4.22.0 和固定版本的 Mathlib。安装了 Elan 后，在仓库根目录准备依赖。

```sh
cd lean_replay
lake update
lake exe cache get Mathlib/Tactic/Ring.lean Mathlib/Data/Real/Basic.lean Mathlib/Tactic/NormNum/Ineq.lean Mathlib/Tactic/NormNum/Pow.lean \
  Mathlib/Tactic/NormNum/DivMod.lean Mathlib/Tactic/Linarith/Frontend.lean Mathlib/Tactic/Positivity/Basic.lean
cd ..
```

以下示例先证明整数命题，再对同一表达式寻找实数反例。实数域中取 `x = 1/2` 即可推翻结论。

```sh
out="$(mktemp -d)"
python3 -m descent prove 'x^2>=x' --domain integer --proof "$out/int.json" --lean "$out/int.lean"
python3 -m descent verify 'x^2>=x' "$out/int.json" --domain integer
python3 -m descent prove 'x^2>=x' --proof "$out/real.json" --lean "$out/real.lean"
python3 -m descent verify 'x^2>=x' "$out/real.json"
python3 -m descent prove 'x^2+y^2>=50' --given 'x+y=10'
python3 -m descent prove '6|n^3-n' --domain integer
```

- `--domain` 可选 `real`（默认）、`integer`、`natural`（含零）或 `positive`（正整数）。乘法显式写 `*`，幂写 `^`，条件按顺序逐条传 `--given`。
- 重放时独立输入原题、前提和变量域。请勿直接从证书取出这些字段作为原题。保留相同的公式拼写。
- `--proof` 保存 JSON，`--markdown` 保存报告。正式入口的 `--lean` 仅在通过后写出完整定理，目标文件须不存在。未指定 JSON 或报告路径时，搜索结果打印到终端。

| 正式入口的结果 | 退出码 | 含义 |
| --- | --- | --- |
| `PROVED` | 0 | Lean 已核验命题 |
| `DISPROVED` | 0 | Lean 已核验原命题的否定 |
| `UNKNOWN` | 1 | 搜索未决、证书尚未支持或 Lean 超时 |
| 错误 | 2 | 证书被拒绝、输入或运行环境出错。无法据此推断命题真假 |

## 量化与构造

量化公式支持全称、存在、合取、析取、否定与蕴含。下例中搜索器按参数的符号分类，Lean 对每个分支核对非负见证和平方等式。

```sh
out="$(mktemp -d)"
goal='exists w. w>=0 and w*w=u*u'
python3 -m descent prove "$goal" --discover --proof "$out/abs.json" --lean "$out/abs.lean"
python3 -m descent verify "$goal" "$out/abs.json" --discover
python3 -m descent prove '∀n. ∃m. m=n+1 ∧ m>n' --domain integer
python3 -m descent prove 'exists x: exists y: a*x+b*y=d' --given 'gcd(a,b)=d' --domain integer
```

量化题和 `--discover` 模式的 `prove`、`candidate` 可用 `--budget-scale N` 同比例调整主搜索预算。默认倍数为 1。设为 72 时，单题搜索从 10 秒增加到 720 秒，节点从 2,048 增加到 147,456，见证从 96 增加到 6,912。单个存在量词的候选数、量词子树节点数和递归见证时间也按同一倍数增加。局部算法仍有各自的限制，搜索可能提前停止。该选项不改变 Lean 核验时限和证明标准。

```sh
python3 -m descent prove 'x^2+y^2!=n' --given '4|n-3' --domain integer
python3 -m descent prove 'y^2!=x^3+7' --domain integer --discover --budget-scale 72
```

正整数构造递降可用普通或量化入口。以下命令从题面搜索、保存证书，再独立重放。

```sh
out="$(mktemp -d)"
goal='x^4+y^4!=z^4'
python3 -m descent prove "$goal" --domain positive --proof "$out/descent.json"
python3 -m descent verify "$goal" "$out/descent.json" --domain positive --lean "$out/descent.lean"
```

## 实验动作开关（默认关）

`prove` 与 `candidate` 的三个代数与计数开关默认关闭，可独立或联用。另有[辅助引理搜索](#试用一条辅助引理)，需要同时开启 `--discover`。

- `--experimental-poly-factor`（F）与 `--experimental-poly-order`（O）：F 对目标及派生多项式做通用分解/配凑，O 从可证前提构造乘积序组合；同时开启时共享候选与符号证据。只产出 `poly_factor_order` 叶（白名单 E1），目标须为单个严格或非严格原子序关系（`>` 或 `>=`），两个非平凡因子及目标/平方底为整数系数多项式。余项分解中，等式前提可用任意有理系数线性组合，序前提系数必须为正，平方项系数为正，常数偏移非负；弱界不能冒充严格界，等式目标不在此规则内。两开关透传量化入口和普通算术入口。
- `--finite-count`：有限计数碰撞（`finite_collision`，白名单 E2）。仅自然数域量化目标；剥去全称与蕴含前缀后须为双存在闭包，合取体恰含双上界 `a<=U`、`b<=U`（同一外部参数整系数多项式上界）、不同性 `a!=b`、碰撞 `K|F(b)-F(a)`（可带 `0<=a`、`0<=b`），且前提可核出 `K>0` 与 `K<=U`（常量或多项式恒等特例在核验端重算）。映射 `F` 由差式分离并以整系数多项式核验；节点可出现在任意子目标深度。仅量化入口透传；非量化题仍走原路径，不强制切换量化入口。

规则依据与限制：`poly_factor_order` 是 E1 有序环符号重算，因子符号须由符号证据核验、余项逐项重算，不使用高级定理；`finite_collision` 是 E2 有限计数与带余除法，Lean 以列表无重复长度归纳重证，不调用 Finset/基数鸽巢定理。核验失败或搜索 `UNKNOWN` 只说明该充分形状/预算未成功，不是命题为假。

代表性正式重放命令（导出后单独 `lean` 编译并核对公理；三例是合入后链路实测，不是十题或面板成绩，历史单线成绩见 [STATE.md](STATE.md)）：

```sh
out="$(mktemp -d)"
# 代数 F/O
python3 -m descent prove 'a^2>=b^2' --given 'a>=b' --given 'b>=0' --domain integer \
  --experimental-poly-factor --experimental-poly-order \
  --proof "$out/algebra.json" --lean "$out/algebra.lean"
python3 -m descent verify 'a^2>=b^2' --given 'a>=b' --given 'b>=0' --domain integer \
  "$out/algebra.json" --lean "$out/algebra_verify.lean"
# 有限计数
python3 -m descent prove 'exists a. exists b. a<=n and b<=n and a!=b and k*k|(b-a)' \
  --given 'k>0' --given 'k*k<=n' --domain natural --finite-count \
  --proof "$out/count.json" --lean "$out/count.lean"
python3 -m descent verify 'exists a. exists b. a<=n and b<=n and a!=b and k*k|(b-a)' \
  --given 'k>0' --given 'k*k<=n' --domain natural "$out/count.json" \
  --lean "$out/count_verify.lean"
# 三开关联用
goal='forall k. forall n. forall a. forall b. (k>0 and k*k<=n and a>=b and b>=0) => ((exists x. exists y. x<=n and y<=n and x!=y and k*k|(y-x)) and a^2>=b^2)'
python3 -m descent prove "$goal" --domain natural \
  --experimental-poly-factor --experimental-poly-order --finite-count \
  --proof "$out/joint.json" --lean "$out/joint.lean"
python3 -m descent verify "$goal" --domain natural "$out/joint.json" \
  --lean "$out/joint_verify.lean"
```

导出文件已内联所需重放引理及 `#print axioms checked_candidate`；在固定 Lean 4.22.0 + Mathlib 环境分别执行 `lean`，应退出码 0、无 `sorry`，公理仅为 `propext`、`Classical.choice`、`Quot.sound`。

## 试用一条辅助引理

`--experimental-lemmas` 只与 `--discover` 一起用于 `prove` 或 `candidate`，默认关闭。现有搜索结束仍未决且有剩余预算时，尝试在全称量词和蕴含前件的作用域内，给完整的多项式序目标补一条中间命题。暂不为存在构造、析取或整除目标生成引理。

```sh
out="$(mktemp -d)"
goal='forall m,n. m^4-2*m^3+2*m^2-3*m+2+(3*m-5*n^2)^2>=0'
python3 -m descent prove "$goal" --domain integer --discover --experimental-lemmas --proof "$out/goal.json"
python3 -m descent verify "$goal" "$out/goal.json" --domain integer --discover
```

上例中，搜索器拿到的是展开式。[反推过程](descent/qlemma_gap.py)从交叉项与两个平方项的系数恢复 `(3m−5n²)²`，于是只需补证 `m⁴−2m³+2m²−3m+2 ≥ 0`。后一条只含一个整数变量，已有的一元多项式规则可独立证明它。这个例子用于开发检查。

1. [分析未解目标](descent/qlemma.py)。查看原子搜索缓存里有没有同一目标的失败记录，保留全称变量的对应关系、严格性和仅凭变量域看不出非负的项。各项可以互相抵消，这份记录只供搜索使用。
2. 从目标减去能识别的正权平方或已知界，把尚缺的部分作为候选。保留具体分解，供假设下试解。能交给已有一元整数非负规则的余项优先。其他新余项排在一元全称、双界合取、子多项式和幂界之后。不同来源给出同一条界时保留原有来源的优先级。
3. 先找反例。有线性等式时，用有理数精确解方程来调整采样点，逐个复查定义域和全部前提。找到反例只淘汰对应引理。未找到反例的候选才进入试用。
4. 暂时加入引理，须能解出完整原题。用 `0=0` 替换引理后，原证据还成立则放弃。只从原前提独立证明留下的引理，不递归发明引理。
5. 用既有 `cut` 规则连接两份证据。在整数域，以 `cP²=(c/d²)(dP)²` 清除平方底式的分母，避免整数除法改变表达式。最终以 `prove` 或 `verify` 对完整原题的 Lean 重放为准。

- 排除同一多项式的比例改写、已知等式的常数线性组合改写以及原前提直接蕴含的原子。展开后每项按一次系数和变量出现次数计，连接词与量词各计一。候选总计必须严格更小，次数不得升高。这是搜索难度的近似，不能识别全部数学等价形式。
- 最多保留 32 条，试用至多 6 条。每次试用至多 128 节点及 1.2 秒，引理自证至多 48 节点及 0.6 秒。全部从单题原有总预算中扣除。调用 `qsearch.prove(..., discovery=True, lemma_discovery=True)` 时，若尝试此路线，可在 `stats['lemma_discovery']` 中查看候选名次、反例和失败阶段。Python 结果仅代表候选。
- 在 `stats['lemma_discovery']` 内，`analysis.unresolved_terms` 给出待解释的项，`records` 按检查顺序记录名次、反例或分解。`reason` 区分原搜索已停止（`base_stopped`）、不支持的题形（`unsupported_shape`）、无候选（`no_candidates`）、全部被反例排除（`refuted_all`）、假设不足（`goal_open`）、引理未证（`lemma_open`）和证书已组合（`assembled`）。原路径直接成功时不会启动这一路线。
- 可运行 `python3 -B -m unittest tests.test_qlemma tests.test_qlemma_gap tests.test_qlemma_proof` 检查过滤、预算、篡改和原题重放。正式 CLI 检查需要 Lean 与 Mathlib。

### 怎样独立证明候选

假设试用已经解出原题且证据依赖引理时，[自证搜索](descent/qlemma_proof.py)只拿原前提和候选本身。在已有原子搜索未找到证据时，尝试配方和利用等式的幂消去高次项。配方时可先解线性方程猜测系数，最后逐项核对平方和恒等式、权重和常数余量。

开启 `--experimental-poly-order` 时还可以从变量的非负性和单变量上下界逐步推出乘积的界。开启 `--experimental-poly-factor` 时还可以试除两个已知符号的因子、提出一元多项式中的偶次因子，或在自然数域将单项式与平方和分开。这些步骤使用现有规则输出证据，仍受每次引理自证 48 节点和 0.6 秒的限制。成功的搜索路径可在相应候选的 `proof_method` 字段查看。

例如在实数条件 `p+2q=9` 下，程序能从下式分出平方项，留下 `p²+2q²≥27`。减去前提的 6 倍，左侧与右侧的差就写成 `(p−3)²+2(q−3)²`。这条命令保留完整证书供独立重放。

```sh
out="$(mktemp -d)"
goal='p^2+2*q^2+(4*r^2-7*p)^2>=27'
python3 -m descent prove "$goal" --given 'p+2*q=9' --domain real --discover \
  --experimental-lemmas --proof "$out/affine.json"
python3 -m descent verify "$goal" "$out/affine.json" --given 'p+2*q=9' --domain real --discover
```

## 从解题记录中学习

实验入口默认关闭。下面的练习先分别处理两个整数幂界，再让系统处理同时需要两条界的目标。须已配置 Lean 和 Mathlib。

```sh
out="$(mktemp -d)"
cat > "$out/questions.jsonl" <<'JSON'
{"goal":"forall t. t^4>=t","domain":"integer"}
{"goal":"forall z. z^6>=z","domain":"integer"}
{"goal":"forall x,y. x^4+y^6>=x+y","domain":"integer"}
JSON
python3 -B -m descent.qpractice "$out/questions.jsonl" --out "$out/run"
python3 -B -m descent.qexperience "$out/run/records.jsonl" --out "$out/model.json"
goal='forall x,y. x^4+y^6>=x+y'
python3 -B -m descent prove "$goal" --domain integer --discover --experimental-lemmas \
  --experience "$out/model.json" --proof "$out/proof.json" --lean "$out/result.lean"
python3 -B -m descent verify "$goal" "$out/proof.json" --domain integer --discover
```

- [顺序练习](descent/qpractice.py)每行只读取 `goal`、`domain` 和可选的 `given`（前提列表或文本）。每题先保存 `before.json`，再搜索并保存 `search.json`。只有通过 Lean 的证明才作为成功轨迹学习。未解决的题只提供系数关系，不假定其成立。对已推翻的一元整数或自然数界，程序可尝试增加常数并全域重证。原结论仍为 `DISPROVED`。核验失败会保留审计文件并停止。
- `experience.json` 为最后的搜索参数。继续练习时给 `descent.qpractice` 传入 `--history "$out/run/records.jsonl"` 并选择新的输出目录。新的记录文件会保留此前历史。固定测试应事先冻结参数，整批题用同一文件，避免把先看到的测试题作为训练。
- [参数提炼](descent/qexperience.py)可单独读取练习记录或每行一份自然演绎证明或反例证书。它从证明中提取平方系数比，也从整数与自然数目标中提取同底幂的系数关系。每题对同一结构最多投一票。用反例点估计常数修正后，必须另外验证整个半轴上的非负性。每类保留至多 32 个结构，文件内没有目标题号、解答或授权标记。
- [跨题组合](descent/qtransfer.py)在原搜索未解后，先尝试把已有参数用到新题的单项式及和差。用精确有理数联立求解非负组合，至多使用 6 个一元引理实例。每个用到的规律都从空前提重新证明，逐一实例化并与原前提、平方项合成原题。不成功时继续尝试普通一层引理，所有路径共享单题预算。该实验仅处理多项式弱不等式，尚不能学习任意证明程序。
- 当组合器报告有某个单项式缺失时，会尝试补充能产生该项的平方。加上 `--experimental-poly-factor` 后，还可给一元规律寻找非负乘子，必须显式证明乘子的符号。每次组合最多保留 32 个一元实例和 64 个二项平方提示，两次求解共享 0.6 秒局部时限。顺序练习默认启用因子、乘积序和有限计数实验。
- 查看 `search.json` 的 `stats.lemma_discovery.experience` 可区分使用了哪些系数和平方比例、组合是否成功。`--experience` 只在同时启用 `--discover`、`--experimental-lemmas` 的 `candidate` 和 `prove` 上可用。传给系统的参数不能授权任何结论。最后的 `verify` 无须训练数据或模型文件。

## 查看 Python 候选

预设表示法（qrep、qspec）仅供候选实验，不接入 Lean。以下命令可单独保存搜索结果和运行 Python 精确预检，无须 Lean。两条命令的退出码 0 只表示相应步骤完成。

```sh
out="$(mktemp -d)"
goal='exists w. w>=0 and w*w=u*u'
python3 -m descent candidate "$goal" --discover --proof "$out/candidate.json"
python3 -m descent inspect "$goal" "$out/candidate.json" --discover
```

`--discover` 开启自动发现，`candidate --experimental-qrep` 开启预设表示法。两者默认关闭、互斥。预设路线不计入自主发现。命令行默认用构造递降。候选实验可用 `--disable PY`、`--disable SQ` 对原有预置规则做消融。底层 Python API 的 `proved` 和 `disproved` 仅供候选搜索与实验统计。

## 验收和历史

```sh
python3 -m unittest tests.test_frozen tests.test_discovery_cli tests.test_kernel_route
python3 -m unittest discover -s lean_replay -t .
```

验收 Lean 时请确认已运行真实编译测试。环境配置和批量变异核验见 [Lean 重放说明](lean_replay/README.md)。当前边界与历史实验索引见 [STATE.md](STATE.md)。

清理前的完整版本保存在 [pre-lean4-cleanup-20261224](https://github.com/stillpluto/math/tree/pre-lean4-cleanup-20261224)。旧网页、旧版证书工具、历史报告与实验数据使用该标签复现。
