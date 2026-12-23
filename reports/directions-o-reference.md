# O 组普通统一入口对照（修订版，#194/#199/#203）

## 结论先行

主干普通统一入口冻结单次：**PROVED 9、DISPROVED 8、UNKNOWN 18、
TIMEOUT 1，correct 17，无伪证**。17 份冻结普通证书经主干
`proofcheck.verify` 新进程重放全过（ordinary 形 17，kind 形 0，
qcheck 不适用）。`so-34` 的冻结 TIMEOUT 是实际超额超时
（墙钟 11.488 秒、自报 11.432 秒 > 5 秒预算，进程正常退出、无证书），
原样保留、不计已解，也不得改写为稳定的未解对照。

搜索诊断层另行真实尝试了该入口（含 `so-34` 的原题×2、改名、缩放，
正式进程/超时同规则）：原题两跑在 18 个差集案例上全部复现冻结状态
（`so-34` 两跑诊断 TIMEOUT，11.977/12.908 秒）；改名变体对冻结已解的
reference 组合 10/10 仍解出；缩放变体仅 6/10 解出（失败 4 例单列）。
诊断尝试不覆盖冻结记录、不升级正式分数。

与七组并集的冻结已解差集：reference 独有 7 题，其中 `so-33` 经展开
同形核对属曾遇须扣减，扣后剩 6 题；七组并集独有（排除超时题）7 题，
`so-34` 因超时单列。vanish 有界差异题 `so-06` reference 冻结为 UNKNOWN，
诊断四变体亦全 UNKNOWN，该单次差异不因本对照被扣掉；但严格可重复
整体增益未在冻结层验收（见 vanish 报告）。

正式独立审查另由 Codex 完成；本报告不重跑正式测量，
#203 后未再启动任何搜索，只依据已完成的诊断结果修订文字与 JSON。

## 更正说明（相对 #172）

- 冻结证书层的改名/缩放是核验器重放，不是搜索；原报告据此称可重复
  的表述撤回。普通证书在冻结层未验证缩放（记 `not_counted`），
  搜索层缩放结果单独列于 `search_diagnosis.json`。
- 「曾遇 0」撤回：展开同形下 `so-33` 匹配旧组 `sh-18`，须扣曾遇
  （见扣减节）；文本签名的 0 只保留为文本口径。
- `so-34` 超时在诊断层被真实尝试四次并全记 TIMEOUT；
  冻结 TIMEOUT 记录本体不变。

## 冻结核验

- reference summary SHA256
  `5e4e84d5c2ff38331a1d502e1b9adc42bbd308d034526905d638381cf2508cba`；
  `direction_reference.py` `88451591…`；测量器 v9 `3a282509…`。
- 源绑定：主干树 111 文件，合并散列
  `7b24aac7bf100b317693681320ad267c89b8e8f6e3a3c822fde00076c56b9b12`，
  head `8e7ebda5…`，逐文件复算一致。36 题题面/域/5 秒预算逐题核对。
- 入口：`prove_unified(goal, "\n".join(given), domain, time_budget=5.0)`，
  库默认、无引理库/提示/缓存传入；其量化路线默认 qrep=False。
  上述通过后才读键。

## TIMEOUT 单列

`so-34` 冻结记录：TIMEOUT，`wall_s=11.488, stats_time_s=11.432 > 5.000`，
子进程 `exit_code=0`、`timed_out=false`、无证书；冻结测量进程因
problems 非空退出码 2。诊断层对该题四次尝试（原题×2、改名、缩放）
墙钟 11.977–13.663 秒、自报 11.915–13.582 秒，按正式工具相同规则
（进程上限 20 秒回收、墙钟超 7 秒或自报超 5.25 秒判 overtime）
全记 TIMEOUT。不追求完成其结果，不把超时改写为未解的稳定对照；
任何含 reference 的差集先剔除该题再报告。

## 冻结计分与重放

| 状态 | 数 | 与键 |
|---|---:|---|
| PROVED | 9 | 全对（layer 合计 8/4/5） |
| DISPROVED | 8 | 全对（domain real 11、positive 3、integer 2、natural 1） |
| UNKNOWN | 18 | — |
| TIMEOUT | 1 | 单列，不计 |

false_claims=0。证书形状 ordinary_proved 9、ordinary_counterexample 8；
主干既有 `proofcheck.verify` 原题重放 17/17 通过（与 #193 对 91 份
含本组 17 份的独立重放一致），文件散列逐份匹配。

## 与七组交叉（冻结已解差集）

reference 独有 7 题：`so-10`（反例）、`so-11`、`so-13`、`so-15`、
`so-19`、`so-30`、`so-33`。七组并集独有（排除超时题）7 题：
`so-06`、`so-08`、`so-12`、`so-22`、`so-27`、`so-28`、`so-35`；
`so-34` 为七组已解、reference 超时，单列。

逐组差集（ref∖组 / 组∖ref，* 为超时题）：

| 组 | ref∖组 | 组∖ref |
|---|---|---|
| default/off | so-05,10,11,13,15,17,19,25,30,33 | 空 |
| ablation/local | so-05,10,11,13,15,19,30,33 | so-28 |
| basis/on | 同左 8 题 | so-06, so-28, so-34* |
| previous | so-10,11,13,15,17,19,30,33 | so-08,12,22,27,28,34*,35 |

无同题方向矛盾、无伪证。证书规则构成（脚本由证书 rule 字段归类）：
普通独有 `so-10` 为反例赋值，`so-11` 消元×乘积×平方和，
`so-13` 消元×平方和，`so-15` 序分类，`so-19` 消元×分类，
`so-30` 加权均值，`so-33` 分类。
previous 独有构成：`so-05/12` product_order，`so-08/35`
cut+product_order+组合，`so-22/27` 组合。

## 扣减（分项）

- **文本同形**：0（仅文本口径，见 vanish 报告更正）。
- **展开同形/曾遇**：主干解析器、域与差式正比例归一、变量全置换、
  前提排序下，旧组 a–k、m 322 条中可比较原子 73 条，匹配
  `so-05=sh-06`、`so-22=sh-17`、`so-33=sh-18`、`so-25=sh-21`、`so-25=sj-16`；
  开发集可比 15 条无匹配。不可比较者（解析失败/非原子/带模/变量>5）
  单列计数，不得断言其余题无同形。
- **reference 独有扣曾遇**：7 题中 `so-33` 扣减，余 6 题
  （`so-10/11/13/15/19/30`）在展开口径下未见曾遇。
  `so-25` 另与 dirnull `tests/test_qvanish.py` 的
  `test_three_var_reduction` target 多项式逐系数相同（裸多项式层）；
  `so-25` 非 reference 独有，不影响上行差集，仅作更正记录。
- **旧工具覆盖**：vanish PROVED 并集 5 题中 previous 覆盖 25/28/34、
  reference 覆盖 17/25，未覆盖仅 `so-06`。
- **时间/不确定**：仅 `so-34`（冻结与诊断四跑全 TIMEOUT）。
- **机制 vs 题数**：脚本只证明展开签名层面的匹配/不匹配。
  匿名复核报告分组（`so-13/30` 共享立方恒等式、`so-19/33` 共享相邻
  整数间隙）为上界分组而非脚本证明；扣曾遇后 reference 独有 6 题
  在该上界下至多 5 个机制组（13/30 合一，余四题各一）。封存主题簇
  为部分索引，不得当完整独立性分组。`so-06` 单题不证明多种机制。

## 搜索诊断层（reference 入口）

18 差集案例 × reference 入口 × 4 变体，新进程、5 秒预算、
不传缓存，与冻结对照如下：原题两跑 18/18 复现冻结状态
（含 `so-34` 两跑诊断 TIMEOUT）；无捕获双射改名对冻结已解
10 组合全解、对冻结未解组合无新解（`so-22` 改名跑 TIMEOUT 7.260 秒
单列）；等值缩放（所有原子两边同乘 2）对冻结已解仅解
`so-05/10/17/25/30/33` 中的 6 例，`so-11/13/15/19` 为 UNKNOWN。
结论只到诊断层：原题与改名重复成立，缩放改写对普通入口不普适；
未解/超时从不计为已解，失败不择优隐藏。

## 签名证据（简明，与 vanish 报告同一题）

`so-06`：`a^4+b^4>=a^2+b^2`，given `a>=0,b>=0,a*b>=1`，real。
reference 冻结 UNKNOWN，诊断四变体全 UNKNOWN；
该题的 basis 证书、零点与缩维数据见 vanish 报告签名节，
本报告不重复展开其证明路线。

## 交付与复现

文件（最终 SHA256 在交付摘要）：`reports/directions-o-reference.md`、
`reports/directions-o-vanish.md`、`results/directions/trials/o/score.json`、
`results/directions/reference/o/comparison.json`、
`results/directions/trials/o/diagnose.py`、
`results/directions/trials/o/diagnosis.json`、
`results/directions/trials/o/search_diagnosis.py`、
`results/directions/trials/o/search_diagnosis.json`。

```bash
python3 -B results/directions/trials/o/diagnose.py --self-test
python3 -B results/directions/trials/o/search_diagnosis.py --self-test
```

（诊断重跑命令见 vanish 报告；#203 后已停止一切新搜索，
本节命令中的搜索重跑仅为复现说明，实际复核以交付的
search_diagnosis.json 与临时断点状态的已完成记录为准。）

## 局限

- 冻结层为单次运行；诊断层重复不升级正式分数。
- 超时题不得用作任一方向的稳定对照，含其差集必须先剔除。
- 同形/曾遇只覆盖可比较原子（73/322），机制分组为复核上界。
- 本报告不是独立审查结论；#193 的独立重放（91 份全过）与
  逐项删除证据已与脚本证据分栏，未把审查临时文件作为脚本依赖。
