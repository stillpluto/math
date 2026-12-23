# 量化反例树证书（多层存在量词）

## 断开点

旧反例路径只有 legacy `env` 证书：`qcheck._falsity` 对 `∃` 只在体化为
单个 Atom 且符号界可判时成立。多层 `∃x∃y. …` 的体仍是 `∃`，恒返回
`None`，故搜索找到具体参数（如 `n=3` 之于 `x^2+y^2=n`）也无法形成
可重放的否定证明，只能返回 UNKNOWN。

## 设计（不新增数学规则）

证书仍为 `{'kind':'counterexample','env':{...}}`，新增可选 `tree` 字段，
与 legacy 严格分派（无 `tree` 时行为逐字不变）：

- `env` 须恰等于参数集：单层显式 `∀` 变量或隐式自由变量，与全部
  given 自由变量之并；不得含内层绑定变量（捕获拒绝）；值须符合域
  （整数类域为整数、自然数非负、正整数为正，0 在正域拒绝）。
- given 须无量词并在该赋值下地面为真（与 legacy 同口径）。
- 否证实例由原题确定性构造（至多剥一层 `∀` 与地面为真的蕴含
  前件，捕获避免逐变量代入，含 Predicate 参数），证书不携带自报公式；
  `tree` 须以原有规则证明 `Not(实例)`，经同一 `_Verifier` 重放，
  `descent_rules`/`qrep` 消融开关同样生效。

搜索侧只在已有 env 证书上携带该子树，骨架为既有
`not_intro`+逐层 `exists_elim`（eigen 避开实例全部变量与 env 名），
末端两类通用否定：

1. 模穷尽：对末端 Atom/Predicate 合取体（整体或经 `and_elim` cut 取
   分量）以 `ntresidue` 通用候选模数集枚举，首个合法剩余类为空者
   给出既有 `residue_clash` 节点（模数/变量/前提由核验端重算）。
2. 符号矛盾：单个原子各单项式次数皆偶且同号时，用其单项式平方底
   作既有 `atom` combination 证据（平方+常数偏移），与原子的符号
   不相容由核验器裁决。

每步候选均经 `_Verifier` 自检、整树自检，返回前再经
`qcheck.verify` 按原题完整重放；枚举只用于搜索参数。

## 搜索范围与预算

- 适用：至多一个全称参数（或零参数）、given 无量词、核心至少两层
  `∃` 且体为 Atom/Predicate 合取、整系数（模路线经描述符筛选）。
  单层 `∃` 的搜索生成维持旧口径（核验器接受合规单层树证书）。
- 位置：置于原搜索与 recurrence/invariants/qrep/qspec 补救之后；
  legacy env 路径与快路径不变，第10题仍走 qrep 并返回原证书。
- 门禁：原全局预算在默认额度内耗尽（`witness_budget`/`node_budget`）
  时仍尝试；任一预算显式小于默认值时不启动（与既有补救一致，
  `witness_budget=5` 的立方和用例保持 UNKNOWN）；超时或内部核验
  失败不启动。限额：单 env 至多 0.75s、整体至多 2s 且不越总截止，
  env 至多 16 次树尝试；小值池扩至覆盖 mod 8 剩余类。
- `stats['refute']` 记录 attempted/reason/combos/tree_attempts/
  cert_kind(`modulus`|`sign`|`legacy_env`)/time。

## 验证

自拟对照见 `tests/test_qrefute.py`（17 项）：

- 正：自然域两平方和 `n=3`（mod 4）、立方和 `x=3`（mod 7）、
  自然域三平方和 `n=7`、四平方和 `=-1` 符号类（含默认 witness
  耗尽后、无参数、合取体 cut 分量）、gcd 谓词体、带 given 前提
  （`n>=0`、`n=7`）、蕴含前件、合取体、扩池后的正域。
- 负：篡改 env（错值/缺失/多余/绑定变量/非既约分数/bool）、篡改
  `enum_modulus`/`vars`/`premises`、篡改符号证据（offset/平方数/
  系数/底）、跨题/跨域/given 不一致、正域用 0、伪造树形状
  （`qrep_goal`、`assumption`、多余字段）；真题不误判；显式小预算
  与极小时间保持 UNKNOWN；legacy env 证书兼容。
- 入口：`qsearch.prove` API、CLI `prove` 与独立进程 `verify`、
  篡改后独立进程拒绝。

复现：

```
python3 -m unittest tests.test_qrefute tests.test_quantified tests.test_frozen
python3 -m unittest tests.test_qspecialize_kernel tests.test_qrep_kernel
```

结果：上述两组与 `test_qjoint/test_qrecsearch/test_qinvsearch/
test_qrep/test_qspecialize/test_qeuclid_witness/test_qinterval/
test_qinvariant/test_qrecurrence/test_qshift/test_kernel_logicbound/
test_kernel_route/test_constructive` 均通过；第10题证书与
`results/four/kernel-api.json` 快照一致（`test_qspecialize_kernel`）。

### `test_kernel_guards` 基线核查与案例拆分

实际基线：在干净 `main`（`05eb3fe…`，`-B` 只读）上单跑
`test_low_degree_quick_reject_unknown_not_disproved` 同样失败
（`proved != unknown`）；同一公式默认入口的证书树规则为
`interval_induction`、经 `qcheck.verify`（含 JSON 往返）独立重放
为 `True`，统计为 nodes=2/candidates=12/quick_reject=12；关
`invariants` 后为 unknown、无证书、nodes=2/quick_reject=12。
在本树（fourrefute）对应测试与同一脚本为同因、同统计（默认
proved 时 refute 未启动；关 invariants 时 refute 为
`inapplicable:shape`）。结论：旧预期过时——该公式已由默认入口的
interval 路线合法闭合，与本次反例改动无关，不得把真 PROVED 判错。

修复（仅本树 `tests/test_kernel_guards.py` 该案例，未放宽断言）：
原名案例改为关闭 `invariants` 的隔离还原，unknown/无证书/
quick_reject=12/nodes=2 四条原断言逐字保留并加 invariants=disabled
钉住隔离；新增默认入口案例断言 proved、树规则
`interval_induction`、`qcheck.verify` 通过及同两项统计。其等价
常态形式 `SQRT_GOAL` 的精确覆盖（含路线与篡改细节）已在
`tests/test_qinvsearch.py` 的 `assert_interval_proved`，新案例只
钉原公式本体并引用它，不重复其细节。注：
`tests/test_arithmetic_integration.py` 对同一公式的旧预期已同法
隔离（仅加 `invariants=False`，unknown/candidates≤48/无证书断言
不变），默认证真只由本节新案例对照覆盖，不重复。

### qsearch.py 最后变动说明

相对首版骨架，`descent/qsearch.py` 的最后几处变动（封存前完成，
此后 descent 冻结、108 项哈希不变）及其原因：

1. 合取 cut 分量叶子改取 eigen 代入后的叶子：首版用原绑定变量名
   的叶子与代入后 gamma 不匹配，`and_elim` 路径从不触发（四平方
   和合取符号例因此失败）。
2. 实例代入由 `_subst_env` 改逐变量捕获避免 `subst()`（搜索与
   qcheck 同口径）：前者不代入 Predicate 参数，gcd 体永不地面化；
   改后 `_tree_instance` 与搜索实例逐字一致。
3. 小值池扩至覆盖 mod 8 剩余类（自然 0..7、正整数 1..7、整数
   前缀不变后接 4..7,-3,-4）：自然域三平方和首个反例 n=7 在旧池
   外；legacy 池不变，树尝试仍受 16 次/2s 上限约束。
4. `qrep` 开关透传最终 `qcheck.verify`，且构造器异常在搜索侧
   兜底丢弃（`_false_ok` 只放宽搜索自检捕获，核验端严格性不变）：
   保证消融不可绕过、候选构造错误不冒出 `prove()`。

### 最终归档与回测

三批隔离盲测与回测的最终计数、分表与历史勘误见
[STATE.md](../STATE.md)（第三批 3→7、四张新反例由模 4/4/4/2
在 n=0/2/-2/-2 解决）。最终归档从 `math-fourreg` 按原相对路径归档
`regression-refute`（18 条：13 证 5 未知，14 个证书文件含第 10 题
API/CLI 双份）、`retest-old8`（8 条：3 证 2 否 3 未知，5 证书）、
`retest-old9`（9 条：5 证 2 否 2 未知，7 证书）的完整
`summary.json` 与 `certs/**`，逐文件散列核对一致；链接见
[STATE.md](../STATE.md) 回测表。过时区间测试的拆分见上节基线核查。
下一项为多条件合取的跨前提联立矛盾（r08 型），泛化测试另行
封存，不改原三批盲测。

## 限制与风险

- 搜索侧不生成单层 `∃`、双参数及以上、带量词 given、体含
  `Or/Not/∃` 嵌套的树反例（保持旧 UNKNOWN 口径）；核验器本身按
  上述绑定规则接受任何满足的树。
- 符号类只覆盖单项式偶次同号分解（如 `(x+y)^2=-1` 的展开交叉项
  不在内）；模类的可达剩余类受通用候选模数与枚举成本上限约束。
- 小值池有限：反例参数超出池值域（如 given 固定为 19）时仍 UNKNOWN。
- 树尝试在证明补救之后，总时限即将耗尽时可能没有剩余切片。
- 合取体只按整体模描述符或单分量 cut 处理；需要跨原子联立的
  矛盾（如 r08 的 `x+y=n ∧ xy>n²`）仍 UNKNOWN，为下一项。
