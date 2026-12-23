# diosplit：--discover 通用合取分解与中间结论复用

## 范围与基线

- 基线：本地 `main=518dd25`（开工核实）；开发树 `/Users/pluto/math-diosplit`，分支 `pluto/feat/diosplit`，未提交/未推送/未合并。
- 只改 `descent/qsearch.py`、新增 `tests/test_qdiscovery_andreuse.py`、本报告。未改核验器、可信规则、白名单、Exists 候选池、模推理模块；未使用冻结十题（第 2/5/6 题）与封存题。
- 既有路径核查：`Imp` 引入时已把前件加入 `gamma`（后件可用前件）；`Or` 只需一支；`gamma` 中的 `And` 已有投影拆解；只有 `And` 目标的两侧在 `_intros` 中独立搜索，已证左侧不能供右侧使用。这是本次缺口根因。

## 缺口复现（改前，同预算）

real 域，given `a>=b, b>=0, c>=d, d>=0`：

| 命题 | 改前 discovery=True |
|---|---|
| A=`a*c>=b*d` | proved（qcombine） |
| B=`a*a*c*c>=b*b*d*d` | UNKNOWN（alone） |
| B 且另以 A 为 given | proved |
| `(A) and (B)` | UNKNOWN，nodes=19，candidates=0 |

即 B 需要先证的 A 作中间前提，旧 And 独立两侧搜索无法组合。

## 方案（仅此一种，discovery 门控）

常规 And 搜索不变且先行；失败后才尝试有界复用（`discovery=True` 且 `discovery_compose=True`，默认与 compose=False 行为不变）：

1. 复用首次成功子证明（常规循环捕获 `first_left`，不重搜整树）作 `cut` 前提搜另一侧，拼 `cut+and_intro(assumption, other)`；左从未成功时才反向搜右一次取首次证明供左用。始终只用首次证明，避免左右证明笛卡尔/指数分支。
2. 对称便宜门控 `_and_reuse_direction_ok`（左右共用）：两侧须纯 `Atom`/`And` 形状、共享自由变量、无常量假侧、帮助侧非常量真、不在 `gamma` 中、自由变量在当前作用域内；`_and_reuse_helpable` 再查证明非空且非 assumption 型。反向方向在搜右侧之前先过该门控。
3. 共用拼装段 `_and_reuse_finish`：逐候选拼装后以 `_Verifier(qrep=False)` 在原 `gamma/params/goal` 自检，失败只丢该候选；自检后复查截止，过期丢弃迟到候选并上抛 `_Timeout`。成功才记 `and_reuse` 记录（终局按对象身份归因）并在 `stats['discovery']['and_reuse_actions']` 计数，总配额 4 次，`path` 令牌防循环。
4. 作用域/预算边界：见证试探期（`_disc_suspend`/`_disc_branch_depth`/联合见证实例搜索）不进入；全局 node/witness/exists/quantifier 预算与总截止照常；`_Budget/_Timeout/_SubtreeBudget` 原样上抛；无产出时正常返回，由 `search` 继续其余步骤（不吞其他分支）。

独审回归（采纳风险修正）：`((0=1) and (exists t. exists u. t*t+u*u=3)) or (exists v. v=a+b+c)`（integer）改前 discovery 因反向搜右侧 Exists 耗尽 96 候选 UNKNOWN；收紧为纯原子/合取复用并加常量假门控后 proved，candidates=1，`and_reuse_actions=0`（根本没启动无用方向），与默认路径一致。复用方向不再启动量词见证枚举。

## 改后证据（同题同预算对照）

| 结构例 | 默认 | compose=False | discovery=True |
|---|---|---|---|
| `(A) and (B)`（左→右） | UNKNOWN | UNKNOWN | proved，reuse=1，nodes=29，cand=0 |
| `(B) and (A)`（右→左） | — | — | proved，reuse=1 |
| 改名 `(u*v>=p*q) and (u*u*v*v>=p*p*q*q)` | — | — | proved，reuse=1 |
| 三重嵌套左结合 `((A)&(B))&(C)`，C 为立方版 | — | — | proved，reuse=2 |
| 三重嵌套右结合 `(A)&((B)&(C))` | — | — | proved，reuse=3 |
| Imp 包裹、ForAll 包裹同链 | — | — | proved，reuse=1 |

全部 proved 均经 `qcheck.verify(qrep=False)` 对原题复验（测试内逐例断言），证书篡改（`and_intro` assumption 下标）被独立 verify 拒绝（exit 2）。

负例/门控：

- 太弱的帮助侧 `(a*a>=b*b) and (B)`：仍 UNKNOWN，未误证。
- 假右支 `(A) and (b*b*d*d>=a*a*c*c)`：复用失败后回退反例通道，disproved 且证书可复验。
- 假左前提 `(a*c<b*d) and (B)`：未误证。
- `node_budget=5`：UNKNOWN，reason=`node_budget`，不越界。
- 单元门控：作用域外、已在 gamma、assumption 平凡证明、常量真原子、Exists 帮助侧、无共享变量、常量假目标均拒绝复用方向；过期截止/零节点预算的 `_Timeout/_Budget` 原样上抛；自检后迟到候选被丢弃且不记记录（确定性单元测试，非计时竞速）。
- 确定性：同一命题两次 proved 的 nodes/candidates 一致。

CLI：在本树以 `python3 -m descent prove '(a*c>=b*d) and (a*a*c*c>=b*b*d*d)' --discover`（重复 --given 同上条件、real）已证明并写证书；`verify --discover` 新进程复验通过。

回归（改后最终代码）：

- `tests.test_qdiscovery_andreuse`：13 tests OK。
- `test_qdiscovery + test_qproject + test_qbranch + test_discovery_conflict + test_default_search + test_discovery_cli` 及上：203 tests OK；另 `test_qjoint + test_quantified + test_qeuclid_witness + test_qcombine + test_qcompose` 122 tests OK，`test_order_cover` 14 OK。

## 得失与未解决问题

得：原子lemma链、嵌套合取、Imp/ForAll 内层合取在 discovery 下由 UNKNOWN 变 proved（同预算对照）；默认行为与 compose=False 消融不变；既有证明路径（正常 And 先行）证书逐字不变。

未解决/限制（如实）：

1. 只支持纯 Atom/And 两侧的复用；Exists/Predicate/Or/Imp 作合取侧仍走各自旧路径，未声称内层量词见证的 isolated 增益（自拟 Exists 例本来就可独立证明或无法启动）。
2. 见证试探期内的 And（如 Exists 体实例）不进入复用，以保紧预算口径逐位不变；该范围内 B 需要 A 的情形仍可能 UNKNOWN。
3. 只复用首次子证明：若首次证明不 enabling、其他证明可 enabling，不穷举（防指数分支）。
4. 增广 gamma 与原 gamma 键不同，右侧原子层可能多付一次 discovery 原子行动；由配额 4 与全局原子行动 16 界住。
5. 冻结十题结论不在本次范围（由主验收在冻结后以原题测量器执行）；模推理失配与非线性见证分别属 residue/poly 两项，本项未改相关模块，集成效果待主树合并后统一测量。
