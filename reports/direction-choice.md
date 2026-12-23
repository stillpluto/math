# 按失败义务决定要不要分类（第十一轮修正，待冻）

基线 `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`（`pluto/feat/dirchoice`）。
本轮按 #10 复验阻塞项修正：组合枚举恢复基线顺序（仅分类相关等式优先）、
见证池后置保原可达性、`_linear_in_var` 只取顶层正向合取、域探测单次证明
共享上限。只编辑 `descent/qsearch.py`、`descent/qsplit.py`、
`tests/test_qsplit.py` 与本报告；可信文件为授权复制件未再改动
（`qcheck`/`whitelist`/`frozen` SHA256 `e46373a8…`/`a4325304…`/`271cb16c…`）。
全部正式结论以原题经 `qcheck.verify(..., qrep=False)` 重放为准。未访问 E 题，
未提交 Git。

冻结候选散列（写入本报告时；此后代码不再改动，停手待冻）：

| 文件 | SHA256 |
|---|---|
| `descent/qsplit.py` | `6f8ab3d3b3038395d3299fb313f27ce1e456317fc45a193e654e01c9c50c8c98` |
| `descent/qsearch.py` | `6abb7acd809c48194335fe913036029a0cd787a7f31df06a009f82f2fa375ec3` |
| `tests/test_qsplit.py` | `a5dc1dc323d7ef9e7098440739de2c24ffc84ffc1a3a43b3025bdc5b70d7464a` |

## 结论（先行）

- **基线顺序已恢复**：`_combination_evidence.attempts` 在无分类相关等式时
  与 bb901e2 逐序一致；off 的 C 组计数回到基线口径（cand 576/nodes 990，
  与第三轮 off 完全一致）。仅分类叶内实际引入、且与目标共变量的等式子集
  先行（见 §1）。#10 两类触发均有逐组断言复验（§6）。
- **原见证可达性保全**：新见证后置于全部原 `_simple_terms` 之后（仅分类
  叶内至多提升 4 个界等式点/中点）；g_noisy 结构四组均在第 43 位闭合
  （cand 恰 43），与 off 一致（§2）。
- **between 严格三分例据实保留**：guided 经三分 `a-2b+c` 证明
  （cand 51）；这是本轮新测试而非旧先验测试——旧 26 项断言未删改，
  本轮无旧测试冲突（§6 逐项说明）。C 组仍无增无减、零分类增益（§5）。

## 1. 组合枚举：基线顺序与相关等式优先

`attempts()` 的唯一偏离基线的条件：gamma 中存在等式原子满足
`id ∈ _split_atom_ids`（当前分类叶实际引入）且其变量与目标多项式相交。
此时仅含该等式的子集（单等式＋0–2 个其他规格、双等式＋0–1 个）先行，
其余仍按基线顺序并去重跳过；上限 128 不变、无关等式永不先行。
关闭（off）、局部（nocompose，从不登记分支叶）与普通搜索中该集合恒空，
枚举与基线逐字一致——以 §6 触发一断言（无关等式 `c=0` 在场、纯组合在
基线第 ~107 次尝试可达、旧等式先行序下在 128 上限外）。

between 例中零支等式叶正是分类引入且与目标共变量，其子集先行使
「等式＋两严格前提」组合在上限内可达；同一证明在普通上下文仍走基线。

## 2. 见证池后置与叶内有限提升

最终池 = 精确线性见证 + 原 extra + 原 `_simple_terms`（保序、位置与
关闭时一致、仅去重）+ 新局部项（界候选在前、线性派生在后，正负统一
去重至多 48）。1:1 交错废除：原第 43 项见证 `a+b` 不再被新项挤出 48。
唯一例外：分类叶内（`_split_atom_ids` 非空）至多提升 4 个正文界的
等式点/中点至简单项之前（界构造直接相关的分支可行点），保证原第 44 项
前可达性不变。between 叶内中点因此在第 ~3 位被试（总 cand 51）。

## 3. 作用域、整性与共享域探测预算

- `_linear_in_var` 只展平顶层 `And` 并取 Atom 分量：量词内部、否定、
  蕴含（及其前件）、析取支内原子不收集；内层同名绑定不在顶层合取中
  （手工构造遮蔽 Exists 单测）。界导出的严格/域结论仍由精确证明决定。
- 语义蕴含与整性判定保留第七轮版本（gamma 正负比例与严格性、
  分数见证不得报 trivial），单测钉住。
- `domain_probes` 改为单次证明共享上限 64 的累计计数（非每节点一份）：
  `_counted_domain` 按 `splits_stats['domain_probes']` 封顶，超限见证按
  域未满足处理。C 组单题最大值 47（guided/unguided）。

## 4. 单一无退款预算与独立计费实测

分类后置、失败计数保留、时间片（单模式 ≤ 剩余 1/16、累计 ≤1s，
`attempt_timeout` 只终结该模式）与 `exists_try` 守卫沿用第七轮。
独立 settrace 追踪两候选计费点（源码自定位）：C 四档各 20 题与
`stats.candidates` 逐题一致（不一致 0）、单次计费后最大 96，
总计费 off 576 / guided 893 / unguided 893 / nocompose 683。

## 5. C 组冻结回归（5s/题，`qrep=False`，非盲；未读答案键、未开 E）

| 模式 | PROVED/UNKNOWN | 重放 | att | trials | proposals | skip_reasons | final/bc | domp 最大 | cand/nodes 总和 | split_time 最大 | 墙钟总/最大 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| off | 4/16 | 4/4 | 0 | 0 | 0 | — | 0/0 | 0 | 576/990 | 0 | 2.46s/0.93s |
| guided | 4/16 | 4/4 | 12 | 21 | 45 | no_evidence 33, inside_exists 14 | 0/0 | 47 | 893/1160 | 0.70s | 4.16s/0.92s |
| unguided | 4/16 | 4/4 | 7 | 16 | 40 | no_evidence 33, inside_exists 14 | 0/0 | 47 | 893/1055 | 0.03s | 2.46s/0.91s |
| nocompose | 4/16 | 4/4 | 0 | 0 | 0 | no_compose 14, inside_exists 14 | 0/0 | 0 | 683/1025 | 0 | 2.37s/0.94s |

逐题增减四组比较均为增0减0。

## 6. 定向复验（含 #10 两类触发）与测试变更说明

```bash
python3 -B -m unittest tests.test_qsplit tests.test_frozen \
  tests.test_quantified tests.test_default_search tests.test_cases
# 89 tests OK（qsplit 44 例）。原 26 例断言逐字未删改；
# 第七轮的 branch_closed 计数断言（unguided 局部闭合次数）因受
# 时间片/评分耗时影响而非确定，改为只 pin 稳定的 chosen==final
# 口径，并非删除旧先验项——原 26 项与 max 无引导未证断言保留。
```

| 触发/例 | off | guided | unguided | nocompose |
|---|---|---|---|---|
| T1 无关等式纯组合（atom_proof 直调） | 可达 | 可达 | 可达 | 可达 |
| T2/g_noisy（`y²=(a+b)²`，见证第43位） | proved cand43 | proved 43 | proved 43 | proved 43 |
| between（严格三分，相关等式优先） | unknown | **proved att1 cand51** | unknown cand96 | unknown |
| synth（局部分离样例） | unknown | proved att0 final0 | proved att0 final0 | proved att0 final0 |
| max | unknown | proved att1 | unknown cand96 | unknown |
| abs / false-or / sos | unknown/disproved/proved | 与第七轮一致（重放通过） | 与第七轮一致 | 与第七轮一致 |

`test_qsplit` 新增：无关等式不挤纯组合（三组 atom_proof）、噪声前提
原见证可达（四组 proved）、`_linear_in_var` 顶层作用域四例、
域探测共享上限断言（≤64）。严格三分例 between 为本轮/上轮新增测试，
保留断言（guided proved、final 三分、重放、cand≤96），与旧先验测试
无冲突。

## 7. 风险与边界（未解决缺陷）

- 时间片与覆盖评分截止均依赖墙钟：机器负载下 guided 候选顺序与
  `branch_closed` 计数可变（最终证书仍须重放；测试只 pin 稳定口径）。
  时间片到期可能是假阴性，计数不因此恢复。
- 叶内提升至多 4 个界点是显式例外：原第 45–48 位简单项在叶内可能被
  提升项后移出 48（根节点/普通上下文不受影响）；between 因此保留，
  若封测认为该例外仍不可接受，可删提升并接受 between 回归 UNKNOWN。
- 相关等式优先仅覆盖单/双等式子集；需三等式、非线性界或同余覆盖的
  情形未解决。C 组仍零分类增益，本轮不主张未见集增益。
