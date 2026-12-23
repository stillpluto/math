# 独立实验验收 · 第二轮 E 组（证明方向与消融）

## 结论先行

- 完整组 `on` 相对 `default` 与 `off` 的正式增解为 **3 题证明**（`se-09, se-11, se-16`），无错误证明/错误反证；但同时丢失基线的 **2 题反证**（`se-03, se-22`），已解决数由 5 升至 6（净 +1）。
- 归因严格分开：`se-09` 是**仅局部见证增益**（`local` 与无引导 `ablation` 同样解出且证书逐字相同，无 `order_cover`）；`se-11, se-16` 是**真分类增益**（实际使用 `order_cover`、两分支见证与证明义务不同、且无引导未解，属排序独有）。
- 关键限定：`se-11, se-16` 的分类证书与第一代 `previous` **逐字相同**，第二代相对第一代的分类新增为 **0**；第二代唯一新增是局部见证 `se-09`。因此本轮**不能**把分类作为第二代默认能力的新增证据；另，启用组装（compose）的三组（`on/ablation/previous`）都丢失了基线的两个负例反证。
- 全部冻结散列、题面/域/given、代码快照一致；31 张原始证书独立重放：27 张非分类证书基线内核通过，4 张 `order_cover` 证书基线以「未知规则 order_cover」拒绝、仅在含该规则的两代树通过。无核验不一致需紧急报告；残余不确定性见第 6 节。

正式评分文件：`results/directions/trials/e/score.json`（SHA256 `1d2aa5a9d3b483366d73cf2a675cc9fa154e918d5566f1260fa75b93623e357d`）。全部正式计数仅以冻结原始六组 + 原题证书重放为准；第 5 节串行/改名复验只作稳定性与干预证据，不改正式计数、不择优。

## 1. 基线与逐项核对

- 工作树 `/Users/pluto/math-dirjudge`，分支 `pluto/test/dirjudge`，HEAD `bb901e2` 与各组记录的三棵受测树一致（`git worktree list` / `git status --short --branch` 已核对；未提交、未合并、未改受测代码）。
- 散列全部一致：六个冻结 summary、密封题面 `dir_sealed_e.json`（`b7ec1d32…`）、评分键 `sealed_e_key.json`（`caf5b2a3…`）。散列核对后才加载评分键。独立复核文件 `sealed_e_detail_review.md` 存在且已读（其结论为 24/24 无错键，仅作辅助，不参与正式计数）。
- 题面：六组每组 24 题的 `goal/given/domain` 与密封题面逐字一致（144 条记录，0 不一致），编号 `se-01..se-24` 连续。
- 代码版本：每组 `target.descent_snapshot` 的逐文件 SHA（基线 111 文件、两代树各 112 文件）与当前受测树逐一比对，0 不一致、0 缺失；测量 harness SHA `b70f25de…` 与记录一致。
- 真实开关/预算（各组 `preregistration` 与 `argv` 一致，单进程、同 5 秒、整数预算均未传即用默认）：

| 组 | 受测树 | 开关 | PROVED | DISPROVED | UNKNOWN | 对键正确 | candidates 合计 | wall（除 se-06） |
|---|---|---|---|---|---|---|---|---|
| default | `/Users/pluto/math` | 不传参（基线） | 3 | 2 | 19 | 5/24 | 733 | 2.36s |
| off | dirchoice | `order_splits=False` | 3 | 2 | 19 | 5/24 | 733 | 2.26s |
| local | dirchoice | `order_splits=True, split_compose=False` | 4 | 2 | 18 | 6/24 | 772 | 2.38s |
| ablation | dirchoice | `order_splits=True, split_guidance=False` | 4 | 0 | 20 | 4/24 | 1731 | 2.50s |
| on | dirchoice | `order_splits=True` | 6 | 0 | 18 | 6/24 | 1628 | 2.66s |
| previous | dircases | `order_splits=True`（第一代 splits） | 5 | 0 | 19 | 5/24 | 1789 | 3.09s |

注：`se-06` 在六组均为 5 秒超时 UNKNOWN；上表 wall 已剔除该题。`default` 与 `off` 结果集完全相同（含证书逐字相同），开关基线成立。同池同上限下，启用组装使 candidates 消耗约为基线的 2.2 倍（1628–1789 对 733），wall 增幅小是因为多数未解题在 witness 预算耗尽时即停。

## 2. 独立证书重放

对六组全部 31 张证书，以原题（goal、given 按行连接、domain）调用独立进程 `descent.qcheck.verify(..., qrep=False)`：

- 非 `order_cover` 证书 27 张：基线树 `/Users/pluto/math` 全部通过（含 `se-09` 局部见证证书、`se-03/se-22` 反例证书），且证书内部 goal/given/domain 与原题一致、无 `qrep` 节点。
- 含 `order_cover` 证书 4 张（`on` 与 `previous` 的 `se-11, se-16`）：基线内核拒绝（`ValueError: 未知规则 order_cover`），在第一代 `/Users/pluto/math-dircases` 与第二代 `/Users/pluto/math-dirchoice` 均通过；两棵树的 `descent/qcheck.py` 逐字相同，故这 4 张的通过不是第二代独有内核放行。
- 对照键：六组均无错误结论（假题无一被证真、真题无一被证假）。负例层（iii，8 题）最好为 2/8 反证（default/off/local），无误证。

## 3. 正式增解、丢失与归因

正式口径：仅当某题在 `default` 与 `off` 均未解、且新组证书经独立重验通过，才计增解。

| 组 | 相对 default/off 增解 | 相对 default 丢失 | 已解决净变化 |
|---|---|---|---|
| local | se-09（证明） | 无 | +1（6） |
| ablation | se-09（证明） | se-03, se-22（反证） | −1（4） |
| on | se-09, se-11, se-16（证明） | se-03, se-22（反证） | +1（6） |
| previous | se-11, se-16（证明） | se-03, se-22（反证） | 0（5） |

### 3.1 se-09：仅局部见证，不计分类

`local/ablation/on` 三组证书逐字相同、规则仅 `exists_intro/and_intro/atom×2`、0 次 splits 尝试、无 `order_cover`；候选数 21 而 default/off 为 20 并失败。禁用组装（local）与关闭引导（ablation）均解出，故增益只能归于启用 splits 时共享的局部见证增补，与分类、与排序均无关。相对第一代 `previous`（UNKNOWN）这是第二代的唯一新增证明。

### 3.2 se-11、se-16：真分类，且排序独有，但非第二代新增

两题在 `on` 与 `previous` 的证书逐字相同，结构为：`cut` 提出析取覆盖公式 → 单个 `order_cover` 叶子（证书只含 `{rule}`）→ `or_elim` 两分支各给不同见证与不同证明义务：

- `se-11`：覆盖 `a-b>=0 ∨ b-a>0`；左分支见证 `y=a`（末项由假设引用闭合），右分支见证 `y=b`（末项为组合证据）。splits 记录 `pair_diff` 分数 35.0、`branch_closed`，attempts=1、branch_trials=2、failures=0、candidates=41。
- `se-16`：覆盖 `a-a*a>=0 ∨ a*a-a>0`；左分支见证 `y=b+1`（组合证据），右分支见证 `y=b`（`product_order` 证据）。记录 `residual` 分数 22.5、`branch_closed`，attempts=1、branch_trials=2、candidates=48。

两题均满足预定分类标准：实际使用 `order_cover`、非空覆盖（同一多项式的负/零/正）、两分支见证不同且义务不同、原始预算内闭合；`local` 未解（排除仅局部动作），`ablation` 未解（相较无引导属排序独有：无引导时 `se-11` 的同一多项式排在第三位尝试且预算耗尽，`se-16` 的残余多项式根本未被提出）。但因第一代已以相同证书解出，两题记为分类路线有效、**不记为第二代分类增量**。

### 3.3 丢失项与旧已解退化

基线证明 `se-05, se-10, se-15` 在六组全部保留（证书逐字相同、基线重放通过），无证明退化。基线反证 `se-03, se-22` 仅在 `default/off/local` 保留，`on/ablation/previous` 全丢，且第 5 节干预确认：`on` 下两题三连跑（含改名）均为 UNKNOWN、`candidates=96` 预算耗尽，而基线改名后仍反证成功。相对第一代，`on` 无证明丢失（previous 的 5 题全保留并新增 se-09）；退化集中在负例层：启用组装即由 2/8 降至 0/8。机理与证据是组装尝试共享并耗尽 witness 预算（local 禁组装时 candidates≈20、反证正常），宜作合入前必解项，而非默认开启。

## 4. 残余预测与失败分布

按层（i 可变选择 / ii 普通构造 / iii 负例，各 8 题）对键正确数：

| 组 | i | ii | iii |
|---|---|---|---|
| default / off | 0/8 | 3/8 | 2/8 |
| local | 0/8 | 4/8 | 2/8 |
| ablation | 0/8 | 4/8 | 0/8 |
| on | 2/8 | 4/8 | 0/8 |
| previous | 2/8 | 3/8 | 0/8 |

`on` 的 splits 记录共 44 条：`failed/_Budget` 22、`failed/branch_not_closed` 3、`failed/attempt_timeout` 2、`skipped/no_evidence` 15、`branch_closed` 2。按来源：残余等式（`residual_eq`）提出 17 条、全部失败（多为预算耗尽），是最大的预算浪费源；残余（`residual`）2 条中 1 条闭合（se-16，分数 22.5）即上文分类增益，另 1 条超时失败。结论：残余预测能发现有用分类，但命中率低（1/19 残余类尝试），且高分残余等式候选大面积占用预算却基本不能闭合分支，需另行节流，不能以「提出高分候选」当作收益。

未解题的原因分工（`on` 组口径）：

- **候选完全缺失（引导无证据整池跳过）**：i 层 `se-07`（3 候选 score=0）、`se-21`（9 候选 score=0），ii 层 `se-08`（3 候选 score=0）——根本没进入分类尝试。
- **候选已试但分支未闭合/预算失败**：i 层 `se-01`（param + residual_eq×2）、`se-02`（residual_eq×3，含 attempt_timeout）、`se-13`（residual_eq/obligation×3）、`se-19`（gamma_atom/residual_eq×3）；iii 层未解 6 题同属此类（`se-04` 含 residual 超时、其余 `_Budget`），加上 `se-03/se-22` 在启用组装时同样落入此类而丢反证。
- **未到达分类层（inside_exists_enum 跳过）**：`se-14, se-17`（各 3 次）、`se-20`（2 次），该三题在 default/off 也早早耗尽 witness 预算。
- **纯时间超时**：`se-06` 六组一致 5 秒超时，无 splits 记录，属预算外不确定，不计失败逻辑（亦不计增解）。

`ablation` 记录同为 0 闭合（`_Budget` 26、`branch_not_closed` 11、`no_evidence` 15），说明无引导时同样烧预算且更差地排序；这反衬 se-11/se-16 的排序贡献是真实的，但也说明共享预算耗尽是所有启用组装共同的结构性成本。

## 5. 串行复验与变量改名（干预证据）

预定计划共 39 次单进程串行同预算（5 秒、`qrep=False`）复跑，位于系统临时目录探针（`.../T/opencode/e42/rerun_probe.py`，结果 `rerun_results.json`）；改名映射统一为 `a→x, b→z, y→w, u→p, v→q`。结果与原始干预预期全部一致、复跑证书与冻结证书逐字相同、所有复跑证书在产生树重验通过：

| 案例组 | 复跑 | 结果 |
|---|---|---|
| se-09 | on/local/ablation 原题×2 + 改名×1；off/default 原题×1 | 三启用组 3/3 证明（无 order_cover）；off/default 均 UNKNOWN，与正式归因一致 |
| se-11 | on、previous 原题×2 + 改名×1；ablation×2、local×1 | on/previous 3/3 证明（order_cover=1，改名后多项式同步变 x-z）；ablation witness_budget UNKNOWN，local UNKNOWN |
| se-16 | 同上结构 | on/previous 3/3 证明（order_cover=1，改名后 a-a*a→x-x*x）；ablation/local 均 UNKNOWN |
| se-03、se-22 | on 原题×2 + 改名×1、ablation×1、default 改名×1 | on/ablation 均 UNKNOWN（candidates=96）；default 改名仍 DISPROVED 且基线重验通过，排除「改名本身破坏」 |

代表性可复现命令（在受测树目录执行，`-B`、单进程）：

```bash
# se-11 原题在第二代树复跑（应 proved）
cd /Users/pluto/math-dirchoice && python3 -B -c "import json;from descent.qsearch import prove;b=[x for x in json.load(open('/Users/pluto/math-dirunseen/benchmarks/dir_sealed_e.json')) if x['case_id']=='se-11'][0];print(prove(b['goal'],chr(10).join(b['given']),b['domain'],time_budget=5.0,qrep=False,order_splits=True)['status'])"
# se-11 原始 on 证书：基线拒绝、dirchoice 通过
python3 -B - <<'EOF'
import json,sys
sys.path.insert(0,'.');from descent.qcheck import verify
cert=json.load(open('/Users/pluto/math-dirjudge/results/directions/trials/e/on/certs/on/se-11.proof.json'))
print(verify(cert['goal'],cert,cert['given'],cert['domain'],qrep=False))
EOF
```
（第二条须在 `/Users/pluto/math-dirchoice` 下运行得 `True`，在 `/Users/pluto/math` 下得 `ValueError: 未知规则 order_cover`。）

## 6. 风险与剩余不确定性

1. **分类证书的内核独立性有限**：`order_cover` 证书基线内核不能验，仅在两代含该规则的树通过（且两树 qcheck 逐字相同、非独立实现）。其数学内容是全序覆盖的析取，覆盖与分支证据可由证书结构直接核查；但严格「基线内核独立重放」对这 2 题不成立，已在正式评分中单列标识，不与 27 张基线证书混计。
2. **负例退化是本轮最明确的阻断级发现**：启用组装使 2/8 反证降为 0/8 且净已解决仅 +1；合入前应先解决组装与反例搜索的预算争用（例如为反例保留独立预算份额），否则默认开启会系统性伤害负例层。
3. **超时不确定性**：`se-06` 全组 5 秒超时，结论是「预算内 UNKNOWN」，不能解释为不可证；其余重要差异已由双跑 + 改名排除单次时序偶然，但原始六组本身仍是单次测量。
4. **残余预测的泛化未证**：17 条残余等式尝试全败、1 条残余闭合，样本太小，不能声称残余预测在跨题面上可靠有效；高分候选的预算节流是明确的可复用改进方向。
5. 增强总结之外的结论一律未声称：`se-09` 局部见证与 `se-11/se-16` 分类均源自受测代码既有路线，未发现需要诉诸题面专用逻辑之处；所有增益均有组间干预（local/ablation/off/default）与证书结构双证据。

## 7. 交付物

- 本报告：`reports/directions-e-second.md`
- 正式评分：`results/directions/trials/e/score.json`（含六组逐题状态、散列核对、证书重放矩阵、增解/丢失归因、39 次复跑摘要与失败分布）
- 临时探针与原始日志在系统临时目录（`.../T/opencode/e42/`：`verify_worker.py`、`prove_worker.py`、`rerun_probe.py`、`cert_replay.json`、`rerun_results.json`），未写入仓库、未改任何原始资料或受测代码。
