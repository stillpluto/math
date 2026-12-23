# M 组独立实验验收 · logic 证明方向与消融（#152，依 #167 独立审查勘误修订 #169）

## 结论先行（修订口径）

冻结单跑计数不变：default/reference 7/30，previous/off/local 10/30，反馈 on 13/30，固定排序 ablation 16/30；无错向声称，无候选丢失 previous 已解集。

- **双口径接受边界**：9 张新证实例（固定臂 6 例、反馈臂 3 例，证书文本各异）在 discovery-v1 内核下全部可重放——其 qcheck/whitelist/frozen 与 logic 树字节相同，同为 KERNEL 1.8 且 order_cover（E1）是该内核既有规则。主干 1.7 只拒绝这 9 张。相对 previous，本轮 logic 搜索器**并未增加任何可信叶/规则**；增益是搜索侧在既有内核内的固定枚举。相对主干可验的净增益只有 +3 旧反例（previous 已有），可验新证明 +0。
- **建议（与审查一致）**：仅保留默认关闭发现模式内的固定枚举（discovery 开、logic_cases 固定排序），反馈暂缓。反馈独有收益 0，且相对固定臂丢失 06、21、22。
- 固定 +6 是 1 个机制家族（goal 来源二分 order_cover 枚举；5 单层、1 双层），按残余结构分四组（见 §4），分组不等于独立创新数。严格分支算术依赖：06、08、21 两侧/两层均有，22 单侧，05、12 无（公共后件）。
- local 单独收益 0（臂级从未触发 logic）。off/previous 的 +3 反例相对主干属 discovery 基线差，非本轮 logic 增量。

本文件为实验执行与复核修订，不是独立审查；#167 审查报告为 `/var/folders/.../T/tmp.1MEgeoy3HO/review.md`（只读交叉核对，未改动其文件）。正式独立审查仍待 Codex。

## 1. 身份、开键前核对与强制散列（修订）

工作树 `/Users/pluto/math-dirjudge`，分支 `pluto/test/dirjudge`。开键前核对结果与 #152 相同（摘要/题单/problems 规范散列、源快照 111/115/114 文件、题面逐行绑定、错误扫描、预注册参数全部通过，见 score.json）。归档测量器 v8（`/Users/pluto/math-discovery/benchmarks/direction_benchmark.py`，SHA-256 `3e0ff6c2…592e0`，内部 SCHEMA /9）为本轮脚本的测量器核对源；本树 `benchmarks/direction_benchmark.py` 在 #152 期间被并行工作改动（现散列 `3a282509…7c7`），本轮不依赖它、未触碰它。六组冻结 summary 与 reference summary 散列复核未变。

修订后 `diagnose.py` 的期望散列由「记录」改为**强制**：题单、problems 规范、键 v2、归档测量器、manifest 所列摘要、reference 摘要任一不符即 exit 3 且不写输出。输出必须显式指定新路径、拒绝覆盖（复现命令改为写系统临时新路径，§7）。

## 2. 计分与先验

| 组 | P/D/U | 对键正确 | 层(1/2/3)正确数 | 总秒 | Σbranch_cb | logic 截断行动数 |
|---|---|---|---|---|---|---|
| default（主干） | 1/6/23 | 7 | 2/3/2 | 8.392 | — | — |
| reference（主干 unified） | 1/6/23 | 7 | 2/3/2 | 8.403 | — | — |
| previous（首版 discovery） | 1/9/20 | 10 | 4/3/3 | 7.265 | 0 | 0 |
| off（discovery+logic=False） | 1/9/20 | 10 | 4/3/3 | 8.692 | 0 | 0 |
| local（logic_cases=False） | 1/9/20 | 10 | 4/3/3 | 9.788 | 0 | 0 |
| on（反馈全开） | 4/9/17 | 13 | 5/5/3 | 23.474 | 214 | 36 |
| ablation（固定排序） | 7/9/14 | 16 | 5/5/6 | 21.992 | 174 | 29 |

解集嵌套 default=reference(7) ⊂ previous=off=local(10) ⊂ on(13) ⊂ ablation(16)。M 为分层设计集：每层 10 题各 7 真 3 假；簇分布整除奇偶同余 10、序与单调乘积 8、gcd 与变量整除 5、二次型平方和 5、多项式符号 2；新增 6 例按层 1/2/3 分布、4 例属序与单调乘积簇。单跑、不可相加消融、不得外推总体能力。

纠正 #152 §4 末段误述：on/ablation 中 9 个 not_triggered 的 UNKNOWN 是同 9 道含整除/gcd 的真题（均未被 off 解出），不是「off 已解」；local 臂级 30/30 未触发是另一层面的事实，两者不得混同。

## 3. 信任边界与重放

73 份声称证书在各自目标树新进程重放全过（reference 另加主干 proofcheck，kind 形加 qcheck qrep=False）。交叉结果：主干 1.7 只拒 9 张新证（未知 order_cover）；discovery-v1 内核对 9 张全过。已逐字节核对三文件：discovery-v1 与 logic 的 `qcheck.py`/`whitelist.py`/`frozen.py` 相同，主干不同（1.7）。order_cover 实现（qcheck.py:578–614）：2/3 叶、同非零多项式非零比例倍、无模数、作用域内、符号并集覆盖正零负；与 1.8 白名单 E1 登记一致。本轮计分据此双口径分列：相对 previous 无可信扩张，不能称 logic 独有新核；相对主干需接纳 1.8 规则才成立。

## 4. 六例新证：分支依赖、反馈与预算

固定臂六例均由 goal 取条件、二分（08 为两层二分），无直接覆盖整题的捷径（final_direct_covers=0）；L/R 为析取引入、假设编号从 0 起（溯源见审查 §证书与干预、diagnosis cert_profiles）。

| 例 | 残余分组 | 分支算术依赖 | 固定回调 | 反馈回调/行动/截断 |
|---|---|---|---|---|
| sm-05 | 公共后件 | 无：两边同一平方组合 | 2 | 7/2/0 |
| sm-12 | 公共后件 | 无：两边同一乘积+组合 | 2 | 6/2/0 |
| sm-06 | 同向乘数比较 | 有：两侧均用分支与内层非负前提 | 2 | 12/4/2 |
| sm-08 | 分段三选（两层） | 有：两层均有实际引用 | 5 | 14/3/0 |
| sm-21 | 同向乘数比较 | 有：两侧乘积引用分支及前提 | 2 | 6/3/3 |
| sm-22 | 两侧不同下界 | 单侧：左残余用分支下界；右残余用 #0(x≥2)、#2(t≥x) 及中间证据，不用 x≤5 | 2 | 8/3/2 |

反馈失败原因按审查与原始记录勘误（替换 #152 的错误叙述）：

- sm-06、sm-22：外层回调条件已有前提对应项，异常记录丢模式，**不能从子行动反推外层先试 gamma**；两例 stats.nodes 均为 258，quantifier_budget=256 命中 1 次（非全局节点封顶）。不得归因为「gamma 优先耗光预算」。
- sm-21：外层先取目标 t−x 三分，6 次回调远低于 32 上限；callback_limit 由局部时间片返回造成（复验中回调数在原题/改名下测得 7、缩放下 3，见 §5），是时间片敏感，不是回调上限。
- sm-08 反馈证**没有 gamma 层**：先试 x²−x 二分未成，成证先按 x−1 二分，再在 x<1 下对 x²−x 三分；两个 false_elim 来自重复拆析取的冲突，并非真实符号区间不可达。
- sm-05、sm-12 反馈证分别确有以 y（05）、y/2−1（12）为条件的冗余三分层（正侧再分 x−y，零侧用等式前提，负侧验矛盾，另两处矛盾由重复拆分产生）：多余但确有引用；固定臂以单个 goal 二分、无包装复现，仍判反馈独有 0。
- 预算结构（审查引 qlogic/qsearch 行号）：候选 ≤16、每行动 ≤3 尝试、行动 ≤8、深度 2、分支回调上限 32；评分耗时不另计节点。paid/tree_paid 回调含局部探针与子调用，不求和比较。

截断字段勘误：`truncated_actions`（固定 29 / 反馈 36）是 logic 行动中止计数，与归档测量器 compact 的深度 8 清空字典是两种截断；后者使 sm-08 的 option_key 子树在 summary 中为空。终局归因以原始证书恢复（diagnosis cert_profiles），不以被清空的子树为准。

干预的区分：独立审查在其临时目录以逐节点方案（删右支/改右条件为零多项式/删覆盖证据/翻转 or_intro 选项）固定 36、反馈 31 次全拒；本轮计分脚本独立实现同一逐节点方案在系统临时目录复做 36+31=67 次并全拒（diagnosis.json interventions）。拒绝只证明证书结构完整性，不能单凭拒推出数学必要性；必要性判断以 §4 的分支引用与可达见证为准。

## 5. 补验：原题重复、改名、等价改写（修订新增）

对 6 例变化项做原题、仅改名、原子正倍缩放三种变体，固定/反馈两臂同额各 2 次（5s、qrep=False，各臂预注册参数；缩放变体为 goal+given 全原子 ×2、量词与域不变，worker 内以 AST 比例等价自检）。结果（diagnosis.json diagnostic_search）：

- 固定臂：三种变体均 6/6 两次 PROVED 且变体证书重放 verified（branch_callbacks 保持 2/2/5/2/2/2）。
- 反馈臂：06、21、22 三种变体均失败（UNKNOWN，失败留证）；05、08、12 三种变体均 PROVED+verified。21 的反馈回调在原题/改名测得 7、缩放 3（正式单跑 6），显示局部时间片敏感。
- 改名映射均为无捕获一对一替换（原题变量→未出现字母）；06 只有一个 given、08 无 given，旧版「逆序 given」确属无效改写，已弃用、不再冒充等价改写。
- 以上为临时定向诊断，不覆盖、不替代正式单跑成绩；失败项保留在诊断文件中。

签名依赖实例（sm-05）：given x≥0、y≥0、x+y≥1（real），目标 ((x≥y)∧(2(x²+y²)≥1))∨((y>x)∧(2(x²+y²)≥1))；固定臂证书为 or_elim(order_cover, x−y) 双支、每支 and_intro(分支假设, atom combination 同一平方证据)；逐节点干预全拒；原题/改名/缩放三变体固定臂各 2/2 PROVED。注意此例属公共后件组、无严格分支算术依赖，引用时不得夸大为分支推理证据；严格依赖的代表见 §4 sm-21（两支见证可达与引用并存）。

## 6. 同形统计勘误

旧版 skeleton 层实际等于 alpha（系数抽象），textual_alpha 仅解析失败时生成——命名与口径已在脚本中更正（alpha_coeff_abstract）。主同形口径改用审查 shape 方法（改名排列枚举 ≤5 变量、And/Or 左右交换、Imp 有序、忽略系数及符号、保留单项式与域）：本脚本独立实现后结果与审查一致——组内仅 sm-12/sm-29 同模板（真假相反），外部 dev 与 a–k 无整题命中（>5 变量跳过：b 1、c 2，审查记录）。同形测试未穷尽代数等价，**不得据零命中宣称全新数学结构**；也不把同形测试说成代数等价证明。sm-12 保留在增益内但标模板对混杂。

## 7. 复现命令（临时新输出，强制散列）

在仓库根目录执行（`--out` 为全新的临时路径，脚本拒绝覆盖已存在文件）：

```bash
python3 -B results/directions/trials/m/diagnose.py \
  --sealed /Users/pluto/math-dirrelations/benchmarks/dir_sealed_m.json \
  --key /Users/pluto/math-dirrelations/results/directions/sealed_m_key_v2.json \
  --manifest results/directions/trials/m/manifest.json \
  --measurer /Users/pluto/math-discovery/benchmarks/direction_benchmark.py \
  --expect-measurer-sha256 3e0ff6c243b427ca1278640d7840ac4ccf6afba87432883dc05c47d9e929c5e0 \
  --expect-reference-summary-sha256 49da0ffa87ef96cd96ce22bd8620e548ae0cafe009780c106db2fce95461e921 \
  --expect-input-sha256 d46ccfcece436b4640ed61fea732290b950faafada3c8d2e9a1ed7ea6c527056 \
  --expect-problems-sha256 419f5e3ac81cf53ef9ef8ad5b221eb351723160b5e16da3927b85e91e99cf9f5 \
  --expect-key-sha256 af10c5644ae9bb7a19a2f714edaef6c84a7df2b2c0e5db59d4dc573cd5a17659 \
  --group default=results/directions/trials/m/default/summary.json \
  --group off=results/directions/trials/m/off/summary.json \
  --group local=results/directions/trials/m/local/summary.json \
  --group on=results/directions/trials/m/on/summary.json \
  --group ablation=results/directions/trials/m/ablation/summary.json \
  --group previous=results/directions/trials/m/previous/summary.json \
  --reference-group reference=results/directions/reference/m/summary.json \
  --allow-target /Users/pluto/math --allow-target /Users/pluto/math-dirlogic \
  --allow-target /Users/pluto/math-discovery --cross-target /Users/pluto/math \
  --cross-discovery-target /Users/pluto/math-discovery \
  --external dev=benchmarks/dir_development.json \
  --external sealed-a=/Users/pluto/math-discovery/benchmarks/dir_sealed_a.json \
  --external sealed-b=/Users/pluto/math-discovery/benchmarks/dir_sealed_b.json \
  --external sealed-c=/Users/pluto/math-discovery/benchmarks/dir_sealed_c.json \
  --external sealed-d=/Users/pluto/math-discovery/benchmarks/dir_sealed_d.json \
  --external sealed-e=/Users/pluto/math-discovery/benchmarks/dir_sealed_e.json \
  --external sealed-f=/Users/pluto/math-discovery/benchmarks/dir_sealed_f.json \
  --external sealed-g=/Users/pluto/math-discovery/benchmarks/dir_sealed_g.json \
  --external sealed-h=/Users/pluto/math-discovery/benchmarks/dir_sealed_h.json \
  --external sealed-i=/Users/pluto/math-discovery/benchmarks/dir_sealed_i.json \
  --external sealed-j=/Users/pluto/math-discovery/benchmarks/dir_sealed_j.json \
  --external sealed-k=/Users/pluto/math-dirsystems/benchmarks/dir_sealed_k.json \
  --diag-arm ablation --diag-arm on --diag-baseline off --diag-repeats 2 \
  --temp-parent <系统临时目录> --out <全新临时输出路径如 /tmp/m169-diagnosis.json>
```

脚本已实际完成：强制散列、73 证双交叉重放、逐节点干预、三种变体复验、shape_perm 同形、截断计数。未做：重跑正式测量、独立审查裁定。

## 8. 风险

- 1.7→1.8 内核接纳与否决定主干口径计数（+0 证明），须 Codex 裁定；相对 previous 无新可信规则，这一点不得再表述为 logic 新核。
- sm-21 的回调数随变体在 3–7 间波动，提示局部时间片敏感；反馈失败原因以记录为准，不做超出记录的因果断言。
- M 为模板复用设计集（shape 对 12/29 等），所有比率不得外推。

交付：`results/directions/trials/m/score.json`、`results/directions/trials/m/diagnosis.json`、`results/directions/trials/m/diagnose.py`、`reports/directions-m-reference.md`、`results/directions/reference/m/comparison.json` 与本文件，共 6 件（散列见提交记录；不提交 Git）。
