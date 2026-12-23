# 第二轮 F 组独立验收（assignment_seq=37）

## 结论

六组共 144 条记录全部为 UNKNOWN：无增解、无丢失、无错误结论、无正式证书。
按预固定标准，**多事实创新不成立（未证实）**；本批结果构成对当前上限下
双事实组合增益主张的反证，不以开发集替代。UNKNOWN 不等于证伪。

评分文件：`results/directions/trials/f/score.json`（聚合口径，不含题面与逐题答案映射）。

## 1. 冻结散列与输入核对（先于加载评分键）

- 六组 `summary.json` 的 SHA-256 与任务冻结值逐项一致（6/6）。
- 题面文件与评分键文件 SHA-256 与任务指定值一致；独立复核报告存在
  （`/tmp/sealed_f_audit.YUlNw2/anonymous_report.md`，散列
  `e7cc919f…`，仅作交叉参考，不作评分依据）。
- 题面：24 条全部有效，`given` 全部为空；域分布为 natural 8、real 6、
  integer 5、positive 5。归一化后 `problems_sha256` 复算为
  `dbe23875…`，与清单一致；六组记录中的题面（goal/given/domain）与
  输入逐条、逐序完全一致。
- 代码版本：三棵受测树（基线 `main`、第一代、第二代合成树）当前
  HEAD 均为 `bb901e2…`；当前 `descent/` 合并散列与六组测量快照一致
  （111/112/113 个文件）；测量器与 `four_transfer` 散列与清单一致；
  新增代的 `qsearch/qabstract/qsynthesis` 及第一代 `qsearch` 文件散列
  与清单一致。基线 `qcheck` 散列与快照一致。
- 真实开关/预算：六组均为 5 秒/题、整数预算均未传（None）、
  `qrep=False`。参数映射与测量器唯一映射表一致：default 不传分量参数
  （基线树入口本无分量参数，无失配）；previous 仅传单引理抽象开启；
  off 关闭抽象；local 仅单引理（合成关闭）；ablation 为双事实同池
  未导引（`abstraction_guidance=False`）；on 为双事实完整导引。
  合成两路共用 4000 次线性求解上限（代码与记录一致）。

评分键在上述核对完成后加载：24 条中真值命题 16 条、假命题 8 条，
域分布与题面一致。独立复核报告的聚合结论（16 真命题恒等式精确成立、
8 反例精确为负、无阻塞项）与键的聚合计数相容。

## 2. 评分结果（144 条）

| 组 | 树/开关 | 记录结论 | 正确结论 | 错误结论 | 未决 | 总耗时(s) | 单题中位(s) |
|---|---|---|---|---|---|---|---|
| default | 基线，不传参 | UNKNOWN 24 | 0 | 0 | 24 | 2.66 | 0.10 |
| previous | 第一代，单引理导引 | UNKNOWN 24 | 0 | 0 | 24 | 8.98 | 0.41 |
| off | 第二代，关闭 | UNKNOWN 24 | 0 | 0 | 24 | 3.53 | 0.14 |
| local | 第二代，仅单引理 | UNKNOWN 24 | 0 | 0 | 24 | 9.42 | 0.41 |
| ablation | 第二代，双事实同池未导引 | UNKNOWN 24 | 0 | 0 | 24 | 10.10 | 0.45 |
| on | 第二代，双事实完整 | UNKNOWN 24 | 0 | 0 | 24 | 10.21 | 0.43 |

- 增解/丢失/错误：任意两组对照均为 0（状态向量完全相同，不一致对 0）。
  按预固定标准无增解可检验，多事实创新门槛（正式证书内至少两条非同义
  事实以非零系数使用、基线独立重放、串行复验、变量改名）无一满足；
  因无新增解出例，串行复验与改名复验无触发对象，未重复正式测量。
- 开销：开启抽象约增至基线的 3–4 倍总耗时，但单题最高 1.06s，
  远低于 5s 上限；合成在 local 之上仅增约 0.8s（共享上限先行耗尽）。

## 3. 证书重放与事实分类

- 正式证书数：六组均为 0（`stats.candidates=0`、
  `candidate_returned=False`、无证书文件）。故独立
  `qcheck.verify(原题, qrep=False)` 重放分母为 0，无可重放对象；
  未使用含旧实验的内核（`qrep/qspec` 全部 disabled）。`order_cover`
  在六组记录中出现 0 次，无候选需按其规则重放。
- 正式证书类别分列（均为 0）：原子直接解 0、多个一元事实 0、
  一个复合引理 0、多个实质不同复合事实 0。无任何合成全称引理在正式
  证书中以非零系数被使用（`used/used_facts/used_composite_facts/
  used_local_facts` 全部为 0/空），不存在平移、简单平方或共同结论
  伪装成新知识的计数——因为根本无计数。
- 内部计数（非正式结论）：仅 1 个案例的内部候选计数非零。导引抽象在
  previous/local 为 6、on 为 9，全部在全称引理整系数/首项检查处被拒
  （失败计数与候选计数相等，引理求解 0 次）；合成在 on/ablation 均为
  5 个线性候选，引理失败 10 次，`effective=0`。先行单事实、未导引同池、
  导引三者的真实动作差异仅限于此：候选计数 0→6/9（导引排序效应），
  合成候选在导引/未导引下同为 5，均未进入可核验证明，结局无差异。

## 4. 失败分布（全部 144 条）

- 域不适用：real 域 6/24 在所有启用组合中为
  `inapplicable:domain_real`，抽象与合成从未尝试；其余 18 个离散域
  案例均被尝试。
- 内部上限截断：导引抽象 truncated 17/18 次尝试
  （previous/local；`solves=4000/4000`），on/ablation 的 truncated
  标志为 18/18；合成 truncated 10/18 次尝试
  （`solves_consumed=800` 的单调上限）。仅 1 个案例在 previous/local
  中以 3630 次求解真正穷尽候选池（`exhausted`）。
- 池级拒绝：`u_domain_rejected` 合计 21773（previous/local）、
  26954（on）、34314（ablation）；合成分筛选池总量仅 875–895 个
  单位（18 次尝试合计），`pairs_pruned` 合计约 165800，
  `pairs_tried` 仅 604（on）/708（ablation）。
- 基线路线：不变量与递推补救对全部 24 条不适用（无见证变量形状，
  11 条为域不适用、13 条为见证变量不合法）；反例路线对全部 24 条
  `inapplicable:shape` 从未尝试——假值命题无可用途径的反例搜索，
  这是入口形状限制，与合成能力无关。

## 5. 首轮全 UNKNOWN 的原因核查（#39）

1. **入口失配：证伪。** 144/144 子进程退出码 0、未超时、stderr 为空；
   全部导入均位于对应目标树内；禁用/导引开关在记录中如实反映。
   补充诊断（系统临时目录，非正式测量）：以通用平凡题经六种参数映射
   调用三棵树 `prove` 均成功，且基线 `qcheck.verify(qrep=False)`
   重放为真。
2. **5 秒墙钟预算截断：证伪。** 单题耗时最高 1.06s；记录字符串
   `truncated:max_solves_or_deadline` 实际由共享线性求解上限
   （4000 次/单调 800 次）触发，而非 5s 截止。内部上限截断成立。
3. **候选域不适用：成立（部分）。** 仅 real 域 6/24 被结构性排除。
4. **需超过两条事实 / 额外平方分解 / 混合 / 表达力不足：未决。**
   合成仅尝试恰两条事实（代码固定），且筛选要求顶次支撑包含于原支撑、
   高次时顶次须精确覆盖（无消去）、残差生成元次数有限；这些是实现级
   限制。结构探针（临时目录）显示真值命题多为单连通耦合、多齐次部，
   少数可按变量分量拆分，与独立复核报告的聚合观察相容，但 UNKNOWN
   记录本身无法区分「需第三条事实」与「两条事实被筛选/上限挡在门外」。

## 6. 可复现命令

```sh
shasum -a 256 results/directions/trials/f/*/summary.json \
  /Users/pluto/math-dirmix/benchmarks/dir_sealed_f.json \
  /Users/pluto/math-dirmix/results/directions/sealed_f_key.json
python3 -B -c "import json; d=json.load(open('results/directions/trials/f/score.json')); print(d['comparisons'])"
```

测量原始命令（含精确 argv）见 `results/directions/trials/f/manifest.json`
的 `groups[].exact_command`；本次仅重新计算聚合与探针（日志在系统临时
目录 `/private/var/folders/…/T/opencode/f-second-probe/`），未重跑正式测量，
未修改受测代码与原始数据。

## 7. 剩余不确定性与风险

- 共享 4000 次上限不可经正常 `prove` 入口调高，本次未做非正常入口探针；
  「放宽上限是否增解」仍未知，不能由本批结果推断。
- 「需超过两条不同事实」无独立证据，保持未决；不得由失败反推其存在。
- `units_total` 字段在记录中恒为 0（统计模板未填充），已改用
  `units_tried/units_yielded` 计数，不影响结论。
- 结论范围限于本批 24 题、5 秒与共享上限；不代表其他题组或上限。

**总判定：无增益。双事实组合创新在第二轮 F 组未获证实，原反证保留。**
