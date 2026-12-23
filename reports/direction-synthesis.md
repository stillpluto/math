# 多条辅助事实的自主组合（抽象第二轮，#6 返工 + #10 统计修正）开发报告

## 结论（有界、可证伪）

默认关闭下，`synthesis=True` 时先让廉价单事实有界优先，再按剩余预算
探索多事实组合：能在自拟双事实/独立一元展开式上由原题自身联立求出
两条事实、逐条以既有规则自证、以两个 `forall_elim` 拼装，并经
`qcheck.verify(..., qrep=False)` 对原题重放；旧单事实在这些构造例上
同预算 UNKNOWN。#5 复现的旧题退化（naive 合取）已修复（见下）。
对未针对性开发命题的普遍命中率未经新封存组检验，不作主张。

## 分配与计量（#5 P1 的修正）

- 每原子三阶段、共用同一累计额度（≤4000，含 positive 子证，不重开）：
  ①单事实首阶段至多 256；②仅当首阶段失败、非 inapplicable 且剩余
  ≥512 时，多事实至多新增 800；③首阶段为截断时以剩余共享额度续跑
  单事实（枚举重启的重复求解照常计入累计）。`synthesis=False` 时旧单
  事实逐字不变。极小预算门禁（`node_budget<64`/`witness<16`）两路不启动。
- `solves_consumed` 由每次调用入口/出口的 `solves` 差值记账，含
  positive 子证的全部真实调用（定向测试断言入口 0 时 consumed==solves
  且 lemma_solves>0）；不再手工双计数。`calls` 记合成调用次数，
  `reason/units_filtered` 为末次合成调用口径。
- 惰性：候选流式产生、配对按第二下标推进、幂按需缓存，拉取与配对
  处均查截止；4 变量稠密目标 `time_budget=0.05s` 实测 0.051s 内
  UNKNOWN 返回（定向测试断言 <0.5s），不再先全池预构幂/配对。

## 方法与分类（不预置引理/系数/题型）

候选 = 投影一元（每变量 `v, v^2`，次数 2/3）∪ qabstract 并集池筛选
（域内显然、顶次 support ⊆ P）。配对空间为全部 i<j：不强制相交
（独立一元成分可组合）；排除仿射平移同义对 `U2=c*U1+k`。导引排名为
类序（一元不交对 → 复合对（≤1 残差、后恰 2 残差）→ 一元交叠对 →
混合对），朴素为列序；两序同一配对空间、仅顺序不同（筛选集合相等
有测试）。系数由原题与两事实、≤2 残差生成元联立精确求解（常数列
去重后在非负整数分拆中回溯，总量 ≤16）；每事实以 qnonneg/positive
atom 锥自证。分类只影响记账：`composite`=多变非平凡，
`univariate_local`=单变普通局部，`square_local`=实域配方可解的
普通平方（二次 F 判别式 ≤0，含平移等价式如 `(s-1)^2+1`，以及仅
偶次正系数的高次形）。`square_local` 事实仍可参与构成有效证明、
不再为计数丢弃，只是不计复合：两复合记 `multi_fact_*`、一复合一
局部 `mixed_fact_*`、双局部 `local_multi_fact_*`。欠定解以 `_nfree`
计数。阶段状态如实分开：`candidate_stage/proved_stage` 记
`single_first/synthesis/single_continuation/single`，阶段一截断后由
合成成功时 `abstractions.reason` 记 `found_via_synthesis_after_<阶段一原因>`。
最终证书以旧 `cut/forall_*` + 末端 `atom` 拼装；`effective/
candidate_returned` 仅为局部核验的候选（强证据），只有经整题核验
且与证书节点求交的事实才记 `used_*/proved_candidates`。

变量名从最终证书与 wrapped 公式并行走查恢复（原文绑定名按出现序
配对），且每条候选节点在到达时记录当时环境快照（不可变拷贝），
合取另一分支的同名内部变量不再覆盖本分支名字（#10 复现
`(forall a,b:C01) and (forall t,u:M1)` 已回归：左支 U/残差正确恢复
`a,b`，右支合成事实只含 `t,u`）。导引排名是同池内的跨类调度
（一元不交/复合/交叠/混合类序 × 残差阶段 × 池内顺序），不能说成
单一打分函数的纯增益；朴素序同样把投影候选放在最前。

## 开发对比（5s、共享 4000；`results/directions/synthesis-dev/dev_results.json`）

模式：旧单事实导引 / 新关闭 / 同池未排序（naive+合成）/ 导引+合成启用。

| 案例 | 旧 | 关闭 | 朴素+合成 | 导引+合成 |
|---|---|---|---|---|
| M1 双事实重叠+R | unknown | unknown | proved, 合成423 | proved, 59 |
| M2 三变链重叠+R | unknown | unknown | unknown（800截断）| proved, 129 |
| M3 异次双事实 R0 | unknown | unknown | proved, 241 | proved, 121 |
| EXTRA 两阶段残差 | unknown | unknown | unknown（800截断）| proved, 382 |
| POS 正域双事实 | unknown | unknown | proved, 591 | proved, 171 |
| RENAME_M1 | unknown | unknown | proved, 423 | proved, 59 |
| UNI2 独立一元×2 | unknown | unknown | proved, 5（双局部）| proved, 5 |
| C01/C04 旧回归 | proved | unknown | proved（回落, used=0）| proved（首阶段）|
| DUAL C02∧C04 | proved | unknown | proved（回落, 总2668）| proved（首阶段, 164）|

汇总（10 主例）：旧 3、关闭 0、朴素 8（多复合 4、双局部 1、回落 3）、
导引 10（多复合 6、双局部 1、回落/首阶段 3）。全部 proved 经
`qcheck(qrep=False)` 重放。M1 导引实际事实为
`U=b²+a,F=[2,-3,1]` 与 `U=a²+b,F=[0,-1,1]`；UNI2 为
`U=a,F=[2,-3,1]` 与 `U=b,F=[0,-1,1]`（记 local，不冒充复合）。
控制：FALSE_M1 unknown、M3 改 integer 域 unknown、UNI_PAD used=0；
#10 复现控制：SQ_SHIFTED_SQUARE proved 但记 mixed（一复合一
`square_local`，判别式 ≤0），不计多复合；CONJ_BRANCH_NAMES proved
且左右分支变量名不串扰。
篡改（U 系数/F 常数/残差系数/交换事实）4/4 拒绝。

## 旧能力与成本

导引序旧例在首阶段 256 内成功、合成零调用、成本逐字不变：
C01=8、C02=157、C03=71、C04=7、X01=1、DUAL=164。
朴素序保留成功但有重启+合成开销：C01 271→980、C02 1545→2601、
X01 2761→3745、DUAL 1612→2668（均 ≤4000；C03 朴素原本即 unknown）。
#5 触发例 DUAL naive 已由 unknown 恢复 proved。

## 边界与风险

- 仅恰两事实；顶次被消去、>2 残差、常数总量 >16、欠定非特解、
  positive 锥外引理（如需 ±2 基）均 UNKNOWN。朴素序 M2/EXTRA 在
  800 截断内失败（排名证据），导引序成功。
- 首阶段 256 与合成 800 为通用有界分配，非按题调参；阶段三枚举
  重启使朴素重案例额外至多约 256+800 开销，是主要成本风险。
- 构造例由两事实展开相加生成，对配对搜索天然有利；下一步需在
  未见封存组预注册同协议（含无配对结构负控）验证命中率与误报。

## 复现

```bash
python3 -B -m unittest tests.test_qabstract tests.test_qsynthesis tests.test_default_search tests.test_arithmetic_entry
python3 -B results/directions/synthesis-dev/run_synthesis_dev.py
```

第二条刷新 `dev_results.json`。未改内核、原测试；未提交/合并/推送。
