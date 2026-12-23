# 研究状态

## 当前结果

- 第 10 题原式 `exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n`（自然数含 0）已正式独立验收 `PROVED`（主证书 API/CLI 重放一致，解读见 [four-squares.md](reports/four-squares.md)）。
- 第 9 题尚未解决：18 题回归中仍为 `UNKNOWN`（见证预算内未决），见[回归摘要](results/four/regression/summary.json)。
- 历史轮次（`04332b8` 基线）：基于[递归见证搜索](reports/recursive-witnesses.md)加入差分不变量和连续区间分类；8 道迁移真题从 2 道证出增至 7 道，关闭两条新路线后回到 2 道，5 道回归题全部证出，3 道假命题均未误证；该成绩是按初版结果改进后的复测，不算盲测。
- 第 9 题已核验三个无限族。对每个正整数 m，程序在 D=m²+1、m(m+1)、m²+2 时都构造出正整数解并排除了平方数。
- 第 10 题找到 64 个附条件变换。允许任选旧表示时，500 以内的奇数单步覆盖从 230/250 提升至 245/250。按模 128 穷尽核验发现，其中余 113 的整类都不能由这张表完成最后一步。后续扩表与同口径对照见 [comparison.json](results/four/comparison.json)：扩展表从零递归到 500 全达，但无穷缺口族仍在。
- [本轮报告与复现命令](reports/witness-invariants.md) · [主实验](results/invariants/summary.json) · [参数族](results/invariants/invariant_families.json) · [条件分支](results/invariants/guarded_lifts.json) · [有限覆盖](results/invariants/coverage.json) · [模障碍](results/invariants/obstructions.json)

## 第二轮（qspec 通用实例化，已验收、代码冻结）

按真实时间分轮：第一轮为上行 `P(n)=n` 的 qrep 全称表示路线（上节
与首轮清单/摘要，见下「冻结基线」）；第二轮把已核验基引理
`∀t∈N ∃w Q(w)=t` 复用到 `∀n ∃w Q(w)=P(n)`（全称实例化 + 域包含 +
等式替换），细节与边界见 [form-specialize.md](reports/form-specialize.md)。

- 第 10 题原式仍 `PROVED`，证书与第一轮快照逐字一致
  （[kernel-api.json](results/four/kernel-api.json)，`qrep_goal` 路线不变）；
  本轮复核 184/184 通过（独立重放时禁 6 个搜索模块）。
- 适用范围：仅定向迁移——`Q` 正定整系数对角、目标多项式 `P` 整系数
  且在目标域（`natural`/`integer`，整数域须覆盖负半轴）上经有限前缀 +
  移位尾部证书证明非负；不能外推为一般多项式可表示性。`Q(w)=t`
  基引理可支持的权重范围继承 qrep（维数 1..6 等），类外/无路线诚实
  `UNKNOWN`。
- 共享预算与禁用：qrep 与 qspec 共用 `qrep_budget` 时间池（qspec 切片
  按 qrep 已耗扣减、与总截止取小）；恒等代换在补救入口不重复规划。
  `qrep=False` 实际效果：核验端拒绝 `qrep_goal`/`qspec_goal`，搜索端
  两路线均记 `disabled` 且不证明（回归用例覆盖）。
- 首批盲 8 题原始口径保留 `2→2`（2 PROVED / 6 UNKNOWN，0 误判）；
  解封后新版回测仅 `2→3`（新增 fh-05），是已知开发回测，
  **不得作为盲测提升**依据。18 题机械回归仍 13 PROVED / 5 UNKNOWN、
  `problems=0`，与第一轮逐题 18/18 无差异
  （[第二轮回归对比](results/four/regression-specialize/COMPARE.md) ·
  [摘要](results/four/regression-specialize/summary.json) ·
  [首批回测对比](results/four/transfer-retest/COMPARE.md)）。
- 第二批结构盲 9 题：3 证 → 5 证，0 误判、0 反例；适用层 5 题
  3→5，旧三证（rep-04/05/07）与基线逐字相同，新证为 rep-02、rep-09；
  类外真 2 题与假 2 题全 `UNKNOWN`（[结构评分](results/four/structural/scoring.json) ·
  [结构摘要](results/four/structural/summary.json) ·
  [题面](benchmarks/representation_holdout.json) ·
  [答案键](results/four/representation_key.json)）。
  两份新证的非负处理：rep-02（自然域 `t^3+2t+1`）正半轴移位 `S=0`、
  无前缀、尾部系数 `[1,2,0,1]` 全非负
  （[rep-02 证书](results/four/structural/certs/final/rep-02.proof.json)）；
  rep-09（整数域 `t^2-t+2`）正半轴 `S=1`、前缀 `[2]`、尾部
  `[2,1,1]`，负半轴代入 `P(-m)=m^2+m+2` 于 `S=0`、尾部同为 `[2,1,1]`
  （[rep-09 证书](results/four/structural/certs/final/rep-09.proof.json)）。
  独立 CLI 核验共 8 张通过（第二批 final 5 证 + 首批回测 3 证，
  记录见上述 summary 的 verify 字段）。
- 原始失败与对照保留不改：首批回测 fh-02/06/07/08 为 `witness_budget`
  的 `UNKNOWN`、fh-03 为搜索不足 `UNKNOWN`（见回测对比）；
  18 题回归 main-09 仍 `UNKNOWN`、inv-d 未闭合。原始结果分轮归档
  于本树 `results/four/` 下，互不覆盖。

## 失败原因与边界

- 第 9 题缺少任意非平方 D 的初始解。新发现的族允许重叠，且漏掉 D=7 等输入。主归纳规则仍要求空前提。
- 第 10 题的有限守卫表路线已放弃作整题路线：`v_descent_gap` 证书证明任何有限规范步表都有无穷多个最后一步不可达目标（旧表族起点 113、扩展表 1793），增加递归深度不能消除整类缺口；主证明改走素数碰撞 + 平衡递降 + 双线性商的存在性路线（不是从基例正向生成有限表）。缺口只限制给定表，不能用于否定原题。
- rec-g 按原题允许的零分量闭合，不能据此声称已构造非退化勾股数。新题 inv-d 尚未闭合。

## 下一步

- 下一研究问题（尚未开始，不代表已有结果）：带存在见证的反例——
  对含存在见证的目标给出可独立核验的否定证书（严格区分「搜索失败」
  与「已证否定」），与本轮 `UNKNOWN` 诊断口径分开。
- 第 9 题：继续研究覆盖其余输入且带严格递降量的参数变换，与新目标复用分开核验，不混淆局部结论与完整证明。

## 冻结基线与证据

- 代码冻结清单分轮标注（勿混用）：第一轮基线快照为
  [descent_sha256.txt](results/four/descent_sha256.txt)（106 个
  `descent/*.py`，清单摘要 `02eb584c124291179615b61b8d4fd26d1bd85d11b1a2ad63ff36e172fec29dc1`，
  原存第一轮集成树 `math-fourstudy` 的 `results/four/`，本树为其复制件）
  与历史内核摘要 [kernel-summary.json](results/four/kernel-summary.json)
  （同为第一轮历史记录，可能仍列第一轮内核版本/散列，仅作历史快照，
  不作当前契约）。第二轮当前清单为
  [specialize_sha256.txt](results/four/specialize_sha256.txt)
  （108 个 `descent/*.py`，自身 SHA256
  `648f43c434730d80aca4d76f033504570279ca8b4ef72ff6e2556d6b5d5b51a6`；
  复现：`sha256sum descent/*.py`），当前内核版本
  `nt-kernel/qrep-graph-1.5`。
- 主证据：第一轮 [four-squares.md](reports/four-squares.md)（12 节点解读）、[form-kernel.md](reports/form-kernel.md)、[kernel-api.json](results/four/kernel-api.json)、[comparison.json](results/four/comparison.json)、[回归摘要](results/four/regression/summary.json)、[盲测评分](results/four/transfer/scoring.json)（首批盲 8 题原始口径 2 PROVED / 0 DISPROVED / 6 UNKNOWN、误判 0）；第二轮 [form-specialize.md](reports/form-specialize.md)、[第二轮回归](results/four/regression-specialize/summary.json)、[首批回测](results/four/transfer-retest/summary.json)、[结构评分](results/four/structural/scoring.json)。
- 勘误（第二批，归档不改）：`results/four/structural/summary.json` 的
  `preregistration.sealed_input_sha256` 残留首轮值
  `611b7cf4…`；真实输入以其 `input.file_sha256`、scoring 记录、
  运行命令与独立散列核对一致，为 `7016fbda…`
  （同 [representation_holdout.json](benchmarks/representation_holdout.json)
  文件散列）。该残留字段由测量器下一版修复，本轮只在此标注、不改写归档。
- 复现：`python3 -B -m descent verify 'exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n' results/four/kernel-cli.json --domain natural`；`PYTHONHASHSEED=0 timeout 600 python3 -B -m benchmarks.guarded_comparison --verify results/four/comparison.json`；第二轮一键核验见 [form-specialize.md](reports/form-specialize.md) 末节。
- 本轮所有集成内容均未提交、未暂存（仅本专用树）；主树 `main` 未改动。
