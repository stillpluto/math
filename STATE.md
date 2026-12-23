# 研究状态

## 当前结果

- 第 10 题原式 `exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n`（自然数含 0）已正式独立验收 `PROVED`（主证书 API/CLI 重放一致，解读见 [four-squares.md](reports/four-squares.md)）。
- 第 9 题尚未解决：18 题回归中仍为 `UNKNOWN`（见证预算内未决），见[回归摘要](results/four/regression/summary.json)。
- 历史轮次（`04332b8` 基线）：基于[递归见证搜索](reports/recursive-witnesses.md)加入差分不变量和连续区间分类；8 道迁移真题从 2 道证出增至 7 道，关闭两条新路线后回到 2 道，5 道回归题全部证出，3 道假命题均未误证；该成绩是按初版结果改进后的复测，不算盲测。
- 第 9 题已核验三个无限族。对每个正整数 m，程序在 D=m²+1、m(m+1)、m²+2 时都构造出正整数解并排除了平方数。
- 第 10 题找到 64 个附条件变换。允许任选旧表示时，500 以内的奇数单步覆盖从 230/250 提升至 245/250。按模 128 穷尽核验发现，其中余 113 的整类都不能由这张表完成最后一步。后续扩表与同口径对照见 [comparison.json](results/four/comparison.json)：扩展表从零递归到 500 全达，但无穷缺口族仍在。
- [本轮报告与复现命令](reports/witness-invariants.md) · [主实验](results/invariants/summary.json) · [参数族](results/invariants/invariant_families.json) · [条件分支](results/invariants/guarded_lifts.json) · [有限覆盖](results/invariants/coverage.json) · [模障碍](results/invariants/obstructions.json)

## 失败原因与边界

- 第 9 题缺少任意非平方 D 的初始解。新发现的族允许重叠，且漏掉 D=7 等输入。主归纳规则仍要求空前提。
- 第 10 题的有限守卫表路线已放弃作整题路线：`v_descent_gap` 证书证明任何有限规范步表都有无穷多个最后一步不可达目标（旧表族起点 113、扩展表 1793），增加递归深度不能消除整类缺口；主证明改走素数碰撞 + 平衡递降 + 双线性商的存在性路线（不是从基例正向生成有限表）。缺口只限制给定表，不能用于否定原题。
- rec-g 按原题允许的零分量闭合，不能据此声称已构造非退化勾股数。新题 inv-d 尚未闭合。

## 下一步

- 下一轮方向（尚未开始，不代表已有结果）：尝试把全称表示结论复用到作了非负代换的新目标上；在此之前不声称任何迁移结论。
- 第 9 题：继续研究覆盖其余输入且带严格递降量的参数变换，与新目标复用分开核验，不混淆局部结论与完整证明。

## 冻结基线与证据

- 代码冻结清单：`results/four/descent_sha256.txt`（106 个 `descent/*.py`，清单摘要 `02eb584c124291179615b61b8d4fd26d1bd85d11b1a2ad63ff36e172fec29dc1`；复现：`sha256sum descent/*.py`）。
- 主证据：[four-squares.md](reports/four-squares.md)（12 节点解读）、[form-kernel.md](reports/form-kernel.md)、[kernel-api.json](results/four/kernel-api.json)、[comparison.json](results/four/comparison.json)、[回归摘要](results/four/regression/summary.json)、[盲测评分](results/four/transfer/scoring.json)。盲测 8 题新旧同为 2 PROVED / 0 DISPROVED / 6 UNKNOWN、误判 0，且未进入 qrep 范围，不能声称盲测增益（限制见 four-squares.md 附录）。
- 复现：`python3 -B -m descent verify 'exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n' results/four/kernel-cli.json --domain natural`；`PYTHONHASHSEED=0 timeout 600 python3 -B -m benchmarks.guarded_comparison --verify results/four/comparison.json`。
- 本轮所有集成内容均未提交、未暂存（仅本专用树）；主树 `main` 未改动。
