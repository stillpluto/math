# 方向探索后的反例回退与多层 ∀ 前缀枚举（返工版，含诊断更正）

冻结版本：`descent/qsearch.py` sha256
`535e6674f5cdaec07494e21b2f63f5761d00618b5728c5e22ce6a6fba4e2ce35`
（本轮未再修改引擎与测试）。可逆补丁
`results/directions/fallback/qsearch-fallback.patch`
（`git diff -U0 bb901e245fb03c52ed1dd4b73ad8a2d57221bfae --
descent/qsearch.py` 生成，sha256
`010cad83aef9947b2191c89abac26ad6a7bdcbe29b92e91c0bd2ac767a592f20`；
临时基线副本上正向应用得冻结 hash、反向应用得基线 hash，
均已实测）。

## 既往诊断错误（作废，与新验收分开）

上一轮四组诊断运行器把题面 `given` 列表直接传入
`qsearch.prove`：密封 E 的 given 全为非空字符串列表（长度 1
共 9 条、长度 2 共 15 条），触发引擎文本类型检查全部拒绝，
`stats` 原因以“拒绝”开头，却被计为搜索 `unknown`。因此上一
轮报告中 E 的“四组均 24 unknown”整行无效，不得作为搜索
结论引用——那是输入拒绝，不是搜索失败。密封 F 的 given 全
为空列表，旧运行器的 `or ""` 恰好归一为正确入口，故旧 F
计数与本轮正确复测一致（见下交叉核对）。泛化自拟样本的
given 本就是字符串，旧四组泛化表不受此 bug 影响，保留在下。

## 新验收（正确入口，四组同一样本）

复现脚本：`results/directions/fallback/run_four_group.py`
（sha256 `1df20d10982509f41e8bc4b00c48c1bfe56570388ee5b84f3129210a9e67ea25`）；
机器记录：`results/directions/fallback/record.json`
（sha256 `aaff33108c4dd8d4341f7a2754e2ba3b5960261bee5312a0a27805f53803eeeb`）。

```bash
python3 -B results/directions/fallback/run_four_group.py
# 输出 OK rejected=0 -> results/directions/fallback/record.json
```

副本生成：以 `git archive bb901e245fb03c52ed1dd4b73ad8a2d57221bfae
descent` 解到临时目录为共同基线；G1/G2/G3 覆盖已冻结
`qsearch.py` 并断言其 sha256；G1（仅预算恢复）在副本中禁用
多前缀扩展开关，G2（仅多前缀）禁用扩展回退开关。不依赖当
前树中其它尚在变动模块。逐题断言：goal 为非空字符串、
domain 在允许域内、given 按正式测量器口径归一（字符串原样、
字符串列表以换行连接）；`prove` 后断言结果不是输入拒绝
（本轮 total_rejected=0，有拒绝即脚本失败退出）；有证书的
题目另起独立子进程 `qcheck.verify(..., qrep=False)` 按原题
精确重放并断言通过。记录只含按序号的状态/证书类别/是否重
放，不含题面、系数或题号。

密封聚合（各 24 条，时间预算 5 秒/条）：

| 输入 | G0 基线 | G1 仅预算 | G2 仅前缀 | G3 两者 |
|---|---|---|---|---|
| E | 3 proved, 2 legacy 否证, 19 unknown | 同 G0（逐题无差异） | 同 G0 | 同 G0 |
| F | 24 unknown | 24 unknown | 8 legacy 已验证, 16 unknown | 同 G2 |

归因：E 上两项修复均无 outcomes 变化（与审查以相同输入方式
复测的 3 证 2 否 19 未决一致）；F 新增 8 例全部归因多前缀
枚举，预算恢复在两套密封样本贡献均为 0。证明方向四组均无
新增证明、无回退、无未验证证书。

泛化自拟样本（旧表，given 为字符串、结论仍有效）：

| 样本 | G0 基线 | G1 仅预算 | G2 仅前缀 | G3 两者 |
|---|---|---|---|---|
| single-budget | unknown | disproved(legacy) | unknown | disproved(legacy) |
| multi-budget | unknown | unknown | unknown | disproved(legacy) |
| multi-simple / multi-three | unknown | unknown | disproved(legacy) | disproved(legacy) |
| implicit / single-simple / small-original | disproved(legacy) | 同左 | 同左 | 同左 |
| true-multi | proved | proved | proved | proved |
| restricted | unknown | unknown | unknown | unknown |
| downstream-tree | disproved(树) | 同左 | 同左 | 同左 |

即预算恢复在泛化单层耗尽样本上单独有效（密封样本上未触发
增益），多前缀单独使双层/三层样本与密封 F 样本可证伪；两
者齐备覆盖组合样本。

## 代码行为（冻结版摘要）

原位置 `reason==''` 时保持旧小预算/截止语义；耗尽后扩展回
退后置于全部下游路线之后（2 秒/1000 组合紧上限）；多前缀
扩展且变量数≥4 时值池取前三值（组合≤729）；`stats['legacy']`
如实记初始化/调用/组合数/耗时/退出原因；预筛不吞实现错误。

## 验证与残余

冻结测试 `tests/test_direction_fallback.py`（20 项）本轮复跑
通过；上一轮在同一冻结 hash 上既有相关 126 项与
`test_direction_benchmark` 48 项已通过（本轮按要求未改引擎
与测试）。残余：`node_budget` 自然耗尽未单独构造泛化样本；
整合树须核对失败原因字符串并以官方测量器（非本诊断脚本）
在整合后代码上复测两套密封输入；扩展紧上限可能漏掉需大值
反例，只会 UNKNOWN。
