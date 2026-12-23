# J 组统一入口交叉评分（补充）

结论：**separation 反馈仍无独有增解**。公开普通统一入口 `prove_unified`（下称 reference）单入口证 15 题、反 6 题，已覆盖 separation 共享池增量的 4/6 与 `purefixed` 增量（除共同基础题外）的 12/15；reference 对全部 J 臂真实独有 2 题（sj-04、sj-26），`purefixed` 对 reference 真实独有 3 题（sj-01、sj-12、sj-15），两者互补但皆非反馈功劳。机器比对：`results/directions/reference/j/comparison.json`。

## 1. 预检与独立重放

- 冻结散列一致：reference `summary.json` 为 `e9100e8f…`、`benchmarks/direction_reference.py` 为 `884515c8…`，与任务给定一致；封存题面与键散列沿用 #75 已核值且复核未变。原始 J 测量（`results/directions/trials/j/` 五组 summary）未改动。
- 绑定：目标树为主干 `bb901e2…`，其 111 个 `descent/*.py` 源快照与现行主干逐文件一致（不一致 0）。28 条 record 的 `goal/given/domain` 与封存题逐字一致；21 份已声称证书的文件散列与 record 声称一致，其 `goal/given（列表原文）/domain` 与原题一致。`problems=[]`，搜索退出码非零 0、进程超时 0（注：sj-01 的 UNKNOWN 为 5s 预算耗尽型，进程级 20s 上限未触及）。
- 参数：单次运行、无择优、`time_budget=5.0`、无答案元数据/提示；`prove_unified` 无 qrep 参数，其 qsearch 路线默认 `qrep=False`。
- 重放：以原题参数在主干新进程逐份调用 `descent.proofcheck.verify(goal, cert, given, domain)`，21/21 通过（15 证明 + 6 反例），无真矛盾。证书为 ordinary 形（sos/wamgm/lemma/eliminate/counterexample），与 J 五臂的 qcheck 形格式不同，散列不可跨格式比对。

## 2. 逐题交集与真实差异（PROVED 集合）

reference PROVED（15）：sj-02、04、05、07、08、09、11、13、16、17、19、20、22、24、26。
DISPROVED（6）：sj-03、10、18、21、23、25——与 J 五臂逐题完全相同。

| J 臂 | PROVED | 与 reference 交集 | 仅本臂有 | 仅 reference 有 |
|---|---|---|---|---|
| default / off | 1（sj-24） | 1 | 0 | 14 |
| ablation / on | 7 | 5 | sj-01、sj-12 | 10 题（sj-02、04、05、07、08、09、11、19、20、26） |
| purefixed | 16 | 13 | sj-01、sj-12、sj-15 | sj-04、sj-26 |

真值对照：reference 对 22 道真题证出 15、6 道假题全部推翻，矛盾 0。reference 与 `purefixed` 并集证出 18 道真题，仍未证出的真题为 sj-06、sj-14、sj-27、sj-28（六个入口全臂皆 UNKNOWN）；并集是事后组合统计，不能记为任一单入口成绩。

路线构成：reference 证明中 phase5 占 12、wamgm 占 2（sj-04、sj-05）、lemma_combo 占 1（sj-13）；reference 独有的 sj-04 经 wamgm、sj-26 经 phase5/sos。耗时：reference 总 23.25s（远高于各 J 臂 6.1–7.6s），最慢为 sj-01 预算耗尽、sj-13 约 4.3s。

## 3. 哪些增解旧普通入口已有

- separation 共享基础池相对主干/`off` 的 6 题增量中，sj-13、sj-16、sj-17、sj-22 在 reference 中已有普通路线证明（phase5/lemma_combo），不应记为新组件功劳；仅 sj-01、sj-12 为 reference 未解。
- `purefixed` 相对主干/`off` 的 15 题增量中，除共同基础题 sj-24 外有 12 题 reference 已证；agenda 固定池对其的边际真实增量只剩 sj-01、sj-12、sj-15。
- `on` 相对 reference 的 2 题独有（sj-01、sj-12）已在 #75 证明为第 0 轮 `proved_by_shared_base`、`dynamic_used` 为空、与 ablation 证书逐字节相同，且 `purefixed` 同样解出——反馈环功劳仍为 0。

## 4. 后续保留建议

1. **保留 `purefixed`（agenda 无反馈固定池）**：对 reference 真实独有 sj-01、sj-12、sj-15，且总耗时最低（6.793s），是当前单入口最强者（16 证 + 6 反）。
2. **保留统一入口普通路线**（phase5/wamgm/lemma_combo/eliminate）：对全部 J 臂真实独有 sj-04、sj-26，并覆盖 separation 增量的 4/6，宜作为基线或与固定池并存的互补路线。
3. **不保留 separation 反馈环**：与 ablation 完全同解、动态平方零使用、只增加耗时；其共享基础池在已有 `purefixed` 时边际贡献为 0，不单独保留。

## 5. 局限

单次冻结运行，本次未重跑/择优/开启其它题；UNKNOWN 不构成证伪（sj-01 为预算耗尽，其余 UNKNOWN 多为战术提前终止）。本比对只回答入口间的真实交集与归因，不改变 #75 的正式结论。

证据：reference summary 与 21 份证书、主干 proofcheck 新进程重放 21/21、J 五组冻结 summary 与 #75 score.json。未改代码与原始测量，未提交。
