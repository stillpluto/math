# 常量整除原子分类搜索层（atomic_mode，round 1 #14 修订版）

结论先行：#12 审查四类缺陷已修。真实 1.8 previous（临时 archive +
#1 双补丁干净还原，9 SHA 复核相符）与 1.9 exp-off 同预算对照下：
`direct` 恰形增益 2 例（所有开启模式共享）；`literal` 在真实 previous
未解的 7 例中新增有效增益 6 例（canon 两例经 direct 共享，nontrivial、
nested、derivedish、交换形经 literal 分裂，其中 derivedish 外层节点
归因 uncertain、内层 divergent，整体按内层有效节点计、保留双节点明细）；
`fixed/permuted/guided` 在 nontrivial/交换形与 literal 同为有效增益，
在 nested/derivedish 因扩展池于辅助子目标耗尽配额未触达胜利行动；
mixed 八臂全 UNKNOWN。派生候选仍无独占增益；交换排中（¬A∨A）属恰形
的等价改写，`direct` 不计增益、literal 分裂增益单列说明，不作新引理。
全部 proved/disproved 证书经相应内核 `qcheck.verify(qrep=False)` 原题重放。

## 冻结面与 #4 报告订正

三可信文件未动：qcheck `5f481177…13211d`、whitelist `6a49e280…5d6c2`、
frozen `0b4e32c3…c40f1`（`verify_frozen=[]`）。`direction-divisibility-
cover.md` 订正：整系数拒绝结论限定公开入口；旧测试 SHA 同步段——本树
复算 `tests/test_order_cover.py` SHA 为 `d844fd88…1fbf48`，尾码即
`bf48`（此前 `…9326` 为串中段截断误作尾码，予以订正），同步范围限定
该方法；旧核拒绝证据为审查真实 1.8 副本结果
（`/private/tmp/leaf.9UeuTtOQ/out`）且与本树模拟一致。

## #14 缺陷修复（对应审查条目）

1. **否定前提与同余等价（qatomic）**：gamma 条目识别 `Not(Atom)`，
   已知键由同常量逐项 mod 化简 + 符号规范形组成（保守归一：仅同模
   逐项同余/变号，如 `3|(x+3)≡3|x`，不作任意代数推断）。已知
   `!(3|x)` 或同余等价前提时不再提议该原子。全部字面键先于截断保留
   并始终参与派生排除：第 9 个字面被截断后不会改标 derived。
   区分完整原题（gamma 与目标经全称实例化规范形相等）与子目标/分支
  gamma，记录逐节点标注，不再以局部目标冒充原题。
2. **归因与 previous 真实性（atomic_dev v2）**：保留全部终局 atomic
   节点（不再只看末项），分列证书参与与有效独占增益；归因用分支
   outcome（选项路径/矛盾）并检查两支对假设的实际引用
   （assumption/ref/premises）。撤回旧说法：derivedish 外层节点两支经
   cut、outcome 同形，归因 **uncertain**（非「结果不同」），其有效增益
   来自内层 divergent 节点，双节点明细保留。previous 改为真实 1.8
   子进程臂（receipt：补丁与还原 9 SHA 全符，见 summary2）；exp-off
   为 1.9 同参 off 臂，二者分开比对、参数同构而内核不同。
3. **截断记账（qsearch）**：量子帧截断（`ATOMIC_TRUNCATED`）、局部
   切片超时（`ATOMIC_SLICE_TIMEOUT`）、回调上限（`NotImplemented`）
   三者分开，不再混记 `branch_not_closed`；仅真实完成失败入失败缓存，
   中断/截断/校验失败均不缓存。attempted 经 progress 名单在回调预算
   中断（budget_abort）时仍保留（节点 30 复现：attempted=1、paid=2）。
   父时钟/分支栈在 finally 恢复；超切片产出的证书被哨兵丢弃。
4. **门控与单次建池**：先查行动/时间门控再构池（配额满时零建池），
   切片内单次建池并传入 prove（diagnostics 同步），guided 评分与池后
   各阶段复查截止（过期零搜索调用，单元测试锁定）。

## 八臂结果（summary2；每例 5s、原计数、相应内核重放）

| 例 | trunk | previous_real | exp-off | direct | literal | fixed | permuted | guided |
|---|---|---|---|---|---|---|---|---|
| canon-d2 / canon-d12 | U | U | U | P | P | P | P | P |
| branches-nontrivial | U | U | U | U | P | P | P | P |
| nested-needs-two-covers | U | U | U | U | P | U | U | U |
| derivedish（`2|(x*x)`） | U | U | U | U | P | U | U | U |
| swapped-direction `¬A∨A` | U | U | U | U | P | P | P | P |
| mixed-order-residue | U | U | U | U | U | U | U | U |
| knownside-neg-d7 | P | P | P | P | P | P | P | P |
| false-two-moduli | D | D | D | D | D | D | D | D |

计数（P/D/U）：trunk/previous_real/exp-off 各 1/1/7（previous_real 与
exp-off 逐例状态一致、节点数以 summary2 为准，差异仅内核）；direct
3/1/5；literal 7/1/1；fixed/permuted/guided 各 5/1/3。
有效增益归因：canon 两例 `atomic_direct_effective`（恰形共享，不记
排序增益）；nontrivial/nested/derivedish/swapped 为
`atomic_effective_gain`（至少一终局节点 divergent 且两支依赖假设；
derivedish 另有 outer uncertain 节点保留）；knownside 为
`already_previous_real`；false 例 `refuted`。触达：derivedish literal
池 2/触达 6/回调 10 胜出，fixed 池 10/触达 14/回调 21 未胜（大池稀释）；
nested 三扩展臂 6 行动耗尽、触达 7 仍 UNKNOWN（辅助子目标耗配额，未
触达胜利行动，非排序差异）；mixed 扩展模式空转更多节点仍 UNKNOWN。
交换形：direct UNKNOWN（内核拒绝交换覆盖），literal 分裂可证——该
目标与恰形等价，仅记为该目标上的分裂增益。

## 命令、散列与风险

```
python3 -B results/directions/atomic-dev/atomic_dev.py          # -> atomic-summary2.json（默认拒覆盖）
python3 -B -m unittest tests.test_qatomic                       # 21 项 OK（含 #14 回归）
python3 -B -m unittest tests.test_qlogic tests.test_order_cover tests.test_frozen tests.test_divisibility_cover  # 60 项 OK
```

散列（SHA256）：qatomic.py `4268dc44…`、qsearch.py `d7e00feb…`、
test_qatomic.py `f8288388…`、atomic_dev.py `81119758…`、
atomic-summary2.json `7a9b1842…`、direction-divisibility-cover.md
`1fa43093…`（atomic-summary.json v1 与 pilot 哈希未变，留作历史）。
风险：仅 9 自拟小例、integer 域；配额（6 行动/32 回调/两层）为既有
纪律量、未因样例调整，扩展池稀释仍是主要瓶颈；guided 评分不计
prover.nodes（analyze 沿既有口径，时间计入总截止）。未提交 Git；
搜索层暂不冻结，是否采用待审查决定。
