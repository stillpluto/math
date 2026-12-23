# discoverycheck 统一交付：projcost 调度验收 + 隔离实验收取

## 基线与边界

- 工作树 `/Users/pluto/math-discoverycheck`，分支 `pluto/feat/discoverycheck`，
  从 `main@b3f6d42` 创建（创建前核对主树干净、`main=b3f6d42`）；改动未提交、
  未暂存、未合并；主树与其它工作树只读。未读 L/P，未改冻结档案与核验规则，
  全程 `qrep=False`，未运行任何新盲测。

## 收取清单（原样复制，源树逐字节核对一致）

| 来源 | 文件 | 在本树的地位 |
|---|---|---|
| math-projcost | `descent/qsearch.py`、`tests/test_qproject.py`（修改）；`reports/projcost.md`、`results/projcost/{check.py,summary.json}` | **已应用**：`qproject` 窄预算两类无收益跳过（见 projcost 报告） |
| math-constructfix | `reports/constructfix.md`、`results/constructfix/`（补丁+复现脚本+五组结果） | 隔离补丁，未集成（基于 bb901 construct-v1） |
| math-eqcontrol | `reports/eqcontrol.md`、`results/eqcontrol/`（补丁+运行器+数据+6 证书） | 隔离补丁，未集成（仅 `qsearch.py` 增量，叠加于 constructfix 版） |
| math-trialjudge | `reports/trialjudge.md`、`results/trialjudge/`、`results/freshtrial/` | 首跑冻结档案原样；§8.6 为本轮追加补充（见下），冻结件未改 |
| math-autocut | `reports/autocut.md`、`results/autocut/`（最终版 run2 + `replay_check.py`，历史件保留） | 隔离实验，保留数据，未接入生产代码 |

构造与等式投影保留隔离实验：本树生产代码只含 projcost 的 `qsearch.py`
调度变更；construct/eqcontrol/autocut 的补丁与数据仅归档，不进默认入口。

## milestone 散列保护：新副本与差异记录（#33）

旧 `results/directions/milestone-check/run.py` 及旧档案（`summary.json`、
`summary-before-compat.json`）未动、未覆盖。新副本置于
`results/projcost/acceptance/run.py`，与旧版逐行 diff 仅两处：

1. 文件头注释增加新副本来源说明（旧冻结版与旧档案保持不变）；
2. `EXPECTED_SOURCE_SHA256["descent/qsearch.py"]` 由旧版
   `c473507e…6bd8d` 更新为本树实际修改文件的散列
   `9156e5b8c485082c6e199f8b832355e40710030b379bb10a7ae4aff25e7f3f90`。

其余预期源码散列（逐一实测：除 `qsearch.py` 外其余 10 项与旧版一致）、
I/K/N 输入散列、无覆盖 `--out` 保护及全部运行/比较逻辑与旧版相同。
旧 `run.py` 散列仍为 `0e933e94…971f`。

## 公开验收结果（I/K/N 102 条，非新盲测）

```bash
PYTHONHASHSEED=0 python3 -B results/projcost/acceptance/run.py \
  --out results/projcost/acceptance/summary.json
```

- 总计 102 条：38 证、16 否、48 未决（I 19/8/13，K 19/6/7，N 0/2/28）；
  非未决 54 条新进程 `qcheck.verify(qrep=False)` 重放 54/54 通过。
- 与冻结旧记录逐题比较：状态与重放结果差异 **0 条**
  （`differences_vs_old=[]`，并与旧 `summary.json` 逐题复核一致）。
- `sources_ok=True`（含更新后的 qsearch 散列）、`frozen_ok=True`、
  I/K/N 输入散列全对；O 组探针 `so-34` 同预算 PROVED 且
  `proofcheck` 通过（不计入 102）。结果文件散列
  `e0d457e9…494f`（`results/projcost/acceptance/summary.json`）。
- 未触碰 L/P，未覆盖任何历史记录。

## 验证命令与结果（本树实测）

- `verify_frozen('.') == []`。
- `tests.test_qproject` 38 例 OK；联合套件
  `test_qproject+test_discovery_conflict+test_qdiscovery+test_direction_fallback+test_order_cover+test_qbranch+test_qcombine+test_discovery_cli+test_frozen+test_default_search`
  共 248 例 OK。
- `python3 -B results/projcost/check.py` → OK：16 行矩阵断言与公开 dev
  22 题三臂对照全过、无 on/omit 翻转；复跑后 `results/projcost/summary.json`
  散列与收取副本相同（`31cd38df…39a5`）。
- `python3 -B results/eqcontrol/run_eqcontrol.py --self-test` → PASS
  （三树由本仓 git 归档重建，合成三例与散列核对通过）。
- 按 trialjudge `rebuild_trees.sh`（补丁路径以环境变量指向本树副本）在临时
  目录重建 construct/projection 两树：补丁散列与报告一致
  （constructfix `d603ddd5…`、eqcontrol `ba996f38…`）；construct 树
  `verify_frozen==[]`、`tests.test_qconstruct` 28 例 OK。
- trialjudge 首跑审计（不重跑搜索）：`results/freshtrial/SHA256SUMS`
  4/4 OK；`formal-run/freeze.json` 39 件散列复核 0 不符；
  `replay_main.json` 记 33/33（旧 main `b3f6d42` 新进程重放）；
  `comparison-postkey.json` 判定「未通过采纳标准」。
- autocut（最终版）：数据与脚本同步件与源树逐字节一致（报告有一处
  文案勘误，见 autocut 口径节）；未重跑搜索，仅以新进程
  `results/autocut/replay_check.py` 对 `run2/results.json` 的 21 张归档
  证书做 `qcheck` 重放（输出写临时路径），21/21 通过且逐证结果与归档
  `run2/replay_check.json` 一致。摘要：原入口证 1/10、空库证 8/10、
  新增 7、复用独有 0、入库门控回归 8/8。

## trialjudge 口径（#33/#35，已补入 trialjudge.md §8.6）

仅采信 `formal-run/` 首跑：首跑已冻结后执行方又做了一次未授权的额外
复跑，二跑目录已由执行方移除、数据不可审计，二跑不计分，勿改正式冻结件。
首跑独立复核（#34）：39 件散列、108 格、18 标签、33/33 重放均已核实。
按预注册新增机制数为 0；18 题中 11 题原链非仿射、FT09 超列限后仅合成
后两元；固定臂 `products=True` 而 local 为 `products=False`，不是单因素
消融，不能推断构造整体无效；18 题 main 对照为旧 `b3f6d42`，与本树
projcost 调度不得混同计数。本轮未重复运行任何新题搜索。

## autocut 口径（#40/#53 最终版）

隔离实验、保留数据，区分两件事：**手拟开发题上自动提炼路径新增 7 题**
（空库 8/10，仅 P1 原入口已证）≠ **跨题复用独有增益 0**（复用成功的
P2/P4/P6/P10 空库同样可证，复用只省一次重证）。样本为人工自拟公开
开发例（带构造痕迹），不作盲测。归因已收窄（最终版报告）：未设
「由提取结果直接合成见证」对照臂，故不能把增益唯一归因于引理一般化；
独审手工对照（#47）以直接填 E²、两叶 identity、零 cut 构造的证书
亦可核验，说明引理并非必要条件。下一轮在独立新结构上对比直接见证
生成与引理提炼（STATE）。

**文案勘误（#58，独审 #57）**：统一树 `reports/autocut.md` 局限节
原「E 非本原……均弃权」一句过强，已在本树订正：提取按系数去内容
作本原化，非本原构造（如 P9 按 2E 构造）本原化后仍可恢复模板
（`2mt−8t³`、`m²−16t⁴`，本树以脚本 `extract` 复核一致），仅在无法
表示或不满足基/整系数边界时弃权。除此一处外实验、脚本与数据未改；
统一树报告与源树报告在该 bullet 不同，故不称逐字相同。

## 复现指引（不依赖其它工作树）

均在本树根目录执行；旧版对照为 `main@b3f6d42` 干净树（可用
`git archive b3f6d42` 在临时目录展开，基底提交均在本仓历史中）。

```bash
TMP=$(mktemp -d)
# 本树（projcost 调度版）：公开验收 102 条，输出写新临时路径
# （勿指向已存在的 results/projcost/acceptance/summary.json）
PYTHONHASHSEED=0 python3 -B results/projcost/acceptance/run.py \
  --out "$TMP/milestone-check-summary.json"

# 旧版（b3f6d42 干净归档树）：在归档路径中用旧副本与其旧预期散列运行，
# 输出同样写新临时路径；勿在本树运行旧 run.py
OLD=$TMP/old-tree; mkdir -p "$OLD"
git archive b3f6d42522c5a1ea47a26be982ff0892b20707b5 | tar -x -C "$OLD"
PYTHONHASHSEED=0 python3 -B "$OLD/results/directions/milestone-check/run.py" \
  --out "$TMP/milestone-check-old-summary.json"
# 注：在本树直接跑旧 run.py 只会报告 qsearch 散列不符（设计内保护），
# 不代表验收失败；差异已记录于上节。

# projcost 窄预算矩阵与公开 dev 对照（每证独立重放）；
# check.py 会原地刷新 results/projcost/summary.json，如需保原件先备份
python3 -B results/projcost/check.py
python3 -B -m unittest tests.test_qproject

# construct/eqcontrol 两树在临时目录重建后跑其测试与自检
CONSTRUCTFIX_PATCH=$PWD/results/constructfix/constructfix-v1.patch \
EQCONTROL_PATCH=$PWD/results/eqcontrol/eqcontrol-v1.patch \
TRIALJUDGE_ROOT=$PWD sh results/trialjudge/rebuild_trees.sh "$TMP/trees"
python3 -B results/eqcontrol/run_eqcontrol.py --self-test

# trialjudge：仅审计首跑（散列/freeze/已归档证书重放），勿重跑正式搜索
(cd results/freshtrial && shasum -a 256 -c SHA256SUMS)

# autocut（最终版）：仅审计归档证书时用新进程重放（输出写临时路径）；
# 如需重跑搜索，先备份 run2/ 两件再跑、比对 summary 后恢复
python3 -B results/autocut/replay_check.py \
  results/autocut/run2/results.json "$TMP/autocut-replay-check.json"
cp results/autocut/run2/results.json "$TMP/autocut-run2-backup.json"
cp results/autocut/run2/replay_check.json "$TMP/autocut-run2-replay-backup.json"
python3 -B results/autocut/run_autocut.py
python3 -B results/autocut/replay_check.py
cp "$TMP/autocut-run2-backup.json" results/autocut/run2/results.json
cp "$TMP/autocut-run2-replay-backup.json" results/autocut/run2/replay_check.json
```

## 缺口与遗留

- construct/eqcontrol 补丁基于 bb901 的 construct-v1，与
  `b3f6d42` 主干的集成适配未做；trialjudge 二跑数据已不可审计，
  不在任何计数内。
- projcost 直达估计的残余风险（次阈值 witness 多耗、深层嵌套未计入
  估计）见 [projcost.md](projcost.md) 与 STATE 当前瓶颈节；未做大样本
  统计。L/P 仍未测。
