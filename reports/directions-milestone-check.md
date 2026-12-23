# 发布候选里程碑复测（directions-milestone-check）

## 结论

- 受测对象不是 8e7ebda 原始源码，而是以 8e7ebda 为基线的本次集成版，具体由 11 份源码散列标识；其 SHA-256 与 `run.py` 内嵌期望值逐一核对一致（见 `results/directions/milestone-check/summary.json` 的 `source_and_frozen.sources`，`sources_ok=true`；期望值仅对该集成版有效，源码变更后须同步更新）；`descent.frozen.verify_frozen` 不一致列表为空（`frozen_ok=true`，共 42 个冻结文件）；实验搜索模块均不在 `KERNEL_FILES` 可信闭包内。
- 公开三组共 102 条单次串行复跑：声明计数与新进程核验后计数一致，合计 PROVED 38，DISPROVED 16，UNKNOWN 48；非 UNKNOWN 共 54 条，新进程 `qcheck.verify(qrep=False)` 全部通过（54/54）。与旧原始记录逐题比较差异 0 条。此为公开验收复现，不是新题成绩。
- UNKNOWN 不作否定结论；额外挑战与 O 超时探针均单独报告，不计入 102 条。
- 两次快照区别：`results/directions/milestone-check/summary-before-compat.json` 为上一版摘要原样保留，其中 `descent/qsearch.py` 的期望/实际散列均为 `329d64160bc797d905072fe20ceb887e09070925baa54875654b47adaafef422`；本版 `results/directions/milestone-check/summary.json` 该文件散列为 `c473507ef3419ef3798cab5f1739fb4ba8efb21c36660c05171b2aca4ab6bd8d`，对应发布树已合入的未设时限（`_Prover` 传入 `None`）兼容修复，其余 10 份源码散列两版一致，I/K/N/O 输入文件散列不变。两版逐题状态与核验结果差异 0 条，计数同为 PROVED 38、DISPROVED 16、UNKNOWN 48，与旧记录差异均为 0；O 探针两版均为 PROVED 且核验通过（墙钟 0.152s→0.141s）。上一版摘要中 N 输入与旧记录记为树外路径，本版记为同树相对路径，文件内容散列不变。

## 复现命令（正式 102 条 + O 探针）

```bash
workdir=$(mktemp -d)
PYTHONHASHSEED=0 python3 -B results/directions/milestone-check/run.py --out "$workdir/summary.json"
```

`--out` 为必填参数且必须指向新路径：目标已存在时脚本直接拒绝并退出，不会覆盖任何既有输出（包括既有 `results/directions/milestone-check/summary.json`）。所有默认输入与旧记录均为同树相对路径，运行前逐一核对存在，缺失即拒绝启动：输入 `benchmarks/dir_sealed_i.json`、`benchmarks/dir_sealed_k.json`、`benchmarks/dir_sealed_n.json`、`benchmarks/dir_sealed_o.json`；旧记录 `results/directions/trials/i/on/summary.json`、`results/directions/portfolio-regression/summary.json`、`results/directions/trials/n/on/summary.json`、`results/directions/reference/o/summary.json`。各输入路径可用 `--i-input/--k-input/--n-input/--i-old/--k-old/--n-old/--o-old/--o-input` 显式覆盖（覆盖后仍须存在），`--out` 须显式指定新路径。本次实测以新建空临时目录为 `--out` 输出，完成后将该摘要置为 `results/directions/milestone-check/summary.json`，上一版原样保留为 `results/directions/milestone-check/summary-before-compat.json`。

方法：逐题新进程、`PYTHONHASHSEED=0`、串行单次；`descent.qsearch.prove(goal, "\n".join(given), domain, discovery=True, qrep=False, time_budget=5)`；每个非 UNKNOWN 再以新进程 `descent.qcheck.verify(..., qrep=False)` 重放原题。逐题记录在 `results/directions/milestone-check/summary.json` 的 `groups.<组>.records[]`（`case_id/index/status/old_status/match_old/verify_ok/wall_s/stats_time_s`）；输入文件 SHA-256 与期望值核对一致。K 组旧记录取 `recorded_new_run.status_by_index`（同参 discovery 运行）。

| 组 | 条数 | 旧记录计数 | 本次声明计数 | 核验后计数 | 与旧记录不符 |
|---|---|---|---|---|---|
| I | 40 | PROVED 19，DISPROVED 8，UNKNOWN 13 | PROVED 19，DISPROVED 8，UNKNOWN 13 | PROVED 19，DISPROVED 8，UNKNOWN 13 | 0 |
| K | 32 | PROVED 19，DISPROVED 6，UNKNOWN 7 | PROVED 19，DISPROVED 6，UNKNOWN 7 | PROVED 19，DISPROVED 6，UNKNOWN 7 | 0 |
| N | 30 | DISPROVED 2，UNKNOWN 28 | DISPROVED 2，UNKNOWN 28 | DISPROVED 2，UNKNOWN 28 | 0 |
| 合计 | 102 | — | PROVED 38，DISPROVED 16，UNKNOWN 48 | PROVED 38，DISPROVED 16，UNKNOWN 48 | 0 |

## 额外已知用户挑战（单独回归观察，不计入 102 条）

只取 `results/default-search/retry.json` 顶层 `goal/given/domain` 原字符串（given 为空列表，domain=`natural`），不加任何提示、特化或预设表示法路线。复现命令（在仓库根目录执行，证书写到新建临时目录）：

```bash
workdir=$(mktemp -d)
PYTHONHASHSEED=0 python3 -B -m descent prove 'exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n' --domain natural --discover --proof "$workdir/cert-discover.json"
PYTHONHASHSEED=0 python3 -B -m descent prove 'exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n' --domain natural --proof "$workdir/cert-default.json"
```

| 入口 | 返回码 | 墙钟(s) | 证书 | 输出 | 核验 |
|---|---|---|---|---|---|
| --discover | 1 | 3.335 | 未生成 | `UNKNOWN，witness_budget` | 无证书，不能记成功（未核验，不适用） |
| 默认（不带 --discover） | 1 | 3.299 | 未生成 | `UNKNOWN，witness_budget` | 无证书，不能记成功（未核验，不适用） |

两入口均 `UNKNOWN，witness_budget`、未生成合规证书，故无证书可供 `verify`/`qcheck(qrep=False)` 重放；该挑战只作回归观察，不改变正式计数。

## O 组曾超时一例（单独探针，不计入正式数据）

从同树旧参考记录 `results/directions/reference/o/summary.json` 按文件顺序自动选取首个 `status=TIMEOUT` 记录（共 1 例，旧子状态：`overtime wall_s=11.488 stats_time_s=11.432>time_budget_s=5.000`），在同树公开输入 `benchmarks/dir_sealed_o.json`（SHA-256 `ba7aefd3fa6b96c519a024907ec4b0203b673530bb6b1758bf00e81553cd503e`）中定位后，以原统一入口 `descent.unified.prove_unified(..., time_budget=5.0)` 新进程单跑一次；有证书时再以新进程 `descent.proofcheck.verify` 核验。程序无按题判定分支。

| 项 | 结果 |
|---|---|
| 本次声明 | PROVED |
| 证书 | 存在 |
| proofcheck.verify（新进程） | 通过 |
| 墙钟 / 引擎统计耗时 | 0.141s / 0.106s（5s 预算内：True） |
| 计为预算内成功（仅探针） | True |

该例旧记录为超时（墙钟 11.488s），本次同额 5s 单跑在预算内返回并通过独立核验；此为单例单次探针观察，不代表 O 组整体成绩，以额外时间取得的结果不计入本轮。

## 风险与边界

- 本报告仅记录上述固定串行复验结果，不含全仓测试结论；计数以 `results/directions/milestone-check/summary.json` 的记录为准，耗时随机器浮动；状态主要由固定种子与确定性搜索决定，但时限附近状态可能受负载影响。
- 所有默认输入与旧记录均为同树相对路径且已核对存在；显式覆盖参数仅用于换用同版归档副本，`--out` 必须指向新文件，已存在即拒绝覆盖。脚本内嵌期望哈希对应当前源码版本，源码变更后须同步更新期望值。
- 额外挑战在默认与 `--discover` 两入口下仍 UNKNOWN（原因词 `witness_budget` 为引擎原样输出），未启用预设表示法实验路线；不能据此判定命题真假。
- O 探针仅覆盖旧记录中唯一超时的一例一次运行，无重复挑选；正式 102 条本版同样单次运行、未因结果变化重跑挑选，上一版摘要原样保留备查。
- 复现输出应写入新建临时目录（如上 `mktemp -d` 命令），不覆盖既有 `results/directions/milestone-check/summary.json`。
