# 测量器版本与差异（#32）

## 基线版本（保留，不覆盖）

- 产生 `results/dioval/before/{default,discover}` 的脚本版本：
  sha256 `b174665c4b6fac8297b297224b6cf2319faffaf407b399c471a81d1deb11cbf5`
  （见两期 summary/meta 的 `benchmark_script_sha256` 与 `bench_sha256`）。
- 原样副本：`results/dioval/diophantine_benchmark_baseline_b174665c.py`
  （散列与上行一致）。基线结果未覆盖、未重跑：default PROVED 4、discover PROVED 3 不变。

## 现行版本

- `benchmarks/diophantine_benchmark.py` sha256
  `657a8bfef3a8488a4b90135892607ae72283564c9fff677bdda587489dae70d7`，
  `MEASURER_VERSION = "dioval-2-bench-hash+qrep-false"`（新跑的 meta/summary 记录此字段）。

## 差异（仅此两项保护）

1. 源题库文件散列保护：新增 `EXPECTED_BENCH_SHA256`
   （`365eee89d2bb21c9db39c6738217d3c551800f7972674a0df1cc34c5494e7a00`，
   即 main@518dd25 的 `benchmarks/diophantine.json`）。题号之外的题面漂移
   现在在创建输出、调用搜索之前即报错退出（exit 2），不再仅按题号绑定。
2. 默认量化证书 qrep=False 附加校验：默认 CLI verify 对量化证书走
   `qcheck(qrep=True)`；现额外以新进程 `descent.qcheck.verify(..., qrep=False)`
   复核 `{goal,given,domain,proof}` 形状证书，不通过记 REJECTED
   （`qrep_false_rejected`），超时记 TIMEOUT。discover 期 CLI verify 本就是
   qrep=False，不重复；旧 elementary 形状证书不适用此门。

## 基线无需变更的依据

`results/dioval/reverify_qrep_false.py` 对基线两期量化证书以新进程
`qcheck(qrep=False)` 独立复验（`results/dioval/reverify/summary.json`）：
default 量化 2/2 通过（q3、q4 为非量化形状跳过），discover 量化 3/3 通过，
无失败。故新增附加门不改变基线结论，基线结果无需重跑或改写。

## 回归

`tests/test_diophantine_benchmark.py` 共 12 项通过，新增：
题库期望散列与仓库文件一致、题面漂移（题号不变）在测量前拒绝且未建输出、
量化形状判定、qrep=False worker 与分类门。
