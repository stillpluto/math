# 18 题机械回归（specialize 树）与第一轮对比

- 运行树：`/Users/pluto/math-foursubst`，HEAD `05eb3fe03234dcae9624783ffca613bd5765a88a`
- 代码清单：`results/four/specialize_sha256.txt`，文件 sha256
  `648f43c434730d80aca4d76f033504570279ca8b4ef72ff6e2556d6b5d5b51a6`（已核对；
  `shasum -a 256 -c` 108/108 files OK）
- 命令（在 foursubst 执行）：
  ```
  PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 python3 -B -m benchmarks.invariant_benchmark \
    --suite all --out /Users/pluto/math-fourreg/results/four/regression-specialize
  ```
- 耗时：约 23.95s（wall），user 23.15s
- 结果：18 题，`problems=0`，冻结输入 sha256
  `c34c0ae74df1dc3f52ebd7b06454c031a03588a8b6d5e6dee2eb7d685cb5b021`（与第一轮一致）
- 状态计数：PROVED 13 / UNKNOWN 5

## 与第一轮 `results/four/regression/summary.json` 逐题比对

比较字段：api/cli 的 status、substatus、invariants_*、difference/interval_induction_hits、
internal_verify_error、证书 sha256。

- 18/18 题无差异（0 题字段不同）。
- main-09 UNKNOWN/UNKNOWN；main-10 PROVED/PROVED（API 与 CLI 证书一致，独立 verify exit 0）。
- 回归 5 题全 PROVED；新题 8 真中 7 PROVED、inv-d UNKNOWN；3 假题全 UNKNOWN。
