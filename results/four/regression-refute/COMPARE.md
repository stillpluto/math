# 第三轮 18 题机械回归（refute 树）与第二轮对比

- 运行树：`/Users/pluto/math-fourrefute`，HEAD `05eb3fe03234dcae9624783ffca613bd5765a88a`
- 代码清单 `results/four/refute_sha256.txt` 文件 sha256
  `5e104a2f4e9c02395c276d7ac51f61344ad848daba1828a109ea2c4883fdf7c2`（已核对；108/108 项 OK）
- 命令：
  ```
  PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 python3 -B -m benchmarks.invariant_benchmark \
    --suite all --out /Users/pluto/math-fourreg/results/four/regression-refute
  ```
- 耗时约 27.80s；18 题，`problems=0`；冻结输入 sha256
  `c34c0ae74df1dc3f52ebd7b06454c031a03588a8b6d5e6dee2eb7d685cb5b021`；PROVED 13 / UNKNOWN 5。

## 与第二轮 `math-foursubst/results/four/regression-specialize` 对比

- 18/18 题状态与全部记录字段（api/cli status、substatus、invariants_*、DI/II 命中、
  internal_verify_error、证书 sha256）无差异。
- main-09 UNKNOWN/UNKNOWN；main-10 PROVED/PROVED（API 与 CLI 证书相同，独立 verify exit 0）。
- 回归 5 题全 PROVED；新题 8 真中 inv-d UNKNOWN、其余 PROVED；3 假题全 UNKNOWN。
- 无 VERIFY_FAILED、无 internal_verify_error、无 ENTRY_MISMATCH。
