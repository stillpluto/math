# four_transfer 旧 8 题回测（已知开发集，非盲测）

- 运行树：`/Users/pluto/math-foureval`；目标树 `/Users/pluto/math-foursubst`
  （HEAD `05eb3fe03234dcae9624783ffca613bd5765a88a`），`--no-local`
- 用例输入 sha256 已核对：
  `611b7cf427ce7762a16ca7affb74d74b791045c54882b64baa176ec7512deab8`
- 命令：
  ```
  PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 python3 -B -m benchmarks.four_transfer \
    --cases /Users/pluto/math-fourblind/benchmarks/four_holdout.json \
    --expect-input-sha256 611b7cf427ce7762a16ca7affb74d74b791045c54882b64baa176ec7512deab8 \
    --worktree /Users/pluto/math-foursubst --no-local \
    --out /Users/pluto/math-fourreg/results/four/transfer-retest
  ```
- 耗时：约 6.38s（wall）；`counts.target = {"PROVED": 3, "UNKNOWN": 5}`；`problems=[]`
- 证书核验：3 个 PROVED 均 `prove+verify_exit0`（独立子进程 verify exit 0）

## 与已有成绩对比（同 HEAD、`math-fourstudy` 上的 final 运行）

已有：fh-01 P, fh-02 U, fh-03 U, fh-04 P, fh-05 U, fh-06 U, fh-07 U, fh-08 U（2 PROVED）
本次：fh-01 P, fh-02 U, fh-03 U, fh-04 P, **fh-05 P**, fh-06 U, fh-07 U, fh-08 U（3 PROVED）

- 唯一差异：fh-05 UNKNOWN → PROVED（证书独立 verify exit 0，elapsed 0.081s）。
- 其余 7 题状态一致；fh-02/06/07/08 `witness_budget`，fh-03 为搜索不足 UNKNOWN。
- 注意：这 8 题是已见的开发回测，不构成盲测或泛化证据。
