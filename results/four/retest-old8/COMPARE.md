# four_transfer 旧 8 题回测（第三轮，已知开发集，非盲测）

- 运行树：`/Users/pluto/math-foureval`；目标树 `/Users/pluto/math-fourrefute`
  （HEAD `05eb3fe03234dcae9624783ffca613bd5765a88a`），`--no-local`
- 输入 sha256：`611b7cf427ce7762a16ca7affb74d74b791045c54882b64baa176ec7512deab8`（已核对）
- 命令：
  ```
  PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 python3 -B -m benchmarks.four_transfer \
    --cases /Users/pluto/math-fourblind/benchmarks/four_holdout.json \
    --expect-input-sha256 611b7cf427ce7762a16ca7affb74d74b791045c54882b64baa176ec7512deab8 \
    --worktree /Users/pluto/math-fourrefute --no-local \
    --out /Users/pluto/math-fourreg/results/four/retest-old8
  ```
- 耗时约 7.59s；`counts.target = {"PROVED": 3, "UNKNOWN": 3, "DISPROVED": 2}`；`problems=[]`

## 与第二轮 `math-foursubst/results/four/transfer-retest` 对比

| case | 第二轮 | 第三轮 | 证书重放 |
|---|---|---|---|
| fh-01 | PROVED | PROVED | verify exit 0 |
| fh-02 | UNKNOWN | UNKNOWN | 无证书 |
| fh-03 | UNKNOWN | **DISPROVED** | counterexample, verify exit 0 |
| fh-04 | PROVED | PROVED | verify exit 0 |
| fh-05 | PROVED | PROVED | verify exit 0 |
| fh-06 | UNKNOWN | **DISPROVED** | counterexample, verify exit 0 |
| fh-07 | UNKNOWN | UNKNOWN | 无证书 |
| fh-08 | UNKNOWN | UNKNOWN | 无证书 |

- 实际差异：fh-03、fh-06 由 UNKNOWN 翻为 DISPROVED，其余 6 题状态不变；耗时普遍增加
  （如 fh-02 2.48s→3.30s），与新增反例搜索一致。
- 错判判定：归档输入本身不含 expected 标签（harness 按设计剥离答案元数据），无法据此
  判定这两个 DISPROVED 是“真反例”还是“错判”。两个反例均由同一代码库的独立子进程
  verify 以 exit 0 接受。若旧 8 题按已知真命题设计，则这是高优先级错判（搜索与核验同时出错）。
  需 lead 用未解封的答案键复核，本任务不读取答案键。
