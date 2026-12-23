# four_transfer 旧 9 题回测（第三轮，已知开发集，非盲测）

- 运行树：`/Users/pluto/math-foureval`；目标树 `/Users/pluto/math-fourrefute`
  （HEAD `05eb3fe03234dcae9624783ffca613bd5765a88a`），`--no-local`
- 输入 sha256：`7016fbda85d8282015c6b571b2f25efe352b263439eb9c8bc7273e206ee433d2`（已核对）
- 命令：
  ```
  PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 python3 -B -m benchmarks.four_transfer \
    --cases /Users/pluto/math-foursealed/benchmarks/representation_holdout.json \
    --expect-input-sha256 7016fbda85d8282015c6b571b2f25efe352b263439eb9c8bc7273e206ee433d2 \
    --worktree /Users/pluto/math-fourrefute --no-local \
    --out /Users/pluto/math-fourreg/results/four/retest-old9
  ```
- 耗时约 12.86s；`counts.target = {"PROVED": 5, "UNKNOWN": 2, "DISPROVED": 2}`；`problems=[]`

## 与第二轮 `math-foursubst/results/four/structural`（final）对比

| case | 第二轮 | 第三轮 | 证书重放 |
|---|---|---|---|
| rep-01 | UNKNOWN | UNKNOWN | 无证书 |
| rep-02 | PROVED | PROVED | verify exit 0 |
| rep-03 | UNKNOWN | **DISPROVED** | counterexample, verify exit 0 |
| rep-04 | PROVED | PROVED | verify exit 0 |
| rep-05 | PROVED | PROVED | verify exit 0 |
| rep-06 | UNKNOWN | **DISPROVED** | counterexample, verify exit 0 |
| rep-07 | PROVED | PROVED | verify exit 0 |
| rep-08 | UNKNOWN | UNKNOWN | 无证书 |
| rep-09 | PROVED | PROVED | verify exit 0 |

- 实际差异：rep-03、rep-06 由 UNKNOWN 翻为 DISPROVED，其余 7 题状态不变；耗时普遍增加
  （如 rep-08 0.09s→1.62s）。
- 错判判定：同 old8，归档输入无 expected 标签，无法判定这两个 DISPROVED 是真反例还是错判；
  反例证书均由独立子进程 verify exit 0 接受。若旧 9 题按已知真命题设计，则为高优先级错判，
  需 lead 用答案键复核。
