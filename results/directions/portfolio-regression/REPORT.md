# 组合版公开组对照记录（#153）

范围：仅已公开的 K 组（32 例）。`19 证 / 6 反 / 7 未知`是同一次集成
运行的原始计数（逐题新进程、`PYTHONHASHSEED=0`、`time_budget=5`、
`discovery=True`、`qrep=False`，非未知逐个以原题独立重放
`25/25` 通过），不是把冻结原型结果集取并集得到的分数；不外推到
任何新题组。本目录脚本只复核上述记录与冻结汇总的集合差异，
不重跑求解器、不计时。

## 还原受测树（从 main 依次应用三个差异）

```sh
REPO=<本仓库根目录>          # 替换为你的检出路径
TMP=$(mktemp -d)
mkdir -p "$TMP/restore"
git -C "$REPO" archive 8e7ebda59e489cab8f50604bdd6e88010f3e5e87 | tar -x -C "$TMP/restore"
for p in discovery-v1 schedule-v1 portfolio-v1; do
  patch -p1 -d "$TMP/restore" < "$REPO/results/directions/repro/$p.patch"
done
```

## 复核计数（脚本按 10 文件 SHA-256 核实还原树）

```sh
python3 -B "$REPO/results/directions/portfolio-regression/reproduce.py" \
    --tree "$TMP/restore" \
    --input-root "$REPO" \
    --benchmark "$REPO/benchmarks/dir_sealed_k.json" \
    --recorded "$REPO/results/directions/portfolio-regression/summary.json" \
    --out "$TMP/recheck.json"
cmp "$REPO/results/directions/portfolio-regression/summary.json" "$TMP/recheck.json"
```

预期：先打印 10 文件与 3 补丁散列核实通过、计数 `19/6/7`，
`cmp` 无输出（复核文件与 `summary.json` 逐字节一致）。
输出路径已存在时脚本拒绝覆盖；还原树任一文件散列不符时拒绝运行且不产出文件。

## 与冻结对照的精确集合差异（位置下标，见 summary.json）

- 对主干（default，14 证/1 反）：新增证明位置 `[10,13,18,24,28]`、
  新增反证位置 `[3,4,5,23,29]`，无丢失、无方向错误。
- 对首版 discovery（14 证/1 反）：新增证明位置 `[0,13,18,28,30]`、
  反证新增同上 `[3,4,5,23,29]`，无丢失、无方向错误。
- 对纯调度版 schedule/on（K 臂 19 证/1 反）：证明集完全相同
  （无增无减）；反证为 6 对 1（+5）。调度的单例反证身份未在其
  comparisons 中列出，本记录不重构该身份。
- 对独立冲突版 conflict/on（14 证/6 反）：反证集相同，证明 +5。

即此单次集成运行同时达到纯调度的证明水平与冲突独立版的反证
水平；该 `25` 为这次运行自身核验通过的计数，不以原型并集充数
（与 constructive/on 取并集会多出 1 例证明，未采用）。

## CLI 已试命令（仅一条，目标取自公开题面原文，不在此复录）

在临时还原树下执行，证书只写临时目录：

```sh
cd "$TMP"
PYTHONHASHSEED=0 PYTHONPATH="$TMP/restore" python3 -B -m descent prove --discover \
    '<goal>' --given '<given-1>' --domain '<domain>' --proof "$TMP/cert_cli.json"
PYTHONHASHSEED=0 PYTHONPATH="$TMP/restore" python3 -B -m descent verify --discover \
    '<goal>' --given '<given-1>' --domain '<domain>' "$TMP/cert_cli.json"
```

已试状态：prove 退出码 0，输出「已核验反例」、无 UNKNOWN，
`cert_cli.json` 为该目录唯一新文件且与 API 运行证书一致；
verify 退出码 0（核验通过、反例成立）。CLI 无预算参数，该次
使用其默认预算；API 记录运行使用 5 秒预算，两者结论一致。
