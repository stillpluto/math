# Lean 4 正式重放

[check.py](check.py) 接收独立原题与 JSON 证书，生成 Lean 定理，要求编译成功并检查 `#check` 与 `#print axioms`。只允许 `propext`、`Classical.choice` 和 `Quot.sound`，拒绝 `sorry`。只有 `status=verified` 才会给出 `verdict` 并允许导出源码。

## 核验范围

| 输入 | 已接入的证书 | 核验方式 |
| --- | --- | --- |
| 无前提实数、整数多项式 | 恒等式、无乘子且零余项的平方和 | `ring` 核对等式或分解，平方非负与加乘保序推出不等式 |
| 整数、自然数、正整数 | 无前提剩余类整除、零与符号分类、正整数平移、系数非负 | 用 ℤ 表达，按域附加非负或严格正条件。覆盖全部分支，逐支证等式或不等式 |
| 实数、整数单等式前提 | 消元后接恒等式或平方和 | 原等式必须是代换关系的非零常数倍，Lean 先证代换再证结论 |
| 具体反例 | 精确有理数或整数赋值，允许多个前提 | 生成全称命题的否定，用 `norm_num` 证明赋值满足域和前提且推翻结论 |
| 结构化数论请求 | 线性等式、同余、正整数常数整除及矛盾的部分规则 | Python 的 `ntcheck` 另检枚举记录，Lean 用 `omega` 逐步从指定前提推出结论 |

文本翻译使用独立的白名单解析器。变量限单个英文字母，系数写整数，运算用 `+`、`-`、`*` 和显式 1 至 100 次幂，关系用 `=`、`>=`。整除使用正整数常数和 `|`。整数域不接收分数代换、分数权重。具体反例暂限等式与非严格大于等于。一般量化树、递降、求和和分式等尚未覆盖。

正式文本重放不调用 Python 的 `proofcheck` 或 `qcheck`。Python 仍负责原题转写、证书解码、调用 Lean 和读取核验结果。审查时可直接核对导出的定理类型和原题。公理检查无法单独判定初等性，仍须检查所用规则及适用条件。

## 接口

推荐从仓库根目录运行 [主命令](../README.md)。也可使用 `python3 -m lean_replay.check request.json --out proof.lean`。输入为下列两种对象之一。

- 文本题传 `goal`、`given`、`domain` 和 `certificate`。无条件用空列表，单条件可传字符串，多条件按顺序传列表。
- 结构化数论题传 `target`、`givens`、`domains` 和 `certificate`。域表只接受单字母变量与 `int`。

`unsupported` 表示翻译尚未覆盖，`rejected` 表示证书或审计被拒，`timeout` 表示超时，`environment_error` 表示工具链或文件错误。默认 Lean 进程时限为 30 秒。

## 环境与重放

工具链和 Mathlib 版本见 [lean-toolchain](lean-toolchain) 和 [lakefile.toml](lakefile.toml)。按[根目录说明](../README.md)准备依赖。未设置 `LEAN_PATH` 时，主命令在本目录运行 `lake env lean --stdin`。已配置独立环境时，直接运行该环境中的 `lean --stdin`。

以下命令从仓库根目录启动，独立编译导出的文件，再运行批量验收。批量验收和测试通过 `PATH`、`LEAN_PATH` 查找 Lean 与 Mathlib。

```sh
out="$(mktemp -d)"
python3 -m descent prove 'x^2>=0' --proof "$out/square.json" --lean "$out/square.lean"
(
  cd lean_replay
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lean --print-prefix)/bin:$PATH"
  cd ..
  lean "$out/square.lean"
  python3 -m unittest discover -s lean_replay -t .
  python3 -m lean_replay.bench "$out/batch"
)
```

基准包含 20 个正例、11 个错配目标和 9 个错误平方和。批量程序保存原始证书、Lean 文件及日志。错误分解必须在对应恒等式处被拒绝。
