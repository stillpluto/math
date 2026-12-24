# 初等数学证明搜索器

Python 搜索候选，Lean 4 核验正式证明和反例。命令行的 `prove` 与 `verify` 共用[重放入口](lean_replay/check.py)。只要 Lean 没有通过编译和公理检查，就不会发布正式结论。当前覆盖范围见 [Lean 重放说明](lean_replay/README.md)。

## 运行

需要 Python 3.10+。正式核验另需 Lean 4.22.0 和固定版本的 Mathlib。安装了 Elan 后，在仓库根目录准备依赖。

```sh
cd lean_replay
lake update
lake exe cache get Mathlib/Tactic/Ring.lean Mathlib/Data/Real/Basic.lean Mathlib/Tactic/NormNum/Ineq.lean Mathlib/Tactic/NormNum/Pow.lean \
  Mathlib/Tactic/NormNum/DivMod.lean Mathlib/Tactic/Linarith/Frontend.lean Mathlib/Tactic/Positivity/Basic.lean
cd ..
```

以下示例先证明整数命题，再对同一表达式寻找实数反例。实数域中取 `x = 1/2` 即可推翻结论。

```sh
out="$(mktemp -d)"
python3 -m descent prove 'x^2>=x' --domain integer --proof "$out/int.json" --lean "$out/int.lean"
python3 -m descent verify 'x^2>=x' "$out/int.json" --domain integer
python3 -m descent prove 'x^2>=x' --proof "$out/real.json" --lean "$out/real.lean"
python3 -m descent verify 'x^2>=x' "$out/real.json"
python3 -m descent prove 'x^2+y^2>=50' --given 'x+y=10'
python3 -m descent prove '6|n^3-n' --domain integer
```

- `--domain` 可选 `real`（默认）、`integer`、`natural`（含零）或 `positive`（正整数）。乘法显式写 `*`，幂写 `^`，条件按顺序逐条传 `--given`。
- 重放时独立输入原题、前提和变量域。请勿直接从证书取出这些字段作为原题。保留相同的公式拼写。
- `--proof` 保存 JSON，`--markdown` 保存报告。正式入口的 `--lean` 仅在通过后写出完整定理，目标文件须不存在。未指定 JSON 或报告路径时，搜索结果打印到终端。

| 正式入口的结果 | 退出码 | 含义 |
| --- | --- | --- |
| `PROVED` | 0 | Lean 已核验命题 |
| `DISPROVED` | 0 | Lean 已核验原命题的否定 |
| `UNKNOWN` | 1 | 搜索未决、证书尚未支持或 Lean 超时 |
| 错误 | 2 | 证书被拒绝、输入或运行环境出错。无法据此推断命题真假 |

## 量化与构造

量化公式支持全称、存在、合取、析取、否定与蕴含。下例中搜索器按参数的符号分类，Lean 对每个分支核对非负见证和平方等式。

```sh
out="$(mktemp -d)"
goal='exists w. w>=0 and w*w=u*u'
python3 -m descent prove "$goal" --discover --proof "$out/abs.json" --lean "$out/abs.lean"
python3 -m descent verify "$goal" "$out/abs.json" --discover
python3 -m descent prove '∀n. ∃m. m=n+1 ∧ m>n' --domain integer
python3 -m descent prove 'exists x: exists y: a*x+b*y=d' --given 'gcd(a,b)=d' --domain integer
```

量化题和 `--discover` 模式的 `prove`、`candidate` 可用 `--budget-scale N` 同比例调整主搜索预算。默认倍数为 1。设为 72 时，单题搜索从 10 秒增加到 720 秒，节点从 2,048 增加到 147,456，见证从 96 增加到 6,912。单个存在量词的候选数、量词子树节点数和递归见证时间也按同一倍数增加。局部算法仍有各自的限制，搜索可能提前停止。该选项不改变 Lean 核验时限和证明标准。

```sh
python3 -m descent prove 'x^2+y^2!=n' --given '4|n-3' --domain integer
python3 -m descent prove 'y^2!=x^3+7' --domain integer --discover --budget-scale 72
```

正整数构造递降可用普通或量化入口。以下命令从题面搜索、保存证书，再独立重放。

```sh
out="$(mktemp -d)"
goal='x^4+y^4!=z^4'
python3 -m descent prove "$goal" --domain positive --proof "$out/descent.json"
python3 -m descent verify "$goal" "$out/descent.json" --domain positive --lean "$out/descent.lean"
```

## 查看 Python 候选

预设表示法（qrep、qspec）仅供候选实验，不接入 Lean。以下命令可单独保存搜索结果和运行 Python 精确预检，无须 Lean。两条命令的退出码 0 只表示相应步骤完成。

```sh
out="$(mktemp -d)"
goal='exists w. w>=0 and w*w=u*u'
python3 -m descent candidate "$goal" --discover --proof "$out/candidate.json"
python3 -m descent inspect "$goal" "$out/candidate.json" --discover
```

`--discover` 开启自动发现，`candidate --experimental-qrep` 开启预设表示法。两者默认关闭、互斥。预设路线不计入自主发现。命令行默认用构造递降。候选实验可用 `--disable PY`、`--disable SQ` 对原有预置规则做消融。底层 Python API 的 `proved` 和 `disproved` 仅供候选搜索与实验统计。

## 验收和历史

```sh
python3 -m unittest tests.test_frozen tests.test_discovery_cli tests.test_kernel_route
python3 -m unittest discover -s lean_replay -t .
```

验收 Lean 时请确认已运行真实编译测试。环境配置和批量变异核验见 [Lean 重放说明](lean_replay/README.md)。当前边界与历史实验索引见 [STATE.md](STATE.md)。

清理前的完整版本保存在 [pre-lean4-cleanup-20261224](https://github.com/stillpluto/math/tree/pre-lean4-cleanup-20261224)。旧网页、旧版证书工具、历史报告与实验数据使用该标签复现。
