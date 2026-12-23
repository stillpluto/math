# 当前状态

本次仅整理仓库与核验入口，未推进搜索研究，也未运行新的盲测。长期方向见 [RESEARCH.md](RESEARCH.md)。

## 正式结果

- [命令行](descent/__main__.py) 的 `prove` 与 `verify` 统一交给 [Lean 4](lean_replay/README.md)。文本重放只从调用者的输入构造题面。Python 搜索成功无法单独给出正式结论。
- 可导出独立 Lean 定理。未接入 Lean 的量化、自然演绎与递降证书只作候选。用 `candidate`、`inspect` 复现 Python 搜索和预检。默认搜索、自动发现和预设表示法仍分开统计。
- 方向实验仅测搜索候选，成功状态为 `PROOF_CANDIDATE` 或 `COUNTEREXAMPLE_CANDIDATE`。丢番图十题测量器调用正式 CLI。旧数据使用 Python 口径，不能与 Lean 正式通过数混计。

## 清理记录

- 移除网页、启动脚本、三角形及旧版 `elementary/1` 证明器、旧命令行和依赖这些入口的工具。保留仍由搜索使用的通用递降、算术和量化模块，以及有独立回归覆盖的底层方程搜索。
- 归档旧阶段跑批、孤立原型、历史报告及生成物。保留 [基准题单与测量器](benchmarks/)、[回归证书](tests/fixtures/) 和核验边界测试。新测量输出放到独立目录。
- [冻结清单](descent/frozen.py) 将正式重放代码与工具链单列。Python 预检版本更新至 `nt-kernel/quantified-1.8.2`，移除旧 `logic.py`，清理 `statement.py` 的网页接口和旧题头，变量域表移到包入口。原有 `qcheck`、白名单和推理规则未改。

## 历史实验

[清理前的标签](https://github.com/stillpluto/math/tree/pre-lean4-cleanup-20261224) 固定在 `e8346df`。在仓库根目录可直接查阅当时的状态、报告和结果，不必切换工作树。

```sh
git show pre-lean4-cleanup-20261224:STATE.md
git show pre-lean4-cleanup-20261224:reports/dioval.md
git ls-tree -r --name-only pre-lean4-cleanup-20261224 -- reports results
```

保留以下结论供后续研究核对，均沿用标签时的实验条件。

- I/K/N 公开复测 102 题中，39 份证明、16 份反例通过旧 Python 重放，47 题未决。L、P 组保持未测。十题第 5 题只表达单步替换，第 9、10 题仍未决。
- 深层嵌套见证预算可能低估开销。缺少可行赋值时 `qproject` 不剪枝，`qconflict` 仅覆盖有界规模。未找到证明不说明命题为假。
- 反馈排序与缩维未显示独有增益。自动提炼的复用成功样例在空库下同样可解。隔离构造、等式投影与提炼实验未纳入默认入口。
