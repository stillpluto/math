# 当前状态

已完成构造递降的 Lean 正式重放与丢番图十题复测。未进行新的盲测。长期方向见 [RESEARCH.md](RESEARCH.md)。

## 正式结果

- [命令行](descent/__main__.py) 的 `prove` 与 `verify` 统一交给 [Lean 4](lean_replay/README.md)。文本重放只从调用者的输入构造题面。Python 搜索成功无法单独给出正式结论。
- 可导出独立 Lean 定理。量化自然演绎、递归与差分见证、互素幂根、缩放和韦达递降已有正式重放路径。构造递降的覆盖范围见[重放说明](lean_replay/README.md)。预设表示法 qrep、qspec 永久只作候选。用 `candidate`、`inspect` 复现 Python 搜索和预检。默认搜索、自动发现和预设表示法仍分开统计。
- 方向实验仅测搜索候选，成功状态为 `PROOF_CANDIDATE` 或 `COUNTEREXAMPLE_CANDIDATE`。丢番图十题测量器调用正式 CLI。旧数据使用 Python 口径，不能与 Lean 正式通过数混计。

## 构造递降验收

2026-12-24，按下节相同环境和命令重跑全部十题。相对 `d0d8205`，两种模式都只有第 4 题从未支持变为通过。默认模式通过 **2/10**（1、4），发现模式通过 **3/10**（1、3、4）。第 7 题仍缺偏移因式的素因子非剩余论证。第 5 题仍只表达单步。其余数论规则按真实命题需求接入。

| 第 4 题入口 | prove + verify（秒） | 独立再编译的 Lean 源码 SHA-256 |
| --- | ---: | --- |
| 普通递降 | 6.589 + 2.891 | `e4e58a547285b0e05fb79ee415e0ebedaa6a41e7e6246d635507f77f8db7781e` |
| 发现模式的量化递降 | 3.206 + 2.818 | `cf5f83075663d9f1f2f7a4a8e49d4800aca7a84301b863e76fb0ac5b111c663e` |

两条路径均从原题生成正整数上的 `x^4+y^4≠z^4`，全部通过项均已导出、再编译并检查公理。第 4 题的搜索树用右端的指数映射给出较强候选方程，再逐支重建更小正整数解。Lean 辅助引理分别处理互素传播、奇偶、同次幂约分、两因式开方和良序。未导入目标定理。改名后的 `¬∃ u v w, u^4+v^4=w^2` 亦通过。两题属于同一递降族，不计为跨题发现。

[构造重放测试](lean_replay/test_constructive.py) 覆盖映射、镜像、开方依据、下降链、量词正性、混用规则和有解原式。Lean 套件 48 项、递降及冻结等 81 项、命令行与底层递降 35 项、候选表示法 78 项均通过。冻结清单升至 `nt-kernel/quantified-1.8.4`，记录构造白名单在量化入口的透传及重放模块变化。

## 十题正式基线（构造递降接入前）

2026-12-24，Python 3.14.10、Lean 4.22.0、[固定 Mathlib 版本](lean_replay/lakefile.toml)。用[原题](benchmarks/diophantine.json)和[固定转写](benchmarks/diophantine_benchmark.py)，每次调用限时 90 秒，不启用预设表示法。默认模式完整通过 1/10，发现模式完整通过 2/10。第 5 题只测单步，不能计为全题通过。两个模式使用相同题面，不能相加。用时为单次实测，仅供复核。

| 题号 | 默认 | 发现 | 默认耗时（秒） | 发现耗时（秒） |
| --- | --- | --- | ---: | ---: |
| 1 | 通过 | 通过 | 13.4 + 4.261 | 10.381 + 4.273 |
| 2 | 未找到候选 | 未找到候选 | 6.759 | 5.732 |
| 3 | 未找到候选 | 通过 | 13.737 | 6.132 + 3.902 |
| 4 | 未支持 | 未支持 | 1.494 | 0.293 |
| 5 | 未找到候选 | 未找到候选 | 2.513 | 3.981 |
| 6 | 未找到候选 | 未找到候选 | 0.807 | 0.789 |
| 7 | 未支持 | 未支持 | 0.096 | 0.089 |
| 8 | 未找到候选 | 未找到候选 | 0.59 | 0.623 |
| 9 | 未找到候选 | 未找到候选 | 2.731 | 2.984 |
| 10 | 未找到候选 | 未找到候选 | 3.406 | 3.313 |

通过项的两段时间依次来自正式 `prove` 与独立进程 `verify`。未找到候选与未支持均为 `UNKNOWN`。第 4 题缺一般递降树重放，第 7 题需要偏移因式的素因子非剩余论证，只枚举原式模 4 不能证明。第 1 题合取消去已补上谓词参数的多项式规整。对通过项再次用 `verify --lean` 导出并独立执行 `lean`，公理均限于 `propext`、`Classical.choice`、`Quot.sound`。

| 模式与题号 | 导出 Lean 源码 SHA-256 |
| --- | --- |
| default #1 | `89c299ca1f52fb71544abd8ff9ac9931ce1bc0dde80bc28cc33b784496e4da51` |
| discover #1 | `89c299ca1f52fb71544abd8ff9ac9931ce1bc0dde80bc28cc33b784496e4da51` |
| discover #3 | `ac098fa7daab94d7fd1d46c6ad7deb07ff8c893831776f0a6a5c98791d65b577` |

在上述 Lean 和 Mathlib 环境中从根目录复测。修复前全仓 1,720 项通过，修复后重跑 Lean 重放套件 43 项和冻结、顺序分类、测量器 31 项，均通过且未跳过。

```sh
out="$(mktemp -d)"
python3 benchmarks/diophantine_benchmark.py --repo . --out "$out/default"
python3 benchmarks/diophantine_benchmark.py --repo . --out "$out/discover" --discover
python3 -m unittest discover -s lean_replay -t .
python3 -m unittest tests.test_frozen tests.test_order_cover tests.test_diophantine_benchmark
```

## 耦合检查与本次变更

基线为 `7ba4210`，行数按物理行统计。以下判断依据是职责、共享状态和调用关系。

| 位置 | 结论与影响 |
| --- | --- |
| [qsearch._Prover](descent/qsearch.py#L174) | 耦合最重。原有 54 个方法、43 个实例属性，时间预算、见证缓存、分类和发现统计共用状态。分类临时缩短截止时间时，见证枚举若保留旧值就可能超支。拆出 [见证池](descent/qwitnesses.py) 与 [反例搜索](descent/qrefute.py)，共用动态截止时间。文件从 3,625 行降到 2,745 行。主类仍有 46 个方法，调度与统计仍耦合 |
| [proofplan](descent/proofplan.py) | 原先只导入规划树核验函数也会加载前向搜索和证明引擎。已拆出 [plancheck](descent/plancheck.py) 和 [ntfacts](descent/ntfacts.py)，保留原调用入口。规划器从 1,470 行降到 788 行。核验器内部的 [_walk_inner](descent/plancheck.py#L246) 仍集中处理作用域、分支、最小解与复用 |
| [bidir._Solver](descent/bidir.py#L50) 与 [ntkernel](descent/ntkernel.py#L2319) | 双向搜索原来逐项导入并重新编排前向规则，新增规则时两套调度容易分歧。前向规则顺序已由数论模块提供。双向搜索仍直接使用内部状态和因式分解工具 |
| [ntcheck._derive](descent/ntcheck.py#L684) | 主要风险是数百行规则分派中的条件交叉。已拆出赋值与最小性、矛盾规则组。主分派仍约 460 行，后续改规则应按前提类型补反向测试 |

在原始与拆分后的工作树上，`6-L2-allocA9` 和 `6-L2-allocB3` 均曾达到 800 条事实后返回未决。跟踪显示第三轮开始时已有 784 条，欧几里得扩展先占满剩余配额。现仅在 C 模式的幂分配目标缺少因式对常数界时调度这组扩展。两题在原预算通过，保留了需要欧几里得界才能完成的迁移测试。没有新增可信数学规则。

[冻结清单](descent/frozen.py) 更新至 `nt-kernel/quantified-1.8.3`。删除退役适配函数、未调用的内部工具及旧同余转发函数。清单分开记录 Lean 重放、候选核验、规划器和搜索基线，文件列表由散列键生成。搜索器仍校验版本漂移，不参与最终数学裁决。原有 `qcheck` 与规则白名单未改。

## 上轮清理记录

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
