# 默认搜索与预设表示法实验

第 10 题原串在默认搜索下为 **UNKNOWN**。显式启用预设表示法实验可得到
**PROVED**，证书与[归档](../results/four/kernel-api.json)逐字节一致。
两份证书都通过独立进程核验。项目当前仍未自主找到这条证明路线。

## 为什么关掉这条默认路线

在开发第 10 题时，语言模型提出了先处理素数、构造素数的可表示倍数、
严格递降、再靠乘法闭合推广到自然数的方向。开发时已将这些中间目标
和依赖顺序写入 [`_candidates`](../descent/qrep_search.py#L379)。
程序在这个框架内搜索双线性恒等式、参数和嵌入。此前的
[规划报告](form-planning.md#自动搜索与人为预设边界)低估了预设的范围。

直接路线的适用范围可以从核验条件推出来。现有
[碰撞证书](../descent/qcollision_check.py#L125)需要两个变化坐标，
还需要至少一个固定坐标提供正的常数项。
[平衡界](../descent/qbalance_check.py#L316)要求正整数权重之和至多为 4。
忽略排列，满足这两项必要条件的权重仅有三组。

| 权重 | 能否表示所有自然数 |
|---|---|
| `(1,1,1)` | 不能。平方模 8 只能取 0、1、4，三项和取不到 7 |
| `(1,1,2)` | 不能。平方模 16 只能取 0、1、4、9，两平方加两倍平方取不到 14 |
| `(1,1,1,1)` | 能。归档的十二节点证书通过精确核验 |

前两条是覆盖全部剩余类的排除。其余形式若靠补零嵌入四平方，或把右端
换成一个非负多项式，仍复用了同一条基础证明。因此直接路线只留作实验。
这个判断限于当前模板、权重和核验条件。

## 保留的能力与核验边界

- `qsearch.prove` 默认 `qrep=False`，统一入口沿用此默认值。
  单独指定 `qrep_budget` 不开启实验。只有 `qrep=True` 或命令行
  `--experimental-qrep` 才会加载[实验入口](../descent/qrep_experiment.py)。
  两类实验成功时在 `stats.proof_source` 标记 `experimental_qrep`
  或 `experimental_qspec`。常规搜索先成功时不贴实验标签。
- 双线性恒等式搜索仍可单独调用。素数碰撞和平衡递降留在实验中。
  常规见证构造、递归、不变量、模穷尽与符号反证仍可独立工作。
- [`qsearch.instantiate`](../descent/qsearch.py#L2015) 接受调用方提供的
  无前提全称证明和一元整系数代入项。它重新核验引理，再用 `cut`、
  `forall_intro`、`forall_elim` 组装并核验目标，拒绝实验表示图。
  这项显式复用与自主寻找引理分开计数。[示例](../README.md#默认搜索与表示法实验)
  将 `t` 换成 `n²−n`。
- [`qspec_search.discover`](../descent/qspec_search.py) 仅组装历史格式的
  表示法代换。调用方提供 `base_cert`（完整的 `qrep_plan`）或指定
  `base_search`。缺少基引理会返回 `base_fact_missing`，损坏的图会被拒绝。
  需要重现实验的调用方改用 `qrep_experiment.discover_specialization`，
  该入口保留 `supplied` 和 `capabilities` 参数。
- `qcheck.verify` 默认仍能核验历史证明。指定 `qrep=False` 时拒绝
  `qrep_goal` 和 `qspec_goal`，普通一元非负证书仍能独立重放。

### 内核变更

从 [`qspec_check`](../descent/qspec_check.py) 抽出
[`qnonneg`](../descent/qnonneg.py)，让 [`qcheck`](../descent/qcheck.py#L246)
也能把已登记的 `poly_nonneg_nat` 和 `poly_nonneg_int` 用于独立目标。
这是本轮将内核更新为 `nt-kernel/quantified-1.7` 的原因。
[冻结记录](../descent/frozen.py)纳入新核验模块，并更新两个调用者与
[白名单](../descent/whitelist.py)的散列。搜索和实验代码均在可信闭包之外。

对作用域内的整系数一元多项式 `P`，核验端从目标 `P(x)≥0` 重新取系数，
逐一核对 `0≤x<S` 的函数值，再重算 `P(S+m)` 的所有系数。
前缀值和移位系数均非负便覆盖整条非负半轴。整数域还须对 `P(−m)`
做同样检查。次数至多 8，系数绝对值至多 10⁶，搜索默认移位上限 256，
核验上限 4096。范围外或搜索失败不能据此否定命题。

## 第 10 题复测

从 `benchmarks.witness_benchmark.MAIN_PROBLEMS` 取 `main-10` 的原串、
空前提和自然数域，保留隐含全称量词。未向求解器传入答案、证明或方向。
[逐次记录](../results/default-search/retry.json)保留参数、耗时与结果。

| 入口 | 见证候选数 | 结果 |
|---|---:|---|
| 默认 `qsearch.prove` | 96 | UNKNOWN，约 3.20 秒 |
| 默认 `prove_unified` | 96 | UNKNOWN，约 3.19 秒 |
| 提高预算的 `qsearch.prove` | 384 | UNKNOWN，约 3.19 秒 |
| `qsearch.prove(qrep=True)` | 96 | PROVED，约 2.72 秒，来源为 `experimental_qrep` |

前 3 次均用完见证候选额度，递归构造触及资源上限，不变量搜索未闭合，
反例搜索也未找到反例。提高总时限与候选预算没有解除各辅助路线的内部限制。
默认命令行同样返回 `UNKNOWN，witness_budget`，退出码 1，未写证明文件。

另在临时目录只复制 `descent/*.py`，排除 `qrep_experiment`、`qrep_search`、
`qspec_search`、`qcollision_search` 和 `qbalance_search`。确认五个模块
都无法导入，目录中没有题库或 `results`。默认 CLI 的第 10 题结果不变，
整数域 `n²−n≥0` 则成功证明并重放。最后单独向 `verify` 传入归档证明的
绝对路径，第 10 题旧证书仍通过。

```sh
goal='exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n'
tmp=$(mktemp -d)
python3 -B -m descent prove "$goal" --domain natural --proof "$tmp/default.json"
python3 -B -m descent prove "$goal" --domain natural --experimental-qrep --proof "$tmp/experimental.json"
python3 -B -m descent verify "$goal" "$tmp/experimental.json" --domain natural
python3 -B -m descent verify "$goal" results/four/kernel-api.json --domain natural
cmp "$tmp/experimental.json" results/four/kernel-api.json
```

```python
from benchmarks.witness_benchmark import MAIN_PROBLEMS
from descent import qsearch
from descent.unified import prove_unified

p = next(x for x in MAIN_PROBLEMS if x['id'] == 10)
args = (p['goal'], '\n'.join(p['given']), p['domain'])
for search, options in [
    (qsearch.prove, {}),
    (prove_unified, {}),
    (qsearch.prove, dict(time_budget=30, node_budget=8192, witness_budget=384,
                         exists_budget=192, quantifier_budget=1024)),
    (qsearch.prove, dict(qrep=True)),
]:
    r = search(*args, **options)
    print(r['status'], r['stats']['reason'], r['stats'].get('proof_source'))
```

## 已知题回归

[逐题对照](../results/default-search/regression.json)使用原有公开题面和默认预算。
三批均为已知题回测。每份新证明和反例均由独立 CLI 进程重放，
另以 `qrep=False` 复核。与第三轮归档比较，22 题状态相同。

| 题组 | 证明 | 反例 | 未决 | 从已证明变为未决 |
|---|---:|---:|---:|---|
| 第一批 8 题 | 2 | 2 | 4 | fh-05 |
| 第二批 9 题 | 3 | 2 | 4 | rep-02、rep-09 |
| 第三批 8 题 | 3 | 4 | 1 | 无 |

变化的 3 题此前都依赖 `qspec_goal`。单独开启实验后三题均重新证出，
新证书与归档证书分别通过核验。另跑[显式实验开发集](../results/default-search/experimental-specialize.json)
11 题，7 证、3 否、1 未决，其中 5 证使用了表示法代换。

```sh
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
tmp=$(mktemp -d)
for suite in four representation refutation; do
  python3 -B -m benchmarks.four_transfer --cases "benchmarks/${suite}_holdout.json" --worktree "$PWD" --no-local --out "$tmp/$suite"
done
python3 -B -m benchmarks.form_specialize --out "$tmp/experiment.json"
sha256sum -c results/default-search/descent_sha256.txt
python3 -B -m unittest tests.test_default_search tests.test_qrep tests.test_qrep_kernel tests.test_qspecialize tests.test_qspecialize_kernel tests.test_qbalance tests.test_qcollision tests.test_qcompose tests.test_qrefute tests.test_frozen tests.test_whitelist tests.test_quantified tests.test_kernel_guards tests.test_arithmetic_integration tests.test_qinvsearch tests.test_qrecsearch tests.test_four_transfer tests.test_guard_feedback
```

相关 351 项测试全部通过。[新增隔离测试](../tests/test_default_search.py)
检查全新进程的模块加载、历史证书独立重放、域和原式绑定、
半轴缺失、前缀及尾部截断、引理篡改与错误代换。
