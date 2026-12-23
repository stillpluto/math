# 递归构造整数解

**第 9、10 题仍为 UNKNOWN。** 搜索器在两题都找到了从已有解出发的条件递推。完整归纳证明的进展来自另外三道迁移题。原题和迁移题使用同一个证明入口，条件递推单独运行、单独核验，不计入原题成绩。

## 哪些结论已经得到核验

| 验证项 | 基线 | 本轮 | 构造 |
|---|---|---|---|
| 第 9 题，任意非完全平方的正整数 D 的佩尔方程 | UNKNOWN | UNKNOWN | 已知 D 的解可以构造 4D 的解 |
| 第 10 题，任意非负整数的四平方和表示 | UNKNOWN | UNKNOWN | 已知 n 的表示可以构造 2n 和 4n 的表示 |
| rec-c，非负整数除以 5 的商和余数 | UNKNOWN | PROVED | 先处理 0 到 4，再将被除数和商分别增加 5 和 1 |
| rec-f，非负整数 n 存在 x 使 2x=n²+n | UNKNOWN | PROVED | 从 (0,0) 开始，(n,x) 变为 (n+1,x+n+1) |
| rec-h，正整数 n 存在正整数 x,y 使 x²−2y²=1 且 y>n | UNKNOWN | PROVED | 起点 n=1 时取 (3,2)，每次 n 增加 1，解变为 (3x+4y,2x+3y) |

以 rec-h 为例，前几对解是 (3,2)、(17,12)、(99,70)。证书需要对**任意**满足旧条件的解证明新等式和新下界。固定 D=2 时能生成任意大的解，仍没有解决如何为每个 D 构造第一个正整数解。

## 两道原题卡在哪里

### 第 9 题

主入口保留条件“对任意正整数 t，D≠t²”。新增的归纳规则要求起点和递推步覆盖整个正整数域，目前不能在依赖输入的前提下启用。原搜索尝试了 96 个候选后返回 UNKNOWN。API 记录为 `inapplicable:params_present`，本题没有进入完整归纳搜索。

独立的分支搜索找到了 $(D,x,y)\mapsto(4D,2x^2-1,xy)$。检查器重算

$$
(2x^2-1)^2-4D(xy)^2-1=4x^2(x^2-Dy^2-1).
$$

式子和正性都得到核验。证书只约束方程和见证的取值范围，不自动传播额外前提。这条变换只到达 4 的倍数，且需要已有解。

### 第 10 题

主入口在原搜索之后启用了递归搜索。逐点构造尝试达到 80,000 次上限，程序返回 UNKNOWN。

对一个已有表示 $(a,b,c,d)$，分支搜索给出 $2n$ 的表示 $(a+b,|a-b|,c+d,|c-d|)$，还找到将四个分量都乘 2 得到 $4n$ 的办法。绝对值只允许用于非负整数域中在所有等式里都只以偶次出现的分量。还缺奇数分支。

下面的限制来自独立数学分析，不计入搜索器的证明。设一个分支对任意旧表示都成立，输出四个固定多项式或其绝对值，目标为 $Kn+r$，其中 $K>0$。在这个范围内，**偏移 r 必须为零**。

1. 写 $u=(a,b,c,d)$，用 $\sum u_i^2$ 替换 n。输出平方和与 $K\sum u_i^2+r$ 在所有非负整数四元组上相同，因此是多项式恒等式。依次固定其余变量，利用一元非零多项式只有有限个根即可得到这个结论。
2. 若代入后输出多项式的最高次数为 $d>1$，左侧的 $2d$ 次齐次部分是各最高次部分的平方和，不可能恒为零。故去掉绝对值后，输出只能写成 $Au+b$。
3. 比较二次项和一次项，得 $A^{\mathsf{T}}A=KI$ 和 $A^{\mathsf{T}}b=0$。四列两两正交且均非零，张成四维空间，所以 $b=0$，常数项 $r=0$。

这排除了用同一组无附加条件的多项式把任意旧表示变成 $2n+1$ 的表示。若只要求对满足某个额外性质的旧解成立，或允许引入辅助整数、分类和整除商，上述论证就不能直接套用。

## 搜索与信任边界

- 开发时由 LLM 实现两种归纳方式、候选搜索和核验规则。运行时由程序选择初值、步长或进位基数、矩阵及分支。样本只参与提议和淘汰候选。
- [搜索器](../descent/qrecsearch.py)从小整数解拟合变换，也枚举保持见证间关系的整数矩阵。普通搜索先运行，递归搜索受剩余总时间和默认 3 秒子限额约束。递归候选单独计数，不能与旧入口的 96 个单变量候选直接相加比较。若显式降低节点或候选预算，会跳过额外的递归搜索。
- [核验器](../descent/qrecurrence.py)只接受单一全称参数、随后连续存在量词、整系数等式或序关系的合取。自然数域下界为 0，正数域为 1。若步长为 k，必须有连续 k 个基例和覆盖后继的递推。按基数 k 递归时，必须有最小值的基例和所有余数的步骤。除基例外，减去域下界后取整数商得到严格更小的前驱。
- 新等式必须是旧等式的常数线性组合。新见证的下界及新不等式需由旧等式、旧不等式的非负组合和移位后非负系数余项推出。线性求解只提供候选，检查器再以精确算术重算。新增 E2 规则 `recursive_witness`，因此更新[白名单](../descent/whitelist.py)和[冻结清单](../descent/frozen.py)，纳入核验模块及其线性求解依赖。
- [条件分支检查器](../descent/qlift_check.py)独立于[分支搜索器](../descent/qlift_search.py)，只检查变换后方程能否写成旧方程的多项式倍式之和，以及新分量是否满足域要求。它没有给整题判定 PROVED 的权限。

## 对照设计与复现

[验证集](../benchmarks/recursive_witness_benchmark.py)在测量前固定了 16 个输入。第 9、10 题保留[原始题集](../benchmarks/diophantine.json)的定义域和前提。基线取 `a4f6d50`。下表只统计经独立重放通过的完整证明。

| 组别 | 基线 | 首轮 | 加入保持关系的矩阵搜索 | 关闭递归 |
|---|---:|---:|---:|---:|
| 第 9、10 题 | 0/2 | 0/2 | 0/2 | 0/2 |
| 旧回归题，含第 1 题 | 3/3 | 3/3 | 3/3 | 3/3 |
| 新增迁移真题 | 4/8 | 6/8 | 7/8 | 4/8 |
| 假命题误证数 | 0/3 | 0/3 | 0/3 | 0/3 |

首轮新增 rec-c 和 rec-f。查看首轮结果后改进了矩阵候选生成，随后又证出 rec-h。后一次对比不能作为独立盲测。rec-g 仍未解决。关闭递归时调用 `qsearch.prove(..., recurrence=False)`，用同一输入检查增益来源。见[逐题结果](../results/recursive-witnesses/summary.json)。

主工作树复验了第 1、9、10 题的 API 和命令行入口，结论一致。[商余证书](../results/recursive-witnesses/certs/rec-c-api.proof.json)、[三角数证书](../results/recursive-witnesses/certs/rec-f-api.proof.json)和[固定系数佩尔方程证书](../results/recursive-witnesses/certs/rec-h-api.proof.json)均通过独立重放。递归核验、搜索、条件分支、冻结清单和白名单共 110 项定向测试通过，未跑全量测试。

分支实验枚举 $2\le K\le 6$、$0\le r<K$。每个分量最多两项，先搜索一次且系数绝对值至多 1 的小变换，再搜索二次以内、系数绝对值至多 2 的变换。每题最多 10 秒，每个搜索层的枚举上限为 25,000。第 10 题有 80 个分层子任务因超过枚举预算而跳过。证书不保证枚举完备。见[分支与乘子证书](../results/recursive-witnesses/recursive_lifts.json)。

从仓库根目录运行以下命令，两个基准分别写入临时目录，两个核验命令读取仓库内已有证书。

```sh
out=$(mktemp -d)
PYTHONHASHSEED=0 python3 -B -m benchmarks.recursive_witness_benchmark --out "$out/full"
PYTHONHASHSEED=0 python3 -B -m benchmarks.recursive_lifts --out "$out/lifts"
python3 -B -m benchmarks.recursive_lifts --verify results/recursive-witnesses/recursive_lifts.json
python3 -B -m descent verify 'exists x: exists y: x^2-2*y^2=1 ∧ y>n' results/recursive-witnesses/certs/rec-h-api.proof.json --domain positive
```

也可直接用递推证书构造解。下面的调用先核验证书，再生成 $n=5$ 的见证 $(3363,2378)$。

```python
from descent.qrecsearch import evaluate_certificate

print(evaluate_certificate("results/recursive-witnesses/certs/rec-h-api.proof.json", 5))
```
