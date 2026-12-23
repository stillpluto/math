# 整数见证的辅助不变量与分类条件

**第 9、10 题完整命题均为 UNKNOWN。** 第 9 题找到了三个可以逐族核验的无限参数族。第 10 题找到了能构造奇数表示的附加条件，但已有分支不能覆盖所有奇数。

本轮从 [递归构造基线](recursive-witnesses.md) `04332b8` 出发。人指定可搜索的关系类型、预算和初等核验规则。程序只读取目标、前提和域，自行选择差分系数、分类边界、见证和附加等式。题号、预期答案和人工解法不参与候选生成。只有完整证明进入通常的证明接口，局部结果分别保存。

## 第 9 题

原题要求对每个非平方正整数 $D$ 构造正整数 $x,y$ 满足 $x^2-Dy^2=1$。原前提含依赖 $D$ 的全称排除条件，主入口的两条新归纳规则不能直接使用。

[参数族搜索](../descent/qfamily_search.py) 按初差分系数的复杂度枚举严格递增的 $P(t)$，沿 $D=P(t)$ 搜索见证。对形如 $\forall z,\ P(t)\ne u(z)$ 的前提，程序尝试拟合整数分界 $B(t)$。[核验器](../descent/qfamily_check.py) 检查 $u$ 的单调性、两侧严格不等式、见证的域和原方程。这里三族都找到了 $B(t)=t+1$，满足 $B(t)^2<D<(B(t)+1)^2$。

令 $m=t+1\ge1$，从[证书](../results/invariants/invariant_families.json)解读出的公式如下。

| $D$ | $x$ | $y$ |
|---|---|---|
| $m^2+1$ | $2m^2+1$ | $2m$ |
| $m(m+1)$ | $2m+1$ | $2$ |
| $m^2+2$ | $m^2+1$ | $m$ |

三族可能重叠，也有遗漏。例如 $D=7$ 没有落入任何一族。每题最多保留三个通过核验的族，不能据此推断找不到其他族。相同搜索在第 10 题找到 $t^2,t^2+1,t^2+2$，其中 $t\ge0$。

## 第 10 题

上轮的无条件变换能从 $n$ 的表示构造 $2n,4n$ 的表示。若要偏移到 $Kn+r$，本轮从已经核验的变换出发，枚举分量在 $\{-1,0,1\}$ 内的平移。将变换代入原等式，减去原等式的已知倍式，尝试把所有剩余项写成同一个仿射式 $G$ 的常数倍。程序将 $G=0$ 提为应用条件。

例如 $n=a^2+b^2+c^2+d^2$，取 $(a+b,|a-b-1|,c+d,|c-d|)$。四项的平方和减去 $2n+1$ 恰为 $-2(a-b)$，由此得到条件 $a=b$。[核验器](../descent/qguard_check.py) 重算恒等式，检查变换后的域、取绝对值的合法性和满足条件的旧解实例。它没有证明每个参数都能选到满足条件的旧解，也没有证明下一步能保持条件。

### 有限覆盖诊断

从[分支表](../results/invariants/guarded_lifts.json)取出不同的 $(K,r,G)$。对每个待构造的奇数 $M$，穷举各个非负整数前驱 $(M-r)/K$ 的全部四平方表示，允许任意重排。只要有一个表示满足一个相应条件，就计为单步可达。这个口径允许每步重新选择任意旧表示，比从固定基例递归生成宽松。

| 平移范围 | 不同条件分支 | 1 至 100 的奇数 | 1 至 500 的奇数 |
|---|---:|---:|---:|
| 仅改一个分量 | 8 | 47/50 | 230/250 |
| 允许同时改多个分量 | 64 | 50/50 | 245/250 |

单分量遗漏的 29、61、93 在放开支撑大小后全部可达。扩展前另选了 500 作为第二个检查上界。[有限诊断](../results/invariants/coverage.json)仍漏掉 113、241、369、449、497。例如 113 的可用前驱只有 56 和 28，前者只有无序表示 $(0,2,4,6)$，后者有 $(1,1,1,5),(1,3,3,3),(2,2,2,4)$，均不能满足相应条件。113 本身有表示 $7^2+8^2+0^2+0^2$。

### 一个可以穷尽核验的无限缺口

**所有 $M=128j+113$（$j\ge0$）都无法用这 64 个分支完成最后一步。** 这解释了 113、241、369、497 四处缺口。449 的余数为 65，当前模障碍没有解释它。

[模障碍搜索](../benchmarks/guarded_obstructions.py)从实际分支的 $K$ 生成公共模数 $L$。对每条分支设 $m=L/K$。若存在整数旧解，旧方程和 $G=0$ 必须在模 $m$ 下同时成立。程序逐变量合并每个余数对等式和条件的贡献，穷尽模 $m$ 的所有可能组合。将可行的旧参数余数 $s$ 映到 $Ks+r\pmod L$，对全部分支取并集。忽略域限制和外部前提只会扩大集合。超限分支也按全可能处理。因此只有补集给出排除结论。

[重算记录](../results/invariants/obstructions.json)显示，在 $L=128$ 时，$K=2,4$ 分别使用旧模数 64、32，64 条分支均未触发资源截断。必要条件允许 93 个余数，其中奇数余数有 63 个，唯一缺少的奇数是 113。用独立的两两分组计算复核得到同一结果。这里不主张另外 63 类全部可达。此前的无偏移变换只生成偶数，也不能补上这一类。

因此增加同一张表的递归深度不能覆盖所有奇数。下一轮应改变可生成的变换，再用模障碍淘汰必然有缺口的候选表。即使没有发现模障碍，仍须另外证明旧解存在且条件可以沿递归保持。

## 完整证明需要什么

[搜索入口](../descent/qsearch.py) 在既有路线未解时尝试以下两类证明，两者合用原总预算内至多 2 秒。适用目标为自然数或正整数域中的单参数全称命题，后接存在变量和整系数等式、不等式的合取，无额外前提。令域下界为 $\ell$。

1. **按余数分类**。搜索 $1\le k\le12$，逐类尝试 $n=\ell+kt+r$。程序用小整数解插值，逐阶选择见证及其差分。核验时每个余数 $0\le r<k$ 必须恰有一个分支，带余除法保证覆盖。[额外示例](../results/invariants/certs/demo-coupled.proof.json)自动选出三类，同时构造 $n=3q+r$ 的商、余数和 $\binom q3$。此例不计入基准。
2. **按连续区间分类**。先找出固定见证可覆盖的整数区间，再从相邻区间的起点拟合 $P(t)$。要求 $P(0)=\ell$ 且 $\Delta P(t)\ge1$，故 $[P(t),P(t+1)-1]$ 连续无遗漏。仅当每个原子对 $n$ 至多一次时，才允许用同一组见证核验两个端点并推出整个区间。程序由此发现平方和立方的相邻幂边界。

两类证明都用整数列表 $c_0,\ldots,c_d$ 定义 $f(t)=\sum_j c_j\binom tj$。辅助状态是各阶差分，由

$$\Delta^j f(t+1)=\Delta^j f(t)+\Delta^{j+1}f(t)$$

逐步更新，最高阶差分恒定。初值和更新式由二项式恒等式保证，故所有 $t\ge0$ 的值都是整数。代回后等式要求有理多项式的全部系数为零。严格不等式用整值性化为下界 1。非负性由某个起点 $S$ 处各阶差分全非负推出，因为在 $S$ 展开时各个二项式基函数在非负整数上都非负。$0\le t<S$ 逐点穷尽。搜索拟合时的样本不参与证明。

上述证明只用整数运算、带余除法、归纳与多项式恒等变换。为此将 [difference_induction](../descent/qinvariant.py) 和 [interval_induction](../descent/qinterval_check.py) 登记为 E2，更新[冻结清单](../descent/frozen.py)。参数族、附条件变换和覆盖统计均无权签发完整证明。

## 对照与消融

[18 题基准](../benchmarks/invariant_benchmark.py)沿用第 1、9、10 题原式。第 9、10 题同时经 API 和 CLI 测试。每题默认总预算 10 秒。[逐题结果](../results/invariants/summary.json)包括耗时和核验状态。看过差分版结果后加入了区间搜索并调整了候选生成，最终成绩属于开发集结果。

| 组别 | 基线 | 差分初版 | 最终 | 关闭新搜索 |
|---|---:|---:|---:|---:|
| 完整原题 9、10 | 0/2 | 0/2 | 0/2 | 0/2 |
| 回归题 | 4/5 | 5/5 | 5/5 | 4/5 |
| 新增真命题 | 2/8 | 5/8 | 7/8 | 2/8 |
| 假命题被误证 | 0/3 | 0/3 | 0/3 | 0/3 |

差分新增 rec-g、inv-b、inv-c、inv-h，区间新增 inv-a、inv-g。rec-g 的题面允许零，所得见证为 $x=0,\ y=z$，不代表非退化勾股数构造。inv-d 仍未在预算内找到见证。三个假命题均返回 UNKNOWN。回归题中第 1 题保持 PROVED。

原题 API 本次分别用时 2.518 秒和 2.886 秒。第 10 题的区间搜索达到枚举上限，差分搜索用尽时间片。局部诊断独立计时，每题参数族搜索上限 20 秒。附条件变换在一次默认 10 秒实验中只评估了 244/320 个平移，保留 48 个分支并报告截断。为完整对照，两档归档都给了 30 秒，第 10 题多分量版实际用时 11.974 秒，评估完 320 个候选。相同程序对二平方和、乘积、平方加线性项、线性和依次找到 15、12、3、0 个分支。第 9 题未找到这种附条件变换。

## 复现

在仓库根目录运行。前两组命令分别重放存档和重做实验。临时目录用于存放新结果。搜索受机器负载和截止时间影响，核验已存证书不需要重新发现它们。

```sh
export PYTHONHASHSEED=0
data=results/invariants
python3 -B -m descent verify 'exists x: 6*x=2*n^3+3*n^2+n' "$data/certs/inv-c.proof.json" --domain natural
python3 -B -m benchmarks.invariant_families --verify "$data/invariant_families.json"
python3 -B -m benchmarks.guarded_lifts --verify "$data/guarded_lifts.json"
python3 -B -m benchmarks.guarded_obstructions --source "$data/guarded_lifts.json" --verify "$data/obstructions.json"
```

```sh
out=$(mktemp -d)
python3 -B -m benchmarks.invariant_benchmark --out "$out/main"
python3 -B -m benchmarks.invariant_families --out "$out/families"
python3 -B -m benchmarks.guarded_lifts --time-budget-s 30 --support-max 1 --out "$out/single.json"
python3 -B -m benchmarks.guarded_lifts --time-budget-s 30 --out "$out/multi.json"
python3 -B -m benchmarks.guarded_coverage --single "$out/single.json" --multi "$out/multi.json" --out "$out/coverage.json"
python3 -B -m benchmarks.guarded_obstructions --source "$out/multi.json" --out "$out/obstructions.json"
```

消融保留原递归搜索，只关闭本轮两条新路线。

```sh
python3 -B - <<'PY'
from benchmarks.invariant_benchmark import ALL_CASES
from descent import qcheck, qsearch
for case in ALL_CASES:
    goal, given, domain = case["goal"], "\n".join(case["given"]), case["domain"]
    result = qsearch.prove(goal, given, domain, invariants=False)
    if result["status"] == "proved":
        assert qcheck.verify(goal, result["certificate"], given=given, domain=domain)
    print(case["case_id"], result["status"])
PY
```

定向检查分三组运行。

```sh
python3 -B -m unittest tests.test_qinvariant tests.test_qinvsearch tests.test_qinterval tests.test_invariant_families tests.test_qrecsearch tests.test_quantified tests.test_frozen tests.test_whitelist tests.test_kernel_logicbound
python3 -B -m unittest tests.test_guarded_lifts
python3 -B -m unittest tests.test_guarded_obstructions
```
