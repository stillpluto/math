# 多项式同余与欧几里得约化：Darmon–Merel 固定指数命题复测报告

> 历史实验记录。旧版把正实数域 pos 错列为整数域，部分规则未检查整系数。下文的规则等级、调度和实验数据仅描述当时的版本。当前实现及复测见[集成审查](poly-euclid.md)。

基线仓库：`da7e587`；本阶段增量见 §1。上一阶段报告见 `darmon-merel-challenge.md`。

约束遵守：未单纯提高已有枚举上限（新增能力是带余除法算法本身）；无奇次幂和 gcd 公式硬编码（下文的界全部由通用除法在运行时发现）；无 Darmon–Merel 专用引理；新规则只依赖多项式恒等式展开与整数互素整除引理，均在白名单登记（E0/E2）。

## 1. 新增通用初等能力

### 多项式层（`descent/statement.py`）

- `degree_in(p, var)`、`leading_coeff_in(p, var)`：按指定主元取次数与首项系数。
- `pseudo_divmod(dividend, divisor, var)`：以 `var` 为主元的伪带余除法，返回 `(scale, quotient, remainder, exponent)`，满足 `scale*dividend = quotient*divisor + remainder` 且 `scale = lc(divisor)^exponent`。不要求除式首一、不做任何求逆；除式为零多项式或在主元中次数为 0 时返回 `None`。

### 核验器规则（`descent/ntcheck.py`，全部经 `ntcheck.verify` 重放）

| 规则 | 结论 | 核验内容 |
|---|---|---|
| `poly_pseudo_divmod` | `cong_poly`（符号同余） | 展开恒等式、次数条件、`scale == lc^exponent` 重算；零除式拒绝 |
| `cong_poly_add/sub/mul/pow` | `cong_poly` | 同模前提形状 + 展开；零模数拒绝；模数须一致 |
| `cong_poly_of_divides` / `divides_of_cong_poly` | 事实互转 | 模数非零、表达式重合 |
| `gcd_dvd_elim_coprime_factor` | `gcd_dvd(a,b,rest)` | 界分解恒等式、被消因子须为互素基底的幂（`power(base,k)==factor`）、整数域检查 |
| `coprime_euclid` | `coprime` 变体 | 结论须为 \((P,Q+qP)\) 型欧几里得变体 |
| `gcd_eq_euclid` | `gcd_eq_pair`（符号 gcd 等式） | 无条件恒等变形，`sign∈{±1}` |
| `gcd_eq_pair_symm/trans` | `gcd_eq_pair` | 中间数对精确匹配 |
| `coprime_of_gcd_eq_pair` / `gcd_dvd_of_gcd_eq_pair` | 沿等式传播 | 右端数对须与前提精确匹配 |
| `gcd_eq_pair_elim_coprime` | `gcd_eq_pair(a,b,c,rest)` | 右端分解恒等式 + 基底幂条件 |
| `gcd_dvd_trans` | `gcd_dvd` 传递 | 中间表达式精确匹配 |

严格性处理：零多项式模数/因子/界一律拒绝；非首一除式走伪除法（只乘以首项系数的幂，绝不求逆）；不可逆系数情形下缩放因子是恒等式的一部分并被核验器重算；所有新规则要求整系数且变量在整数域（`int/nnint/pos/posint`）内。

### 搜索端 applicator（`descent/ntkernel.py`，接入模式 B/C/F 及 `descent/bidir.py` 前向列表）

- `_apply_poly_euclid`：对候选数对（优先 `eq_factored` 的因子对，其次 gcd 界中的表达式对）按各主元计算伪除法，一步生成三条已核验事实——`cong_poly`（符号同余）、`gcd_dvd`（Bezout 界，`u=-q, v=scale`）、`gcd_eq_pair`（`scale=±1` 时）。只接受有进展的余式（总次数下降或单项式余式）。
- `_apply_cong_poly`：`divides` 与符号同余互转，同模下加/减/乘/乘方传播（带次数护栏）。
- `_apply_coprime_euclid`：由 `coprime(a,b)` 生成 `coprime(a,b+qa)` 型变体（乘子取 ±1 与一次单项式）。
- `_apply_gcd_elim`：用互素性消去 gcd 界与 gcd 等式中的冗余因子（每条事实只取一次最大消除），并做界传递与沿等式传播。

## 2. 验收结果

### 2.1 此前 12 个命题复测（忠实编码：`eq + coprime(x,y) + nonzero(xyz-1)`，目标 `false`，模式 C，20 秒预算）

12 例在 NT 前向饱和下均为 `unknown`（仍在 800 条事实上限处停滞，未超时），这与上一阶段一致——NT 内核本身没有最小解递降闭环；旧递降引擎的两个已证案例（式 (2) \(n=4\)、式 (3) \(n=3\)）不受影响，命令行复核仍通过。但中间事实的质量显著提高：

| \(n\) | 式 (1) | 式 (2) | 式 (3) | 关键新事实 |
|---|---|---|---|---|
| 3 | \(\gcd(A,B)\mid3\) ✓ | \(\gcd(A,B)\mid3\) ✓ | \(\gcd(A,B)\mid3\) ✓ | \(A=x+y,\ B=x^2-xy+y^2\) |
| 4 | —（无有理分解） | — | — | \(x^4+y^4\) 不可约，欧几里得数对无从取 \(\gcd(A,B)\) |
| 5 | \(\gcd(A,B)\mid5\) ✓ | \(\gcd(A,B)\mid5\) ✓ | \(\gcd(A,B)\mid5\) ✓，且 \(\gcd(A,B)=\gcd(A,5)\) ✓ | 符号同余事实 61–85 条/例 |
| 7 | \(\gcd(A,B)\mid7\) ✓ | \(\gcd(A,B)\mid7\) ✓ | \(\gcd(A,B)\mid7\) ✓，且 \(\gcd(A,B)=\gcd(A,7)\) ✓ | 同上 |

即：**9/9 个奇 \(n\) 命题都自主发现了余因子的常数 gcd 界**（上阶段仅 \(n=3\) 靠旧启发式得到）。符号 gcd 等式 \(\gcd(A,B)=\gcd(A,n)\) 在全量运行中于式 (3) \(n=5,7\) 被发现；在定向管线（给定 `eq_factored` 事实、直接运行新 applicator）中式 (2) \(n=5,7\) 亦可发现。

完全幂分配（`alloc_power`）**未被触发**（12 例均无 \(A\) 或 \(B\) 的分配事实，只有平凡的 \(x^2,z^2\) 类完全幂事实）。定向调查（式 (2)(3) \(n=5\)，目标 `alloc_power`）：已拿到常数界 5（坏素数仅 5），但派生事实中**不存在** \(A\) 或 \(B\) 在素数 5 处的 `valuation_mod/eq/ge` 事实，也没有 `not_divides(5,A)` 或 `coprime(A,B)`；剩余类 \((v_5(A),v_5(B))\bmod k\) 在现有约束下不唯一（式 (2) \(k=2\)：\((0,0),(1,1)\) 均可；（式 (3) \(k=3\)：\((0,0),(1,2),(2,1)\) 均可），故分配 applicator 无法确定常数。开根（`extract_root`/`extract_alloc_root`）随之未触发。

### 2.2 迁移测试 \(n=11,13,17,19\)

- 欧几里得阶段定向管线（给定因式分解事实，直接运行 `_apply_poly_euclid → _apply_coprime_euclid → _apply_gcd_elim`）：\(n=11,13,17,19\) 全部在 **0.01 秒以内**发现常数界 \(\gcd(A,B)\mid n\) 与符号等式 \(\gcd(A,B)=\gcd(A,n)\)，事实数恒为 61（受 applicator 批次上限约束，与 \(n\) 无关）。
- 全量 `prove_fact`（目标 \(\gcd(A,B)\mid n\)，模式 C）：\(n=5\) 0.5 秒、\(n=7\) 1.9 秒、\(n=11\) 22 秒、\(n=13\) 59 秒（预算 60 秒内）。增长主要来自既有 `_apply_factorization` 对辅助表达式（如 \(x^n-z^2\)）的试除分解与模枚举饱和，不是新除法链。
- 单独计时的既有 `_factor_poly(x^n+y^n)`：\(n=5,7,11,13,17,19\) 分别为 0.01 / 0.04 / 0.30 / 0.63 / 2.13 / 3.60 秒（近似三次增长：每个线性试除因子做一次高斯消元）。
- `pseudo_divmod` 本身：\(n=3,5,7,11,13,17,19\) 为 0.1 / 0.1 / 0.1 / 0.2 / 0.2 / 0.3 / 0.4 毫秒（\(n-1\) 步、每步 \(O(n)\) 项运算，总 \(O(n^2)\)，在 \(n\le19\) 时可忽略）。

### 2.3 非幂和形式盲测（`tests/test_poly_euclid.py`）

- 一元非首一：除式 \(2u+1\)、被除式 \(u^2+u+3\)，伪除法得 \(4b=(2u+1)(2u+1)+11\)，自动发现并证书化 \(\gcd\mid11\)。
- 二元构造型：任取商 \(Q=s^2+3t^2+2st+5s-7t\)、除式 \(A=s+t\)、余式 \(6s^3\)，令被除式 \(=QA+6s^3\)；在互素 \((s,t)\) 前提下自动发现常数界 \(\gcd(A,B)\mid6\) **与**符号等式 \(\gcd(A,B)=\gcd(A,6)\)，证书经 `ntcheck.verify` 复核通过。
- 负控制：错误缩放、错误余式、零除式、缺互素前提、因子不是基底幂、零符号模数、模不匹配等伪造证书均被拒绝（`derive` 返回 `None`）。

### 2.4 回归

`tests/test_poly_euclid.py`（8 项）、`test_ntkernel`、`test_euclid`、`test_bidir`、`test_proofplan`、`test_planner_interface`、`test_whitelist`、`test_ntcheck_soundness` 全部通过。其中 `test_prove_fact_short_budget_honored` 的原断言（\(n=3\) 的 gcd 常数界用例在 0.5 秒预算内不可证）因欧几里得约化提速而失效，已改为“预算须被遵守；若已证则证书须可核验”（核验标准未放松）。

## 3. 重点报告

**1. 能否自主发现高次余因子的常数 gcd 界？** 能。机制是通用的：对因式分解的因子对做伪带余除法得非恒界 \(\gcd(A,B)\mid n y^{n-1}\)（或 \(n x^{n-1}\)），再由 `coprime_euclid` 得到 \(\gcd(A,y)=1\) 后用 `gcd_dvd_elim_coprime_factor` 消去 \(y^{n-1}\)。12 命题中 9/9 个奇 \(n\) 情形、迁移 \(n=11,13,17,19\) 均成功，全程无针对幂和的公式。

**2. 能否发现比整除界更强的 gcd 等式？** 能。`gcd_eq_euclid` 给出无条件的 \(\gcd(A,B)=\gcd(A,ny^{n-1})\)，再经 `gcd_eq_pair_elim_coprime` 消去冗余因子得到精确等式 \(\gcd(A,B)=\gcd(A,n)\)（全量运行于式 (3) \(n=5,7\) 发现，定向管线于式 (2)(3) \(n=5,7,11,13,17,19\) 均可发现）。这是比“\(\mid n\)”严格更强的符号结论。

**3. 能否继续触发完全幂分配和开根？** 否（本轮未触发）。常数界已满足分配的前提之一，但坏素数（\(n\) 的素因子）处 \(A,B\) 的赋值剩余类不唯一：派生事实中缺少 \(A,B\) 的 `valuation_mod` 与 `not_divides(p,A)`，分配的唯一性检查失败。开根依赖分配结论，故亦未触发。

**4. 指数增长时搜索复杂度如何变化？** 新除法链本身近似 \(O(n^2)\)（伪除法毫秒级，定向管线在 \(n=19\) 仍低于 0.01 秒、事实数恒定）。全量运行的wall-clock增长（\(n=5\) 0.5 秒 → \(n=13\) 59 秒）几乎全部来自既有阶段：`_apply_factorization` 对辅助表达式的试除分解（单项 \(x^n+y^n\) 本身 0.01→3.60 秒，全部表达式合计更甚）与模枚举/赋值事实的饱和填充（800 条上限）。换言之，瓶颈已从“gcd 界不可达”转移到“因式分解发现与事实枚举的规模”。

**5. 新的数学停滞位置在哪里？**

- 分配唯一性：需要坏素数 \(p\mid n\) 处 \(v_p(A),v_p(B)\bmod k\) 的信息（等价于 \(A,B\) 模 \(p^2\) 乃至更高次幂的剩余类在方程约束下的分布）。现有模枚举能给出变量层面的同余/不整除事实，但不会生成复合表达式 \(A,B\) 的 `valuation_mod` 事实；这是当前链条断裂的第一处。
- \(n=4\)（偶指数）：\(x^4+y^4\) 在有理数上不可分解，没有 \((x+y)B\) 数对，欧几里得约化无从着手（只能由其他收集到的多项式对给出弱界）；式 (3) \(n=4\) 的 \(z\equiv1\pmod{16}\) 等模约束仍停留在旧水平。
- 式 (1) 的分配结构不同：右端是 \(2z^n\) 而非完全幂，\(A\cdot B=2z^n\) 的分配需要同时处理因子 2 与 \(z^n\) 的幂分配（2-adic 赋值在 \(A,B\) 处的分布，\(A\) 为偶数时 \(v_2\) 至少为 1），现有 `perfect_power` 前提不满足。
- NT 前向饱和没有最小解递降闭环：即使将来分配与开根成功，仍需 Planner/旧递降的最小性框架把新方程接回“更小解”矛盾；本次 12 命题在 NT 内核中仍为 `unknown`，与此相关。

## 4. 复现

```sh
python3 -m unittest tests.test_poly_euclid tests.test_ntcheck_soundness tests.test_whitelist
python3 -m descent prove 'x^4+y^4!=z^2' --domain positive   # 旧递降仍可证（回归）
```

常数界发现的最小复现（模式 C，约 0.5 秒，\(n=5\) 式 (2)）：

```python
from descent.ntkernel import prove_fact
def P(d): return {k: str(v) for k, v in d.items()}
A = P({'x': 1, 'y': 1})
B = P({'xxxx': 1, 'xxxy': -1, 'xxyy': 1, 'xyyy': -1, 'yyyy': 1})
givens = [
    {'kind': 'eq', 'poly': P({'xxxxx': 1, 'yyyyy': 1, 'zz': -1})},
    {'kind': 'coprime', 'a': P({'x': 1}), 'b': P({'y': 1})},
    {'kind': 'nonzero', 'poly': P({'xyz': 1, '': -1})},
]
r = prove_fact({'kind': 'gcd_dvd', 'a': A, 'b': B, 'bound': P({'': 5})},
               givens, {'x': 'posint', 'y': 'posint', 'z': 'posint'},
               time_budget=30, mode='C')
# r['status'] == 'proved'
# 证书步骤: coprime_euclid, gcd_bound(伪带余除法恒等式), gcd_dvd_elim_coprime_factor
```
