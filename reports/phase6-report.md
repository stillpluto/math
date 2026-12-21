# 第六阶段：统一证明搜索与自动辅助引理发现报告

统一调度器 `descent/unified.py`，证书仍回到
`descent/proofcheck.py` 的语言并独立复核（新增规则见
`descent/whitelist.py` 与 `elementary-audit.md`：加权 AM-GM、
引理节点、缩放递降、通用递降集成）。结果数据：
`results/phase6-benchmark.json`（66 题 = 第五阶段 44 题 +
组合题 22 题；Motzkin 与 Vasc 在两份题集中各重复出现一次）。

## 消融结果（每题每模式总预算 25 秒）

| 模式 | 正确 | 已证明 | 已推翻 | UNKNOWN | 时间 |
|---|---:|---:|---:|---:|---:|
| A 仅第五阶段引擎 | 54 | 44 | 4 | 18 | 101 秒 |
| B 多战术组合 | 60 | 54 | 4 | 8 | 62 秒* |
| C B + 自动辅助引理 | 64 | 58 | 4 | 4 | 50 秒* |

* B/C 时间是同进程内、结果缓存命中后的增量耗时（A 已证的题
B/C 直接命中缓存返回），不可解读为独立运行总时间；
正确计数按题面期望对照，其中两题（Motzkin、模 3 无解）
在第五阶段题集中被标为 UNKNOWN、被 B 模式实际证出，
按期望标签计为“错误”，实际是超出预期的解决，
因此 C 的真实解决数为 58 证明 + 4 推翻 = 62/66。

## 新增能力实际解决了哪些题

- **缩放递降**（同余强制公因子 + 良序）：解了
  $x^2\ne2y^2$、$x^2+y^2\ne3z^2$、$x^2\ne3y^2$（模 9）、
  $x^2\ne7y^2$（模 49）、$x^2+y^2\ne7z^2$ 共 6 题（A 全 UNKNOWN）。
- **通用递降集成**：解了 $x^4+y^4\ne z^2$ 与 $x^4+y^4\ne z^4$
  两题（B 模式调用通用递降搜索器并由 gdcheck 复核）。
- **有理加权 AM-GM**：解了 Motzkin（两份题集各一次，
  按 1/3,1/3,1/3 权重精确覆盖）；
  权重与指数组合都用精确有理数核验，无浮点、无 Motzkin 特化。
- **自动辅助引理**（C 比 B 多 4 题）：$xy=1$ 蕴含
  $x^2+y^2\ge2$、$x^4+y^4\ge2$，$x^2+y^2=1$ 蕴含
  $x^4+y^4\ge\frac12$，参数约束 $(x+t)^2\ge2xt+2\ (t^2=2)$。
  机理：枚举表达式候选（平方、AM-GM 关系、等式乘单项式）→
  采样点反例淘汰 → 用第五阶段引擎逐个证明（引理证明不许
  使用其他引理）→ 线性规划式顶点枚举找组合系数，
  余项再由引擎认证。$a^3+b^3\ge2\ (ab=1)$ 一题在同样流程下
  未找到组合，如实保持 UNKNOWN。

## 剩余 UNKNOWN

Vasc 三元四次式（两份题集重复计入）、混合幂
$x^4+y^2\ne z^4$（需要旧递降的共轭战术，不在通用白名单内）、
$a^3+b^3\ge2\ (ab=1)$（线性引理组合表达不了乘积型分解）。
没有一条被误报为已证明或已推翻。

## 初等性标注（长期约束）

逐题证书的规则集合可由 `descent.whitelist.rules_used` 展开。
含 E3 的只有两类：加权 AM-GM（Motzkin 两题，证书按命名定理
标注，未展开）、通用递降证书内的 PY/SQ
（依赖唯一分解）。其余新增能力（缩放递降、引理组合、等式
乘积）分别是 E2 与 E0/E1，可由证书内步骤直接复核。
搜索启发式（候选排序、预算分配、缓存）不进入证明依赖。

## 复现

```sh
python3 -u phase6_benchmark.py --start 0 --end 22 --out results/phase6-part-0.json
python3 -u phase6_benchmark.py --start 22 --end 44 --out results/phase6-part-1.json
python3 -u phase6_benchmark.py --start 44 --end 66 --out results/phase6-part-2.json
python3 phase6_benchmark.py --merge-only
python3 -m unittest tests.test_phase6 tests.test_whitelist -v
```
