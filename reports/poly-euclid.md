# 多项式欧几里得约化集成审查

本地基线为 `8f05014`。从以 `da7e587` 为起点的 OpenCode 工作树移植通用伪除法、符号同余、互素变换、gcd 界和数对等式。原始实现由 Muse Ember 1.1 Max 生成，集成时由 Codex 修订并审查。样例及策略由开发者预设，证明由程序搜索，证书由独立核验器精确重放。旧版的[挑战记录](darmon-merel-challenge.md)和[复测记录](darmon-merel-poly-euclid.md)仅作历史对照。

## 数学依据与修复

- 伪除法逐项验证 `lc(B)^s A = QB + R` 和余式次数。结论只断言 B 整除左边与 R 的差，不能约掉缩放因子。符号同余按差的整除解释，不对模数取逆。即使非零多项式在某个赋值下为零，展开恒等式仍给出整数倍关系。
- 同模的加、减、乘和非负整数幂保持同余。核验器对新规则的前提和辅助多项式逐一检查整系数和整数域。拒绝正实数乘子，例如 x=1/2 时 gcd(2,2x)=1 不能推出 gcd(2,4x)=1。拒绝对 1/3、7/3 这类分数使用整数同余的乘方规则。
- gcd(a,b)=gcd(a,±b+qa) 来自双向整数线性组合。互素因子的幂可以从整除界中消去。数对等式传递、界传递和互素桥接要求中间对象匹配。原有 Bézout 规则也改为检查整数系数，约化前核对原数对，防止由 2×(1/2)=1 错推 gcd(2,4) 整除 1。
- 完全幂分配只在赋值剩余类唯一时成立。由模 m 的赋值直接确定模 k 的剩余类须满足 k 整除 m。例如 2×4=2³，第二因子的 2 进赋值为偶数，仍不能推出 4 为立方。核验器拒绝不足的模数，搜索器过滤此类证据。
- 共新增 16 条 E2 规则。核验器、规划器的变量收集与替换覆盖 c、d、modpoly。保留主线的外部域绑定、见证作用域和分类覆盖检查。核验器不调用伪除法搜索过程。
- 版本更新为 `nt-kernel/poly-euclid-1.0` 和 `proofplan/poly-euclid-1.0`。更新 ntkernel、ntcheck、bidir、statement、whitelist 和 proofplan 的冻结哈希。会话接口不变。

## 消融实验

[脚本](../benchmarks/poly_euclid_ablation.py)在同一集成版本内切换候选生成器。四组均使用 C 模式、每题 1 秒和 800 条事实，核验逻辑完全相同。每格独立运行一次。[原始记录与证书](../results/poly-euclid-ablation.json)包含输入、实际耗时、超时、事实数和证书核对结果。禁用组仅关闭四个新增候选生成器，仍保留核验修复。

| 目标 | 全关 | 关闭同余传播 | 默认 | 强制全开 |
|---|---|---|---|---|
| 五次幂和的 gcd 常数界 | UNKNOWN | PROVED | PROVED | PROVED |
| 五次幂和的 gcd 数对等式 | UNKNOWN | PROVED | PROVED | PROVED |
| 非幂和构造的 gcd 等式 | UNKNOWN | PROVED | PROVED | PROVED |
| 由互素与乘积立方推出因子立方 | UNKNOWN | PROVED | PROVED | PROVED |
| 符号同余加法 | UNKNOWN | UNKNOWN | PROVED | PROVED |
| 普通同余 | PROVED | PROVED | PROVED | PROVED |
| 无关目标 | UNKNOWN | UNKNOWN | UNKNOWN | UNKNOWN |
| 五次幂和等于立方的完整反证 | UNKNOWN | UNKNOWN | UNKNOWN | UNKNOWN |
| 证出数 | 1 | 5 | 6 | 6 |

32 次运行中 18 张成功证书均通过重放与原题、前提、变量域核对。搜索异常数为零。单次最大发生约 58 毫秒预算超限，预算检查发生在候选之间，不能打断正在执行的单次算术运算。

默认只对 gcd、互素、符号同余和完全幂分配目标启用欧几里得候选，只对符号同余与整除目标展开同余传播。直接优先处理目标给出的多项式数对。纯历史模式 A 保持关闭。完整反证中默认产生 46 条事实，全开产生 127 条。无关目标分别为 361 和 670 条。两种策略均未证明这两题。事实数受时间预算影响，样本只用于判断调度取舍。

从已给数对求界和从原方程发现分解是不同任务。对 n=3、5、7、11、13、17、19，前向与双向入口仅给互素前提及目标数对，都能证出整除界。另一个构造样例中，程序从已给乘积分解发现 gcd 界 1，接续完全幂分配。完整反证仍缺足够的赋值和递降证据，未将中间界当作原命题的证明。

## 复现

在仓库根目录运行。下列定向测试涵盖证书篡改、域边界、预算、分类、旧内核和规划器。

```sh
PYTHONHASHSEED=0 python3 -B -m benchmarks.poly_euclid_ablation > /tmp/poly-euclid.json
python3 -B -m unittest tests.test_poly_euclid tests.test_poly_euclid_soundness \
  tests.test_ntcheck_soundness tests.test_whitelist tests.test_frozen \
  tests.test_ntkernel tests.test_phase9 tests.test_bidir tests.test_euclid \
  tests.test_planner_interface tests.test_kernel_planproof tests.test_proofplan
```
