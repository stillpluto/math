# 阶段 11.5：数学核验器健全性专项修复报告

外部独立代码审查复现多处错误接受。本阶段不新增数学求解能力，
只修复健全性并重跑历史基准。永久回归测试：
`tests/test_phase115_soundness.py`（32 项）。

## 1. 负数下界不得推断为非负域（最高优先级）

原 `_initial_domains`（proofengine 与 proofcheck 两份副本）对
单变量约束直接赋值：`x >= -5`（integer）推断为 `nnint`、
`x > -5` 推断为 `posint`、real 域同理误升 `nn/pos`，且多条
约束相互覆盖而非取交集。搜索器与核验器共用错误语义，可推出
`x >= -5 |- x >= 0` 一类假命题（伪造证书已被复现接受）。

修复：`proofcheck.domain_after_bound` 实现域交集语义
（域格 real/int/nn/nnint/pos/posint 以 (整数性, 下界层级) 交集；
整数性只来自问题域；分数阈值对整数按 ceil/floor）。两份副本
统一调用它逐条交集。`natural` 初始域对齐为 `nnint`。
整数分类拆分（sign_int/zero_int/mod_int）的核验与搜索两侧
同步收紧为真整数域（`int/nnint/posint`），order_cases 间隙
变量整数性同步修正。

## 2. verify_tree 重构：禁止仅凭 status 接受证明

原实现多处仅凭 `status == 'proved'` 返回闭合（如无证书的
goal/branch 节点、introduce_vars、symmetry_reuse 回退到父 ctx
等），伪造的"仅状态"树可被判 fully_proved（已复现）。

重构后 `verify_tree`（`descent/proofplan.py`）强制：根节点与
原始 givens/target/domains 逐字绑定；上下文必须是父上下文的
前缀扩展；分支假设与上下文新增事实一致；父子目标一致
（本原约化/derive/引入/递降内部各有专属绑定规则）；非递降
子树变量域与父一致；minimal discharge 须主子树全部闭合且
最小假设的 constraints 声明与主方程之外的全部父事实一致；
descent_close 须像变量域恰为父域加像变量 posint 且闭合规则
复核通过；split 覆盖集合复核保留；symmetry_reuse 须置换保持
父上下文与目标、映射分支假设且被复用子树闭合。任何节点
声称 proved 而依据（证书/子证明/构造）缺失即记结构错误。

## 3. descent 正整数域检查

最小解规则原接受 `pos`（正实数）域——正实数集无最小元，
良序论证失效（已复现 `coprime_of_minimal_solution` 在 pos 域
被接受）。修复：两条最小性规则严格要求 `posint`；规划器最小根
与递降子集、会话最小根同步收紧；模枚举整数域剔除 `pos`
（`ntcheck` 与 `ntkernel._INT_KINDS`）。

## 4. 反例核验的变量域与整数性

`proofcheck.verify` 的 counterexample 分支只查"满足已知条件、
不满足结论"，不查问题声明域：分数值可作 integer 域反例、
负值可作 positive 域反例（均已复现接受）。修复：integer 要求
分母为 1，positive 要求正整数，natural 要求非负整数。

## 5. NT 子证书前提与变量域合法来源

`ntcheck.verify` 原全信 `cert['domains']`：把 int 域篡改成
posint 可使最小性规则通过（已复现）。修复：`verify(cert,
expected_domains=None)` 增加绑定——与外部域共享变量须完全
一致；givens 中每个变量须有域声明；引入变量只能由引入规则
以 aux 域引入、不与预声明冲突；步骤结论变量只能来自
givens/引入步/外部域。`case_false` 分支递归传入当前域。
调用点全部更新：`prove_fact`/`prove_bidir` 内部核验传入其输入
域；规划器 `check_leaf` 与 `_leaf` 传入节点域；proofcheck 的
`nt_kernel`/`nt_kernel_ge` 分支传入 replay 当前域，并新增
前提合法性检查：NT 子证书的每个前提必须在"原题等式/下界语句
编码集合 ∪ {目标方程（仅 nt_kernel 分支）}"内，虚构前提
（如伪造的 valuation/congruent 事实作 given）被拒绝。
双向证书提取同时过滤未使用变量的域声明。

## 6. 白名单规则审计（131 条）

逐条核对 ntcheck/proofcheck/gdcheck 可执行规则的适用条件，
修复以下不健全接受（F1–F17，永久回归见测试文件）：

| 编号 | 规则 | 原缺陷 | 修复 |
|---|---|---|---|
| F1 | contradiction_coprime_dvd | 公共常数=1 也推出 false | 要求 \|const\|>=2 |
| F2 | contradiction_congruent | 残数未规范化（1 与 4 mod 3）误判矛盾 | 要求 0<=r<modulus |
| F3 | congruent_add/mul/sub | 模数 0/负未检 | 要求模数正 |
| F4 | congruent_reduce | 新模数可 ≤0 | 要求 >=1 |
| F5 | divides_of_congruent | 模数未检 | 要求正 |
| F6 | valuation_mod_of_eq | 模数/素数未检 | 要求正模数与素数 |
| F7 | valuation_ge_of_dvd | prime=1 时 `_vp_int` 死循环、合数冒充素数 | 要求素数；`_vp_int` 守卫 prime<2 |
| F8 | gcd_dvd_reduce_prime | prime 未检（=1 死循环） | 要求素数 |
| F9 | dvd_of_pow_dvd | k=0 时结论无据 | 要求 k>=1 |
| F10 | perfect_power_extract | 偶次幂对负因子不健全（int 域 x=-1 反例） | 偶次须因子非负前提；内核 applicator 同步补 `ge_of_domain` 前提 |
| F11 | gcd_eq_of_bound | 界只需被 g 整除、两式整除前提未核对表达式 | 要求界恰为 g 且 a、b 两式整除前提齐全 |
| F12 | mod_enum_* | enum_modulus 可为负（空元组→任意结论）、prime 可合数、not_congruent 残数未规范化 | enum>=2、prime 须素数、残数规范化 |
| F13 | valuation_eq_of_ge_not_dvd | 负界时 prime 的负幂混入 | 要求界>=0 |
| F14 | valuation_product/pow/ge_product/ge_pow/neg/eq_of_ge_and_eq_sum/mod_of_product | 前提素数未检 | 统一要求素数 |
| F16 | substitute_mod | 模数未检 | 要求正模数 |
| F17 | proofcheck scaling_descent | modulus=0 时枚举为空真接受、prime 未检 | modulus>=2 且 prime 为素数 |

其余规则经逐条核对条件充分（等式线性组合、因子恒等式、
Bezout 界、gcd 约化、赋值和/积/幂公式、分配律展开、mod 过滤
仅在模数可判定时使用等保持原样）。gdcheck 的递降规则依赖
代数层正整数变量约定与 unified 的 positive 域门禁
（`_try_descent` 严格要求 problem.domain == 'positive'），
`_check_minimum`/`_check_pythagorean` 构造性检查保持。白名单
中 E3 条目（几何 ALTITUDE/SIMILAR、旧 NORM 等）只属于独立的
几何/旧递降子系统，NT 形式化证书路径不可达；其结论不计入
初等 NT 证明等级，保留条目仅作登记。

## 7. Benchmark 禁止跨策略缓存污染

统一调度结果缓存键由 `(goal, given, domain)` 改为
`(goal, given, domain, level)`：A 模式不得命中 B/C 的结果
（复现：scaling_sqrt2 在 B 模式证出后，A 模式曾直接返回缓存
的 B 证书）。其余缓存（SOS 基底、纯函数 lru_cache、规划器
实例内叶子缓存）均为完整输入键的纯函数缓存。

## 8. 可回溯数学状态 vs 不可回退累计预算

会话快照/恢复/回溯原会同时回滚资源计数器与截止时间，
可被外部 Planner 用恢复操作重置预算。修复：累计计数器
（leaf_calls/超时/探测与正式花费/超支）与累计步数单调不回退；
截止时间不得晚于会话硬截止；只有数学状态（节点、帧、缓存、
路径步数）可回滚。`stats()` 新增 `cumulative_steps`。

## 9. 修复后失效的历史证书

- `perfect_power_extract_square`（ntdata）：int 域下结论不可证
  （x=y=-1, z=1 满足全部前提但 x=-1 不是平方），历史期望
  `proved` 基于 F10 不健全规则。已改期望为 `unknown` 并在
  数据文件中注明。修复后内核输出 unknown（两模式复测）。
- 第十一阶段费马树 `results/phase11-flt3-tree.json`：新
  verify_tree 复核仍为结构合法、fully_proved=False（本原约化
  证书在 posint 域下依然有效），无失效叶。
- 其余历史证书失效情况见 §10 基准对比（待填）。

## 10. 历史基准重跑与费马 n=4

重跑输出：`results/phase115-phase6.json`、
`results/phase115-phase10-mode{A,B,C,D}.json`（旧基线保留在
`phase6-final.json` / `phase10-final-mode*.json` 供逐例对比）。

- **phase6（62 题去重）**：三模式逐例状态与修复前完全一致
  （A 43 证+4 反例/15 未知，B 51+4/7，C 55+4/3）。缓存隔离
  （第 7 项）只改变耗时归因（A 56.2s、B 52.1s、C 53.8s，
  不再有跨模式缓存命中），不改变任何结论状态。
- **费马 n=4**：`descent_flt4` 与 `descent_flt4_square` 在 B、C
  模式仍由通用递降引擎证出（与修复前一致），递降证书经
  收紧后的 gdcheck/verify_tree-free 路径复核通过。
- **phase10（55 题）**：四模式唯一状态变化是
  `perfect_power_extract_square` 由 proved 变为 unknown
  （A/B 47→46 证，C/D 46→45 证；其余逐例一致，
  `valuation_weaken` 的 C/D 模板取舍缺口维持原状）。
  该题旧证书依赖 F10 不健全的偶次幂提取规则，属本次审计
  确认的失效历史证书（§9），不是求解能力退化。

## 11. 重新冻结

允许重新冻结（本节记录变更原因）：8 项修复改变了核验器、
域语义与接口预算语义。`descent/frozen.py` 已更新：

- 接口版本：`planner-session/1.0` → `1.1`（累计预算单调与
  硬截止语义）
- 内核版本：`nt-kernel/phase11.5-1.0`；
  规划器版本：`proofplan/phase11.5-1.0`
- 变更原因（写入 frozen.py 文档字符串保留）：域交集语义、
  反例域检查、NT 子证书绑定、verify_tree 重构、最小性规则
  正整数域、白名单 F1–F17 审计修复、跨策略缓存隔离、会话
  累计预算单调。

| 文件 | SHA-256（11.5 冻结） |
|---|---|
| descent/ntkernel.py | e91a46d2a77db583ff15fa68c172b16e34879f27967453057946276e2dc8b159 |
| descent/ntcheck.py | 88fcd1cbc6830bd6182d07fa900f30954bab6a3c13c386f0cc886ad1179456d5 |
| descent/bidir.py | 1a16a5d3d55d10529012f678834ce903c85de0008682c9030bbf6564e30b80f0 |
| descent/whitelist.py | f70e46f289b0613e934e015e3e2788d34fbd0744b126ce4258eaa56d34fbd6fa |
| descent/proofcheck.py | 831e958aa4ea4bbc1c7e1c41f4f09ae224a2f1bf377b488aae293ccfab5e8674 |
| descent/proofengine.py | 272180fc5161b60cae946f71cc4f13b0becc2ed22b47f4ddc8e5cc7117a81e99 |
| descent/statement.py | 445353230a4c6843c4a22a57cc60e470adc963409cf4eb7016bf1e863237b252 |
| descent/proofplan.py | 283ed77fa0f2b152f9cc97698d980fcf615b7f3d9156cf524dedcf6f0e0fa91d |
| descent/planner_interface.py | de1e0b7e659de8ef37fc358f2757ca2d8037a4c66290859a708d411cfb0026cc |

`tests/test_frozen.py` 通过（接口版本与实现常量一致、9 文件
哈希一致）。全套测试：phase5/6/7（12）、conjecture/discovery/
euclid/familycheck/invariant（34）、phase9/bidir/ntkernel/
ntcheck_soundness/phase115_soundness（50）、phase10diag/
whitelist/audit/proofplan/planner_interface（26）、frozen（2）
全部通过。
