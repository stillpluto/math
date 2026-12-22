# 阶段 11.6：独立审查测试修复报告

独立测试文件 `test_phase115_independent.py` 已原样置于仓库根目录
（SHA-256 与交付件一致，全程未修改）。8 项测试中 1 项控制用例
通过、7 项复现错误接受。全部修复后 8/8 通过；自有永久回归见
`tests/test_phase116_soundness.py`（8 项，同类变体构造）。
禁止改动独立测试、禁止针对测试命题特化：所有修复均为通用规则
层面的前提补强，并对同类规则做了横向审计（§9）。

## 1. 负分母：通分符号不变性（statement 解析器）

`1/x>=0`（给定 x=-1）被证明成立。根源在
`statement._denominator_nonnegative`：单变量仿射事实
`v + c >= 0` 被无条件登记为 "v 非负"，但 c>0（如 x>=-2）时
只能推出 v>=-c，分母 x 的符号不可判，通分却按非负处理。
修复：仅当 c<=0 时登记非负（此时 v>=-c>=0），否则分母
非负性不可证、解析拒绝、证明搜索返回 UNKNOWN。

## 2. descent 证书在整数域被接受（零解）

FLT4 递降证书只改 `domain='integer'` 即被接受：proofcheck 的
`descent` 分支从不核查变量域，而递降最小解语义以正整数解为
前提（整数域有零解 (0,0,0)）。修复：该分支要求目标多项式全部
变量域为 `posint`（与 `scaling_descent` 分支既有门禁对齐；
搜索侧 unified 本已门禁 positive）。

## 3. 零整体因子（descent 分支）

递降证书 `goal='0!=0', factor='0'` 被接受：方程乘以 0 与零
多项式恒等，gdcheck 仍在验证原方程的证书。修复：要求整体
因子非零且方程非空。

## 4. 叶子不得自设目标为前提（verify_tree 循环）

伪造树把目标事实本身放入叶子上下文、空证书自证，被判
fully_proved。根源：verify_tree 只查上下文前缀扩展，任意
父子边都可凭空新增事实。修复：引入 `allowed_extra_keys`
机制——上下文新增事实只能由对应机制引入：split→branch/
symmetry 仅分支假设、minimal→primitive 仅最小解假设、
minimal→主干仅最小解假设与本原派生目标、descent 内部仅
同级派生链接目标，其余父子边新增必须为空。

## 5. 空赋值划分（case_false modulus=0）

`case_false` 在 modulus=0、branches={} 时真空通过
（range(0) 为空），任意目标可由此推出 false。修复：
要求 modulus>=1 且 prime 为素数。横向同步：规划器
`_expected_branches` 对 valuation_mod/residue 分类增加
模数>=1 守卫。

## 6. 分类不得收紧无关变量域（proofcheck case_split）

分支 `domains` 字段可任意改写其他变量域（如把整数域的 y
声明为 nnint），再用 coeff 证明原命题。修复：分支 domains
只许声明新鲜 `new_var`（且不得与已有域变量重名），零分支
不得声明域；域种类须合法。residue_divide 分支的域由核验器
自身置 int，不受证书影响，无此问题。

## 7. 和度量须检查全部分量链（gdcheck）

`_check_minimum` 的 sum 分支用 `any(_check_chain(...) ...)`
短路求值：第一条链严格即不再检查其余链，伪造的第二条链
（`[['bad','<','wrong']]`）被放行。修复：逐条求值全部链，
再要求至少一条严格。

## 8. 对照组

真实 FLT4 证书在修复前后均通过核验（修复未误伤合法递降
证书）。

## 9. 同类规则横向审计

- **分母/符号类**：statement 通分是唯一以"条件推出符号"方式
  放行分式的点，已修；factorproof 的非负项判据
  （正系数 + 自然/正域或偶指数）、cases/library 的精确事实
  查表（f.p 全等匹配）均无阈值误判。
- **零因子/退化类**：proofcheck `product` 的零因子只对应
  零目标（0>=0 真命题），`eq_multiply` 零因子只对应零等式目标，
  均无独立漏洞；§3 的整体因子是唯一"以退化乘积冒充原方程"
  的点，已修。
- **空划分/真空通过类**：proofcheck residue_divide 要求
  modulus>0 且剩余类完整；order_cases 要求全排列分支齐全；
  ntcheck mod_enum 已要求 enum>=2（11.5 F12）；exists 类在
  exprs 为空时因 any() 为假而拒绝。
- **域改写类**：除 case_split 外，shift 要求新变量不重名、
  eliminate 只删变量、order_cases 间隙域由核验器自算
  （11.5 已修正整数性归属），NT 侧引入变量域一律 int
  （内核与双向模板均然）且 11.5 起受 verify 绑定检查。
- **短路未检类**：除 gdcheck 和度量外，lemma_combo/wamgm/
  eq_linear_combination/power_allocate 均为全量求和后等式
  核对，无短路跳过。
- **仅凭状态类**：proofcheck 每条规则分支均以具体等式/
  系数/覆盖检查收尾，gdcheck 的 mirror 分支以 apply()
  确定性重算的标签为准，均非状态信任。

## 10. 历史基准重跑

重跑输出：`results/phase116-phase6.json`、
`results/phase116-phase10-mode{A,B,C,D}.json`，与 11.5 结果
逐例对比：

- **phase6（62 题）**：三模式逐例状态零变化
  （A 43 证+4 反例/15 未知，B 51+4/7，C 55+4/3）。
- **phase10（55 题四模式）**：逐例状态零变化
  （A/B 46 证，C/D 45 证；唯一缺口仍为 11.5 已记录的
  `perfect_power_extract_square` 失效例与 `valuation_weaken`
  的 C/D 模板取舍）。
- **费马 n=4**：`descent_flt4`、`descent_flt4_square` 在 B/C
  模式仍由通用递降引擎证出；独立测试的对照组在修复后直接
  调用 `prove_unified(FLT)` 生成证书并核验通过。
- 结论：本阶段 7 类修复未改变任何历史基准题目的结论状态，
  仅拒绝此前被错误接受的构造。

## 11. 重新冻结

允许重新冻结（变更原因写入 `descent/frozen.py` 文档字符串）：

- 内核版本：`nt-kernel/phase11.6-1.0`；规划器版本：
  `proofplan/phase11.6-1.0`；接口版本保持 `planner-session/1.1`
  （本阶段未改变会话接口语义）。
- `descent/gdcheck.py` 自本次起纳入冻结范围（其和度量核查
  逻辑发生变更）。
- 冻结文件由 9 增至 10 个，哈希由 `tests/test_frozen.py`
  核对一致；独立测试文件哈希保持
  `397f5efb...c7199c3` 不变（未修改）。

测试汇总：独立测试 8/8、自有 11.6 回归 8/8、phase5/6/7 与
conjecture/discovery/euclid/familycheck/invariant 46 项、
phase9/bidir/ntkernel/ntcheck_soundness/11.5 回归/11.6 回归/
独立测试 66 项、phase10diag/whitelist/audit/proofplan/
planner_interface 26 项、frozen 2 项，全部通过。
