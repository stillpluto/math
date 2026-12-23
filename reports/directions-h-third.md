# 方向 H 第三次独立实验验收（证明方向与消融）

结论先行：固定池在量化入口新增 12 例已证（全部可由基线核验器重放），
但失败反馈独有增解为 0、量化 wamgm 独有增解为 0；反馈在已解题上只改变
阶段（basic 早退），在未解/已否题上只增加未被任何证书使用的组合次数。
未发现核验矛盾或错误证明。入口仅为 `qsearch`，未与主干普通多项式入口
`prove_unified` 比较，不得宣称整个系统同等新增。

## 冻结核对（先于加载键）

- 六组 `summary.json` 散列与冻结值逐一相等：default `894c5c31…`、
  off `5de6fe4e…`、purefixed `df9b2c3e…`、local `54a0feeb…`、
  ablation `c480d7d3…`、on `786e799f…`；与 `manifest.json` 内记录一致。
- 题单散列 `d16425bb…cef231`、键散列 `aee71a8a…fb4`（先核对后加载键）、
  测量器散列 `9e45387c…0f1` 均相符；六组题面逐题一致，共 32 题；
  全部非 UNKNOWN 证书散列与清单记录一致（0 不符）。
- 当前源快照重算与清单一致：基线树（`/Users/pluto/math` @ `bb901e245…`）
  合并散列 `7b24aac7…`（111 文件），候选树（`/Users/pluto/math-diragenda`，
  同一 HEAD 工作树改动）合并散列 `7373dc92…`（112 文件）。候选差异：
  新增搜索模块 `descent/qagenda.py`，`descent/qsearch.py` 增加默认关的
  agenda 钩子，`descent/qcheck.py` 新增量化 `wamgm` 叶子（`frozen.py`/
  `whitelist.py` 登记），`lemma_cone.py` 仅增加诊断残余单项式记录。
- 匿名审计报告可用（散列 `0d8c0191…`）：32 题分层各 8、真 24 假 8；
  解析/AST/域/见证可行性 32/32、真题恒等式 24/24、假题有理反例 8/8，
  数学阻断项 0。据此确认真实题意结构后才加载键（仅用真值与分层计分，
  未用键内论证路线）。
- 判重：候选树自拟开发题 12 题与密封 H 精确重叠 0；密封题内部互异 32。

## 协议与开关

每题 5 s、单次运行不取最好值、整数预算不传（旧默认计数）、
`qrep=False`、无答案元数据传入；核验入口为产生树与基线树独立子进程
`qcheck.verify(..., qrep=False)` 原题重放。六组无超时（退出码全 0，
逐题最长 0.56 s，预算未成为约束）。

| 组 | 树 | 开关 |
|---|---|---|
| default | 基线 | 不传参数（基线默认） |
| off | 候选 | `agenda=False` |
| purefixed | 候选 | `agenda=True, feedback=False, wamgm=False`（仅旧原语固定池） |
| local | 候选 | `agenda=True, feedback=True, wamgm=False`（无新权叶反馈组） |
| ablation | 候选 | `agenda=True, feedback=False, wamgm=True`（可复用 wamgm、关反馈） |
| on | 候选 | `agenda=True, feedback=True, wamgm=True`（完全开启） |

## 逐题结果与分层（与键对照）

方向错误 0 例（192 个组×题结果中无一例已证/已否与真值相反）。

| 组 | 已证 | 已否 | 未知 | 已定且正确 | S1 | S2 | S3 | S4 |
|---|---|---|---|---|---|---|---|---|
| default | 2 | 8 | 22 | 10 | 1/8 | 0/8 | 1/8 | 8/8 |
| off | 2 | 8 | 22 | 10 | 1/8 | 0/8 | 1/8 | 8/8 |
| purefixed | 14 | 8 | 10 | 22 | 8/8 | 0/8 | 6/8 | 8/8 |
| local | 14 | 8 | 10 | 22 | 8/8 | 0/8 | 6/8 | 8/8 |
| ablation | 14 | 8 | 10 | 22 | 8/8 | 0/8 | 6/8 | 8/8 |
| on | 14 | 8 | 10 | 22 | 8/8 | 0/8 | 6/8 | 8/8 |

S4 为 8 例假题（全部组 DISPROVED）；S1 新增 7 例、S3 新增 5 例已证；
S2 八例真题全部组仍 UNKNOWN。default 与 off 逐题状态与证书字节全同；
purefixed/local/ablation/on 四组逐题状态全同，无结论丢失。

## 独立重放与新节点归因

每份非 UNKNOWN 证书在产生树重放：default/off 10/10、其余四组 22/22，
全部通过，无矛盾。再以基线树交叉核验：purefixed、local 22/22 可重放；
ablation、on 各 19/22，三份仅新版可重放的证书均含量化 `wamgm` 叶子，
基线以“未知规则 wamgm”拒绝。三例 wamgm 证书题在 purefixed/local 中
另有基线可重放的旧规则证书（同题状态不变），故新节点只增加证明对象。

证书恒等关系：purefixed 与 local 全部证书字节相同；ablation 与 on
全部字节相同；purefixed 与 ablation 仅在上述三例不同。既有主搜索已证
2 例在六组证书字节全同且 agenda 未启动；8 例已否在 off（无 agenda）下
同样成立，故已否不归因于 agenda。

## 机制分离

- 固定池增益：off→purefixed 新增 12 例已证。归因证据：获胜证书进入的
  候选全部来自 basic 来源（entered_by_source 仅 basic），且证书只用基线
  既有规则。结论限于“既有 basic 候选生成可供量化端使用”，不构成新规则。
- wamgm 单独增益：0 例独有。新工具与触发既有工具已分离：wamgm 关组在
  入池前剔除 wamgm 候选（purefixed 共剔 398、local 295），开组剔 0；
  开组仅在 3 例改用 wamgm 叶子组装，其余获胜证书来源与关组相同。
- 反馈独有增解：0。按预设判据（同工具同预算、关反馈未解、开反馈已证、
  能指出反馈新增并被证书使用的非平凡事实/切换、改名复现）逐组核对：
  purefixed（反馈关）解出 local/on 的全部 12 例，ablation（反馈关）解出
  on 的全部 12 例；反馈组获胜全部发生在 basic 阶段（反馈决策之前），
  targeted/residual/reduce 候选无一进入任何获胜证书；展平失败重试在六组
  均未触发（flatten_fail 全空）。反馈的实际效果仅为：已解题早退（候选
  生成较少）与未解/已否题额外组合（local 58 次对 purefixed 30 次、
  on 62 次对 ablation 30 次，均落在未被证书使用的 targeted 阶段）。
- 初始阶段与早退：主搜索先行已证 2 例与 agenda 无关；agenda 在候选四组
  对其余 30 例均启动。固定池组一次生成全来源后单次组合（每例 1 次）；
  反馈组先 basic 组合，成功即停，失败才按诊断定向补候选。

## 时间

总耗时（每组 32 题，含逐题子进程启动）：default 5.564 s、off 4.415 s、
purefixed 5.519 s、local 5.445 s、ablation 6.472 s、on 6.783 s。
agenda 统计耗时和：purefixed 0.538 s、local 0.475 s、ablation 0.566 s、
on 0.542 s。反馈对固定池的墙钟增量接近噪声（local−purefixed −0.074 s、
on−ablation +0.311 s），主要代价体现在组合次数而非墙钟；5 s 预算未绑定。

## 复跑与篡改（仅分析，不计正式分）

按不同机制抽代表各跑两次同预算复跑（原题 + 变量捕获安全改名，改名到
未用字母、fresh 子进程、候选树 `qsearch.prove`、`qrep=False`），共 22 次
全部复现冻结状态且已证者自验通过、候选/组合计数与冻结一致：

- sos basic 固定池增益与反馈早退（purefixed/local）；
- wamgm 替代证书与 sos 证书对照（ablation/on/purefixed）；
- 前提乘积进入证书（purefixed/on）；
- UNKNOWN 反馈额外组合（local/purefixed）；
- DISPROVED 不变（off/on）。

篡改拒绝（候选树核验）：wamgm 权重篡改被拒、sos 组合系数篡改被拒、
反例环境篡改被拒；wamgm 篡改在基线树亦被拒。因无反馈独有、无结论丢失，
无需对其余题目逐一复跑。

## 局限与风险

- 入口仅 `qsearch`：未与主干 `prove_unified` 比较，固定池增益不可外推
  为整个系统同等新增；基线主搜索在该入口的表现亦在此范围内成立。
- 每题仅冻结单次运行；复跑虽一致，但时限切片路径未在临界预算下压力测试。
- 题集形态同质（匿名审计：全部单原子非负目标、展开整系数、单字符变量，
  量化触发 0/32；分层与变量域高度集中，S2 全灭），跨形态迁移未证实。
- 反馈组 targeted 阶段在 18 例未解题上真实触发（诊断非空）却零产出；
  若在其他题集上 targeted 候选开始进入证书，需按本判据重新归因。
- 量化 wamgm 叶子为新增信任节点：其基线不可重放部分已单列（每组 3 份），
  正式采用前应按既有解冻记录独立复审该单组重放绑定。

交付：`results/directions/trials/h/score.json`（逐题状态、分层、证书散列、
双树重放、机制归因与复跑记录）。未修改任何冻结结果，未提交。
