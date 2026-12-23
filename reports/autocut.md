# autocut：失败目标自动提炼、广义中间命题与跨题复用（P1 隔离实验）

基线：`b3f6d42`（`pluto/feat/autocut` 工作树内，未提交、未合并）。
产物：`results/autocut/run_autocut.py`、`results/autocut/run2/results.json`、
`results/autocut/replay_check.py`（新进程重放）、
`results/autocut/run2/replay_check.json`（本次输出；历史
`results.json`/`replay_check.json`/`replay_out/` 保留未覆盖）。复现（工作树根）：
`python3 results/autocut/run_autocut.py` 后另起进程
`python3 results/autocut/replay_check.py`。全程 `qrep=False`，未读其它树、
未读任何盲题、未改生产代码与核验规则；库键仅为（域，Alpha 归一化原子
序列），不读题目的 template/role 等标签。

## 方法（无目标替换提示、无预设引理）

对 `forall u. exists v. 原子合取`，把每个原子多项式按 v 次数分组得
系数多项式 C_k(u)。两条提取路径随后统一走“模板恢复”：

- **平方路径**：等式原子 C_2 为常数 c2、C_1 非零且 C_0 = c2·E²，
  E = −C_1/(2c2) 为整系数多项式（即原子为 c2·(v−E)²）。
- **系数路径（无平方锚）**：原子仿射于 v 时，取 v 一次系数 C_1(u)
  除内容 gcd 与符号后的非恒定多项式为 E。E 是系数，见证未必是 E。

模板恢复对每个原子在基 {v^i·t^j}（i≤4，j≤6）上精确求 Q(v,t) 使
Q(v,E(u)) 与原原子恒等（无解/非整系数即弃权），代入复核后以新全称
变量 t 替换 E 得中间命题，存在变量沿用原题名；`qsearch.prove`
（qrep=False）自主证明，再以 `qsearch.instantiate`（E 的低到高系数）
完成原题。复用：Alpha 键命中已核验引理证书；存在变量异名时改写证书
goal 串、并对 proof 做严格限定的同名遍历（eigen/var 字段与值可解析为
Fraction 的多项式键），再以显式判 True 的 `qcheck.verify(qrep=False)`
复核（不用可禁用断言）通过才代入。引理证书仅在空库臂整体 proved、
引理重放通过且未超统一预算时入库（门控与键重排回归见
run2/results.json 的 `regressions`，8/8）。

## 统一预算口径

三臂是各自独立的尝试、各从零计时，统一上限 4.0 s 只约束单臂（非
“原入口失败后在同一 4 s 管线内续跑”，跨臂总耗时可超过 4 s）：原入口
为整段 `prove` 时间；自动提炼臂总账 = 提取 + 引理证明（空库）或
验库/改名核验（复用）+ 代入，独立重放耗时单列不计入。P2 另有 15 s
长预算诊断（不计入统一比较）。

## 结果（人工自拟公开开发例，非盲测）

| 题 | 路径 | 原入口 | 空库总账 | 复用 |
|---|---|---|---|---|
| P1 (n⁶ 见证对照) | square | proved 0.078s | proved 0.015s | miss（源） |
| P2 (n⁸) | square | unknown 0.269s | proved 0.014s | proved，源 P1，改名 m→b |
| P3 (3·平方+立方, integer) | square | unknown 0.003s | proved 0.022s | miss（源） |
| P4 (同模板, integer) | square | unknown 0.002s | proved 0.010s | proved，源 P3，改名 y→v |
| P5 (不等式合取) | square | unknown 0.090s | proved 0.011s | miss（源） |
| P6 (不等式合取) | square | unknown 0.131s | proved 0.020s | proved，源 P5，改名 m→k |
| P7 (假命题对照 (v−E)²+1=0) | — | unknown 0.084s | 弃权 | 弃权 |
| P8 (第二原子含独立 n²) | — | unknown 0.100s | 弃权 | 弃权 |
| P9 (系数路径，见证 E²) | lincoef | unknown 0.315s | proved 0.009s | miss（源） |
| P10 (系数路径，见证 E²) | lincoef | unknown 0.365s | proved 0.010s | proved，源 P9，改名 m→b |

汇总：原入口证 1/10（仅 P1）；空库证 8/10；复用证 4/4 目标题。
空库相对原入口新增 P2、P3、P4、P5、P6、P9、P10（7 题）。
**复用成功 4 题（P2/P4/P6/P10），复用独有增益 0 题**：四题空库同样
可证（引理证明约 0.6–0.8 ms），复用只省去这一次重证，不增加解题数。

系数路径明细（P9/P10）：E 由仿射原子 v 一次系数提取（P9 得
n⁴+2n²+3n+1，P10 得 a⁴+3a³+2a+1），中间命题为
`forall t. exists m/b. m*t−t³=0 and m²−t⁴=0`，见证为 E² ≠ E；
该配对不含 (v−E)²=0，原子不直接给出见证。归因收窄：未设“由提取
结果直接合成见证（如 E²）”的对照臂，故不能把增益唯一归因于引理
一般化（与直接合成之间不可区分）；现有证据只表明系数提取 + 引理
路线可证且可复用。独审手工对照（#47，本机复核一致）：P9/P10 直接
填见证 E²、以两叶 identity 且零 cut 构造的证书可经核验，进一步说明
引理并非必要条件。

原入口失败形态：均为快速耗尽而非超时（P2 以 15 s 上限仍在 0.27 s
unknown）；观察到默认拟合路线对见证次数存在上限（6 次可证、7 次以上
失败），integer 域下 invariants/recurrence 记 `inapplicable:domain`。
自动提炼增益以这一缺口为前提，不是普适优越性证据。

## 拒绝与弃权（均如实记录）

- P7 提取弃权：`inconsistent_square`（C_0 = E²+1 与锚一致性不符）；
  原入口 unknown，无误报。
- P8 提取弃权：`recovery_failed_atom_1`（第二原子不能表为 E 的多项式）；
  原入口 unknown，无误报。
- 非法/错域/错配证书 5/5 被拒：篡改引理树、integer 引理充 natural、
  非整系数、带 given 的“引理”、P1 系数错配用于 P2（见 run2/results.json）。
  R5 已分离混杂：先改名 m→b 并以正确系数成功（阳性对照 1/1），仅改
  系数后被拒；旧版未改名直接代入因变量名不匹配同样失败。
- 入库门控回归 8/8：重放失败/超预算/代入失败的引理均不入库，合法
  proved 引理可入库，篡改证书改名后被拒；Alpha 键单项式字符在替换后
  重新排序，P2 仅改名 b→z 亦命中并重放成功（`regressions`）。

## 独立重放

脚本内每张 `proved` 证书均做 JSON 往返后 `qcheck.verify(qrep=False)`
重放；另以新进程运行 `results/autocut/replay_check.py` 读取
run2/results.json 对全部 21 张证书（原入口/空库/复用/引理）按原题复验，
结果 21/21 通过，输出写入独立新目录 `run2/replay_check.json`
（历史 `results.json`/`replay_check.json`/`replay_out/` 保留）。

## 局限

- 平方路径的 E 即见证根：增益可归因于“提取”而非引理一般化本身。
  系数路径配对（P9/P10）中 E 非见证本身，但缺直接合成对照臂，归因
  同样收窄为“引理路线可行”，不可唯一归属一般化；其规则限于
  “v 仿射原子 + 系数本原”结构，见证 E² 亦须在广义问题中可被简单项找到。
- 模板恢复限于基 v^i·t^j（i≤4、j≤6）且系数须为整数；多变量全称、
  谓词原子等不支持形状弃权。提取按系数去内容作本原化，故 E 非本原
  （如按 2E 的倍式构造、C_1 = 2E）并不必然弃权：本原化后仍可能恢复
  模板（P9 改以 2E 构造时恢复为 2mt−8t³、m²−16t⁴）；仅在无法表示
  （无整数系数的模板解）或不满足上述边界时弃权。
- `instantiate` 系数表长度上限 1..9（开发中实测 9 次 E 被拒），故
  E 次数 ≤8；复用要求同域，异名存在变量靠经核验的改名，证书树内
  编译名与表面名不一致时靠 qcheck 把关（失败即弃权重证）；Alpha 键
  对替换后的单项式字符重新排序，仅改名（b→z）亦命中（回归覆盖）。
- 样本全为自拟开发例（结构池小、带构造痕迹），不作盲测；未增加
  诊断：复用独有增益为 0、P7/P8 弃权、P1 对照原入口已证——均如实。
