# D 组首次正式实验独立评分

## 结论先行

- 冻结四组：`default` 0 证明、`off` 0、`ablation`（同池朴素序）0、`on`（同池导引序）1，唯一正式增解为 `sd-02`。
- 按键真值计：真题 16 道中正式证明 1（`on`），假题 8 道中证伪 0；四组均无误证假题、无 ERROR/TIMEOUT/VERIFY_FAILED。
- 分类：①普通既有求解 0；②复合换元中整式代换（`identity_R0`）0、还需非零余项组合（`combination_Rnonzero`）1（`sd-02`）；③相对同池朴素序的正式独有增解 1（`sd-02`），两者正式均解出 0。
- `sd-02` 经基线内核独立重放、代数恒等式与篡改拒绝三重核对成立，但与开发例同核心（同 U/F、异余项，见下），仅为同核心结构的近迁移，不能据单例主张广泛迁移。盲题面未知不等于证明方向陌生。
- 非正式扩容诊断（上限 4000→20000，见 §5）：`sd-02` 朴素序最终找到逐字相同证书（6294 solves），故正式增益是上限内的排序/预算增益、不是池外新方向；`sd-10` 双序均在扩容后找到同一核心，未解真题其余或池耗尽、或 20000 仍截断、或实数域不适用。

## 1. 散列、匹配与受测树

先核对：`git worktree list` 与 `git status --short --branch` 确认本工作树为 `/Users/pluto/math-dirjudge`、分支 `pluto/test/dirjudge`，基线提交 `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`；只写本报告与 `results/directions/trials/d/score.json`，临时探针在系统临时目录。

| 来源 | SHA-256 | 与任务给定一致 |
|---|---|---|
| `results/directions/trials/d/default/summary.json` | `59502c5b74011e4b3f4bb2281a46ba4b59b95582c061ba40c7d9849870c7f298` | 是 |
| `results/directions/trials/d/off/summary.json` | `93b00da97ef7cebf459b7923b37a84db372eada7d1655d1254ec2af49fbc4977` | 是 |
| `results/directions/trials/d/ablation/summary.json` | `7b0e2472b8b4aabd90c09ded788c335b7ed6484246033bc165c588b5505d701d` | 是 |
| `results/directions/trials/d/on/summary.json` | `0b01bd3049de5220575d8786526c7b0b17e09bad6b1699661fb8b3f8eefc864a` | 是 |
| `math-dirdiscrete/benchmarks/dir_sealed_d.json` | `580a67c17b050ce26375d53f29ea7e0dc5a02025814b8e9343a8b4d227732615` | 是 |
| `math-dirdiscrete/results/directions/sealed_d_key.json` | `f99200db9e89ed72ff66bb49056e0071a57043d95305c1c04b56473ae82d148b` | 是 |

- 题单、键、四组运行的 case_id 集合均为 24 道；逐题原题域、前提（全为空）、量词结构在题单与四组 `problem` 条目间逐项一致，无不一致项；键适用域与题单域逐项一致，无不一致项。键真值：真 16、假 8。
- 只读复核报告存在（SHA-256 `66bd7fd1e7cf20644a7638f0ab795e36ef2c826f6b97ce02d36c22af0551415b`），其题单/键散列与计数独立一致；报告提示的局部标签瑕疵（个别数学族标签与齐次性描述不符、两题切片重复）不影响真值/域计分，本评分未用族标签计分（见 §7）。
- 受测树：`default` 为基线树 `/Users/pluto/math`（descent 快照合并散列 `7b24aac7…b12`，无 `qabstract.py`）；其余三组为 `/Users/pluto/math-dirabstract`（快照 `108214ad…1201`）。两树 `descent/qcheck.py` 逐字节相同（`195d6e79…ed9`），`qsearch.py` 不同，抽象实现 `qabstract.py` 仅后者有（`031867d6…145a`）。基线与同版关闭的表现一致（均 0），未见版本漂移冒增。

## 2. 逐题正式结果

记法：状态 `U`=UNKNOWN、`P`=PROVED；次数为该组抽象计数 `solves`（`default` 无抽象字段记 `—`）。完整逐题 stats、失败计数与证书引用在 `score.json` 的 `per_item` 中。

| case_id | 域 | 真值 | default/off/ablation/on | on solves | 诊断代码（未解真题） |
|---|---|---|---|---|---|
| sd-01 | integer | 真 | U/U/U/U | 4000 截断 | mixed_budget_not_exhausted_at_20000 |
| sd-02 | integer | 真 | U/U/U/P | 458 | ②combination_Rnonzero；③导引独有（近迁移） |
| sd-03 | natural | 真 | U/U/U/U | 4000 截断 | mixed_budget_not_exhausted_at_20000 |
| sd-04 | integer | 假 | U/U/U/U | 4000 截断 | false_not_disproved |
| sd-05 | natural | 真 | U/U/U/U | 4000 截断 | pool_exhausted_no_candidate |
| sd-06 | real | 真 | U/U/U/U | 0（域不适用） | real_domain_inapplicable |
| sd-07 | integer | 假 | U/U/U/U | 4000 截断 | false_not_disproved |
| sd-08 | natural | 真 | U/U/U/U | 4000 截断 | pool_exhausted_no_candidate |
| sd-09 | integer | 真 | U/U/U/U | 4000 截断 | mixed_budget_not_exhausted_at_20000 |
| sd-10 | integer | 真 | U/U/U/U | 4000 截断 | budget_direction_in_pool_found_at_20000 |
| sd-11 | integer | 假 | U/U/U/U | 4000 截断 | false_not_disproved |
| sd-12 | positive | 真 | U/U/U/U | 4000 截断 | pool_exhausted_no_candidate |
| sd-13 | integer | 真 | U/U/U/U | 4000 截断 | pool_exhausted_no_candidate |
| sd-14 | positive | 假 | U/U/U/U | 4000 截断 | false_not_disproved |
| sd-15 | natural | 真 | U/U/U/U | 4000 截断 | mixed_budget_not_exhausted_at_20000 |
| sd-16 | natural | 真 | U/U/U/U | 4000 截断 | mixed_budget_not_exhausted_at_20000 |
| sd-17 | natural | 假 | U/U/U/U | 4000 截断 | false_not_disproved |
| sd-18 | natural | 假 | U/U/U/U | 4000 截断 | false_not_disproved |
| sd-19 | integer | 真 | U/U/U/U | 4000 截断 | pool_exhausted_no_candidate |
| sd-20 | integer | 真 | U/U/U/U | 4000 截断 | pool_exhausted_no_candidate |
| sd-21 | integer | 假 | U/U/U/U | 4000 截断 | false_not_disproved |
| sd-22 | natural | 真 | U/U/U/U | 4000 截断 | mixed_budget_not_exhausted_at_20000 |
| sd-23 | real | 真 | U/U/U/U | 0（域不适用） | real_domain_inapplicable |
| sd-24 | integer | 假 | U/U/U/U | 4000 截断 | false_not_disproved |

时间与错误：四组 manifest 的 ERROR/TIMEOUT/VERIFY_FAILED/REJECTED/INVALID_CASE 均为 0；单题 wall 最高约 0.36s（远低于 5s 预算），故成功/截断均非时间巧合，截断由 4000 solves 上限触发。除 `sd-02` 的 `on` 外，真题损失 15/16、假题证伪损失 8/8（记 UNKNOWN，不作任何方向结论）。

分类口径再核：①要求基线或同版关闭独立解出——四组对照均为 0；②要求非平凡多变量 U、F 由原题求出并自证、`forall_elim` 实际复合代入——仅 `sd-02` 且为非零余项组合类；单变量、单项重述、仅题面同义者均未计入（池内统计亦有单变量跳过计数）。③要求同池对照——正式层 `sd-02` 为导引独有增解；无双解题，故无「相等证书的求解次数差」正式样本（扩容诊断中的次数差见 §5，不计正式）。

## 3. sd-02 证书深核（独立重放、实际使用、非预置）

冻结证书 `results/directions/trials/d/on/certs/on/sd-02.proof.json`（3567 字节，SHA-256 `579b025553a6c4df8deecd36bfbebf438cd5faf1db9326ef0e8b167e7d554094`），题头与题单逐字一致。在基线树 `/Users/pluto/math` 以 `descent.qcheck.verify(goal, cert, '', domain, qrep=False)` 重放返回 `True`；证书规则清点为 `forall_intro×4、cut×2、forall_elim×1、poly_nonneg_int×1、assumption×1、atom×1`，无任何 qrep/qspec 节点。

程序选出的结构（冻结 stats 的 `used_list` 与证书互证）：

- U = `a^2+b`（两项，跨变量 a、b，非单变量、非单项重述），域 `integer` 下整值；
- F(t) = `t^2-t`，系数由原题经精确线性求解得到（`qabstract.discover` 以 F(U) 列与残差列联立解原多项式），引理在整数域由既有 `poly_nonneg_int` 自证（`lemma_how=qnonneg`），未预置；
- 余项 R = `(a*c)^2`（单项平方，系数 1，非零组合类；c 不出现在 U 中）；
- 有理数精确代数核对 `P - F(U) - R = 0` 恒等成立；
- 证书中 `forall_elim` 以 U 实例化全称引理，其结论再由 `atom` 组合（引用该实例 1 次 + 余项平方）闭合目标，实际使用而非旁置。

导引来源：`origin=guided`、并集内排名 27、导引单位 38 个内命中（朴素单位 0），外层计数 458 solves。故为程序按原式结构实际选出并求解，非给定知识注入。

near-transfer 限定（据 lead 补充说明并独立核对新题一侧）：开发例与本证书同 U、同 F，开发例余项为 `(a-b)^2`；本项余项为 `(a*c)^2`，支撑与次数均不同，域同为 integer。本项与开发例共用同一证明骨架（全称一元引理→复合代入→平方余项组合），差异仅在余项，故只计同核心近迁移；不得据此主张对陌生结构的广泛迁移能力。

篡改拒绝（基线 qcheck，`qrep=False`，仅内存改证，5/5 均拒绝）：

| 篡改 | 结果 | 拒绝要点 |
|---|---|---|
| `forall_elim` 项中 U 系数 +1 | 拒绝 | 实例化与结论不匹配 |
| 全称引理公式 t² 系数 +1 | 拒绝 | poly_cert 系数与原式不一致 |
| 引理内部 qnonneg 系数 +1 | 拒绝 | poly_cert 系数与原式不一致 |
| 余项平方系数 +1 | 拒绝 | 该组合没有推出目标原子 |
| F(U) 切公式系数 +1 | 拒绝 | 系数格式/一致性不合 |

## 4. sd-02 复现性（串行、变量改名、独立重验）

| 运行（5s、qrep=False、串行见证） | 结果 | solves | 证书核对 |
|---|---|---|---|
| on 正式第 1、2 遍 | 均 PROVED | 458、458 | 与冻结证书逐字相等；基线重放通过 |
| ablation 正式第 1、2 遍 | 均 UNKNOWN（截断） | 4000、4000 | 无证书 |
| 变量改名（a→x,b→y,c→z）on | PROVED | 416（rank 25） | 改名后 U=`x^2+y`、余项 `(x*z)^2`，基线对改名题独立重放通过 |
| 扩容 on（非正式） | PROVED | 458 | 与冻结证书逐字相等，基线重放通过 |
| 扩容 ablation（非正式） | PROVED | 6294（朴素 rank 325） | 与冻结证书逐字相等，基线重放通过 |

解读：结局在重复与改名下可复现，排除单次时间/改名巧合；但改名后计数由 458 变 416，计数不具改名不变性（名称排序敏感），正式比较只用结局与同预算计数并注明此点。扩容下朴素序找到全等证书，证明同一候选在朴素池内（导引单位亦属同一并集池），导引增益是在 4000 上限内的排名/相位收益，而非新候选来源。

## 5. 扩容敏感性诊断（非正式，不计分）

方法：仅在临时探针子进程内把内部计数上限由 4000 扩至 20000（内存调用层补丁，受测文件未改），仍经 `qsearch.prove` 正常入口、5s 时间预算串行运行；扩容所解不计入任何正式计数。

- `sd-02`：见 §4（朴素 6294 解出）。
- `sd-10`（其余未解真题中唯一扩容解出者）：导引序 15447、朴素序 10297 均 PROVED，所用 U/F/余项核心一致（来源朴素池，排名 548/543），基线重放均通过。故 `sd-10` 正式未解归因于预算：方向在池内、正式上限未到达；且此处导引先行反而多耗约五成计数，不能把导引排序概括为普遍加速。
- 未解真题按原 stats + 本诊断分四类（正式计数：4000 截断 13 道整数/自然/正域真题，实数域 2 道真题抽象为 0 次）：

| 主类 | 题 | 扩容证据 |
|---|---|---|
| 预算（池内有方向） | sd-10 | 20000 内双序均解出（上） |
| 现有池耗尽无候选 | sd-05、sd-08、sd-12、sd-13、sd-19、sd-20 | 双序均在 ≤20000 内 `exhausted`（依次约 5152、5152、6776、19028、19028、10318 solves，两序总数相同） |
| 混合（20000 仍截断） | sd-01、sd-03、sd-09、sd-15、sd-16、sd-22 | 双序均 20000 截断，池未耗尽，方向有无未定 |
| 实数域不适用 | sd-06、sd-23 | 双序均 `inapplicable:domain_real`、0 solves |

次级机制为事后结构指向（不作确定性断言，未以答案方向强制运行验证）：池耗尽组中，`sd-05/sd-08` 指向多单变量分量之和，`sd-12` 指向「平方×正因子」乘积形，`sd-13` 指向带权残差平方基不在固定生成元内，`sd-19` 指向单变量 U 被规则跳过（按口径不计②），`sd-20` 指向整数值舍入表达力；混合组同理分别指向多分量、乘积形、舍入或多项单项形，但因未耗尽只能标混合。池耗尽结论仅限现有池与过滤（单变量跳过、F 次数、残差生成元与规模、引理搜索能力），不是数学不存在性。

假题：`sd-04、07、11、14、17、18、21、24` 四组均 UNKNOWN，反证搜索统计均为 `inapplicable:shape` 未被触发，证伪损失与抽象组件无关，记为基线反例路线的既有缺口。

## 6. 可复验命令

在 `/Users/pluto/math-dirjudge` 核对散列：

```sh
python3 -B -c "import hashlib,pathlib; [print(hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest(),p) for p in ['results/directions/trials/d/default/summary.json','results/directions/trials/d/off/summary.json','results/directions/trials/d/ablation/summary.json','results/directions/trials/d/on/summary.json','/Users/pluto/math-dirdiscrete/benchmarks/dir_sealed_d.json','/Users/pluto/math-dirdiscrete/results/directions/sealed_d_key.json']]"
```

基线独立重放唯一证书（在 `/Users/pluto/math`）：

```sh
python3 -B -c "import sys,json,pathlib; sys.path.insert(0,'/Users/pluto/math'); from descent.qcheck import verify; bench={b['case_id']:b for b in json.loads(pathlib.Path('/Users/pluto/math-dirdiscrete/benchmarks/dir_sealed_d.json').read_text())}; b=bench['sd-02']; cert=json.loads(pathlib.Path('/Users/pluto/math-dirjudge/results/directions/trials/d/on/certs/on/sd-02.proof.json').read_text()); print(verify(b['goal'],cert,'',b['domain'],qrep=False))"
```

正式入口串行复跑（在 `/Users/pluto/math-dirabstract`；朴素序改 `abstraction_guidance=False`）：

```sh
python3 -B -c "import sys,json,pathlib; sys.path.insert(0,'/Users/pluto/math-dirabstract'); from descent.qsearch import prove; bench={b['case_id']:b for b in json.loads(pathlib.Path('/Users/pluto/math-dirdiscrete/benchmarks/dir_sealed_d.json').read_text())}; b=bench['sd-02']; r=prove(b['goal'],'',b['domain'],time_budget=5.0,qrep=False,abstractions=True,abstraction_guidance=True); print(r['status'],r['stats']['abstractions']['solves'])"
```

## 7. 风险、局限与后续可验证思路

风险：

1. 唯一增解为同核心近迁移（同 U/F、异余项支撑），且余项为不出现在 U 中的单项平方垫项；单例不能支撑广泛迁移，且不应包装为全新结构发现。
2. 扩容证伪了「导引独有发现候选」的强解读：朴素序同池可达同一证书，增益仅为上限内排序。`sd-10` 扩容下导引反而更慢，进一步限制排序结论的普适性。
3. 24 题中存在审计报告指出的切片重复与个别键标签瑕疵；有效独立结构少于名义题数。评分只依赖真值与域，但样本独立性弱于 24 这个名义数。
4. 混合组的首要原因按要求不强行归类；池耗尽组的次级机制均属事后指向，未经强制验证，不得反向注入枚举或生成器。

局限：本轮只读冻结测量结果与两受测树量化引擎，未改代码、未择优；扩容为单档（20000）敏感性诊断，不是预算曲线；改名仅一例一映射。D 今后仅作回归，不得再用作发现集或调参依据。

下次可验证的通用思路（均须在新未见封存组上预注册、同协议对照验证）：

1. 混合调度：残差规模与单位排名交错/每单位限额，避免整相位循环烧光共享额度；以新组上的到达排名与 solves 差作判据。
2. 可分离多分量：按单项式支持连通分量提出「多个一元抽象之和」的通用构造，先验证判据命中率与误报率。
3. 带权残差基：由待分解二次型求有理平方基替代固定 ±1 生成元，与现生成元同池对照。
4. 先核验表达力缺口（整数值舍入、实数 SOS、乘积形）在现有规则内能否拼装，再决定是否需要新规则；实数域若纳入须先明确适用域与对照组，不得以 D 题事后补规则回溯计分。

## 8. 交付物

- 本报告：`reports/directions-d-first.md`
- 机器可读评分：`results/directions/trials/d/score.json`（逐题正式统计、键匹配、分类计数、sd-02 深核与篡改结果、复跑/改名/扩容诊断、风险与命令）
- 既有冻结记录未改动；未提交、未合并、未推送。
