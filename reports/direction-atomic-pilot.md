# 离散命题自动分类可行性实验（atomic pilot，round 1）

结论先行：在不新增任何受信规则时，现有初等逻辑 + 唯一余数机制能闭合
「一侧由前提唯一确定」的整除原子分类（直接闭合、已知正/负侧、唯一余数
多项式情形），但对「两侧都可实现」的整除原子 `A∨¬A` 无覆盖凭据：三支
规范例中分支在扩展上下文均有可重放证明、两侧本身不可证、直接覆盖搜索
（plain+logic）均失败，保持 UNKNOWN。混合序/整除与嵌套双原子例的单层
分支本身不闭合。discovery 臂在本组用例上无增量；logic 臂仅增量于
order_cover 直证控制例（+1）。

## 基线与还原（命令与证据）

工作树 `/Users/pluto/math-diratoms` 分支 `pluto/feat/diratoms`，
基线 `main@8e7ebda59e489cab8f50604bdd6e88010f3e5e87`，起始干净。

```
git worktree list; git status --short --branch
shasum -a 256 .../repro/discovery-v1.patch .../repro/logic-v1.patch
# 1302128a…f71a / a3791a99…5308，与授权一致
patch -p1 < discovery-v1.patch && patch -p1 < logic-v1.patch
shasum -a 256 descent/{__main__,qsearch,qcheck,whitelist,frozen,qcombine,qdirection,qbranch,qlogic}.py
# 9 SHA 与任务书逐项相符（pilot.json.restored_sha256 全等校验 True）
python3 -B results/directions/atomic-dev/pilot.py        # 生成 pilot.json
python3 -B results/directions/atomic-dev/pilot.py        # 退出码 2，拒绝覆盖（已验）
```

新增文件仅 `results/directions/atomic-dev/pilot.py`、`pilot.json`、本报告；
未提交、未改动任何已还原源码/测试。`pilot.py` SHA256
`10a164f8…cf`，`pilot.json` SHA256 `f86a68d9…88`（全文见文件，含每例
三臂状态、节点/秒数、证书哈希与通用探测全记录）。
三臂统一 `time_budget=3.0, node_budget=2048, qrep=False`；`prove()` 其余
默认（recurrence/invariants）三臂一致。所有 proved/disproved 证书均以
`qcheck.verify(..., qrep=False)` 原题重放（`verified_qrep_false`）。

## 结果表（15 自拟小例，integer 域，常数 2/3/4/7/12）

| 例 | 类别 | default | discovery | logic | pilot 通用探测 |
|---|---|---|---|---|---|
| ctrl-order-cover | 控制：order_cover 直证 | unknown | unknown | **proved**（direct=1） | no_divisibility_candidate |
| ctrl-atom-direct `2|(x+x)` | 控制直闭合 | proved | proved | proved | assembled（cut_positive/divides_intro） |
| direct-pos-unique `2|x*x`←`2|x` | 直接·已知正侧 | proved | proved | proved | assembled（side=residue_fact） |
| direct-neg-shifted `!(2|x)`←`2|(x+1)` | 直接·已知负侧 | proved | proved | proved | assembled（cut_negative，side=not_intro） |
| known-side-pos-or | 已知一侧（正） | proved | proved | proved | assembled（side=assumption） |
| known-side-neg-d7 | 已知一侧（负，唯一余数 5 mod 7） | proved | proved | proved | assembled（cut_negative） |
| unique-poly-d4 `4|(x*x-1)`←`2|(x+1)` | 唯一余数多项式正侧 | proved | proved | proved | assembled（side=residue_fact） |
| direct-neg-poly-d3 `!(3|(x*x))`←`3|(x+1)` | 直接·负侧多项式 | proved | proved | proved | assembled（cut_negative） |
| canon-d2 `(2|x)∨!(2|x)` | 两侧可实现（规范） | unknown | unknown | unknown | **branches_close_cover_missing** |
| canon-d12 `(12|x)∨!(12|x)` | 两侧可实现（规范） | unknown | unknown | unknown | **branches_close_cover_missing** |
| branches-nontrivial | 两侧可实现、分支需余数推理 | unknown | unknown | unknown | **branches_close_cover_missing**（两候选原子均双支闭合） |
| nested-needs-two-covers | 须嵌套第二原子分类 | unknown | unknown | unknown | branch_not_closed（mod2 负支闭合、正支不闭合；mod3 双支不闭合） |
| mixed-order-residue | 序×整除多选 | unknown | unknown | unknown | branch_not_closed（order_cover 前提单独可重放，双支仍不闭合） |
| false-two-moduli `(2|x)∨(3|x)` | 假目标负例 | disproved | disproved | disproved | not_applicable_disproved |
| false-mixed | 假目标负例 | disproved | disproved | disproved | not_applicable_disproved |

计数：default proved 7 / disproved 2 / unknown 6；discovery 同；
logic proved 8 / disproved 2 / unknown 5。pilot 通用探测组装成功 7 例
（均为三臂已证的已知侧/直闭合例，`cut` 组装 + 原题重放 True），未新增
解决三臂未解项——其证据价值在于分解记录（见下）。

## 机制边界（关键证据，细节见 pilot.json 各候选记录）

1. **两侧可实现、分支可闭合、覆盖缺失（3 例）**：canon-d2、canon-d12、
   branches-nontrivial 中，`gamma+(A)` 与 `gamma+(¬A)` 两支均由 plain
   `_Prover` 找到并经 `_Verifier` 重放的证明（如 or_intro_left / cut，
   nontrivial 例的分支内含 residue_fact 正向晋升与 not_intro+clash）；
   但 `gamma⊢A`、`gamma⊢¬A` 与直接覆盖搜索 `gamma⊢A∨¬A` 在 plain 与
   logic 两层均失败，组装列表为空。故保留 UNKNOWN——不是分支证不了，
   是无凭据把两支拼起来。
2. **分支本身不闭合（2 例）**：nested 例单层拆 mod2 时正支失败
   （支内还需对 mod3 原子分类），拆 mod3 时双支失败；mixed 例双支在
   plain+logic 两层均失败，尽管序覆盖前提 `Or(P>=0,-P>0)` 单独经
   `_Verifier` 重放为 True。现有 logic 形状门要求目标叶全为无模数序
   原子（含整除/否定叶即被拒，见 `qsearch._logic_attempts` 与
   `qlogic._ordinary`），混合目标不进入 order 分类。
3. **已知一侧足够（7 例含 2 控制）**：前提唯一确定余数时，residue_fact
   （正侧唯一余数）或 not_intro + residue_clash（负侧唯一非零余数）
   给出侧证明，三臂直证、pilot 以 `cut` 组装同样重放成功。
4. **控制本身已解**：order_cover 直证控制仅 logic 臂解出
   （`final_direct_covers=1`，不计分类贡献），与既有测试口径一致；
   整除直闭合控制三臂均解。
5. **伪证被拒（3/3）**：伪造 `residue_cover` 规则 →「未知规则」；
   order_cover 节点加字段 →「字段不合法」；residue_fact 余数 +1 →
   「同余事实与目标不符」。均以 `qcheck.verify(qrep=False)` 原题拒绝。

## 最小语义缺口（不主张不可导，不新增规则）

现有 verifier 有 order trichotomy 的受信覆盖先例（`qcheck._r_order_cover`，
`descent/qcheck.py:578-615`，仅无模数原子），且 qresidue 已能在核验器内
按有限模独立重算「余数唯一 / 合法类为空」；唯独没有把有限余数穷尽导出
为析取前提的规则：`residue_fact` 只证单原子正向事实、`residue_clash`
只证 False、`order_cover` 拒绝模原子。因此最小缺口是一条类比
`order_cover` 的有限余数覆盖凭据（例如由核验器按小模独立重算
`(d|P)∨¬(d|P)`，模数上界与枚举成本沿用 ntresidue 既有上限）——是否
引入、形状如何，由 lead/独立审查决定，本实验不实现。嵌套与混合例另
显示：即使补该凭据，单层拆分仍需分支内嵌套分类与混合形状支持。

## 风险与限制

- 仅 15 个自拟 1–2 变量小例、常数抽样（2,3,4,7,12）、integer 域，非基准
  评测；结论限于机制可用性，不外推成功率。
- 各例搜索在远小于 3s/2048 预算下穷尽（节点 ≤31、秒 ≤0.05），未触预算
  边界；大例上 discovery/logic 时间切片（35% 既有上限）可能另行起作用。
- pilot 通用探测使用包内 `_Prover` 接口与 1.5s/层切片；候选原子只从
  原题结论与 gamma 收集，未输入任何见证或逐题路线。
- 无外部网络/付费；未接触真实题、旧测评与答案；临时探针在系统临时
  目录；未提交 Git。后续开发与独立审查按分工另行进行。
