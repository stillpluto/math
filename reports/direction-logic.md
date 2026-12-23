# 从未闭合逻辑义务发现分类条件（logic 第一轮）

## 基线与边界

- 工作树 `/Users/pluto/math-dirlogic`，分支 `pluto/feat/dirlogic`，基线
  `main@8e7ebda59e489cab8f50604bdd6e88010f3e5e87`；开工时工作树干净。
- 唯一额外来源 `discovery-v1.patch` SHA-256 核对为
  `1302128a2e94c56812e754afe7eba35c82bb68dc7b0e45c3e3b0cc8c7b47f71a`，
  `patch -p1 --dry-run` 通过后才在本树应用；8 份受测源摘要与任务预期
  逐字一致（应用后复核）。已批准 `qcheck/order_cover`、白名单、冻结与
  旧测试未改（qcheck 摘要仍 `e46373a8…`）；`qrep=False` 贯穿所有重放。
- 只读本树常规规则/搜索与 patch 装入的源测试；未查看其它工作树、题库
  或已知证明。全部验证命题为自拟结构，无题号/系数/路线专用逻辑。

## 设计（假设检验）

假设：普通证明/析取尝试失败后，未闭合 And/Or 目标的叶义务本身就
包含可用的分类多项式；按符号分支后各支可由既有规则自选选项关闭。

- 新增 `descent/qlogic.py`：`candidate_pool`（目标叶优先、与目标变量
  相交的 gamma 原子在后；有向正比例 `_pos_unit` 去重，`support` 计
  出现次数；上限 16）、`prove_logic_cases`（二分 `P>=0/-P>0` 或三分
  `P>0/P=0/-P>0`，节点恒为既有 `order_cover`+`or_elim`）、
  `prove_local_options`（无分支局部工具）。
- 反馈排序只用轻量符号蕴含估计（复用 qbranch 的 `_gamma_context`/
  `_entails`/`_branch_contradictory`）：目标数为闭合分支比例，其次
  分支数少者优先（二分先于三分）、可估闭合选项对数、已蕴含叶数、
  support、池序。估计只决定同额 3 次尝试的次序；任一分支必须回调
  真实搜索到节点，否则整体回退。矛盾分支同样要真实 `false_elim`。
- `descent/qsearch.py` 小改：`prove(..., logic=False, logic_cases=True,
  logic_feedback=True)` 三项严格 bool，`logic+qrep` 明确拒绝；搜索在
  普通引入与 fresh 行约化之后、`_cuts` 之前插入 `_logic_attempts`：
  先局部工具、后分类。父级标记保证预算优先给外层 Or/And（And 分量、
  Or 选项不重复触发同一分类）；分类分支内深度封顶 2 层、条件栈防
  同一多项式复用，可组合第二次分类。
- 局部工具：逐原子选项/合取分量试 `atom_proof`；仅当 discovery 关
  或见证挂起抑制发现层时补一次直连 `qcombine.prove_atom`（共享
  tick）。分支内且发现层未挂起时跳过（普通引入刚试过同一原子路）。
- 预算共享不退款：分类行动≤8、局部≤8、分支回调≤32、logic 时间
  ≤总时限 35% 且每行动取 `min(2.0s, 剩余*0.34, 共享剩余)` 切片
  （局部 1.0s/0.25），全局 node/witness/quantifier 与总截止不变；
  失败键 `(gamma,params,goal,条件栈)` 缓存防重烧。节点返回前先以
  `_Verifier(..., qrep=False)` 在原 gamma/params/goal 重放，终局再由
  `qcheck.verify(..., qrep=False)` 对原题复验。
- `stats.logic`：enabled/cases/feedback、case/local 行动数、付费分支
  回调、gated/errors/time(仅最外层行动计墙钟，避免嵌套重复计)、
  records（kind/goal/reason/checked/attempted/proposed/used{condition,
  mode,source,branches{branch,via}}）、final_used/explored_unused
  （按证书对象身份交集；仅含≥2分支的真实分类节点计
  `final_case_contributions`，局部单独计 `final_local_used`）。

## 四模式对照（统一 discovery=True；results/directions/logic-dev/results.json）

| 案例 | off | local | ablation(无反馈) | on | on 终局贡献 |
|---|---|---|---|---|---|
| 二分 x≥0∨-x≥0（及改名缩放/附加无关前提/整域乘积形 4 例） | unknown×4 | unknown×4 | proved×4（节点30–31） | proved×4（32–34） | 1/例，左右支分别关不同选项 |
| And 选项入 Or `(x≥0∧x²≥0)∨(-x>0∧x²≥0)` | unknown | unknown | proved(35) | proved(38) | 1 |
| Or 分量入 And | unknown | unknown | proved(61) | proved(65) | 2（两分量各一分类） |
| 两层四象限 | unknown | unknown | proved(149) | proved(157) | 3（外层+两内层，条件各异） |
| 诱饵平方合取项在前+四象限 | unknown | unknown | **unknown(258)** | **proved(253)** | 3 |
| 假析取 x>0∨-x>0 | disproved | disproved | disproved | disproved | 0（如实 explored_unused） |
| 平方恒真例（对照） | proved | proved | proved | proved | 0（普通路直达，未触发） |

- 诱饵例是反馈的正证据：池序前两位为 `w*w>=0`、`z*z>=0`，固定枚举
  同额 3 尝试耗尽在诱饵上（且内层再分类受深度2封顶），unknown；
  反馈按覆盖率先试内层 y/外层 x 二分，proved 且 3 个分类节点全部
  进入证书。两层四象限中 ablation 也成功（首候选即够深），如实标明
  反馈无增益的情形。
- 局部工具正证据（单独行，discovery=False）：
  `a*a>=b*b ∨ b*b>=a*a`（`a>=b,b>=0`）off unknown，local 直连
  qcombine proved、`final_local_used=1`、分类行动 0；discovery 开时
  普通路已直达，local 不触发（未夸大）。
- 直接 qlogic 矛盾支：gamma `x>=0`、目标 `(-x>0∧y>=0)∨x>=0`，
  二分负支由真实搜索产出 `false_elim`（via.contradiction=true）、
  正支右选项关闭，整树经 `_Verifier` 重放（`test_qlogic` 覆盖）。
- 证伪路径：假析取四模式均只经既有反例通道 disproved，logic 贡献 0。

## 验证命令与结果

- `python3 -B -m unittest tests.test_qlogic`：17 项通过（0.6–2s 量级）。
- `python3 -B -m unittest tests.test_qlogic tests.test_qdiscovery tests.test_order_cover`：
  78 项通过；另跑 patch 六文件合集 174 项通过（默认 discovery 旧语义不变；
  未跑全量，遵任务禁令）。
- `python3 -B results/directions/logic-dev/run_dev.py`：生成
  `results/directions/logic-dev/results.json`，42 行四模式结果与上表一致，
  proved 行 `verified=True` 均为脚本内 `qcheck.verify(qrep=False)` 复验。
- 显式小预算：`node_budget=5` 时 on 不证明、`stats.nodes<=5`、logic 无终局使用。
- 篡改：交换 `order_cover` 分支左右、或给 premise 加字段，均被
  `qcheck.verify` 拒绝（测试覆盖）。

## 局限与风险

- 候选只来自目标叶与相交 gamma 原子（差分/和式新多项式未生成）；
  需“差分条件”而叶中没有对应原子的命题会漏（UNKNOWN，不误证）。
- 估计器只认单形/两形比例蕴含：平方可判、乘积闭合的分支估计为 0，
  靠尝试次序里的真实回调兜底；诱饵重时可能被同额 3 次尝试截断。
- 分类仅两层、同条件不可复用；需三层或同条件再分（如零支再细分）
  的命题超出本轮能力（三分模式部分覆盖零支）。
- `logic_time` 只记最外层行动墙钟；内层行动的切片仍受外层切片约束，
  但逐行动时间账在 records 中不可见（仅终局总量）。
- 局部工具与普通路高度重叠：discovery 开且未挂起时基本等同 off
  （测试中 local 多为 unknown/not_triggered），其独立价值只在
  discovery 关/挂起的直连组合。
- `_logic_attempts` 对非纯普通原子叶的 And/Or 直接跳过；Exists 内层
  析取靠既有 witness 路径，logic 只在体搜索失败后以挂起状态进入，
  分支内 discovery 原子层仍被挂起抑制。

## 文件摘要（SHA-256）

- `descent/qlogic.py` af7671e7c54530f45f749bc3cfc4d1fb7fc02c29ac0208aec8c8fa48faebe706（新增）
- `descent/qsearch.py` df86bc3a0d01b3ea29b7113bbe907b2254d47cd6a59264dbcb7053cf6aad2348（四模式接口+搜索插入）
- `tests/test_qlogic.py` 798a07114cf8e09680a5df5d5f38bceb4ef12d88e473197bf52bf1054ebb185b（新增）
- `results/directions/logic-dev/run_dev.py` 7b34f7a8a17fb44504020b230ea489496e3173e4fac95890818efd5b8e6c8cdf（新增）
- `results/directions/logic-dev/results.json` dbb2ef0227ee80e4810a2b240b7dcf3002ad545ee2063be7dd63263ccaa2f1d2（新增，以脚本重跑为准）
- 未改：`qcheck.py e46373a8…`、`qcombine.py be0b86f5…`、`qdirection.py a9ec93bb…`、`qbranch.py 40718098…`（均为 patch 基线摘要）

未提交/未推送/未合并；工作树保持未暂存，patch 基线改动与本轮改动
同处工作树，提交时须由 lead 按上述摘要分离。
