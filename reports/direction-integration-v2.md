# 第二版集成：联合矛盾反证接入 discovery 单一入口

## 基线与边界

- 本树 `pluto/feat/dirportfolio`，基线 `main@8e7ebda`；开工时所列
  9 个冻结源码 SHA 与 `tests/test_qproject.py` 均逐一核对一致
  （`qproject.py=0c4215ff…` 本次未改）。
- 额外只读原型补丁 `conflict-v1.patch`
  （SHA256 `93f4f4a0…b88a1524`，已校验）。临时在系统临时目录
  `git archive main` 后应用该补丁检查原型：其基座是 main 单独树
  （对 main+discovery-v1 有 2/5 hunk 冲突，故手工适配接入，
  从未用原型覆盖当前 `qsearch.py`）。
- 本次仅改 `descent/qsearch.py`，新增 `descent/qconflict.py`、
  `tests/test_discovery_conflict.py`、本报告。未改旧测试、可信
  核验器、白名单、冻结表与既有调度/冻结补丁；无新 CLI 开关，
  无第二套预算。未提交 Git。

## 接入设计

- `qconflict.py` 算法与已复核原型逐项一致（仅多出 meta 的
  `cut_formulas/gamma_len` 归因字段与说明文字）：保留精确语义
  （同一 env 池顺序、同一有序无条件工具池序列——逐叶局部池在前、
  全局池在后、域事实全局共用、容量与提前消耗/异常拒绝口径）；
  复用既有 `lemma_cone.solve_cone`、`qcheck._Verifier/_tree_instance`
  与 `_truth`，不另建核验器或搜索器。仅新增 meta 字段
  `cut_formulas/gamma_len` 供终局归因复核。
- 调用门控（在 `prove` 尾部、全部既有回退之后）：仅
  `discovery=True`、普通证明与旧反例/树反例/legacy 回退均失败、
  仍有总时间、原预算非显式小额（`_explicit_small`）且主搜索未被
  超时/核验失败阻断时运行；截止为 `min(总截止, 现在+2 秒)`，
  不重置任何累计计数或总时限。已解或关闭时不引入新默认工作
  （`stats['conflict']` 保持 not_started/disabled）。
- `discovery_compose=False`：保留单条件+同一环境/工具池局部闭合
  （含平方），仅禁止联合（joint=False）。
- 终局归因：候选先经原题 `qcheck.verify(qrep=False)` 重放；
  通过后还须由证书树实际 cut 公式与证据 `ref` 反推使用条件
  并与锥解 meta 一致（`_conflict_actual_used`），才记
  `used_conditions/found`。不以删一项仍通过之类的事后推断归因。

## discovery_omit（单一研究消融参数）

`qsearch.prove(..., discovery_omit=None)` 为唯一新增参数；
不传时全开单一入口、默认行为不变。允许值与效果：

| 值 | 效果 |
|---|---|
| `None` | 全开（受 discovery/compose 门控） |
| `'project'` | 仅关嵌套必要性检查（qproject 调度） |
| `'conflict'` | 仅关整个联合反证 |
| `'conflict_joint'` | 仅禁多条件同时使用（平方保留） |
| `'conflict_squares'` | 仅禁附加平方（联合保留） |

非 None 要求 `discovery=True`、`discovery_compose=True` 且不与
`qrep=True` 混用；错值/类型/门控冲突均明确拒绝
（`拒绝：discovery_omit …`，`stats.conflict.reason='rejected'`，
先于 time_budget 等校验）。旧 `discovery+qrep` 拒绝保持原样。
关闭状态在 `stats.conflict`（omit/joint/squares）与
`stats.discovery.omit` 中明确记录。

## 实测（自拟小例，证书均原题复验）

- 联合线性：`∃x≥2∧x≤1` 全开 disproved（used [0,1]、linear）；
  omit_joint/compose=False 未解，omit_conflict 未解且零尝试。
- 平方单条件：`∃x. x²+x+1≤0` 全开/omit_joint/compose=False 均
  disproved（used [0]、squares）；omit_squares 未解。
- 分数/严格/子集选择、正域事实、多参数（自然域 a,b）、显式
  ∀、蕴含前件（env_attempts=1、combos_seen=4）、改名、附加无关
  条件、等式型均按原型预期 disproved 且归因一致。
- 保留：兼容真题 proved 且 conflict 未尝试；旧多层树反例
  （modulus）与 legacy env 反例优先于联合路线；显式小预算
  blocked；非原子正文 inapplicable；调度链例在 omit='project'
  时回到未解、omit='conflict' 时调度仍证（互不串扰）。
- 归因/篡改：单条件证书恰 1 cut+1 ref、联合证书 2 cut+2 ref；
  伪 env、改 cut 公式、改证据 ref 均被核验器拒绝。

## 验证命令与结果

- `python3 -B -m unittest tests.test_discovery_conflict` → 24 OK
  （含可控时钟回归：锥求解返回后越时、终局核验中越时均拒绝迟到
  候选并记 deadline；端到端边界测试以受控时钟拨定终局核验返回
  时刻——全局截止与冲突子截止两种情形下，略早于截止均接纳且
  证书在时钟外独立重放通过，略迟均丢弃、无归因、已付计数保留）。
- `python3 -B -m unittest tests.test_qproject tests.test_qdiscovery
  tests.test_direction_fallback tests.test_order_cover
  tests.test_qbranch tests.test_qcombine` → 187 OK。
- `python3 -B -m unittest tests.test_quantified tests.test_qjoint
  tests.test_qrefute tests.test_qpromotion tests.test_qspecialize
  tests.test_qspecialize_kernel` → 123 OK。
- CLI 冲突与解决：`exists y. y>a and y<b`（given `b<=a`，
  --discover）原被旧测试期望为 UNKNOWN，现被联合反证正确判为
  已核验反例（used [0,1]，CLI 退出 0 并写证书）。解决方式是
  最小更新该测试：原精确例保留为新增端到端反例检查（断言真实
  输出/退出码、原域 real、proof 存在、verify 子命令通过、新进程
  `qcheck(qrep=False)` 通过，并检查错域与篡改 env 拒绝、默认
  无 --discover 时仍 UNKNOWN）；原 UNKNOWN 不落证书测试改用
  经确认仍未知的四参数普通输入（联合反证参数上限外 inapplicable、
  旧搜索亦无证明），断言退出 1、不宣称已解、不写文件。
  `python3 -B -m unittest tests.test_discovery_cli` → 21 OK。

## 边界与风险

- 适用面沿用原型有界口径：参数 ≤3、存在层 1–6、原子叶 ≤8、
  env 组合 ≤1024、树尝试 ≤48、锥枢轴总量 ≤512（单次 ≤128）、
  生成列 ≤64、单项式 ≤160、平方底 ≤20；超出即 inapplicable 或
  限额退出（reason 留真值，不冒充反例）。
- 无确认可行 env（普通搜索侧）绝不以启发式判真假：联合反证的
  每个 env 均须 given 地面为真且实例经 `_tree_instance` 构造，
  末端矛盾由锥解+逐节点核验+整树核验+原题重放四重把关；
  调度侧无可行点保留旧搜索的纪律未改（qproject 未改动）。
- 2 秒时间片仍在同一总截止内：总时间紧张时旧路径优先，
  conflict 可能只得到不足的时间片（deadline 记账）。
- 硬截止复查：子截止恒为 `min(总截止, 开始+2 秒)`；锥求解返回后、
  解码后、每次局部核验前后、整树核验后、生成返回时、调用方终局
  核验返回后均复查，逾时即丢弃迟到候选（记 `deadline`，已付
  cone/pivot 计数保留，不记 found/used，主搜索原失败原因不被
  覆盖）。这是有界步骤间的协作检查，不声称操作系统级硬中断；
  单步耗时由既有容量上限约束。

## 文件 SHA256

- `descent/qsearch.py` `329d64160bc797d905072fe20ceb887e09070925baa54875654b47adaafef422`
- `descent/qconflict.py` `495ae52a25d77c7a28dc5066ed8ffd09c230f7281c355e23b5176c206012a4e5`
- `tests/test_discovery_conflict.py` `2b0d311d608f0c557af19877633db202f740ec792addf0405cc37c4a1e249fd7`
- `tests/test_discovery_cli.py` `1ac9d96c8736742d5c41a905a5ffdd063ca58deb929d00930cca1be11cc1f865`
- `descent/qproject.py`（未改）`0c4215ff8dd4c1715e9611c5a633008d857d9a567cf40ec9d55237ac1c5fd978`
