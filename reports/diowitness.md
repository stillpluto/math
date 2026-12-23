# diowitness：discovery 下通用多项式见证生成

基线：本地 `main=518dd25`。开发树 `/Users/pluto/math-diowitness`
（分支 `pluto/feat/diowitness`，未提交）。未改核验器、可信规则、
白名单与冻结档案；未用预设 qrep、L/P、封存题或固定十题验收，
全部开发例为自拟跨结构题。事后对照脚本
（`math-qmemory/results/qdivision/run_qdivision.py`）仅作逻辑参考，
本实现不依赖该树。

## 改动

- 新增 `descent/qwitness_poly.py`（纯提议模块，不搜索、不计费）：
  - 按符号极性与必然性遍历正文：`And` 两支同必然性，`Or` 分支
    为可选，`Imp` 前件翻转极性，`Not` 翻转极性，量词正文沿用
    外层标记。含前提（gamma/蕴涵前件）、合取与嵌套时，只从
    必需或可选位置、且只含当前见证变量与当前参数的等式提候选；
    前件/否定位置的伪目标等式不提，含内层绑定变量的等式留到
    其自身引入点。
  - 线性式 `A1(params)*v+A0(params)=0`：精确整除得 `-A0/A1`。
    系数多项式可求值为零（如 `x*v+x*y=0` 给 `-y`），此时恒等式
    仍成立；非整除则跳过该等式。零系数、与见证无关、次数>2
    的等式跳过。
  - 二次式 `A2*v^2+A1*v+A0=0`：判别式为多项式平方 `S^2` 时提议
    两根 `(-A1±S)/(2*A2)`，各须精确整除。平方根用分级字典序
    逐项恢复并以 `S*S==判别式` 复核（首项系数取正规范）。
  - 每候选复核代入来源等式为零恒等式、参数作用域与域条件：
    非实数域分数候选须命中 gamma 中 `modulus*w==前提多项式`
    的整除引用，与 `_try_witness` 的引用条件一致。
  - 硬上限：等式项数 64、系数项数 64、参数 8、候选 8、
    必需等式 12/可选 6、单项式长 64。长除每步检查协作截止，
    步数 256、中间项数 128（见下方回归）；平方根恢复步数 96。
- `descent/qsearch.py` 最小挂钩（仅 `_intros` 的 Exists 分支，
  约 35 行）：discovery 时在旧候选池与 qbranch 局部见证之后，
  经既有 `_local_keys` 机制把多项式候选追加进同池；仍有可达
  额度（重算 takeable）且共享时间未耗尽时才生成；子截止取
  `min(共享剩余, 总截止剩余)`，生成耗时计入 `_disc_time`，
  迟到结果整批丢弃且不计 `local_added`。尝试仍走原循环的
  `_try_witness`（每候选扣 1、不得重复到池内已有候选）与
  全义务、域证明及终局 `qcheck`。钩子不捕获 TypeError，生成
  的实现错误直接暴露。默认 `discovery=False` 时
  `witness_candidates` 逐项不变、本模块不被调用。

## 验证（可复现）

    python3 -m unittest tests.test_qwitness_poly -v
    # 30 tests OK（0.07s）

    python3 -m unittest tests.test_qdiscovery tests.test_qjoint \
        tests.test_qbranch tests.test_quantified \
        tests.test_qeuclid_witness tests.test_qcombine -q
    # 207 tests OK

新测试覆盖：参数系数整商与系数可为零、非整除跳过、两根顺序与
域选择、合取/蕴涵后件/双重否定必需、前件/否定伪目标排除、
析取可选、嵌套 Exists/ForAll、其它自由变量排除、分数域引用、
平方根消去例与非平方、截止与大原子、同预算对照、gamma 前提
子目标、嵌套合取中 Exists、高次一元整商、旧成功路径不挤占
（候选数与 discovery 关时一致）、篡改证书拒绝、共享切片计时
与迟到丢弃（受控时钟）、共享帽耗尽不生成、TypeError 不吞。

同预算对照（线性例，关闭 recurrence/invariants 隔离主搜索）：
先以默认预算 discovery 开跑得成功候选数 C，再以同一
`witness_budget=C` 复跑——关时 UNKNOWN、开时 PROVED 且
候选数不超过 C；成功运行默认预算下计数 21（关时 20 且未证）。

长除回归（#19）：`(z*z-a-b-c)*t=` 后接 36 个 z 相乘，
`time_budget=0.03` 时旧实现耗时约 0.075s 变 UNKNOWN。
严格小预算计时仅为本机复现记录（现实现单元子截止 0.01s
内中止返回空、端到端约 0.011s 得 DISPROVED），不进正式
断言；回归改用受控时钟（每步推进下的协作截止数步内返回
None）与无截止步数/项数硬限断言，并以 2s 合理时限做真实
反例重放（DISPROVED 且 `qcheck.verify` 通过）。高次一元
精确整商仍可达。

## 得失与未解决

得：参数系数一次式与判别式为平方的二次式在合取、前提后件
与嵌套子目标中可提议并经原路径证明；旧池/qbranch 优先级、
计费与截止语义不变。

失（有意取舍）：多项式候选排在旧池与 qbranch 局部见证之后，
紧预算下可能达不到（takeable 门控保旧路径优先）；候选与规模
上限会漏掉超限等式；长除序与平方根恢复均为有界启发，失败
只丢候选（有复核、不产伪证）；析取可选候选可能白费已计费
尝试；共享时间帽耗尽（含被原子/分类行动共用）时不生成。

未解决：#17① 的反向复用问题属 split 侧改动，不在本树；
与 split/residue 的 qsearch 改动在 `_intros` 附近可能需要
主树合并时复核。固定十题与封存题验收按任务约束留待冻结后
由主树执行，本报告不作结论。
