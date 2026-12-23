# 四平方和正式入口集成（qrep 适配）报告

状态：本地 API/CLI 与独立进程复核通过；封存时归档状态为待独立复核
（`proved_local_pending_independent_review`，见
`results/four/kernel-summary.json` 原样保留），其后独立复核已通过
（屏蔽 5 个搜索模块重放、专项 88/88、相关 138/138），主证书现按
已独立验收引用（解读见 [`four-squares.md`](four-squares.md)）。工作树
`/Users/pluto/math-fourkernel`（分支 `pluto/feat/fourkernel`，基于本地
`main` `05eb3fe03234dcae9624783ffca613bd5765a88a`），当时改动未暂存、未提交。

## 第10题原串（主目标，禁止改写）

- 来源：`benchmarks/witness_benchmark.py:50-53`，`MAIN_PROBLEMS` 中 `id==10`
  （`case_id=main-10`，拉格朗日四平方和定理）。
- 原串：`goal="exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n"`，
  `given=[]`，`domain="natural"`。不加 `forall n`、不改逗号绑定语法；
  项目正常入口经 `qformula.prepare` 隐含全称化后得到 wrapped 全称 AST。
- 显式改写版（`forall n: exists a,b,c,d: ...`）仅另列为
  `results/four/kernel-explicit-{api,cli}.json`，不顶替主证书。

## 适配设计（最小透明容器，不新增数学推理）

- 核验端 `descent/qcheck.py:246` `_r_qrep_goal`：仅顶层（`depth==0`）、
  自然数域、全称头部（剥顶层蕴含后须 `ForAll`）才分派；显式调用
  `qrep_check.verify_goal(goal, list(gamma), domain, cert)`，传入核验器
  实际在证的 wrapped AST 与 given 上下文，绝不传 cert 内嵌自报；
  `verify(weights, cert)` 不作主入口。开关 `qrep`（`qcheck.py:766-767`）
  与 `descent_rules` 严格独立，`False`/非 bool 均拒绝；老证书无此规则、
  行为不变。
- 搜索端 `descent/qsearch.py:1690,1960-2031`：`prove(..., qrep=True,
  qrep_budget=None)` 补救路线（主搜索与既有补救之后），门禁依次为禁用、
  无剩余时间、非自然数域、非全称、显式小预算；由 wrapped AST 经
  `parse_universal_goal_ast` 抽权重后调用快照
  `qrep_search.discover(weights, goal_ast=wrapped, given_ast=list(gamma),
  domain, request='all_rep_nat', time_budget_s=<片>, stats=...)`，候选包为
  `qrep_goal` 节点并经 `qcheck.verify(qrep=...)` 复核才可 `proved`；
  失败仅 `UNKNOWN`，不构成反例。模块缺失/`TypeError` fail-closed 记
  `unavailable:*`。
- 白名单 `descent/whitelist.py:30` 起逐节点登记（容器本身仅组织，内层
  每条规则独立计级；`rules_used` 对 `qrep_goal` 展开内层规则名）：
  `compose_fact` E0（双线性恒等式逐系数）、`collision_fact` E2（素数整除+
  差分因式单射+鸽巢+阈值见证）、`balance_fact` E2（仅 `qbalance_bound`：
  对称最小余数、正定界、`k∤n` 排除全半/`u=0`）、`mul_closed` E0、
  `div_quotient` E2（对角/反对称重算+整数商）、`k_not_dvd_prime` E2
  （素数定义）、`const_rep`/`zero_rep` E0（见证直接重算）、
  `sign_return` E1（逐坐标绝对值，平方与正权）、
  `embed_nat/int/prime` E0（逐项权重相等+单射+维数递减）。
  其中 `strict_descent` E2：`deps` 须逐项绑定
  `balance_bound(W)+div_quotient(W)+k_not_dvd_prime`（良序严格递降）；
  `prime_rep` E2：须绑定 `collision_all(W)+strict_descent(W)`，对 `k`
  强归纳；`all_rep_int` E2：须绑定
  `rep_const(W,0)+rep_const(W,1)+prime_rep_int(W)+mul_closed(W)`，对自然
  数 `n` 强归纳（见证为整数向量）。三条均逐项绑定前提、无黑盒整图规则。

## 快照同步与冻结

- `qrep_{search,check}.py` 于 #87 同步自 `/Users/pluto/math-fourproof/descent/`
  最新冻结版（#86：内嵌 AST 规范重编码严检、叶搜索零时限守卫、
  `all_rep_int` 论域说明）；六个叶依赖与来源逐文件哈希一致，未改动快照。
- 哈希（SHA-256）：`qrep_search.py`
  `0745bf3823ee9dfd31bcea005d938d975738c1943523247ab238b2525082378c`；
  `qrep_check.py`
  `3374a2c25a53e2575b5e136c63fd6e851a2ca3ba2752664986643f2c15c031fb`；
  `qcompose_{check,search}.py`
  `36913f2b…/ceec89d0…`、`qcollision_{check,search}.py`
  `fa00d7f8…/1f121b76…`、`qbalance_{check,search}.py`
  `1ea51625…/e2bec5e3…`（全文见 `results/four/kernel-summary.json`）。
- 冻结 `descent/frozen.py:89`：`KERNEL_VERSION='nt-kernel/qrep-graph-1.4'`；
  `KERNEL_FILES` 新增仅可信核验端四件（`qcompose_check`、
  `qcollision_check`、`qbalance_check`、`qrep_check`），同步
  `whitelist/qcheck` 哈希；搜索快照不入可信闭包。理由见 `frozen.py`
  解冻条与本报告。

## 验证（实际运行）

- `python3 -m unittest tests.test_qrep_kernel tests.test_frozen
  tests.test_quantified`：49 项 OK（3.6s）。覆盖：原串 API 主证书
  （goal/given/domain 与冻结条目逐字相等）、`verify_goal` 直调、JSON
  往返、原串 `qrep=False` 双端消融、改写版另列、九类篡改拒绝（缺
  balance 叶、篡改 compose B/collision 阈值/balance 界、实例证书冒充
  通用界、请求降格、跨形式权重、嵌套调用、题面篡改）、错误
  given/domain 拒绝、交叉项/同名绑定变量/权重 `2,1,1,1` 诚实 UNKNOWN、
  CLI prove→verify 与篡改拒绝、独立进程复核（不导入搜索模块）。
- `python3 -m unittest tests.test_whitelist tests.test_qinvsearch
  tests.test_qrecsearch`：86 项 OK；`frozen.verify_frozen('.')==[]`。
- API（原串、默认调用）`proved`，图 12 节点：
  `zero_rep,const_rep,collision_fact,balance_fact,compose_fact,
  div_quotient,k_not_dvd_prime,strict_descent,prime_rep,mul_closed,
  all_rep_int,sign_return`，`request=all_rep_nat`、`weights=[1,1,1,1]`。

## 可独立重放证据

- `results/four/kernel-api.json`、`results/four/kernel-cli.json`：主证书
  （原串）。`results/four/kernel-explicit-{api,cli}.json`：显式改写版另列。
  `results/four/kernel-summary.json`：原串条目、节点/依赖、全部文件哈希。
- 复现：
  `python3 -m descent prove 'exists a: exists b: exists c: exists d:
  a^2+b^2+c^2+d^2=n' --domain natural --proof results/four/kernel-cli.json`
  与 `python3 -m descent verify '<原串>' results/four/kernel-cli.json
  --domain natural`（均退出码 0）。

## #94 终验缺陷修订

- `prime_multiple_collision`（qcollision 嵌套证书的 `rule` 字段）已在
  `whitelist.py` 登记为 E2 并写明 pair 族适用条件（见登记条）；反测对
  实际主证书断言 `rules_used` 全部有级别（无 UNKNOWN）。
- `qsearch.prove` 权重门禁：形状抽取后经共用
  `qrep_check.validate_weights`（维数 1..6）窄捕获 `ValueError`，超界记
  `inapplicable:weights_not_supported(dim=N):...` 安全跳过，不宽泛吞错。
  端到端回归：7 见证变量 UNKNOWN 且不抛错；6 维边界（全 1 权重）经嵌入
  路线 PROVED 并独立复核。
- 同步 `whitelist` 冻结哈希（`f409ddf2…`）；重新生成的原串/显式 API 与
  CLI 四证书与修订前 SHA-256 逐一相同（见 `kernel-summary.json`）。
  复跑：`test_qrep_kernel+test_frozen+test_quantified+test_whitelist`
  55 项 OK；`qrep=False` API 消融保持，未扩展 CLI。

## 未解决风险

- CLI `--disable` 尚不能切换 `qrep`（`__main__`/`ALL_RULES` 不在本任务
  改动面）；真实消融开关为 API 双端 `qrep` 参数，`descent_rules` 不代开/
  代关。`discover` 的 `capabilities` 未经 `prove` 转发。`qrep_budget`
  以 `time_budget_s` 片传入，叶级时限由快照内部守卫。上述均待 lead
  决定是否扩面；上述风险不改变已验收主证书在其适用范围内的结论，
  表述边界以 [`four-squares.md`](four-squares.md) 为准。
