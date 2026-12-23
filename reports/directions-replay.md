# 第一版引擎冻结补丁与重放说明（初始说明）

本文件只说明如何从旧共同基线干净重现本次受测引擎树，
不包含任何测量结果。重装说明只涵盖快照，最新数据见
各组报告；本轮未运行引擎、测试或任何正式/回归组。

## 基线版本区分

- 补丁基线（原快照头版本）：
  `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`。
- 实际受测的当前主干头版本：
  `8e7ebda59e489cab8f50604bdd6e88010f3e5e87`。该版本相对
  上述基线只有 `RESEARCH.md` 文档不同；两版的
  `descent` Git 树摘要同为
  `b398471d0a69228daf47b84db274e80ec3ad2328`，
  `benchmarks` Git 树摘要同为
  `2cdf7946133637fe305242c7114d4e2667807c4d`。
  因此本补丁以 bb901 为基线生成，不改变受测树的代码内容。

自动发现功能与预设表示法路线均默认关闭、相互独立；
但 discovery-v1 的 `qsearch` 在默认反例路径上还包含
扩展回退与多层全称枚举修正，与独立基线版本有实质差别，
复现须用本补丁锁定的整棵快照，不得以基线搜索器替代。
重现一棵树不等于运行测量，两者分开记述。

## 补丁范围

补丁文件：`results/directions/repro/discovery-v1.patch`
（相对路径的 `-U0` 统一差异，304310 字节，SHA-256
`1302128a2e94c56812e754afe7eba35c82bb68dc7b0e45c3e3b0cc8c7b47f71a`）。
共 14 个文件：8 个引擎文件与 6 份直接对应的新测试。
不含 `README.md`、个人路径或其它在途报告。

引擎文件原样 SHA-256（基线 111 文件中修改 5 个、新增
3 个）：

| 文件 | SHA-256 |
|---|---|
| `descent/__main__.py` | `e4d23d280325ee31df9da51d90928633a05279c045782411181d8648dccbd169` |
| `descent/qsearch.py` | `e5838680f52b71fc928dd776919c37baecf5a6eb64ddad689d649c9e44af19af` |
| `descent/qcheck.py` | `e46373a81e74fc69245c7215ed80147b292c40d9561dc983dfafdce41fcaffb8` |
| `descent/whitelist.py` | `a43253040ef7acbead0a28476a883facbc8747bfa0688dc5181a6e9ab35cb447` |
| `descent/frozen.py` | `271cb16c85045001847fd255a897645b60b6d94534c0319ec739d0e7c0fd8e48` |
| `descent/qcombine.py` | `be0b86f562303b4fae700e87c4f3e2ea0abb54bb2c9a4abe57d5edf79deb75a1` |
| `descent/qdirection.py` | `a9ec93bbae637584f6ee628401b602c41ad359bf54780f56918fa3a2aae870b7` |
| `descent/qbranch.py` | `407180986b9957221e056096ab7967df0847f3216ddecb31dd5da3c43b123fc3` |

整棵 `descent` 快照：114 个 `.py` 文件，合并散列
（对按相对路径排序的 `path + sha256` 条目做
`sha256(json.dumps(entries, sort_keys=True, separators=(",", ":")))`）
为 `8e273bf79a25faad5629118d359eb253a78b73e196feb1d850d42ab935008efc`，
与前几轮目标快照同一口径。

六份新测试原样 SHA-256：

| 文件 | SHA-256 |
|---|---|
| `tests/test_qbranch.py` | `9ae7d2e884d55da78246b2aa0ec89155b5f29f99a6183cda74aaa64a33a93587` |
| `tests/test_qcombine.py` | `2d8db008a2240805340119275673acf0d962218608025edd3ba2ca1dc3e08ecd` |
| `tests/test_qdiscovery.py` | `b4e586254311088506e18297a01fff03c9b018040b343546b74d2cd06ec755bd` |
| `tests/test_order_cover.py` | `a87eca5fb5c84ca2b573b72c39b52b8e2ad03d29842d58f4ba8694a2353997ab` |
| `tests/test_discovery_cli.py` | `3885f53d6a1159bd2b1c670136732fd4bcef08da797ad208c1cc26c5c0d42927` |
| `tests/test_direction_fallback.py` | `fb4f65083ece3f592116dc68c02db8759c25d4168045782e1f7d14af814f0c48` |

六份测试按同一条目口径的合并散列为
`963e6777d63d7f853a945fc56f446f127e7f52f23c0d547aceb25c77a03f9cc4`。

## 已核实（临时干净副本，未运行引擎）

在本树根目录之外以 `git archive` 取得 bb901 干净副本，
用 `patch -p1` 应用补丁后：14 个文件逐字节与冻结原件
一致；整树合并散列与六份测试合并散列均与上表一致；
可选的 `descent.frozen.verify_frozen('.')` 返回 `[]`。
未在本工作区直接打补丁，未跑测试与计时。

## 复现命令（相对路径，在本仓库根目录执行）

```bash
BASE=bb901e245fb03c52ed1dd4b73ad8a2d57221bfae
TMP=$(mktemp -d)
mkdir -p $TMP/rebuilt
git archive $BASE | tar -x -C $TMP/rebuilt
patch -p1 -d $TMP/rebuilt < results/directions/repro/discovery-v1.patch
sha256sum $TMP/rebuilt/descent/__main__.py $TMP/rebuilt/descent/qsearch.py \
  $TMP/rebuilt/descent/qcheck.py $TMP/rebuilt/descent/whitelist.py \
  $TMP/rebuilt/descent/frozen.py $TMP/rebuilt/descent/qcombine.py \
  $TMP/rebuilt/descent/qdirection.py $TMP/rebuilt/descent/qbranch.py
(cd $TMP/rebuilt && python3 -B - <<'PY'
import hashlib, json, pathlib
def sha(p): return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
entries = [{"path": p.relative_to(".").as_posix(), "sha256": sha(p)} for p in sorted(pathlib.Path("descent").rglob("*.py"))]
print(len(entries), hashlib.sha256(json.dumps(entries, sort_keys=True, separators=(",", ":")).encode()).hexdigest())
PY
)
(cd $TMP/rebuilt && python3 -B -c "from descent.frozen import verify_frozen; assert verify_frozen('.') == []")
```

期望整树输出以 `114 8e273bf7…` 开头且与上表合并散列
完全相同，8 个文件散列与上表逐个相同。

后续组别结果归档时，只需引用本补丁与上述散列锁定受测树，
不必重建其它工作树；测量命令与结果见各组报告，不写进
本重装说明。

## 版本与重建索引（新增 construct / conflict 原型）

两条研究原型都以同一旧基线
`bb901e245fb03c52ed1dd4b73ad8a2d57221bfae` 为起点，
只作隔离测量：两条独立策略的成绩不可相加，它们的原型
测试、结果与报告将在评分后另行归档，不在本索引中。

| 补丁 | 相对基线的文件 | 整棵 `descent` 合并散列（112 文件） |
|---|---|---|
| `results/directions/repro/discovery-v1.patch` | 见上文 8 引擎文件与 6 测试 | `8e273bf79a25faad5629118d359eb253a78b73e196feb1d850d42ab935008efc`（114 文件） |
| `results/directions/repro/construct-v1.patch` | `descent/qconstruct.py`（新）、`descent/qsearch.py`、`tests/test_qconstruct.py`（新） | `6b2483136fbd6e91934c616d998570bc8dfd75d6a3d15fcdc4bd440d52d89332` |
| `results/directions/repro/conflict-v1.patch` | `descent/qconflict.py`（新）、`descent/qsearch.py`、`tests/test_qconflict.py`（新） | `e16288a2e03803557221b7325607aa47c3dfae958dc7c5151c987a04370d86c3` |

已在干净临时副本以 `patch -p1` 重装核对：两份补丁的
列示文件均与授权源逐字节一致；两棵源树及重装树的可信
文件（`descent/qcheck.py`、`descent/whitelist.py`、
`descent/frozen.py`）与基线逐字节相同；重装后
`frozen.verify_frozen('.')` 返回 `[]`。未运行搜索器。

```bash
for NAME in construct conflict; do
  mkdir -p $TMP/$NAME
  git archive $BASE | tar -x -C $TMP/$NAME
  patch -p1 -d $TMP/$NAME < results/directions/repro/$NAME-v1.patch
  (cd $TMP/$NAME && python3 -B -c "from descent.frozen import verify_frozen; assert verify_frozen('.') == []")
done
sha256sum $TMP/construct/descent/qconstruct.py $TMP/construct/descent/qsearch.py \
  $TMP/conflict/descent/qconflict.py $TMP/conflict/descent/qsearch.py
# construct: qconstruct 532b6bce…, qsearch 8feae0e1…
# conflict:  qconflict 8c6f3d01…, qsearch d45dfba9…
```

整棵合并散列用上文同一片段在各自重装目录内运行
（期望分别得到上表两值，计数为 112）。

## logic 实验树（叠加在 discovery-v1 之上）

`results/directions/repro/logic-v1.patch` 是在已核实的
`discovery-v1.patch` 应用之后再应用的 `-U0` 差异
（SHA-256
`a3791a992976f75a62390a5050f1c7535a7eb02a90f9844e0fcf183ffa9c5308`），
只含 `descent/qlogic.py`（新）、`descent/qsearch.py` 与
`tests/test_qlogic.py`（新）。配套报告为
`reports/direction-logic.md`、`direction-logic-r2.md` 与
`direction-logic-r3.md`，开发记录在
`results/directions/logic-dev/`；多轮历史以 r3 为准
（r3 已明确：局部原子尝试计入本层已付数、单列记录，
不进入分支全局计数，分支本层计数不可跨层加总为树合计；
本说明不改动旧报告口径）。

已在系统临时目录从
`main@8e7ebda59e489cab8f50604bdd6e88010f3e5e87` 的干净
归档依次应用两份补丁核对：9 份受测源码与
`tests/test_qlogic.py` 逐字节一致，整棵 `descent`
115 个文件合并散列与源树一致，为
`6a9a94ba1c6e60c02a35810f349306de38db7cdf343066a23b92c58d16f7919c`；
可信文件 `qcheck.py`、`whitelist.py`、`frozen.py`
与 discovery-v1 一致，`verify_frozen` 返回 `[]`。
未运行搜索器。

```bash
MAIN=8e7ebda59e489cab8f50604bdd6e88010f3e5e87
mkdir -p $TMP/logic
git archive $MAIN | tar -x -C $TMP/logic
patch -p1 -d $TMP/logic < results/directions/repro/discovery-v1.patch
patch -p1 -d $TMP/logic < results/directions/repro/logic-v1.patch
sha256sum $TMP/logic/descent/qlogic.py $TMP/logic/descent/qsearch.py \
  $TMP/logic/tests/test_qlogic.py
(cd $TMP/logic && python3 -B -c "from descent.frozen import verify_frozen; assert verify_frozen('.') == []")
```

整棵合并散列用上文同一片段在 `$TMP/logic` 内运行，
期望计数 115 且得到上表散列。

## K 组与测量器 v8（索引）

K 组正式测量（v7 测量器冻结记录）与普通入口补充的
完整结果、重放范围和可移植命令见
[第四轮报告](directions-wave4.md)；其四棵受测树
（基线、discovery、construct、conflict）分别由上文与
原型节的既有补丁从 bb901 重装得到。测量器归档已升级
至 v8 并保留到 v1 的完整恢复链，K 组正式记录不追溯
改写。construct 与 conflict 的开发记录只作开发档案，
不与正式测量混计。测量器现已升级至 v9（完整恢复链
保持），M 组结果与相对命令见
[第四轮报告](directions-wave4.md) 的 M 节；
M 的受测树由 discovery-v1 再叠加 logic-v1 得到。
三补丁叠加树在公开 K 上的集成验证另见
[portfolio-regression](../results/directions/portfolio-regression/REPORT.md)，
与调度回归和首版执行树分开、只作验证。

## schedule 实验树（叠加在 discovery-v1 之上）

`results/directions/repro/schedule-v1.patch` 是在已核实的
`discovery-v1.patch` 之后再应用的 `-U0` 差异
（SHA-256
`ff9a4d72378cab34d137a0ac55fd250f5d45d9b1edbca5989796aee4803184cd`），
只含 `descent/qproject.py`（新）、`descent/qsearch.py` 与
`tests/test_qproject.py`（新）；配套清单
`results/directions/repro/schedule-v1.json`、报告
`reports/direction-scheduling.md` 与自拟开发记录
`results/directions/schedule-dev/` 已原样归档（开发记录
不是正式测量）。

已在系统临时目录从
`main@8e7ebda59e489cab8f50604bdd6e88010f3e5e87` 的干净
归档依次应用两份补丁核对：9 份受测源码与
`tests/test_qproject.py` 逐字节一致；按通用测量器惯例
对 `descent/*.py` 计算的整目录合并散列为
`dcf54b373a7df75b93b23495dfc68aa257fb528153be32ce3a21790511cc96ae`
（115 个 `.py` 文件，与源树一致；这不是清单中
「全部普通文件」的另一口径摘要）；可信文件
`qcheck.py`、`whitelist.py`、`frozen.py` 与 discovery-v1
一致，`verify_frozen` 返回 `[]`。注意窄量子预算下仍可能
退化（报告记录有量词子预算仅余一个节点也触发边界情形
的记账例），不得笼统称调度无损。未运行搜索器。

```bash
MAIN=8e7ebda59e489cab8f50604bdd6e88010f3e5e87
mkdir -p $TMP/schedule
git archive $MAIN | tar -x -C $TMP/schedule
patch -p1 -d $TMP/schedule < results/directions/repro/discovery-v1.patch
patch -p1 -d $TMP/schedule < results/directions/repro/schedule-v1.patch
sha256sum $TMP/schedule/descent/qproject.py $TMP/schedule/descent/qsearch.py \
  $TMP/schedule/tests/test_qproject.py
(cd $TMP/schedule && python3 -B -c "from descent.frozen import verify_frozen; assert verify_frozen('.') == []")
```

整棵 `.py` 合并散列用上文同一片段在 `$TMP/schedule`
内运行，期望计数 115 且得到上表散列。

## portfolio 组合候选（叠加在 discovery + schedule 之上）

`results/directions/repro/portfolio-v1.patch` 是在已核实的
`discovery-v1.patch` 与 `schedule-v1.patch` 之后再应用的
`-U0` 差异（SHA-256
`dae0a6e8a36c18229cf5353d5d2f4b6402f5c37c0dc627cadec869578eac4002`），
只含 `descent/qconflict.py`（新）、
`descent/qsearch.py`、`tests/test_discovery_cli.py` 与
`tests/test_discovery_conflict.py`（新）；配套报告为
`reports/direction-integration-v2.md`，已原样归档。

已在系统临时目录从
`main@8e7ebda59e489cab8f50604bdd6e88010f3e5e87` 的干净
归档依次应用三份补丁核对：10 份受测源码与两份测试逐字节
一致；整棵 `descent/*.py` 合并散列为
`8a1363ce1a105dca7c7765c8e8d412296ea1a7f8693f0785428d55cdcb2c1b88`
（116 个文件，与源树一致）；`qcheck.py`、`whitelist.py`、
`frozen.py` 与 discovery-v1 无变化，`verify_frozen` 返回
`[]`。新联合反证使一例旧 CLI 的 UNKNOWN 用例现可核验
反证：原例保留为反证验证，未决不写文件的契约改以另一
合法未决输入测试。全部新实测此后独立归档，本说明不含
任何测量结果，也未运行搜索器。

```bash
mkdir -p $TMP/portfolio
git archive 8e7ebda59e489cab8f50604bdd6e88010f3e5e87 | tar -x -C $TMP/portfolio
patch -p1 -d $TMP/portfolio < results/directions/repro/discovery-v1.patch
patch -p1 -d $TMP/portfolio < results/directions/repro/schedule-v1.patch
patch -p1 -d $TMP/portfolio < results/directions/repro/portfolio-v1.patch
sha256sum $TMP/portfolio/descent/qconflict.py $TMP/portfolio/descent/qsearch.py \
  $TMP/portfolio/tests/test_discovery_cli.py $TMP/portfolio/tests/test_discovery_conflict.py
(cd $TMP/portfolio && python3 -B -c "from descent.frozen import verify_frozen; assert verify_frozen('.') == []")
sha256sum results/directions/repro/portfolio-v1.patch
```

## vanish 实验树（直接叠加在主干基线之上）

`results/directions/repro/vanish-v1.patch` 是从主干
`main@8e7ebda59e489cab8f50604bdd6e88010f3e5e87` 干净版本
生成的 `-U0` 差异（SHA-256
`ba5e2e56f8cf94a996583836c3b27d2ea75bbf993c2848d22ba2f86919a01810`），
只含 `descent/qvanish.py`（新）、`descent/qsearch.py` 与
`tests/test_qvanish.py`（新）；它不叠加在 discovery 之上，
与上文两条原型分开记述、成绩不得相加。配套报告为
`reports/direction-vanish.md`，开发脚本与三版结果在
`results/directions/vanish-dev/`（已排除缓存与临时文件）：
其中 `results-v2.json` 才是最终版本，另两份是弱参数化与
预算不一致的历史运行，只作溯源。对照增强后暂无独有
收益，本索引不预写任何正式成绩。

已在系统临时目录核对：补丁应用后 3 个列示文件与授权源
逐字节一致；按测量器相同口径的整目录 `.py` 合并散列为
`9f65491701c61952b683a562a6fef288bd13c55b8e2fd64cbda7edd93a914966`
（112 个文件，与源树一致）；可信文件
`qcheck.py`、`whitelist.py`、`frozen.py` 与主干基线逐字节
相同，`verify_frozen` 返回 `[]`。未运行任何测试或搜索。

```bash
mkdir -p $TMP/vanish
git archive 8e7ebda59e489cab8f50604bdd6e88010f3e5e87 | tar -x -C $TMP/vanish
patch -p1 -d $TMP/vanish < results/directions/repro/vanish-v1.patch
sha256sum $TMP/vanish/descent/qvanish.py $TMP/vanish/descent/qsearch.py \
  $TMP/vanish/tests/test_qvanish.py
(cd $TMP/vanish && python3 -B -c "from descent.frozen import verify_frozen; assert verify_frozen('.') == []")
```

## deadline 诊断快照（独立版本，未启用）

`results/directions/repro/deadline-v1.patch` 是从主干
`main@8e7ebda59e489cab8f50604bdd6e88010f3e5e87` 干净版本
生成的 `-U0` 差异（SHA-256
`55ba25983cdcff4a58e6d774fce405dba827999cf6e89f8a474ed03d28e2f3ec`），
只含 `descent/proofengine.py` 与新增的
`tests/test_circuit_deadline.py`；配套报告为
`reports/direction-deadline.md`（已原样归档）。
这是时限诊断的单独版本、未启用，不是原正式测量的
主干，也未预写任何未测效果；是否并入源码另定。

已在系统临时目录核对：补丁应用后两文件与授权源逐字节
一致；按测量器相同口径的整目录 `.py` 合并散列为
`4c98137da1c8c811324022ac624aba3ac841f060ea2687d89d61076a69d4565d`
（111 个文件，与源树一致）；可信文件 `qcheck.py`、
`whitelist.py`、`frozen.py` 与主干基线逐字节相同。
注意冻结登记未随诊断补丁更新，`verify_frozen` 会列出
`descent/proofengine.py`，故该树不能冒充已冻结内核。
未运行求解器或测试。

```bash
mkdir -p $TMP/deadline
git archive 8e7ebda59e489cab8f50604bdd6e88010f3e5e87 | tar -x -C $TMP/deadline
patch -p1 -d $TMP/deadline < results/directions/repro/deadline-v1.patch
sha256sum $TMP/deadline/descent/proofengine.py $TMP/deadline/tests/test_circuit_deadline.py
# 期望 fbf30c92…（proofengine）、9dd183a3…（test_circuit_deadline）
```

## circuit 修正包（基于 1.7.1 冻结版，与 deadline-only 快照不同）

`results/directions/repro/circuit-v1.patch` 是从主干
`main@8e7ebda59e489cab8f50604bdd6e88010f3e5e87` 干净版本
直接生成的 `-U0` 差异（SHA-256
`44dc66bf824aebced0b8a21a3961677230f3cdf12a2d55b22ace1316323eb1c3`），
只含 `descent/proofengine.py`、`descent/frozen.py` 与新增的
`tests/test_circuit_deadline.py`；配套报告
`reports/direction-circuit.md` 已原样归档（源文件后更名，
内容与源报告逐字一致），既有 deadline-only 补丁与原时限
报告保持不变。本修正包基于 1.7：除已归档的截止检查外，
还包含残差更新符号一行修复，并把冻结版本升至
`nt-kernel/quantified-1.7.1`；时间检查只止损、不产生新
证明，残差符号修复使搜索维护与核验端一致的不变量，
两项影响分开表述，未经复测不预写实际解题结论。

已在系统临时目录核对：补丁应用后三文件与授权源逐字节
一致；按测量器相同口径的整目录 `.py` 合并散列为
`b763c398f2d2d1c09d015cd2b302fd8f62345d4f83bba8c351eeec7e53afc5ff`
（111 个文件，与源树一致）；真实核验器
`descent/proofcheck.py` 与主干基线逐字节相同，
`proofengine.py` 仍在冻结清单中，`verify_frozen` 返回
`[]`。未运行求解器或测试。

```bash
mkdir -p $TMP/circuit
git archive 8e7ebda59e489cab8f50604bdd6e88010f3e5e87 | tar -x -C $TMP/circuit
patch -p1 -d $TMP/circuit < results/directions/repro/circuit-v1.patch
sha256sum $TMP/circuit/descent/proofengine.py $TMP/circuit/descent/frozen.py \
  $TMP/circuit/tests/test_circuit_deadline.py
(cd $TMP/circuit && python3 -B -c "from descent.frozen import verify_frozen; assert verify_frozen('.') == []")
```
