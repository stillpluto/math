# 第三轮 H 组归档、测量器 v5 与 agenda 补丁验收

实验归档基线为 `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`。
本报告只描述该基线上的冻结实验快照与本轮归档副本；当前交付树
正在由他人集成引擎，本报告不评价、也不冒称当前工作区
`descent/` 的状态。本轮未触碰任何 `descent/` 代码或非测量器
测试，未改第一至第二轮的原始资料；暂未提交。

## 结论先行

- H 组 32 题：`default`/`off` 均为 2 证 / 8 否 / 22 未决；
  四个候选臂（仅固定池、固定池加反馈、固定池加新叶子、
  完全开启）均为 14 证 / 8 否 / 10 未决，无误判、无结论丢失。
  新增的 12 个已证主要来自固定候选工具配合原生证据组装；
  新叶子独有增解为 0，分阶段反馈独有增解为 0。
- 因此本轮**不把新增量化规则与分阶段反馈计入当前引擎的
  新增能力**，也不宣称整个主干获得全新能力：本批入口仅为
  量化搜索入口，未与主干普通多项式统一入口对照，统一旧
  入口对照须另行进行。
- 测量器归档已由 v3 升级到 v5，旧 v3 向下恢复补丁保持不变；
  实测恢复链可依次复原 v4、v3、v2、v1 的散列（见下）。
- 本树验收：`agenda-patch.patch` 从干净基线重装后与 H 组
  目标快照一致，定向测试通过，冻结清单返回空；H 组全部
  108 份正式证书按产生树在原题重放 108/108 通过。

## H 组结果（32 题，192 条组×题记录）

每题 5 秒、单次运行、库默认整数预算、`qrep=False`：

| 模式 | 产生树 | PROVED | DISPROVED | UNKNOWN |
|---|---|---:|---:|---:|
| default | 基线 | 2 | 8 | 22 |
| off | agenda 实验树 | 2 | 8 | 22 |
| purefixed（仅固定池） | agenda 实验树 | 14 | 8 | 10 |
| local（固定池加反馈） | agenda 实验树 | 14 | 8 | 10 |
| ablation（固定池加新叶子） | agenda 实验树 | 14 | 8 | 10 |
| on（完全开启） | agenda 实验树 | 14 | 8 | 10 |

归因分开记录：

- 固定池增益：相对关闭新增 12 个已证。胜出证书使用的候选
  来自既有基础来源且只用基线既有规则，属于「既有候选生成
  可供量化端使用」，不构成新规则。
- 新量化叶子的单独增益：0 例独有。开启新叶子的两组各有
  3 份证书改用新叶组装，基线内核以未知规则拒绝；同题在
  关新叶子组另有基线可重放的旧规则证书，状态不变。故新叶
  只增加证明对象，不增加解题数，且该部分须单列，不能与
  基线可重放证书混计。
- 分阶段反馈独有增解：0。反馈开启组的胜出全部发生在基础
  阶段（反馈决策之前），定向补充候选无一进入胜出证书；
  反馈的实际效果仅是已解题早退与未解题多耗组合次数。
- 否证不归因：8 个已否在关闭组同样成立。
- 形态限定：本题集结构同质（单原子非负目标等），其中一层
  真题全部未解，跨形态迁移未证实。

独立重放口径：上表全部证书先在各自产生树原题重放
（共 108 份：default 10、off 10、其余四组各 22）。
再以基线内核交叉核验时，default/off 与仅固定池/加反馈的
四臂全部通过，含新叶子的两臂各有 3 份被基线拒绝
（合计基线可重放 102/108）；192 条测量记录的题面域、
前提与目标逐项一致（0 不一致），无误判。

## 测量器升级与恢复链（v1–v5）

本树归档的测量器已升级为 v5（`benchmarks/direction_benchmark.py`
SHA-256 `40d305dd5d4cafa2942354cf93854535f4951c205ba75fcde8d314d6b4a46c0e`，
`tests/test_direction_benchmark.py` 62 项测试通过）。
版本与散列对应：

| 版本 | SHA-256 |
|---|---|
| v1 | `b2a490a032c409a2df587f692b52822dbb5a131ed7d35da7582188230fbeea0e` |
| v2 | `30504fb00f59c65dfe80ced50d01a7cd9b6a8e6730a7615cdc0872fb19f498db` |
| v3 | `b70f25de0eea7e58c683ddf4727c2d616dbd65d8bd908823f5303f88b6d32cee` |
| v4 | `9e45387cdffe6f179c387db818521b71575885098e69eb77103cd4a3b3c9b0f1` |
| v5 | `40d305dd5d4cafa2942354cf93854535f4951c205ba75fcde8d314d6b4a46c0e` |

本轮实测恢复链：v5 经 `v5-to-v4.patch` 得 v4，经
`v4-to-v3.patch` 得 v3；再以原有 `v3-to-v2.patch` /
`v3-to-v1.patch` 分别得 v2 / v1，散列全部与上表一致。
旧 v3 向下补丁未作任何修改。

v5 的入口拒绝守卫（据 `reports/direction-evaluation.md` 第 10 节
与随附测试）：

- 组件支持集不变：仅 `choice`/`synthesis`/`agenda` 支持
  `local`，仅 `agenda` 支持 `purefixed`；新组件
  `separation`/`discovery` 配 `local`/`purefixed` 一律拒绝，
  未知 mode/component 与经控制面自由透传组件参数同样拒绝
  （命令行退出 2、不建输出、不搜索）。
- 测量质量守卫（`classify_worker_result` 唯一接缝）：搜索
  返回未知且原因为精确全角拒绝前缀开头时，该条规范为
  `ERROR` 并单列、整批退出 2；其余拒绝前缀、普通未知原因
  与已证/已否条目分类不变。历史正常组的开发集默认复跑
  与旧版逐题零差异，说明守卫不改变正常测量语义。

## agenda 开发目录的现状说明

`results/directions/agenda-dev/` 原样归档，其中文件名含
`stale` 的两份结果是更早阶段的开发运行，已被同目录
`final` 文件取代，**不得冒称当前结果**；两类文件都只是
开发记录，不参与 H 组正式评分。原开发运行脚本默认引用
原工作树的绝对封存路径，离开原树不可直接运行；本报告的
复验命令改用本树相对路径与临时重装树（必要的移植修正
只写在本报告，不回写原脚本）。

## 复验方式（相对路径，在本树根目录执行）

```bash
BASE=bb901e245fb03c52ed1dd4b73ad8a2d57221bfae
TMP=$(mktemp -d)
sha256sum benchmarks/direction_benchmark.py benchmarks/dir_sealed_h.json
mkdir -p $TMP/agenda $TMP/baseline
git archive $BASE | tar -x -C $TMP/agenda
patch -p1 -d $TMP/agenda < results/directions/repro/agenda-patch.patch
git archive $BASE | tar -x -C $TMP/baseline
(cd $TMP/agenda && python3 -B -m unittest tests.test_qagenda)
(cd $TMP/agenda && python3 -B -c "from descent.frozen import verify_frozen; assert verify_frozen('.') == []")
python3 -B -m unittest tests.test_direction_benchmark
```

期望：重装树 `descent` 合并散列为
`7373dc9262211cb0baba42c3c15e53ea49dbcc29957ccc785b66c9fe9140e6db`
（112 文件）；基线为
`7b24aac7bf100b317693681320ad267c89b8e8f6e3a3c822fde00076c56b9b12`。

证书重放（把下述探针写到临时目录后按产生树分别运行）：

```bash
cat > $TMP/replay_h.py <<'PY'
import json, os, pathlib, sys
sys.path.insert(0, os.environ["TMP_TREE"])
from descent.qcheck import verify
probs = {p["case_id"]: p for p in json.loads(pathlib.Path("benchmarks/dir_sealed_h.json").read_text())}
ok = total = 0
for mode in os.environ["MODES"].split(","):
    for cf in sorted(pathlib.Path(f"results/directions/trials/h/{mode}/certs/{mode}").rglob("*.proof.json")):
        p = probs[cf.name[:-len(".proof.json")]]
        given = "\n".join(p["given"]) if isinstance(p["given"], list) else p["given"]
        total += 1
        try:
            ok += verify(p["goal"], json.loads(cf.read_text()), given, p["domain"], qrep=False) is True
        except ValueError:
            pass  # 基线树下新叶证书按拒绝计数，见下方期望
print(ok, "/", total)
PY
TMP_TREE=$TMP/baseline MODES=default python3 -B $TMP/replay_h.py
TMP_TREE=$TMP/agenda MODES=off,purefixed,local,ablation,on python3 -B $TMP/replay_h.py
```

期望输出 `10 / 10` 与 `98 / 98`（合计 108/108）。
若改在基线树重放后四组，期望 `92 / 98` 通过、6 份含新叶
证书被基线拒绝。

测量器恢复链：

```bash
mkdir -p $TMP/chain/benchmarks
cp benchmarks/direction_benchmark.py $TMP/chain/benchmarks/
patch -p1 -d $TMP/chain < results/directions/repro/v5-to-v4.patch
patch -p1 -d $TMP/chain < results/directions/repro/v4-to-v3.patch
sha256sum $TMP/chain/benchmarks/direction_benchmark.py
# 期望 b70f25de0eea7e58c683ddf4727c2d616dbd65d8bd908823f5303f88b6d32cee
git diff --check
```

## 存量风险与体积

- H 组本轮复制 132 个文件约 2.2 MB（含升级后的测量器三件
  与两份恢复补丁）；`agenda-patch.patch` 约 54 KB。
  新建文本工作区空白检查无冲突；原始报告、键与测量数据
  一字未改，后续整理须另建派生件。
- 本报告与第一至第二轮归档描述的是已冻结的实验快照。
  当前交付树的引擎集成由他人进行中，与本归档的基线快照
  分开陈述；本轮未触碰任何 `descent/` 代码或非测量器测试，
  也未查看后续封存题库。

## 补充更正：H 统一入口官方对照（新增，保留上文历史结论）

上文「统一旧入口对照另行进行」一句已被本补充取代；上文的
量化入口内结论（固定池 +12、新叶独有 0、反馈独有 0）保持
不变。以下官方比对的范围仅限主干普通用户统一入口
`prove_unified`（基线树、5 秒、默认参数、单次冻结运行；
本轮未重跑搜索，只独立重放证书并做集合交叉），详见
`reports/directions-h-reference.md` 与
`results/directions/reference/h/comparison.json`：

| 口径 | 题数 |
|---|---:|
| 普通统一入口已解 | 26（18 证 / 8 否，另 5 未决、1 超时单列） |
| 量化候选四臂各已解 | 22（14 证 / 8 否） |
| 交集 | 21 |
| 普通入口独有 | 5 |
| 量化候选独有 | 1（普通入口超时例外） |
| 并集 | 27 |

H 的 12 例量化新增已证中，普通入口已有 11 例在 5 秒内
解出、0 例为普通 UNKNOWN，另 1 例为普通入口 TIMEOUT
（单列，无证书计入）。因此严格按已解口径量化端无系统
级净新增；计入该超时例外至多 1 例，不能声称系统级新增。

本树核实（复制 32 个文件，与源逐字节一致；对照摘要与
`benchmarks/direction_reference.py` 散列与冻结值相符）：
在干净基线临时重装树中以 `descent.proofcheck.verify`
对 26 份对照证书原题重放 26/26 通过、题面绑定 0 不一致
（证书 `given` 为列表，按换行拼接后比较）；上表集合计数
由本树复算一致。`tests.test_direction_reference` 在本
交付树 21 项通过；在无 `.git` 的归档临时副本中仅一项
关于目标 HEAD 的环境断言失败（临时副本缺仓库元数据），
非代码结论失败。源码集成已由他人接入但尚未验收，本节
不将其描述为已完成。

补充复现（在本树根目录；先由上文命令得到 `$TMP/baseline`
干净基线树，再运行）：

```bash
cat > $TMP/replay_ref.py <<'PY'
import json, os, pathlib, sys
sys.path.insert(0, os.environ["TMP_TREE"])
from descent.proofcheck import verify
probs = {p["case_id"]: p for p in json.loads(pathlib.Path("benchmarks/dir_sealed_h.json").read_text())}
ok = total = mismatch = 0
for cf in sorted(pathlib.Path("results/directions/reference/h/certs").glob("*.proof.json")):
    prob = probs[cf.name[:-len(".proof.json")]]
    cert = json.loads(cf.read_text())
    given = "\n".join(prob["given"]) if isinstance(prob["given"], list) else prob["given"]
    cg = cert.get("given")
    cg = "\n".join(cg) if isinstance(cg, list) else cg
    if cert.get("goal") != prob["goal"] or cert.get("domain") != prob["domain"] or cg != given:
        mismatch += 1
    total += 1
    try:
        r = verify(prob["goal"], cert, given, prob["domain"])
        ok += r is True or (isinstance(r, int) and r >= 0)
    except Exception:
        pass
print(ok, "/", total, "mismatch", mismatch)
PY
TMP_TREE=$TMP/baseline python3 -B $TMP/replay_ref.py
python3 -B -m unittest tests.test_direction_reference
```

期望输出 `26 / 26 mismatch 0`；测试 21 项通过。

## J 组、separation 补丁与测量器 v6（新增）

J 组 28 题的正式测量仍由 v5 测量器产生（旧正式记录继续
按 v5，不追溯改写）；本轮同步的 v6 只升级归档测量器并
保留完整恢复链。separation 原型的反馈独有增解为 0；
本轮工作不把独立分离反馈直接写入生产版。

| J 模式 | 产生树 | PROVED | DISPROVED | UNKNOWN |
|---|---|---:|---:|---:|
| default | 基线 | 1 | 6 | 21 |
| off | separation 实验树 | 1 | 6 | 21 |
| ablation（无反馈） | separation 实验树 | 7 | 6 | 15 |
| on（开启） | separation 实验树 | 7 | 6 | 15 |
| purefixed（强对照） | agenda 树 | 16 | 6 | 6 |

- 开启与固定池（无反馈）计数、状态完全相同：相对关闭多出
  的 6 个已证全部来自共享基础池的首轮闭合，动态反馈独有
  为 0（调制机制细节见原报告；本树只独立重放证书与复算
  集合）。强对照 `purefixed`（agenda 固定池，16 证 / 6 否）
  覆盖开启的全部已证，故该共享池增量也不能称为超过最强
  旧工具；其恢复用第一轮已归档的 `agenda-patch.patch`。
- 普通统一入口对照（基线树，`prove_unified`）：15 证 / 6 否
  （已解 21）。已证集合交叉：开启与普通入口交集 5、仅开启
  有 2（共享基础池首轮结果）、仅普通入口有 10；强对照与
  普通入口交集 13、仅强对照有 3、仅普通入口有 2。普通
  与强对照的已证并集为 18，那是事后组合统计，**不得冒充
  任何一入口的一次运行成绩**。开启相对关闭的 6 例增证中
  4 例普通入口已有，剩余 2 例与强对照重合。
- 本树验收：`separation-patch.patch` 从干净基线重装后合并
  散列为 `77ffe31d37795c6156ad8cb2399b712bc484afb3d03985f6fb000649667bceae`
  （112 文件，与 J 组目标快照一致），`tests.test_qseparate`
  通过，冻结清单返回空。J 五组 62 份正式证书按产生树
  在原题重放 62/62 通过；普通入口对照 21 份证书以
  `proofcheck` 在干净基线树重放 21/21 通过；168 条测量
  记录的题面域、前提与目标 0 不一致；无误判。
- `separation-dev/` 是可观测性勘误之前的早期开发结果，
  勘误后未重测：只作早期开发档案，不得冒称当前结果，
  不参与 J 组正式计数。原报告与原始数据一字未改。

测量器 v6 与恢复链：本树原 v5
（`40d305dd…c0e`）已核对后升级归档至 v6
（`9ce335e5c8def0cd3bdb277babcf1b133c6cd6003997898ed557ece78ceca746`，
`tests.test_direction_benchmark` 68 项通过）。实测
v6→v5→v4→v3 及 v3→v2、v3→v1 的散列全部复原到表中版本
（v5 `40d305dd…`、v4 `9e45387c…`、v3 `b70f25de…`、
v2 `30504fb0…`、v1 `b2a490a0…`）；旧链补丁保持不变。

J 组复现（在本树根目录；干净临时重装，禁止在当前工作区
直接打补丁）：

```bash
BASE=bb901e245fb03c52ed1dd4b73ad8a2d57221bfae
TMP=$(mktemp -d)
for NAME in separation agenda baseline; do mkdir -p $TMP/$NAME; done
git archive $BASE | tar -x -C $TMP/separation
patch -p1 -d $TMP/separation < results/directions/repro/separation-patch.patch
git archive $BASE | tar -x -C $TMP/agenda
patch -p1 -d $TMP/agenda < results/directions/repro/agenda-patch.patch
git archive $BASE | tar -x -C $TMP/baseline
(cd $TMP/separation && python3 -B -m unittest tests.test_qseparate)
python3 -B -m unittest tests.test_direction_benchmark
cat > $TMP/replay_j.py <<'PY'
import json, pathlib, sys
tree = pathlib.Path(sys.argv[1]); root = pathlib.Path(sys.argv[2]); sys.path.insert(0, str(tree))
from descent.qcheck import verify
def load(p): return json.loads(pathlib.Path(p).read_text())
probs = {p["case_id"]: p for p in load(root / "benchmarks/dir_sealed_j.json")}
total = ok = fail = checked = mismatch = 0
for mode in sys.argv[3].split(","):
    s = load(root / f"results/directions/trials/j/{mode}/summary.json")
    for r in list(s["runs"].values())[0]:
        checked += 1; sp = probs.get(r["case_id"]); pr = r.get("problem", {})
        if sp is None or pr.get("given") != sp.get("given") or pr.get("domain") != sp.get("domain") or pr.get("goal") != sp.get("goal"): mismatch += 1
    for cf in sorted((root / f"results/directions/trials/j/{mode}/certs/{mode}").rglob("*.proof.json")):
        prob = probs[cf.name[:-len(".proof.json")]]; cert = load(cf); total += 1
        gv = "\n".join(prob["given"]) if isinstance(prob["given"], list) else prob["given"]
        cg = cert.get("given"); cg = "\n".join(cg) if isinstance(cg, list) else cg
        if cert.get("goal") != prob["goal"] or cert.get("domain") != prob["domain"] or cg != gv: mismatch += 1
        try: ok += verify(prob["goal"], cert, gv, prob["domain"], qrep=False) is True
        except Exception: fail += 1
print(json.dumps({"certs": total, "ok": ok, "fail": fail, "records": checked, "mismatch": mismatch}))
PY
python3 -B $TMP/replay_j.py $TMP/baseline . default
python3 -B $TMP/replay_j.py $TMP/separation . off,ablation,on
python3 -B $TMP/replay_j.py $TMP/agenda . purefixed
mkdir -p $TMP/chain/benchmarks
cp benchmarks/direction_benchmark.py $TMP/chain/benchmarks/
patch -p1 -d $TMP/chain < results/directions/repro/v6-to-v5.patch
sha256sum $TMP/chain/benchmarks/direction_benchmark.py
# 期望 40d305dd5d4cafa2942354cf93854535f4951c205ba75fcde8d314d6b4a46c0e
```

期望三条重放分别输出证书 7/7、33/33、22/22 且
`mismatch` 为 0。普通入口的 21 份对照证书按 H 补充节的
`proofcheck` 方法在基线树重放（证书目录换为
`results/directions/reference/j/certs`，题单换为
`benchmarks/dir_sealed_j.json`，期望 21/21）。

## I 组正式结果（discovery 冻结树，40 题）

I 组以冻结的 discovery-v1 树正式测量（测量器 v7；
候选树合并散列 `8e273bf7…efc`，114 文件）。相对主干与
普通统一入口均为 9 证 6 否、无误判与丢失，候选增量为：

| 模式 | PROVED | DISPROVED | UNKNOWN |
|---|---:|---:|---:|
| 主干 / 普通统一入口 | 9 | 6 | 25 |
| 候选关（off） | 9 | 8 | 23 |
| 仅局部（ablation） | 12 | 8 | 20 |
| 完整（on） | 19 | 8 | 13 |

分层归因（审核更正后口径）：新增 2 例反证来自外层多层
全称枚举的捆绑旧改动，与发现功能分开记账；3 例为直证
（2 例直接平方组合、1 例直接乘积）；7 例使用程序运行时
挑选的乘积中间事实，终局联合原子共 10 个，独立核对的
真实乘积依赖共 18 处——这是同一乘积机制在一个题组内
的多次使用，绝不能算作 7 个独立方法，同源配对还使
10 例增益只剩 7 个模板簇。代表恒等式
`xy−4=(4−x)(4−y)+4(x+y−5)` 中，实际乘积由程序挑选，
没有预设系数或中间式。量化端本组无分类、也无新可信叶
独有收益（新叶子在本组证书中使用 0 例）；普通入口与
量化基线的已证交集为 9 例、普通入口独有已证为 0，
候选的 10 例已证增益与 2 例反证增益普通入口均未解
（即量化与普通基线都未解、由候选解出的贡献部分）；
其同源与近迁移局限见原报告，不外推为跨形态能力。

本树复核（干净临时重装，未运行搜索）：四组冻结摘要与
题单/键散列逐一相符；79 份已声称证书实例（27 份不同
证书散列，两口径分开）按产生树原题重放 79/79 通过；
普通入口 15 份证书 `proofcheck` 重放 15/15 通过
（含其 kind 形证书的 `qcheck` 复核 14/14）；200 条
测量记录与封存题面逐项一致。I 组复现沿用上文 J 节的
重装方法：以 `discovery-v1.patch` 重装候选树、bb901
干净副本作基线树，再把重放脚本的题单与证书目录换为
`benchmarks/dir_sealed_i.json`、`trials/i` 与
`reference/i`（期望四臂 15/17/20/27、普通入口 15/15）。
`STATE.md` 中 106 条公开诊断的最近冻结快照以
`reports/direction-integration.md` 与
`results/directions/integration-regression/REPORT.md`
为准（三臂 38/41/54 证、各 15 否），此前 53 证的较早
快照已更新，不再引用。
