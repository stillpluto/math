# 第四轮 K 组归档与测量器 v8 索引

基线仍为 `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`；
当前主干头 `8e7ebda59e489cab8f50604bdd6e88010f3e5e87` 与基线
只差 `RESEARCH.md` 文档（审查模型说明更换），`descent` 与
`benchmarks` 的 Git 树摘要两版相同，核心源码不变。
第一版发现（discovery-v1）与 construct、conflict 两个隔离
原型分开记述、不得相加成绩；调度受限造成的真实退步单列，
调度后的复测不得冒充原盲测。

## 测量器 v8（与 K 同时归档）

本树测量器已由 v7（`5bbc69db…1594`，已核对）升级到 v8
（`3e0ff6c243b427ca1278640d7840ac4ccf6afba87432883dc05c47d9e929c5e0`，
schema `/9`，仅新增 logic 组件），配套测试与说明同步原样
归档，新增 `results/directions/repro/v8-to-v7.patch`。
实测恢复链 v8→v7→v6→v5→v4→v3 以及 v3→v2、v3→v1 的散列
全部复原；`tests.test_direction_benchmark`（v8 版）75 项
通过。K 组正式测量本身仍按冻结的 v7 记录解释
（各组摘要内登记的测量器散列均为 v7），不追溯改写。

## K 组正式结果（32 题，11 组，v7 测量）

| 树（组） | 证 / 否 / 未决 | 与键一致 | 相对主干差集（按已证侧） |
|---|---:|---:|---|
| 基线树 default | 14 / 1 / 17 | 15 | — |
| discovery 树 discovery | 14 / 1 / 17 | 15 | +2 证、−2 证（净 0） |
| construct 树 off / ablation | 14 / 1 / 17 | 15 | 无变化 |
| construct 树 local / on | 15 / 1 / 16 | 16 | +2 证、−1 证 |
| conflict 树 off / ablation / base | 14 / 1 / 17 | 15 | 无变化 |
| conflict 树 local | 14 / 4 / 14 | 18 | +3 否 |
| conflict 树 on | 14 / 6 / 12 | 20 | +5 否 |

归因以原报告为准，要点如下：

- 构造联合合成有真实增益但只有一个核心机制：相对关闭
  多证 2 题、丢 1 题；附加平方列的作用为 0；独立诊断
  确定两例见证都在旧候选池内，增益是上限内的选择时机，
  不是池外发明。丢失来自共享见证预算耗尽，是调度受限
  的真实退步，不是超时抖动。
- 联合冲突矛盾是另一条独立路线：线性阶段多推翻 3 题，
  再加平方子类多推翻 2 题；单条件各臂在同组题上全部
  未解出。它的增益全在已否侧，与构造的已证增益不得
  相加冒充一次运行的成绩。
- discovery 树有进有退、净值不变：局部见证新增 2 证，
  同时因共享预算内层开销丢失 2 题；分类与组合终局
  使用为 0。晚位见证对同池任何新增开销都有翻转风险，
  后续接入须保留旧路径预算份额。
- 普通统一入口对照与主干 `default` 的已解集合完全相同
  （14 证 1 否）；构造已证与普通入口交集 13、仅构造有
  2、仅普通入口有 1；discovery 与普通入口交集 12、
  双向各异 2。两条路线的并集只是事后组合统计。
- 全部 11 组方向错误为 0；K 组在模板层面有同源重复，
  按独立机制计数远少于按题计数（细节见原报告）。

construct 与 conflict 的开发记录
（`results/directions/construct-dev/`、
`results/directions/conflict-dev/`）及两份开发报告已原样
归档；其中含返工前的开发快照，只是开发记录，不是正式
测量，不得与上表混计。

## 本树核验范围

- 复制校对：K 两套资料、题单/键、v8 测量器三件与逆补丁、
  construct/conflict 报告与开发记录共 226 个文件，与源
  逐字节一致；六份计分件（两报告、score、comparison、
  diagnose.py、diagnosis.json）散列与冻结清单一致。
- 四棵树在干净临时副本从 bb901 重装核对：基线、discovery、
  construct、conflict 的整目录合并散列与各组摘要登记一致。
- 重放：正式证书 175 份按产生树在原题 `qcheck` 重放
  175/175 通过（不同证书散列 31 份）；普通入口补充
  15 份在基线树 `proofcheck` 重放 15/15 通过，其 kind 形
  证书再以 `qcheck(qrep=False)` 复核 15/15 通过；
  384 条测量记录的题面域、前提与目标逐项一致。
  未运行完整求解器评测或全套测试。

## 复现命令（相对路径，在本树根目录执行）

先在临时目录重装四棵树并核对整目录摘要：

```bash
BASE=bb901e245fb03c52ed1dd4b73ad8a2d57221bfae
TMP=$(mktemp -d)
mkdir -p $TMP/baseline $TMP/discovery $TMP/construct $TMP/conflict
for T in baseline discovery construct conflict; do git archive $BASE | tar -x -C $TMP/$T; done
patch -p1 -d $TMP/discovery < results/directions/repro/discovery-v1.patch
patch -p1 -d $TMP/construct < results/directions/repro/construct-v1.patch
patch -p1 -d $TMP/conflict < results/directions/repro/conflict-v1.patch
sha256sum benchmarks/direction_benchmark.py
# 期望 3e0ff6c243b427ca1278640d7840ac4ccf6afba87432883dc05c47d9e929c5e0
```

证书重放脚本（写到临时目录后按产生树运行；普通入口
一行为 `ref` 模式，走 `proofcheck` 加 kind 形 `qcheck`）：

```bash
cat > $TMP/replay_k.py <<'PY'
import json, pathlib, sys
tree = pathlib.Path(sys.argv[1]); root = pathlib.Path(sys.argv[2]); sys.path.insert(0, str(tree))
def load(p): return json.loads(pathlib.Path(p).read_text())
def norm(g): return "\n".join(g) if isinstance(g, list) else g
probs = {p["case_id"]: p for p in load(root / "benchmarks/dir_sealed_k.json")}
mode = sys.argv[3]
if mode == "ref":
    from descent.proofcheck import verify as pv
    from descent.qcheck import verify as qv
    ok = total = kindok = kind = 0
    for cf in sorted((root / "results/directions/reference/k/certs").glob("*.proof.json")):
        prob = probs[cf.name[:-len(".proof.json")]]; cert = load(cf); total += 1
        try:
            r = pv(prob["goal"], cert, norm(prob["given"]), prob["domain"])
            ok += r is True or (isinstance(r, int) and r >= 0)
        except Exception: pass
        proof = cert.get("proof") if isinstance(cert, dict) else None
        if isinstance(proof, dict) and "kind" in proof:
            kind += 1
            try: kindok += qv(prob["goal"], cert, norm(prob["given"]), prob["domain"], qrep=False) is True
            except Exception: pass
    print(f"ref proofcheck {ok}/{total} kind-qcheck {kindok}/{kind}")
else:
    from descent.qcheck import verify
    ok = total = 0
    for m in mode.split(","):
        for cf in sorted((root / f"results/directions/trials/k/{m}/certs").rglob("*.proof.json")):
            prob = probs[cf.name[:-len(".proof.json")]]; total += 1
            try: ok += verify(prob["goal"], load(cf), norm(prob["given"]), prob["domain"], qrep=False) is True
            except Exception: pass
    print(f"{mode}: {ok}/{total}")
PY
python3 -B $TMP/replay_k.py $TMP/baseline . default
python3 -B $TMP/replay_k.py $TMP/discovery . discovery
python3 -B $TMP/replay_k.py $TMP/construct . off,ablation,on,local
python3 -B $TMP/replay_k.py $TMP/conflict . conflict_off,conflict_ablation,conflict_on,conflict_local,conflict_base
python3 -B $TMP/replay_k.py $TMP/baseline . ref
```

期望依次输出 `default: 15/15`、`discovery: 15/15`、
构造四组 `62/62`、冲突五组 `83/83`、
`ref proofcheck 15/15 kind-qcheck 15/15`。

可选诊断（`diagnose.py`，显式输入、不写原归档）：它从
指定的 trials 根寻找摘要，本归档的 `trials/k` 恰含 11 个
受测组目录、无额外组。调用前先按上一步核对四棵重装树
的来源摘要（脚本本身不自动核实四棵源树散列）；散列清单
须用运行时生成的绝对路径逐项列出 11 份摘要、开发集、
a 至 j 十个封存集与两组指定证书，输出写到不存在的临时
新文件：

```bash
mkdir -p $TMP/kdiag
cp results/directions/trials/k/diagnose.py $TMP/kdiag/
sha256sum \
  $PWD/results/directions/trials/k/default/summary.json \
  $PWD/results/directions/trials/k/off/summary.json \
  $PWD/results/directions/trials/k/ablation/summary.json \
  $PWD/results/directions/trials/k/on/summary.json \
  $PWD/results/directions/trials/k/local/summary.json \
  $PWD/results/directions/trials/k/discovery/summary.json \
  $PWD/results/directions/trials/k/conflict_off/summary.json \
  $PWD/results/directions/trials/k/conflict_ablation/summary.json \
  $PWD/results/directions/trials/k/conflict_on/summary.json \
  $PWD/results/directions/trials/k/conflict_local/summary.json \
  $PWD/results/directions/trials/k/conflict_base/summary.json \
  $PWD/benchmarks/dir_development.json \
  $PWD/benchmarks/dir_sealed_a.json $PWD/benchmarks/dir_sealed_b.json \
  $PWD/benchmarks/dir_sealed_c.json $PWD/benchmarks/dir_sealed_d.json \
  $PWD/benchmarks/dir_sealed_e.json $PWD/benchmarks/dir_sealed_f.json \
  $PWD/benchmarks/dir_sealed_g.json $PWD/benchmarks/dir_sealed_h.json \
  $PWD/benchmarks/dir_sealed_i.json $PWD/benchmarks/dir_sealed_j.json \
  $PWD/results/directions/trials/k/on/certs/on/*.json \
  $PWD/results/directions/trials/k/conflict_on/certs/on/*.json \
  > $TMP/kdiag/hashes.txt
python3 -B $TMP/kdiag/diagnose.py \
  --trials-root $PWD/results/directions/trials/k \
  --main-tree $TMP/baseline --constructive-tree $TMP/construct \
  --conflict-tree $TMP/conflict --discovery-tree $TMP/discovery \
  --dev-file $PWD/benchmarks/dir_development.json \
  --hash-file $TMP/kdiag/hashes.txt --out $TMP/kdiag/diagnosis.json \
  --sealed-file $PWD/benchmarks/dir_sealed_a.json \
  --sealed-file $PWD/benchmarks/dir_sealed_b.json \
  --sealed-file $PWD/benchmarks/dir_sealed_c.json \
  --sealed-file $PWD/benchmarks/dir_sealed_d.json \
  --sealed-file $PWD/benchmarks/dir_sealed_e.json \
  --sealed-file $PWD/benchmarks/dir_sealed_f.json \
  --sealed-file $PWD/benchmarks/dir_sealed_g.json \
  --sealed-file $PWD/benchmarks/dir_sealed_h.json \
  --sealed-file $PWD/benchmarks/dir_sealed_i.json \
  --sealed-file $PWD/benchmarks/dir_sealed_j.json
```

该诊断含有限的定向搜索核查，只应由调用者在临时重装树
上自选运行；本轮归档核验未运行它，归档内的
`diagnosis.json` 按冻结散列原样保留。原报告中出现的
临时路径引用只是历史记录，不作为复现依赖。

## 风险

- K 是冻结的单次测量：构造与 discovery 的丢失来自共享
  见证预算的调度挤占，是真实退步；修复调度后的复测必须
  另行封存，不得冒充本次盲测，也不得覆盖本组原始结果。
- 题集模板重复使按题计数高估独立证据；全部结论限于
  5 秒与冻结预算，未解不构成不存在证明的推断。

## M 组（logic 冻结测量，30 题）

M 组以 v8 测量器正式测量（各组摘要登记的测量器散列
均为 v8），本轮同步的 v9 只升级归档测量器（见下）。
有效评分键为 v2（`sealed_m_key_v2.json`），原键与勘误
文件一并原样归档；六份计分件散列与冻结清单一致。

| 模式 | 产生树 | 证 / 否 / 未决 | 与键一致 | 相对主干差集 |
|---|---|---:|---:|---|
| default / 普通统一入口 | 基线 | 1 / 6 / 23 | 7 | — |
| previous（首版 discovery） | discovery | 1 / 9 / 20 | 10 | +3 否 |
| off / local | logic | 1 / 9 / 20 | 10 | 同首版 |
| ablation（固定变体） | logic | 7 / 9 / 14 | 16 | +6 证、+3 否 |
| on（反馈） | logic | 4 / 9 / 17 | 13 | +3 证、+3 否 |

分层归因：多出的 3 份反例来自首版 discovery 捆绑的多层
全称枚举改动，与 logic 本身分开记账。固定变体新增的
6 张原题证明是一个目标驱动覆盖机制（其中 2 例为公共
结论、3 例两侧或多层有实质分支依赖、1 例仅一侧依赖），
不是 6 个发明；反馈排序无独有正例、且同预算比固定
变体少 3 题，未获支持。全部组方向错误为 0。

信任边界双口径：主干 1.7 核验器不认识
`order_cover`，首版 discovery 与 logic 原型的三可信文件
（`qcheck.py`、`whitelist.py`、`frozen.py`）逐字节相同，
同为含该规则的 1.8 内核；故相对首版没有新增可信叶，
可验净增益只在搜索侧固定枚举。相对主干口径，含该新叶
的 9 张证书实例（固定变体 6、反馈 3）基线不可重放。

本树核验（干净临时重装，未运行搜索）：六组正式量化
摘要（default、previous、off、local、ablation、on）与
1 组普通入口摘要共 7 组、210 条记录与题单逐项一致；
66 份正式证书实例按产生树原题重放 66/66 通过（不同
证书散列 19 份，两口径分开，其中基线交叉的分母 49 是
logic 树四臂 off、local、ablation、on 的证书实例数
10+10+16+13，交叉时 40 通过、9 份新叶证书被拒绝）；
普通入口补充 7 份 `proofcheck` 重放 7/7 通过，其
kind 形再以 `qcheck(qrep=False)` 复核 7/7 通过。公开的
调度回归诊断见
[schedule-regression/REPORT.md](../results/directions/schedule-regression/REPORT.md)：
178 个已见输入上完整臂为 93 证 24 否，仅作公开诊断、
不冒充盲测，窄节点/量词预算的已知退化按调度报告记录。
另见 [portfolio-regression/REPORT.md](../results/directions/portfolio-regression/REPORT.md)：
它是在公开 K 上对三补丁叠加树（discovery+schedule+
portfolio）的一次集成运行记录（19 证 6 否、25/25 重放），
只作验证；与仅调度层的 schedule-regression、与当前
工作树的首版（discovery-v1）执行树都不是同一棵树，
不得混作正式成绩或相互替代。

测量器 v9：本树 v8 散列已核对后升级归档至 v9
（`3a282509…7c7`，schema `/10`；v9 新增 vanish 与
portfolio 两类受限组件及相关模式——vanish 含 basis、
portfolio 含五个负消融，两者均不支持 purefixed 等
受限模式，logic 组件属于 v8），
`tests.test_direction_benchmark`（v9 版）82 项通过；
恢复链 v9→v8→v7→v6→v5→v4→v3 以及 v3→v2、v3→v1 的
散列全部复原，旧链不变。K 组正式记录仍按其冻结的
v7、M 组仍按 v8 解释，不把旧版口径说成当前版。

复现命令（相对路径，在本树根目录执行；「重装」先从
`main@8e7ebda…` 归档恢复三棵树并核对整目录摘要，
预期分别为基线 `7b24aac7…`（111）、discovery
`8e273bf7…`（114）、logic
`6a9a94ba1c6e60c02a35810f349306de38db7cdf343066a23b92c58d16f7919c`
（115），均按 `descent/*.py` 口径）：

```bash
MAIN=8e7ebda59e489cab8f50604bdd6e88010f3e5e87
TMP=$(mktemp -d)
mkdir -p $TMP/baseline $TMP/discovery $TMP/logic
for T in baseline discovery logic; do git archive $MAIN | tar -x -C $TMP/$T; done
patch -p1 -d $TMP/discovery < results/directions/repro/discovery-v1.patch
patch -p1 -d $TMP/logic < results/directions/repro/discovery-v1.patch
patch -p1 -d $TMP/logic < results/directions/repro/logic-v1.patch
cat > $TMP/replay_m.py <<'PY'
import json, pathlib, sys
tree = pathlib.Path(sys.argv[1]); root = pathlib.Path(sys.argv[2]); sys.path.insert(0, str(tree))
def load(p): return json.loads(pathlib.Path(p).read_text())
def norm(g): return "\n".join(g) if isinstance(g, list) else g
probs = {p["case_id"]: p for p in load(root / "benchmarks/dir_sealed_m.json")}
mode = sys.argv[3]
if mode == "ref":
    from descent.proofcheck import verify as pv
    from descent.qcheck import verify as qv
    ok = total = kindok = kind = 0
    for cf in sorted((root / "results/directions/reference/m/certs").glob("*.proof.json")):
        prob = probs[cf.name[:-len(".proof.json")]]; cert = load(cf); total += 1
        try:
            r = pv(prob["goal"], cert, norm(prob["given"]), prob["domain"])
            ok += r is True or (isinstance(r, int) and r >= 0)
        except Exception: pass
        proof = cert.get("proof") if isinstance(cert, dict) else None
        if isinstance(proof, dict) and "kind" in proof:
            kind += 1
            try: kindok += qv(prob["goal"], cert, norm(prob["given"]), prob["domain"], qrep=False) is True
            except Exception: pass
    print(f"ref proofcheck {ok}/{total} kind-qcheck {kindok}/{kind}")
else:
    from descent.qcheck import verify
    ok = total = 0
    for m in mode.split(","):
        for cf in sorted((root / f"results/directions/trials/m/{m}/certs").rglob("*.proof.json")):
            prob = probs[cf.name[:-len(".proof.json")]]; total += 1
            try: ok += verify(prob["goal"], load(cf), norm(prob["given"]), prob["domain"], qrep=False) is True
            except Exception: pass
    print(f"{mode}: {ok}/{total}")
PY
python3 -B $TMP/replay_m.py $TMP/baseline . default
python3 -B $TMP/replay_m.py $TMP/discovery . previous
python3 -B $TMP/replay_m.py $TMP/logic . off,local,ablation,on
python3 -B $TMP/replay_m.py $TMP/baseline . ref
```

期望依次输出 `default: 7/7`、`previous: 10/10`、
`off,local,ablation,on: 49/49`、
`ref proofcheck 7/7 kind-qcheck 7/7`。

可选诊断（`diagnose.py`：显式输入、强制散列、输出到
不存在的临时新路径；它含有限的定向核查搜索，只应在
调用者选定时于临时重装树上运行，本轮归档未运行它）。
命令须明确传入预期散列；测量器文件用临时还原出的
v8 版本（本树现行为 v9）：

```bash
mkdir -p $TMP/measurer/benchmarks $TMP/diagparent
cp benchmarks/direction_benchmark.py $TMP/measurer/benchmarks/
patch -p1 -d $TMP/measurer < results/directions/repro/v9-to-v8.patch
python3 -B results/directions/trials/m/diagnose.py \
  --sealed benchmarks/dir_sealed_m.json \
  --key results/directions/sealed_m_key_v2.json \
  --manifest results/directions/trials/m/manifest.json \
  --measurer $TMP/measurer/benchmarks/direction_benchmark.py \
  --expect-measurer-sha256 3e0ff6c243b427ca1278640d7840ac4ccf6afba87432883dc05c47d9e929c5e0 \
  --expect-reference-summary-sha256 49da0ffa87ef96cd96ce22bd8620e548ae0cafe009780c106db2fce95461e921 \
  --expect-input-sha256 d46ccfcece436b4640ed61fea732290b950faafada3c8d2e9a1ed7ea6c527056 \
  --expect-problems-sha256 419f5e3ac81cf53ef9ef8ad5b221eb351723160b5e16da3927b85e91e99cf9f5 \
  --expect-key-sha256 af10c5644ae9bb7a19a2f714edaef6c84a7df2b2c0e5db59d4dc573cd5a17659 \
  --group default=results/directions/trials/m/default/summary.json \
  --group previous=results/directions/trials/m/previous/summary.json \
  --group off=results/directions/trials/m/off/summary.json \
  --group local=results/directions/trials/m/local/summary.json \
  --group ablation=results/directions/trials/m/ablation/summary.json \
  --group on=results/directions/trials/m/on/summary.json \
  --reference-group reference=results/directions/reference/m/summary.json \
  --allow-target $TMP/baseline --allow-target $TMP/logic \
  --allow-target $TMP/discovery --cross-target $TMP/baseline \
  --cross-discovery-target $TMP/discovery \
  --external dev=benchmarks/dir_development.json \
  --external sealed-a=benchmarks/dir_sealed_a.json \
  --external sealed-b=benchmarks/dir_sealed_b.json \
  --external sealed-c=benchmarks/dir_sealed_c.json \
  --external sealed-d=benchmarks/dir_sealed_d.json \
  --external sealed-e=benchmarks/dir_sealed_e.json \
  --external sealed-f=benchmarks/dir_sealed_f.json \
  --external sealed-g=benchmarks/dir_sealed_g.json \
  --external sealed-h=benchmarks/dir_sealed_h.json \
  --external sealed-i=benchmarks/dir_sealed_i.json \
  --external sealed-j=benchmarks/dir_sealed_j.json \
  --external sealed-k=benchmarks/dir_sealed_k.json \
  --diag-arm ablation --diag-arm on --diag-baseline off --diag-repeats 2 \
  --temp-parent $TMP/diagparent --out $TMP/m-diagnosis.json
```

原诊断命令中的临时路径引用只是历史记录，不作为
复现依赖；诊断不得写入本归档的原始文件。
