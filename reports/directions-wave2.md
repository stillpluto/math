# 第二轮 E/F 组归档与可重放验收

基线 `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`，分支 `pluto/feat/autoplan`。
本轮只新增 E/F 两组封存资料、choice 与 synthesis 两份源代码补丁、
本报告及 `STATE.md` 的阶段说明；未改既有引擎（`descent/`）、测试、
测量器、第一轮补丁与第一轮测量。当前交付树尚在集成前，另有并行
工作，暂未提交；本任务未对默认行为作任何宣称。

## 结论先行

- E 组（24 题）：`on` 为 **6 证 / 0 否 / 18 未决**；基线为
  3 证 / 2 否 / 19 未决。已解决数净 +1，但开启组装后丢失基线的
  2 个反证。引导相对仅局部模式有 2 项真分类增量，然而相同分类
  证书在第一代 `previous` 中已经存在，故第二代分类新增为 0；
  第二代唯一新增是 1 项局部见证增益（无引导与仅局部同样解出，
  不计分类）。
- F 组（24 题）：六种模式 **144 条记录全部 UNKNOWN**，无正式
  证书（重放分母为 0），无增解、无丢失、无错误结论。按预固定
  标准，双事实组合创新未获证实；UNKNOWN 不等于证伪。
- 本树独立验收：两份新补丁与第一轮 `previous` 补丁均从干净基线
  重装后与首轮/次轮目标快照一致；定向测试通过；各重装树
  `frozen.verify_frozen('.')` 均返回 `[]`；E 组全部 31 份正式
  证书按各自产生树独立重放 31/31 通过，F 组无证书可重放；
  E/F 共 288 条测量记录的题面域、前提与目标逐项一致（0 不一致）。
- G 组（20 对基题 + 等价扰动，见下节；与 E/F 分开计数）：
  全部 130 条已解证书在原题经基线内核独立重放
  130/130 通过，无 `order_cover` 证书。

## 版本区分（不得混记）

每题 5 秒、单次运行、库默认整数预算、`qrep=False`；
下表合并散列为各组 `summary.json` 的目标快照：

| 组 | 模式 | 产生树 | `descent` 合并散列 | 补丁 |
|---|---|---|---|---|
| E | default | 基线 | `7b24aac7…b12`（111 文件） | 无 |
| E | previous | 第一代分类 | `a63b5cce…e62`（112 文件） | `cases-patch.patch`（第一轮） |
| E | off/local/ablation/on | 第二代 choice | `716e9a17…470a`（112 文件） | `choice-patch.patch`（本轮） |
| F | default | 基线 | `7b24aac7…b12`（111 文件） | 无 |
| F | previous | 第一代抽象 | `108214ad…501`（112 文件） | `abstract-patch.patch`（第一轮） |
| F | off/local/ablation/on | 第二代 synthesis | `07209559…a8694`（113 文件） | `synthesis-patch.patch`（本轮） |

完整合并散列见下方复验命令的期望值。`order_cover` 证书只能在
含该规则的第一代/第二代树重放；F 组记录中该规则出现 0 次。

## 输入与键散列核对

| 组 | 题面文件 SHA-256 | 键 SHA-256 |
|---|---|---|
| E | `b7ec1d321b977d12c7439e59a0278d0187826bb4acf252d967a6fa1155dad310` | `caf5b2a34b5b0648642779d2a7bbd5631d598a37c0376274f9151e4d7d38848a` |
| F | `f8931608462a0c6a5ad258fbc3cbae7330b4481833b344016ef19deb0f767838` | `31b0f6c7e632ee3f1f1a549525ec356fdb18af2559435b634518f1db091f4016` |

各组 `sealed_*_manifest.json` 与题面、键一并原样归档；
`results/directions/synthesis-dev/` 仅含开发运行脚本与开发结果
两文件，已检查无绝对路径或临时目录依赖（原样复制，不作正式
评分来源）。

## E 组真实结果与归因

| 模式 | PROVED | DISPROVED | UNKNOWN | 对键正确 |
|---|---:|---:|---:|---:|
| default / off | 3 | 2 | 19 | 5 |
| local | 4 | 2 | 18 | 6 |
| ablation | 4 | 0 | 20 | 4 |
| **on** | **6** | **0** | **18** | **6** |
| previous | 5 | 0 | 19 | 5 |

- 相对基线/关闭：`on` 新增 3 个证明，同时丢失 2 个反证，
  净已解决 +1。基线 3 个证明在六模式全部保留，无证明退化。
- 归因严格分开：其中 1 项是仅局部见证增益（仅局部、无引导与
  开启的证书相同且无 `order_cover`，与分类和排序无关）；
  另 2 项是真分类增益（实际使用 `order_cover`、分支见证与
  证明义务不同、无引导未解）。但这 2 项的分类证书与第一代
  `previous` 逐字相同，所以只能记为分类路线有效，**不能记为
  第二代相对第一代的分类新增**；第二代对第一代的唯一新增
  是上述局部见证项。
- 阻断级负结果：启用组装的三组（`on`/`ablation`/`previous`）
  都丢失基线反证，负例层由 2/8 降为 0/8；机理证据是组装
  尝试共享并耗尽见证预算。合入默认前必须先解决组装与反例
  搜索的预算争用。另有残余等式候选大面积占用预算却基本
  不能闭合分支，须节流而非以「提出高分候选」计收益。

## F 组真实结果、回落与待修问题

六模式全部 UNKNOWN（无证书、无错误结论），任意两组对照均为
0 差异。以下三类必须分开，不得混淆原始结果、事后修复与
未来新重测：

1. **原始正式结果**：本批 24 题在 5 秒与共享求解上限下双事实
   组合未获证实。内部失败以共享上限截断为主（非墙钟超时），
   合成候选未进入可核验证明。
2. **回落与结构性限制（原始记录内）**：实数域案例被结构性
   排除；反例路线因入口形状不适用而从未尝试（假值命题无
   反例搜索）；合成仅尝试恰两条事实，筛选与残差深度有限。
   这些是本批实现级限制，不改变全 UNKNOWN 的原始判定，
   也不能由失败反推「需要第三条事实」。
3. **待修与未来重测**：放宽共享上限、扩大事实数或修正入口
   形状后是否增解，目前均未知；任何修复后的新测量必须另行
   封存、另行计数，不得回写或覆盖本批原始结果。开发运行器中
   的旧单事实回落修复属于开发阶段证据，不纳入 F 组正式计数。

## G 组（基题 + 等价扰动，20 对计）

G 与扰动版是同一批 20 对命题的两个侧面，必须按对计分，
不得按 40 道独立题合并计数。版本区分如下（完整合并散列
见复验命令）：`default` 为基线（111 文件，合并散列
`7b24aac7…b12`）；`previous` 为第一代方向树（112 文件，
`172ca8a8…ec3`，复用第一轮 `directions-patch.patch` 重装核对）；
`off`/`ablation`/`on` 为修订版 plan 树（112 文件，
`3489a9ef…8c97`，本轮 `plan-patch.patch`）。

| 模式 | 基题侧答对 | 扰动侧答对 | 双侧答对（对） | 单侧答对（对） |
|---|---:|---:|---:|---:|
| default / off / ablation | 12/20 | 12/20 | 12 | 0 |
| previous / on（修订） | 15/20 | 14/20 | 14 | 1 |

- 相对基线/关闭/仅局部：完整组合新增 3 对双侧组合成功，
  且第一代 `previous` 对这 3 对同样成功。故按对计真实
  增益为 3 对，但**不能称修订版比上一版有新增**：修订
  `on` 与 `previous` 的 40 侧状态逐侧完全相同（无新增、
  无丢失），仅一对扰动侧的第二条已用事实不同、来源类别
  不变。200 条记录、130 条已解记录均无误判。
- 唯一单侧丢失是扰动版的一例反证：开启方向后在 5 秒上限
  时间用尽为 UNKNOWN（第一代同样如此；关闭模式可解出），
  属相对关闭/基线的稳定退步，不是修订版新引入，但使
  「开销受控、无稳定退步」不成立。总墙钟随开启明显上升
  （基题侧约为关闭的 2.6 倍、扰动侧约为 1.8 倍，依原
  报告各批记录总和；不同批次负载不完全可比）。
- 本树核实：`plan-patch.patch` 从干净基线重装后合并散列
  与 G 组目标快照一致，`tests.test_qdirection` 与新增的
  `tests.test_qplan` 均通过；全部 130 条已解证书（基题与
  扰动两套、五种模式）均在原题上经**基线内核**
  `qcheck.verify(..., qrep=False)` 重放通过（130/130），
  无需分类树例外；200 条测量记录的题面域、前提与目标
  逐项一致（0 不一致）。
- G 题面与键散列：基题
  `9974481c62d0a008f1fd46a6c93f3de21489c8bd07859f711f26a6ca9f7cacbc`、
  扰动版 `2289868dd1575a77c0912bd74f5da3b32bb69a80ec2f9707cf9d7dd4074b85e1`、
  键 `632781d8fcce318fef4fd6f6e1670281438c42463b574a5eaae7802b7ce9438a`；
  键与清单文件原样归档于 `results/directions/sealed_g_*`。

G 组基线重放命令（在本树根目录执行，先按下方复验方式
重装出 `$TMP/baseline`）：

```bash
TMP_B=$TMP/baseline python3 -B - <<'PY'
import json, os, pathlib, sys
sys.path.insert(0, os.environ["TMP_B"])
from descent.qcheck import verify
ok = total = 0
for batch, sealed in (("g", "benchmarks/dir_sealed_g.json"),
                      ("g_variant", "benchmarks/dir_sealed_g_variant.json")):
    probs = {p["case_id"]: p for p in json.loads(pathlib.Path(sealed).read_text())}
    for mode in ("default", "previous", "off", "ablation", "on"):
        sub = "on" if mode == "previous" else mode
        for cf in sorted(pathlib.Path(f"results/directions/trials/{batch}/{mode}/certs/{sub}").rglob("*.proof.json")):
            p = probs[cf.name[:-len(".proof.json")]]
            given = "\n".join(p["given"]) if isinstance(p["given"], list) else p["given"]
            total += 1
            ok += verify(p["goal"], json.loads(cf.read_text()), given, p["domain"], qrep=False) is True
print(ok, "/", total)
PY
```

期望输出 `130 / 130`。

## 局限与风险

- E 的分类证书在基线内核不能重放，只能在含 `order_cover`
  的两代树验证（两树该规则实现相同，不构成独立实现）；
  严格「基线内核独立重放」对这 2 项不成立，须单列。
- E 有一题六模式均为 5 秒超时，结论只记预算内 UNKNOWN。
  E 组原始六组为单次测量；串行/改名复验是原报告的干预
  证据，不改变正式计数。
- F 的结论范围限于本批 24 题、5 秒与共享上限；「需超过两条
  事实」保持未决。E/F 已接触评分，此后只能作回归集，
  不得据此调参或定向补题。
- G 的原始各组为单次测量，时间敏感题在不同负载下可能翻转；
  干预敏感只说明该证书依赖被替换节点，不证明数学不可替代。
  前提在对之间有复用（全题无重复），解读结构多样性时须保留
  该限定。
- 本轮补丁只是冻结实现的可重放归档，未决定是否进入默认；
  当前交付树尚在集成前，另有并行工作，暂未提交。

## 复验方式（相对路径，在本树根目录执行）

原始记录中的绝对路径仅是历史现场信息，下方命令全部使用
相对路径，并从干净基线临时重装，禁止在当前工作区直接打补丁：

```bash
BASE=bb901e245fb03c52ed1dd4b73ad8a2d57221bfae
TMP=$(mktemp -d)
sha256sum benchmarks/direction_benchmark.py benchmarks/dir_sealed_e.json benchmarks/dir_sealed_f.json
for NAME in choice synthesis cases abstract plan directions; do
  D=$TMP/$NAME; mkdir -p $D
  git archive $BASE | tar -x -C $D
  patch -p1 -d $D < results/directions/repro/$NAME-patch.patch
done
mkdir -p $TMP/baseline && git archive $BASE | tar -x -C $TMP/baseline
(cd $TMP/choice && python3 -B -m unittest tests.test_qsplit)
(cd $TMP/choice && python3 -B -c "from descent.frozen import verify_frozen; assert verify_frozen('.') == []")
(cd $TMP/synthesis && python3 -B -m unittest tests.test_qabstract tests.test_qsynthesis)
(cd $TMP/plan && python3 -B -m unittest tests.test_qdirection tests.test_qplan)
```

期望重装合并散列：choice
`716e9a172784f088522e92c23e2fa0377372fa0844a2e1d50510969e0daa470a`、
synthesis `072095591184e82d9961fbfcf378aa56c87068040de94750d373a3a25bea8694`、
cases（previous）`a63b5cce75bccb689349a4691941572a5d45ec1a61d7c5863859343384188e62`、
abstract（previous）`108214adbabda1d2ab95829d6ca6245034092ccc8b02faf1313c21a36e383501`；
G 组 plan
`3489a9efca0d4ed37349efb2b48381c89e3f906863cdd6dfe863a37af0288c97`、
G 组 previous（directions）
`172ca8a8d1195a0eedf0edbb5ae768b6534a0b5a98d8406e76b3d54a611adec3`。

证书按产生树重放（在对应重装树内执行；`GROUP/SEALED/MODES`
按组与树替换，模式与其证书子目录同名，`previous` 的证书
子目录为 `on`）：

```bash
python3 -B - <<'PY'
import json, pathlib
from descent.qcheck import verify
probs = {p["case_id"]: p for p in json.loads(pathlib.Path("benchmarks/dir_sealed_GROUP.json").read_text())}
ok = total = 0
for mode in MODES:  # 如 ["off", "local", "ablation", "on"]
    sub = "on" if mode == "previous" else mode
    for cf in sorted(pathlib.Path(f"results/directions/trials/GROUP/{mode}/certs/{sub}").rglob("*.proof.json")):
        p = probs[cf.name[:-len(".proof.json")]]
        given = "\n".join(p["given"]) if isinstance(p["given"], list) else p["given"]
        total += 1
        ok += verify(p["goal"], json.loads(cf.read_text()), given, p["domain"], qrep=False) is True
print(ok, "/", total)
PY
git diff --check
```

期望：E 组 default 5、previous 5、choice 四模式合计 21，
共 31/31；F 组各模式均为 0/0（无正式证书）。

## 存量风险与体积

- 归档原件一字未改；后续整理必须另行生成派生件，不得回写
  `trials/e`、`trials/f`、`sealed_e/f_*` 与各组报告原文。
- E/F/G 三轮复制共 208 个文件约 5.1 MB，新增补丁约 0.3 MB；
  新建文本已以 `git diff --check`（含工作区新增文本的空行
  检查）核对，无格式冲突报告项。合成开发目录原样保留，
  不含绝对临时依赖。
