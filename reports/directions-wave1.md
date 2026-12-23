# 首轮自主规划实验归档与可重放验收

基线 `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`，分支 `pluto/feat/autoplan`。
本轮只归档首轮结果、测量器与三份源代码补丁，并更新 `STATE.md`；
`descent/`、默认入口与既有约定未改，默认搜索仍为基线。

## 结论先行

- 四组封存集（A/B 各 24 题、C 20 题、D 24 题）与开发集基线产物已原样
  复制归档，逐文件散列与源文件一致（215 个复制文件，0 不一致）；
  原始 `trial/score/manifest/summary` 中的绝对路径仅作历史现场记录，
  本报告的复验方式全部使用相对路径。
- 形式计数：A、B 各从基线 14 解增至 16 解（均新增 2 个 PROVED，
  0 误判）；C 无新增且有 1 个真实回归（4 → 3 证明）；D 从 0 解增至
  1 个 PROVED。详见下表与各组原报告。
- 本树独立验收：从基线干净重装三份补丁后，`descent` 合并散列分别与
  首轮目标快照一致；对应新增测试全部通过；分类补丁树
  `frozen.verify_frozen('.')` 返回 `[]`；归档的全部正式证书
  （A/B/C/D 与开发集基线，共 149 份，含 PROVED 与 DISPROVED）
  在相应重装内核上以原题 `qcheck.verify(..., qrep=False)` 重放
  149/149 通过，且题面域、前提与目标逐项一致（0 不一致）。
- 测量器反向补丁已核实：归档的 v3 测量器（SHA-256
  `b70f25de0eea7e58c683ddf4727c2d616dbd65d8bd908823f5303f88b6d32cee`）
  分别经 `v3-to-v1`、`v3-to-v2` 补丁可复原首轮 A/B/C 组与 D 组
  实际使用的测量器散列（见「复验方式」）。

## 输入与键散列核对

| 组 | 题面文件 SHA-256 | 键 SHA-256 |
|---|---|---|
| A | `96e599cc98e53e941de7a8e892792f5a2759ed5863ad4dfc36baf3fde5ce357c` | `57a548a9fb957f38ab6ff91c4a3f7ba436d0f0f113fea7fb048aaf9550ac580a` |
| B | `8f444a1ccd8dcac1b05e692607e0dbb7bc9f9ba351db53ef742d3ccf98a6ae65` | `ff1df1d36592f94778f0fcdfcabd36f777b6145076ed5172fea488641c4914d9` |
| C | `4df43267bb43299b76e7d5ebd5e67f56c2c8cdd064230220a75013749a5dc19c` | `197fbb6030979504b08caf82280062a5e5a826faf85611121941af70b17bc281` |
| D | `580a67c17b050ce26375d53f29ea7e0dc5a02025814b8e9343a8b4d227732615` | `f99200db9e89ed72ff66bb49056e0071a57043d95305c1c04b56473ae82d148b` |

各组 `sealed_*_manifest.json` 与题面、键一并原样归档。
开发集题面与基线 5s 产物见 `benchmarks/dir_development.json` 与
`results/directions/development/default-5s/`。

## 初始假设与设计分工

共同假设是：保持原题与精确核验不变，由搜索器生成中间命题、分类
分支或复合换元，再由既有可信规则组合闭合，并以独立重放为准；
生成候选的启发式排序不冒充已证，未核验候选无推理权。

- 人工/模型设计的是候选生成器、排序与预算上限，以及三条路线的
  接口开关：方向中间事实（`cut` 组合）、序分类分裂、复合抽象
  （低维单位、全称引理与非负残差）。
- 程序在运行时自主做的是：按当前目标与前提生成候选、逐项核验、
  选择并试切、回溯、记录最终证书中实际使用的节点。报告中的
  「使用」口径是最终证书节点与生成记录的实际求交，失败分支的
  探索不计入使用。
- 可信新规则 `order_cover` 与自主组合不是同一类东西：前者是
  核验端规则，只从目标析取叶重算符号覆盖（覆盖成立才有推理权，
  不负责提出分裂或选择中间事实）；后者是搜索侧在既有规则上
  自主生成、选择并组合中间事实，真实性由原题证书重放判定。
  两者的增益必须分开计数，不得把「新增核验规则」写成「自主发现」，
  也不得把自主组合写成新规则。

## 真实结果（每题 5 秒、单次运行、库默认计数预算、`qrep=False`）

| 组 | 题数 | 基线 default | 关闭 off | 仅局部 ablation | 开启 on |
|---|---:|---|---|---|---|
| A（方向组合） | 24 | 8 证 / 6 否 / 10 未决 | 同基线 | 同基线 | **10 证 / 6 否 / 8 未决** |
| B（方向组合） | 24 | 8 证 / 6 否 / 10 未决 | 同基线 | 同基线 | **10 证 / 6 否 / 8 未决** |
| C（序分类） | 20 | 4 证 / 16 未决 | 4 证 / 16 未决 | 3 证 / 17 未决 | 3 证 / 17 未决 |
| D（复合抽象） | 24 | 0 解（全未决） | 0 解 | 0 解 | **1 证 / 23 未决** |

- 误判：四组原评分均为 0，正式结论只认重放通过的证书；
  A/B 的已解题与键一致，C 的已证题与键一致且无 DISPROVED，
  D 的唯一已证题与键一致。搜索失败一律记 UNKNOWN，不作
  真假结论。
- A/B：开启完整组合后各新增 2 个 PROVED，且「仅局部动作」
  不解出，说明增益来自组合而非单个局部构造器。排序诊断
  （`reports/directions-ranking.md`，非盲）显示：A 组两个增益例
  在去残差、中性序、逆序下仍解出（排序非必要）；B 组增益
  依赖原序（两个增益例在部分或全部重排下丢失），说明排序
  机制在候选池触顶时才起决定作用，批次间结论不可合并。
- C：正式预算下没有任何证书实际使用分类叶子，开启分裂反而
  使 1 题由已证退为 UNKNOWN；扩预算的非正式诊断能走通分裂
  路径，但不计正式增益，也不能覆盖正式回归。评分接触过键，
  C 只能作冻结回归集，不能再标为盲测。
- D：导引序使 1 题在正式上限内解出，同池朴素序与关闭均未解；
  非正式扩容诊断表明朴素序最终也能找到同一核心，故这是
  上限内的排序/预算增益而非池外新方向。该例与开发例同核心，
  仅算近迁移，不能据单例主张广泛迁移。其余未解题或池耗尽、
  或在上限截断、或域不适用。
- 开发集基线（`default-5s`，22 题）：13 证 / 5 否 / 4 未决；
  开发集只作管线与量级调试，不作正式评分来源。

## 一条程序选出的实际证明（例）

以 A 组开启模式的一份新增证书为例（按证书文件 SHA-256
`eb556cd021b293c74bc25460f2b208cfe589ef6658332faaf6fd8080602625be`
在 `results/directions/trials/a/on/certs/on/` 下定位）：该题在基线、
关闭与仅局部模式均为 UNKNOWN，仅完整组合模式解出；运行记录的
方向统计为候选检查/通过 3/3、最终证书中实际使用 2 条由运行时
选出的中间事实，证书只用既有规则（标准 `cut` 两处及既有
序/原子规则），不含 `order_cover` 叶，并已由基线内核独立重放
通过。这说明该例是程序自主生成与组合中间事实的证据；
`order_cover` 是另一条路线上经审查的可信核验规则（见上节），
本例既不依赖它，也不能用它冒充组合增益。C 组正式结果
（0 增、1 减、无分类叶使用）则说明：有了可信覆盖规则不等于
正式预算下能自主选出可用的分类，覆盖合成仍须由原题证书证明。

## 局限、负结果与后续计划

- A/B 已接触并评分，此后只能作回归集，不得再据此调参或定向补题；
  默认仍保持基线，是否保留任何路线须另以未参与开发的新题验证。
- 方向路线的排序增益批次异质（A 存活、B 丢失），残差排序的
  一般性未定；候选检查/试切上限、节点与见证预算仍是主要瓶颈。
- 分类路线在正式预算下试错成本不可承受，且开启后有真实回归，
  在解决预算分工前不启用。
- 抽象路线正式增益仅 1 例且属近迁移，多数题在求解上限截断或
  池耗尽；任意多项式泛化仍为 UNKNOWN。
- 第 10 题不作为本轮开发目标；第二轮评估与新盲测仍待完成，
  须另行封存，不得用已评分的四组结果反向调参。
- 后续集成（由他人负责）应逐条决定三份补丁中哪些机制进入默认
  路径，并用未见题复验迁移与回归；本轮补丁不改变默认行为。

## 复验方式（相对路径，在本树根目录执行）

三份补丁均为基线之上的 `-U0` 统一差异，只含源代码与相应新增
测试；用 `patch -p1` 应用（本机验收即以此成功重装并核对散列）：

```bash
BASE=bb901e245fb03c52ed1dd4b73ad8a2d57221bfae
TMP=$(mktemp -d)
sha256sum benchmarks/direction_benchmark.py benchmarks/dir_sealed_*.json
for NAME in directions cases abstract; do
  D=$TMP/$NAME; mkdir -p $D
  git archive $BASE | tar -x -C $D
  patch -p1 -d $D < results/directions/repro/$NAME-patch.patch
done
(cd $TMP/directions && python3 -B -m unittest tests.test_qdirection)
(cd $TMP/cases && python3 -B -m unittest tests.test_qsplit)
(cd $TMP/cases && python3 -B -c "from descent.frozen import verify_frozen; assert verify_frozen('.') == []")
(cd $TMP/abstract && python3 -B -m unittest tests.test_qabstract)
```

证书重放（在对应重装树内执行；`GROUP/CERTDIR` 按组替换，
A/B 用 directions 树、C 用 cases 树、D 用 abstract 树，
每组四种模式的保存证书都要重放）：

```bash
python3 -B - <<'PY'
import json, pathlib
from descent.qcheck import verify
# GROUP 与 SEALED 按组替换，如 a / benchmarks/dir_sealed_a.json
probs = {p["case_id"]: p for p in json.loads(pathlib.Path("benchmarks/dir_sealed_GROUP.json").read_text())}
ok = total = 0
for mode in ("default", "off", "ablation", "on"):
    for cf in sorted(pathlib.Path("results/directions/trials/GROUP", mode, "certs").rglob("*.proof.json")):
        p = probs[cf.name[:-len(".proof.json")]]
        given = "\n".join(p["given"]) if isinstance(p["given"], list) else p["given"]
        total += 1
        ok += verify(p["goal"], json.loads(cf.read_text()), given, p["domain"], qrep=False) is True
print(ok, "/", total)
PY
```

期望：重装后各树 `descent` 合并散列分别为
方向 `172ca8a8d1195a0eedf0edbb5ae768b6534a0b5a98d8406e76b3d54a611adec3`、
分类 `a63b5cce75bccb689349a4691941572a5d45ec1a61d7c5863859343384188e62`、
抽象 `108214adbabda1d2ab95829d6ca6245034092ccc8b02faf1313c21a36e383501`
（亦见各组 `summary.json` 的目标快照）；证书重放 A/B/C/D
加开发集基线共 149/149。测量器反向核对：

```bash
mkdir -p $TMP/measurer/benchmarks
cp benchmarks/direction_benchmark.py $TMP/measurer/benchmarks/
patch -p1 -d $TMP/measurer < results/directions/repro/v3-to-v1.patch
sha256sum $TMP/measurer/benchmarks/direction_benchmark.py
# 期望 b2a490a032c409a2df587f692b52822dbb5a131ed7d35da7582188230fbeea0e
# v3-to-v2.patch 同理，期望 30504fb00f59c65dfe80ced50d01a7cd9b6a8e6730a7615cdc0872fb19f498db
git diff --check
```

## 存量风险与体积

- 归档原件一字未改：后续若做格式整理，必须另行生成派生件，
  不得回写 `trials/`、`sealed_*` 与各组报告原文。
- 原始记录中的绝对路径是历史现场信息，离开原树后应按上节的
  相对路径复验重新定位，不得据此路径读取其他工作树。
- 三份补丁只覆盖源文件与新增测试，不含报告与运行数据；
  数据体积主要来自各组 `summary.json` 与诊断文件。
  归档新增文件共 220 个（含本报告与三份补丁），约 5.5 MB，
  其中结果数据约 5.2 MB；新建文本已以 `git diff --check`
  检查，无格式冲突报告项。
