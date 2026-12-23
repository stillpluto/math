# O 组 vanish 计分（修订版，#194/#199； supersede #172 报告表述）

## 结论先行（更正后）

**冻结单次跨基线差异仍只有 `so-06` 一题；严格可重复整体增益在冻结证据上
尚未验收。** #172 报告把「对冻结证书的核验器重放/改写」误写成搜索可重复，
该表述撤回。新增的诊断层真实搜索（`search_diagnosis.json`，576 跑）结果是：
原题两跑与冻结结果在 144/144 个案例×入口组合上一致；改名变体在全部
冻结已解组合上仍解出；等值缩放变体在 35 个冻结已解组合中解出 28 个、
失败 7 个（见下）。对 `so-06` 本身，八入口×四变体与冻结结论完全一致
（basis/on 四变体全解，其余六入口四变体全未解），但这是诊断层证据，
不升级正式分数、不改写冻结单次测量。

分层不变：静态 ablation 已解 3 题（`so-17/25/28`）单列；basis 同工具
独有 2 题（`so-06`、`so-34`），其中 `so-34` 首版已解不计整体新增；
仅删列独有 0、双开协同独有 0、相对 default 无损失、无伪证。
普通统一入口对照与 TIMEOUT 处理见 `reports/directions-o-reference.md`。

## 对 #172 的更正清单（#193 独立审查）

1. **证据分层更正**：原 `diagnose.py` 的重复/改名/×2 项目全部是对冻结
   证书调用核验器重放（改名保序、缩放时同步改证书权重），且按题/证书/
   目标树去重合并、失败对照未重测。原报告第 5–9、115–122 行的「可重复」
   主张撤回；该层改称「冻结证书重放层」。两份 previous 证书
   （`so-05`、`so-12`）与全部普通证书在该层均未验证缩放，只记不计数。
2. **同形更正**：原「曾遇 0」只对文本签名成立，撤回。展开差式签名下有
   4 题与旧组匹配（见同形节），其中普通独有题 `so-33` 须扣曾遇。
3. **机制更正**：`so-06` 的增益不是新证明原语，而是缩维改变参数化后
   特解在同一枚举中被命中（见归因节，含 #193 的枚举覆盖分析）。
4. 冻结分数、开关与单次结果不变；原始测量文件未动。

## 冻结核验（开键前，与 #172 相同口径）

- 输入/键/清单散列：`ba7aefd3…` / `fb24a3f8…` / `dc2af68d…`（全称见
  diagnosis.json）；测量器 v9 `3a282509…`、`direction_reference.py` `88451591…`。
- 七组 summary 与 reference summary 散列与任务清单逐一匹配；逐文件源快照
  复算一致（主干 111 文件 `8e7ebda5…`、dirnull 112 文件同 HEAD 含新文件、
  discovery 114 文件 `bb901e24…` on/discovery）。288 条原题/域/预算核对通过。
- 参数：default 不传；off=`vanish=False`；ablation=`True,False,False`；
  local=`True,False,True`；basis=`True,True,False`；on=`True,True,True`；
  previous=`discovery=True, discovery_compose=True`。预算均为 5 秒、qrep=False。
- 七组无 ERROR/REJECTED/TIMEOUT（problems 为空、exit 0、无 stderr）；
  reference 的 1 条 TIMEOUT 单列于对照报告。

## 冻结计分

| 组 | PROVED | DISPROVED | UNKNOWN | correct | 分层 1/2/3 |
|---|---:|---:|---:|---:|---|
| default（主干 qsearch） | 0 | 7 | 29 | 7 | 3/2/2 |
| off | 0 | 7 | 29 | 7 | 3/2/2 |
| ablation（静态，双关） | 3 | 7 | 26 | 10 | 5/3/2 |
| local（仅删列） | 3 | 7 | 26 | 10 | 5/3/2 |
| basis（仅缩维） | 5 | 7 | 24 | 12 | 6/3/3 |
| on（双开） | 5 | 7 | 24 | 12 | 6/3/3 |
| previous（首版 discovery） | 9 | 7 | 20 | 16 | 8/4/4 |

逐题/逐域计数见 `score.json`；全部声称与键方向一致，相对 default 无损失。

## 归因分层与机制（脚本证据与 #193 证据分开）

**静态已解 3 题** `so-17/25/28`：ablation 中零采样、维数未缩
（attempts 37/1/24），是静态分解工具产出；普通统一入口覆盖 17/25，
首版覆盖 25/28，整体新增 0。basis 只把三题尝试数降至 1。

**`so-34`（basis 同工具独有，旧版已覆盖）**：初池 10→7、Gram 55→28；
240 次采样截断，正整数对角零点 5、评价秩 3，两平方底在对角上消失、
权重 1 与 3/4、PSD 秩 2。首版以三项半权平方在 0.049 秒已解，
不能算整体新增；封存主题簇把它与 `so-25` 同列。

**`so-06`（唯一单次跨基线差异）**：同池 `[1,a,b,a²,b²,ab]`、同列序，
静态合并常数偏移，缩维后 basis 留 offset、on 再删之。可行点 `(1,1)`
处评价秩 1（85 评估、15 可行、1 零点），Gram 21→15；
静态/local/basis/on 线性自由度 9/7/4/3，尝试 64/64/1/1，
vanish 耗时均 <3ms，并非 5 秒或阶段时限不足。
三个单位权底 `a-b`、`a²-1`、`b²-1` 均在零点核内、PSD 秩 3，
另用 `2(ab-1)`；前两条 given 未被使用，去掉乘积条件时 `a=b=1/2` 即为假例。
#193 枚举分析（qvanish.py，其工作与本文脚本证据分开引用）：静态 Gram 列
覆盖全部前提，乘积列为最后一个自由元且必须为正；枚举仅含单轴步进与
前五轴两两组合，该解需要协同移动多个自由元，即使跑完此网格也不含该解。
故缩维证实的是「受限参数化改变使特解命中」，无新增证明能力，
也不能排除另一基序命中。

**失败分布**（diagnosis.json vanish_extra_counts）：basis/on 各采样 26 题、
24 题有零点、23 题维数缩小、18 题缩维仍未解、16 题采样截断、
3 题池截断（含 1 题跳过）、3 题参数门控、7 题先行反证；
尝试触顶（attempts_cap）静态/local/basis/on 为 11/7/2/1 题。
删列独有 0、联用独有 0，on 与 basis 同分。

签名证据 `so-06`（冻结证书层）：原题 `a^4+b^4>=a^2+b^2`，
given `a>=0, b>=0, a*b>=1`，real。证书 SHA256
`702ffda6df5e032f1e94ad058bc9cf28aaa0649491b21ab9bd7346f957d41fe1`，
三平方底同上、ref:2 系数 2；零点 `(1,1)` 处三底全零（脚本有理网格核验）。

## 冻结证书重放层（不是搜索）

- 首轮逐份重放 91 份（七组 qcheck qrep=False 74 份 + reference proofcheck
  17 份），本脚本与 #193 用主干既有核验器独立重放结论一致、全过、与键一致。
- basis 五题每平方项、每前提项逐一删除均被拒（#193 check.py 证据）；
  本脚本只删第一平方项做干预，结论以逐项删除版为准并已分栏标注来源。
- 17 份去重代表证书的重复重放/改名/缩放为核验器层结果，见 diagnosis.json
  `evidence_kind=frozen_cert_replay_not_search`；缩放未验证者（previous 两题、
  普通证书全部）只记 `not_counted`。此层不支撑可重复搜索主张。

## 搜索诊断层（真实重搜，诊断分数非正式分数）

对 18 个差集案例（已解状态在八入口间不一致者）×8 入口×
（原题×2、改名×1、等值缩放×1）=576 跑，严格串行、每跑新进程、
5 秒预算与各入口正式工具同规则、普通入口不传缓存、不择优；
新证书均在对应树新进程对所搜变体独立重放。结果：

- **原题两跑：144/144 组合与冻结状态一致**（含 reference 对 `so-34`
  的两跑诊断 TIMEOUT；冻结 TIMEOUT 记录另行原样保留）。
- **改名变体**（无捕获双射、逆序分配）：35 个冻结已解组合全部仍解出；
  冻结未解组合无一新解；`so-22` 的 reference 改名跑超时（7.260 秒，
  记 TIMEOUT）。
- **缩放变体**（所有原子两边同乘 2）：冻结已解 35 组合中解出 28、
  失败 7（reference 的 `so-11/13/15/19`、ablation/local 的 `so-17`、
  previous 的 `so-27` 均 UNKNOWN）。等值改写保真值但改变搜索参数化，
  不得宣称缩放普适可重复。
- **`so-06` 专表**：basis/on 四变体全 PROVED；default、off、ablation、
  local、previous、reference 四变体全 UNKNOWN。
- **`so-34` 专表**：basis/on/previous 四变体全 PROVED；
  reference 四变体诊断全 TIMEOUT（11.977–13.663 秒，正式进程规则），
  冻结 TIMEOUT 仍是正式记录本体；其余入口四变体全 UNKNOWN。

## 同形与曾遇（更正后）

文本签名层：内部重复 0、与开发集/旧组匹配 0（仅文本口径）。
展开差式层（主干解析器：域 + 每原子差式正比例归一 + 变量全置换 +
前提排序）：O 组 36 题全部可比较；旧组 a–k、m 共 322 条中仅 73 条可比
（其余解析失败/非原子/带模/变量>5，单列计数，见 diagnosis.json），
开发集 22 条中 15 条可比。匹配：`so-05=sh-06`、`so-22=sh-17`、
`so-33=sh-18`、`so-25=sh-21` 且 `so-25=sj-16`；`so-25` 的目标多项式
还与 dirnull 测试夹具 `tests/test_qvanish.py` 中 `test_three_var_reduction`
的 target 多项式逐系数相同（裸多项式层比对）。`so-06` 在可比旧原子中
未见匹配。不可比较的旧题不能据此断言无同形；非原子题的同形不在本法范围。

## 交付、复现与散列

- `results/directions/trials/o/score.json`、
  `results/directions/reference/o/comparison.json`
- `results/directions/trials/o/diagnosis.json`、`diagnose.py`
- `results/directions/trials/o/search_diagnosis.json`、`search_diagnosis.py`
  （SHA256 在最终交付摘要中逐个列明）

```bash
python3 -B results/directions/trials/o/diagnose.py --self-test
python3 -B results/directions/trials/o/search_diagnosis.py --self-test
python3 -B results/directions/trials/o/diagnose.py \
  --input-root /Users/pluto/math-dirjudge --out /private/tmp/o-diagnosis.json
python3 -B results/directions/trials/o/search_diagnosis.py \
  --input-root /Users/pluto/math-dirjudge \
  --out /private/tmp/o-search-diagnosis.json \
  --state-path /private/tmp/o-search-state.jsonl
```

两脚本均须显式输入根、已核准文件精确列表，散列不符或覆盖旧输出即拒绝；
搜索脚本断点状态在临时目录、续跑不重做已完成项。临时完整日志不入仓库。

## 风险与局限

- 正式分数仍是冻结单次运行；搜索诊断重复一致支持差集的稳定性，
  但严格可重复整体增益的验收口径由审查方决定，本报告不升级正式结论。
- `so-06` 增益依赖同池同列序下的参数化命中与 64 次枚举结构；
  另一基序、另一枚举可能以静态命中，不能排除。
- 缩放变体 7 例失败说明等值改写对部分入口并非无扰动；
  改名成功也不能外推到任意改名/任意等价改写。
- 同形结论只覆盖可比较原子（旧组 73/322）；不可比较题目的同形未检。
- 本报告不是第二模型独立审查；#193 的逐项删除与枚举分析为审查证据，
  与本脚本可重放证据已分栏，未把其临时路径作为脚本依赖。
