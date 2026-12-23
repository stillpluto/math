# diotransfer 独立迁移检查（基线冻结报告）

本报告只记路径、散列、计数与就绪状态。题面与答案键仅归档于本专属树
`results/diotransfer/problems.json` 与 `results/diotransfer/answer_key.json`，
未抄入本报告，未传入搜索器；设计与运行时未查阅其它实现工作树、历史题库、
封存数据与解答，未接触 L/P。

## 树与基线

- 专属树：`/Users/pluto/math-diotransfer`，分支 `pluto/feat/diotransfer`
- 基线提交：`518dd25fbae136ed2275a6e279402f419450ef89`（本地 `main`，建树前已核对）
- 写入范围：仅 `results/diotransfer/` 与本报告；未提交、未推送、未改核验器/规则/白名单

## 集构成（冻结，事后未因搜索结果改题）

- 共 12 题：模障碍或其近邻 4、带合取/蕴含及嵌套存在量词 4、存在变量的
  二次/一次等式含高次参数 4
- 预期标签：`proved` 7、`disproved` 5（假命题 ≥4）
- 域：整数 11、自然（非负）1

## 冻结散列（先落盘后跑搜索；复核未变）

- `problems.json` SHA256：`503e16c5af7ea28c5a47324cc8fe2d2543e4b29761cfe96ad4d04f06b21f0362`
- `answer_key.json` SHA256：`9badcead81b167b15087029df0e21a9bd923cf4f4d34e3561fde6fb731098710`
- combined SHA256（`sha256(problems_bytes + b"\n" + key_bytes)`）：
  `ed1ea0f68860a29542618cb2e170b069f089a1ce7ffaf168c81b85ca7d68b85e`
- 明细见 `results/diotransfer/freeze.json`

## 手工校验（跑 `qsearch.prove` 之前）

`python3 results/diotransfer/manual_check.py` 输出 `manual_check.json`，12/12 通过：
逐题解析成功；域与标签计数复核；真题作模余数穷尽或见证代入样本点验算；
假题作地面反例赋值点验算及外层赋值下有限盒内无见证点验算，解析依据在答案键。

## 基线运行（main@518dd25）

```sh
python3 results/diotransfer/run_baseline.py   # 每题 qsearch.prove(discovery=True, qrep=False, time_budget=5)
python3 results/diotransfer/verify_certs.py   # 新进程：原题 + qcheck.verify(qrep=False) 绑定核验
```

汇总（与预期标签比；`match` 计状态与预期一致者）：

| 类别 | proved | disproved | unknown | match | 反向误判 |
|---|---|---|---|---|---|
| A 模障碍/近邻 | 0 | 1 | 3 | 1/4 | 0 |
| B 合取/蕴含+嵌套存在 | 2 | 2 | 0 | 4/4 | 0 |
| C 高次参数等式 | 2 | 0 | 2 | 2/4 | 0 |
| 总计 | 4 | 3 | 5 | 7/12 | 0 |

- 12 题总墙钟约 11.4 秒（逐题记录在 `baseline_results.json`），无异常逃逸。
- 新进程核验：7 份证书全部绑定原题且 `qcheck.verify` 通过（`baseline_verification.json`），
  0 坏证；5 题未决无证书。
- 未决分布：A 类 3 题、B 类 0 题、C 类 2 题。未决仅为当前搜索能力不足，不作真假断言。

## 文件清单（results/diotransfer/）

`problems.json`、`answer_key.json`、`freeze.json`、`manual_check.py`、
`manual_check.json`、`run_baseline.py`、`baseline_results.json`、
`certificates.json`、`verify_certs.py`、`baseline_verification.json`

## 未解决与风险

- 基线 5 题未决（集中于模障碍真题与高次参数假题），需后续集成树在不改题、不看键的
  前提下复跑同一冻结集对比；本轮按指派仅跑本地 `main@518dd25` 基线。
- 手工校验中的有限样本/有限盒仅为点验算，最终真值依据答案键内的解析论证
  （模余数类已作全余数类穷尽核对）；标签与域已逐题复核。
- 状态：基线完成；集成复跑见下文 Assignment #48 节（本节为基线时点记录，
  “等待后续指派”已过期）。

---

# 集成复跑（Assignment #48，diounify 冻结版）

## 冻结对象与单次执行协议

- 搜索器树：`/Users/pluto/math-diounify`（只读运行，未修改、未调整搜索器；
  运行前后散列复核一致，运行使用 `PYTHONDONTWRITEBYTECODE=1`）。
- 冻结散列（运行前 assert，不符即在任何 `prove` 前中止；与 lead 给定值一致）：
  - `descent/qsearch.py`：`2febd46675591903642a65a91afb9e472effb95b0a3cad2c992e13aafd06a151`
  - `descent/qwitness_poly.py`：`f8bd2d5d4580cab577915a36e85cf5af5e1ce339e1ce5c5d4c3d8de8f561f561`
  - 核验器 `descent/qcheck.py` SHA256（记录备查）：`e46373a81e74fc69245c7215ed80147b292c40d9561dc983dfafdce41fcaffb8`
- 题面/答案键散列复核未变（同上冻结值）。执行恰一次：原序 DT01–DT12，
  每题 `qsearch.prove(discovery=True, qrep=False, time_budget=5)`，
  搜索器来源由脚本断言为上述树；未重跑、未挑分、未因结果改题。

## 结果（基线 main@518dd25 对照）

| 类别 | 基线 match | 集成 match | 新增 | 丢解 | 集成状态分布 |
|---|---|---|---|---|---|
| A 模障碍/近邻 | 1/4 | 4/4 | 3 | 0 | proved 3, disproved 1 |
| B 合取/蕴含+嵌套存在 | 4/4 | 4/4 | 0 | 0 | proved 2, disproved 2 |
| C 高次参数等式 | 2/4 | 2/4 | 0 | 0 | proved 2, unknown 2 |
| 总计 | 7/12 | 10/12 | 3 | 0 | proved 7, disproved 3, unknown 2 |

按域核对：整数域 11 题 match 6→9（新增 3、丢解 0、反向 0）；
自然域 1 题 match 1→1。逐题状态、预期、域一致性、证书同一性见
`results/diotransfer/comparison.json`。

## 新增/丢解证书来源（落盘证书与 stats 归因）

- 新增 3 题（均为 A 类预期 `proved`、`unknown -> proved`）：
  证书 `proof.kind=proved`，规则计数均为
  `forall_intro×3, or_elim×2, order_cover×1, false_elim×1, residue_clash×1, assumption×1, atom×2`。
  归因更正（整合复核）：这 3 题的增益来自显式 discovery 模式
  （`discovery=True`）下集成树新增的模桥接（`order_cover` 三分 +
  等式支 `residue_clash`/`false_elim` + 严格支 `atom`），不是基础路径，
  也不归入原子/分类组合层。同题 stats 中 `discovery.status=not_triggered`、
  `final_used`=0 只说明行动集合（原子、分类、合取复用行动与局部见证
  节点）未进入终局证书：`status` 只跟踪行动集合，模桥接不是行动记录，
  故未触发不代表 discovery 未生效，实际使用按证书规则节点统计。
  新进程核验 3/3 通过。
- 丢解 0 题。状态变化须分开记：`changed`（基线已判定题之间的状态
  互翻）为 0，而新增判定（基线 UNKNOWN → 集成 PROVED）为 3 题，两者
  不可混同（`comparison.json` 的 `changed_note` 同步区分）。
  基线已解 7 题在集成下保持同状态，其中 6 份证书与基线逐字相同，
  1 份（C 类）状态与规则计数相同但证书文本不同。
- 仍未决 2 题（均为 C 类预期 `disproved`）：无证书，stats reason 为通用 unknown，
  不作真假断言。
- 反向误判 0；集成证书 10/10 经新进程 `qcheck.verify(qrep=False)` 核验通过，
  且逐份与原题题面/条件/域绑定一致、域与答案键一致（`integrated_verification.json`）。

## 可复现命令

```sh
# 在本树（统一树 math-diounify）根目录执行；不覆盖已归档结果，
# 不依赖兄弟工作树：先把 results/diotransfer 复制到 mktemp 临时副本，
# 在副本内运行（各脚本写其自身目录），搜索器来源为本树根目录
# （run_integrated.py / verify_integrated_certs.py 的 SEARCHER_ROOT
# 指向本树 descent/）。复跑结果可能受墙钟预算影响，见失效边界。
T=$(mktemp -d)
cp -R results/diotransfer "$T/diotransfer"
PYTHONDONTWRITEBYTECODE=1 python3 "$T/diotransfer/run_integrated.py"
PYTHONDONTWRITEBYTECODE=1 python3 "$T/diotransfer/verify_integrated_certs.py"
python3 "$T/diotransfer/compare_integrated.py"
shasum -a 256 descent/qsearch.py descent/qwitness_poly.py \
  results/diotransfer/problems.json results/diotransfer/answer_key.json
```

新增落盘文件：`run_integrated.py`、`integrated_results.json`、
`integrated_certificates.json`、`verify_integrated_certs.py`、
`integrated_verification.json`、`compare_integrated.py`、`comparison.json`
（均在 `results/diotransfer/`）。

## 失效边界

- 这是冻结散列、固定顺序与 5 秒/题上限下的**单次**运行记录；超时/节点预算使
  结果可能随时钟与机器负载变动，复跑不保证逐题复现，亦未做多轮统计。
- 增益归因为整合复核结论（落盘证书规则结构 + 冻结实现说明）；
  `not_triggered` 只跟踪行动集合，不能据此归因为基础路径或排除
  discovery：模桥接在 `discovery=True` 下产生 `order_cover`+`residue_clash`
  证书结构，须按证书统计。
- 未决 2 题与基线的未知项均不构成存在性/不存在性结论；没有证书即没有可核结论。
- 结论范围限于本冻结 12 题与上述两个冻结文件散列；搜索器文件或题面/键任一
  散列变化即失效，须重新冻结另行指派。
- 状态：集成复跑完成并已整合入统一树（math-diounify）；本报告归因与
  `changed` 两处措辞已按整合复核更正（见上），原始结果文件未改写
  （`comparison.json` 仅补 `changed_note` 区分字段）。
