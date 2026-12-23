# 第二轮 G 组独立验收（证明方向与消融）

## 结论先行

- 修订版完全开启（`math-dirplan`，下称修订 on）相对自身关闭组有 **3 对稳健组合增解**：`sg-11`、`sg-13`、`sg-14`。三对在原始与等价变换两侧均由修订 on 解出，默认基线、修订 off 与消融（仅局部、不组合）两侧均未解出；最终证书中实际使用的切入点经基线内核干预后失效，串行同预算复验两次同证书、变量改名一次仍解出。
- 修订版相对第一版（`math-directions`，previous）**无新增、无丢失**：40 侧状态与逐对计数完全相同；仅变体 `sg-13` 第二个已用事实不同，来源仍为 `product_sign`。
- 所有组**无误判**（按评分键真值，200 条记录、130 条解出记录均无反向判定）。31 张唯一证书全部可用基线树 `/Users/pluto/math` 的 `qcheck.verify(qrep=False)` 重放（无 `order_cover` 证书）。
- 但存在一条稳定侧面退步：`sg-18` 变体侧修订 on 与第一版均在 5 秒上限超时为 UNKNOWN，修订 off 在约 1.1 秒解出为 DISPROVED。修订 on 总墙钟约为 off 的 2.60 倍（G）与 1.80 倍（变体）。
- **裁决：不建议按预设门槛无条件启用修订版完全开启。** 理由是「无误判」与「至少两对真实增益」成立，但「原有无稳定退步、开销受控」在相对 off/默认基线口径下不成立（`sg-18` 变体）。相对第一版，它是等价保留而非新改进。本报告不主张数学创新；来源区分见 §6。

## 1. 散列、配置与代码版本核对

冻结的 10 个 `summary.json` 散列、`dir_sealed_g.json`、`dir_sealed_g_variant.json` 与 `sealed_g_key.json` 散列逐项一致；独立复核匿名报告存在。10 组摘要中的题面、域与 `given` 与对应输入文件逐题完全一致，`problems` 字段为空（无坏状态记录）。

| 组 | 目标树 | 模式参数（摘要登记） | 时间/整数预算 | 解出（对） |
|---|---|---|---|---|
| default | `/Users/pluto/math` | 不传实验参数 | 5 秒，整数预算默认 | 两侧各 12/20 |
| previous | `/Users/pluto/math-directions` | `directions=True` | 同上 | G 15/20、变体 14/20 |
| off | `/Users/pluto/math-dirplan` | `directions=False` | 同上 | 两侧各 12/20 |
| on | `/Users/pluto/math-dirplan` | `directions=True`（完全开启） | 同上 | G 15/20、变体 14/20 |
| ablation | `/Users/pluto/math-dirplan` | `directions=True, directions_compose=False`（仅局部） | 同上 | 两侧各 12/20 |

- 10 组目标树 HEAD 均为 `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`。
- 以摘要登记的逐文件散列重算三棵受测树的当前 `descent/**/*.py` 快照：10 组均与登记 combined 散列一致、差异文件 0；测量器 `direction_benchmark.py` 当前散列也与登记一致。
- 摘要登记的搜索与重放入口均为 `qrep=False`，单次运行、无最好-of 选择。验证子进程导入来源均在各自目标树内。

## 2. 等价变换与重复检查

- 按预先固定的 20 对计分（不按 40 道独立题计分）：原始与变体一一对应。用评分键的逆重命名映射、去除变体额外恒真前提、原子正缩放归一化、合取扁平化排序后，以基线解析器 AST 规范形核对，20/20 对语义等价；评分键内嵌等价字段全真，匿名审计报告亦为 20/20。
- 结构重复（变量改名 + 正比例缩放 + 去额外恒真前提的全题同构）：G 与开发集 0 对、变体与开发集 0 对、G 内部全题 0 对。
- 仅前提重复（忽略目标）：同域口径下 `sg-14`/`sg-20` 一对前提相同而目标不同；忽略域另有 `sg-05`/`sg-12`、`sg-06`/`sg-11`。这是前提复用而非全题重复；匿名审计另报 NB-01 前提系统重复 2 对、NB-02 子命题包含 1 对、NB-03 变体额外前提恒真（均非阻塞）。

## 3. 独立重放

对全部解出记录的唯一证书（31 张，按「批 + 题 + 证书散列」去重）在基线树 `/Users/pluto/math` 新子进程中以 `descent.qcheck.verify(原题, qrep=False)` 重放：**31/31 通过**，无旧实验模块载入（`qsearch`/`qrep_experiment` 未载入）。任一证书文本均未检出 `order_cover`，故不需要第一版分类树例外重放。证书文件散列与摘要登记一致。

## 4. 逐组结果（20 对口径）

下表原生状态计数为侧计数；逐对计数中「双侧答对」指原始与变体两侧均答对（PROVED 且真、或 DISPROVED 且假）。

| 模式 | 侧答对 G/变体 | 双侧答对 | 单侧答对 | 双侧未答对 | 误判对 | G→变体保留 | 总墙钟（秒） |
|---|---:|---:|---:|---:|---:|---:|---:|
| default | 12 / 12 | 12 | 0 | 8 | 0 | 12/12 | G 3.709；变体 10.898 |
| off | 12 / 12 | 12 | 0 | 8 | 0 | 12/12 | G 4.757；变体 12.590 |
| ablation | 12 / 12 | 12 | 0 | 8 | 0 | 12/12 | G 4.860；变体 12.360 |
| previous | 15 / 14 | 14 | 1（sg-18） | 5 | 0 | 14/15 | G 13.039；变体 20.952 |
| on（修订） | 15 / 14 | 14 | 1（sg-18） | 5 | 0 | 14/15 | G 12.392；变体 22.647 |

`default`、`off`、`ablation` 三组状态逐侧完全相同。失败分布：任何组都未解出的对为 `sg-05`（假）、`sg-07`（真）、`sg-10`（假）、`sg-15`（假）、`sg-20`（真）；on 在真命题上未答对 2 对、假命题上未答对 4 条侧记录（含 `sg-18` 变体超时）。200 条记录中解出 130 条、UNKNOWN 70 条，其中仅 2 条为超时子状态（`sg-18` 变体在 previous 与 on），其余为搜索能力不足的 UNKNOWN。摘要中节点/见证/exists/量词预算拒绝计数全为 0。

## 5. 逐题分类

状态记法为「G / 变体」，P=PROVED，D=DISPROVED，U=UNKNOWN。基线列 `default/off/ablation` 三组逐侧相同。

| 题对 | 真值 | 基线列 | previous / on | 分类 |
|---|---|---|---|---|
| sg-01 | 真 | P/P | P/P | 双侧答对（所有相关组） |
| sg-02 | 真 | P/P | P/P | 双侧答对 |
| sg-03 | 假 | D/D | D/D | 双侧答对 |
| sg-04 | 真 | P/P | P/P | 双侧答对 |
| sg-05 | 假 | U/U | U/U | 任何组未答对 |
| sg-06 | 真 | P/P | P/P | 双侧答对 |
| sg-07 | 真 | U/U | U/U | 任何组未答对 |
| sg-08 | 假 | D/D | D/D | 双侧答对 |
| sg-09 | 真 | P/P | P/P | 双侧答对 |
| sg-10 | 假 | U/U | U/U | 任何组未答对 |
| sg-11 | 真 | U/U | P/P | **稳健组合增解（修订 on）** |
| sg-12 | 真 | P/P | P/P | 双侧答对 |
| sg-13 | 真 | U/U | P/P | **稳健组合增解（修订 on）** |
| sg-14 | 真 | U/U | P/P | **稳健组合增解（修订 on）** |
| sg-15 | 假 | U/U | U/U | 任何组未答对 |
| sg-16 | 真 | P/P | P/P | 双侧答对 |
| sg-17 | 真 | P/P | P/P | 双侧答对 |
| sg-18 | 假 | D/D | D/U（变体超时） | 变体侧稳定丢失（on/previous） |
| sg-19 | 真 | P/P | P/P | 双侧答对 |
| sg-20 | 真 | U/U | U/U | 任何组未答对 |

## 6. 增解证据：结构、干预与复验

三对增解均满足严格认定：两侧修订 on 均通过基线原题重放；off、default、ablation（仅局部）两侧均 UNKNOWN；已用切入点确在最终证书中且替换后基线重放被拒（不是死中间步，也不是仅语法匹配出现）；同预算串行复验与改名复验均成功；无全题重复。

| 题对 | 已用来源（两侧） | 干预（基线重放） | 串行复验（同 5 秒、正常入口） |
|---|---|---|---|
| sg-11 | `product_sign` ×1 | 替换匹配 cut 后被拒 | 两次证书散列与原 on 相同；改名后 PROVED 且基线重放通过 |
| sg-13 | `product_sign` ×2 | 两处匹配 cut 替换后均被拒 | 两次证书散列与原 on 相同；改名后 PROVED 且基线重放通过 |
| sg-14 | `eq_multiple` + `product_sign` | 两处匹配 cut 替换后均被拒 | 两次证书散列与原 on 相同；改名后 PROVED 且基线重放通过 |

- 干预方法：对每条 `used_in_final` 事实，在证书中定位公式完全相同的 cut 节点，把该节点公式与左证替换为闭合恒真 `0=0`（`then` 子树不动），再用基线 `qcheck.verify(qrep=False)` 重放。on 与 previous 的增解证书共 20 条已用事实条目全部敏感（被拒）。这仅证明该配方的 cut 节点在证书内承重，不证明数学必要性或新颖性。
- 消融复验：增解三对两侧的 ablation 各串行复验 1 次（共 6 次）均为 UNKNOWN，与原记录一致。因此增益不是「仅局部生成」；组合进入最终证书是必要的（在这些记录内）。这满足排除「仅局部工具增益」。
- 来源拆分：最终证书的演绎规则（如 `product_order`、`combination`、`eq_combination`、原子组合）属于预设基线核验工具；候选事实的生成来源登记为 `product_sign`/`eq_multiple`；`directions_compose` 负责把候选组合进最终证明。`product_sign` 在 sg-11、sg-13 单独足够；`eq_multiple` 只与 `product_sign` 在 sg-14 共现，无单独成功对，故按「来源独立性」计的证据弱于按「命题对独立性」计的 3 对。
- 与第一版的机制差异：G 侧三对 previous 与 on 证书散列完全相同；变体侧 sg-11、sg-14 相同，仅 sg-13 第二个已用 `product_sign` 事实不同（previous 为 `12k-3kl` 型配式 `ref0*dom(k)`，修订为含常数项的配式 `ref0*ref3`），两侧干预均敏感，状态不变。

## 7. 丢失、失败与开销

- `sg-18` 变体：原记录 previous 与 on 均为 UNKNOWN，子状态超时，墙钟 5.072/5.081 秒达到上限；串行复验 on 两次与改名一次仍为 UNKNOWN（约 5.08 秒），off 复验与改名均为 DISPROVED（1.097/1.159 秒，改名证书基线重放通过）。故该侧丢失在同预算下稳定，且第一版已有，不是修订版新引入，但相对 off/默认基线是开启方向后引入的退步。G 侧 sg-18 的 on 为 DISPROVED，但墙钟 3.978 秒（off 0.614 秒），接近上限，存在负载敏感性。
- on 相对 off 的额外墙钟主要落在未答对题：G 侧 sg-18（+3.36 秒）、sg-20（+1.00 秒）、sg-05（+0.80 秒）；变体侧 sg-18（+3.85 秒）、sg-20（+1.08 秒）、sg-05（+0.90 秒）。未答对题上 directions 多次尝试被回溯（cuts_tried 多为 12、backtracks 12，used 为 0；sg-15 则无候选），属已尝试未成功的死路开销，而不是误判。

## 8. 剩余不确定性与风险

- 原始各组为每题单次运行；本验收仅对增解、丢失与明显机制变化题做两次串行复验与一次改名。时间敏感题（变体 sg-18 超时边界、G 侧 sg-18 on 的 3.978 秒、变体 sg-11 on 的约 2.6 秒）在不同负载或预算下可能翻转；复验中增解题两次证书散列未变，确定性较好。
- 干预敏感性是证书局部的：替换已用 cut 被拒只说明该证书依赖该节点，不能推出该事实数学上不可替代，也不能推出搜索过程无其他路径。
- 成本比值使用各批原记录总墙钟（不同批次负载条件不完全可比）；复验的外层墙钟与原记录方向一致，但不构成正规化基准。
- 前提复用与审计 NB-01/NB-02 降低结构多样性；全题无重复，但 `sg-14`/`sg-20` 同域同前提、`sg-05`/`sg-12` 与 `sg-06`/`sg-11` 忽略域同前提，解读「独立结构切入」时应保留该限定。
- 本轮未对从未答对的 5 对做额外预算探索；其 UNKNOWN 只表示当前 5 秒搜索未确定，不表示命题无初等证明或反例。

## 9. 可复现命令（代表性例）

基线内核重放任一原证书（示例为 G 侧 sg-11 的 on 证书，题面从摘要记录读取，不硬编码题面）：

```bash
PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 python3 -B - <<'PY'
import json, sys
sys.path.insert(0, '/Users/pluto/math')
from descent.qcheck import verify
base = '/Users/pluto/math-dirjudge/results/directions/trials/g/on'
s = json.load(open(base + '/summary.json'))
r = [x for v in s['runs'].values() for x in v if x['case_id'] == 'sg-11'][0]
cert = json.load(open(base + '/' + r['certificate']['path']))
print(verify(r['problem']['goal'], cert, '\n'.join(r['problem']['given']), r['problem']['domain'], qrep=False))
PY
```

同预算串行复验（单题 case 文件放在系统临时目录，输出到临时空目录；搜索子进程只接收题面与控制参数）：

```bash
PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 python3 -B benchmarks/direction_benchmark.py \
  --cases <临时单题case.json> --worktree /Users/pluto/math-dirplan \
  --time-budget 5 --component directions --mode on --out <临时空输出目录>
```

改名复验为对上式 case 文件做变量双射改名（新字母取原题未用字母）后同命令运行。干预与全量重放探针在系统临时目录：
`/private/var/folders/t7/gr0t1k552bvfy49bb25vnxzc0000gn/T/opencode/g_probe/probe1.py`、
`probe_equiv.py`、`rerun.py`，其结果 JSON 同目录（`probe1.json`、`equiv.json`、`rerun_results.json`）。

## 10. 交付

- 本报告：`reports/directions-g-second.md`
- 机器可读评分：`results/directions/trials/g/score.json`
