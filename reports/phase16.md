# 阶段 16 · 本地引理与搜索记录

`python3 -m descent.lemmas` 每次启动都重验预置库和本地来源证明。搜索器从证明中取出平方系数比、加权 AM-GM 权重等结构，按当前题目的变量、条件和定义域重新构造引理。最终证书自带推导，单独使用 `descent.proofcheck.verify` 就能重放。

## 确认第二题用到了第一题

以下命令使用临时库，不会使用个人历史。对照组只用[阶段 15 的固定训练库](../results/phase15-bank.json)。

```sh
work=$(mktemp -d)
db="$work/experiment.sqlite3"
python3 -m descent.lemmas '49*u^4+9*v^4+w^4>=42*u^2*v^2' --frozen
python3 -m descent.lemmas '49*x^2+9*y^2+z^2>=42*x*y' --local-db "$db"
python3 -m descent.lemmas '49*u^4+9*v^4+w^4>=42*u^2*v^2' --local-db "$db"
python3 -m descent.lemmas --stats --local-db "$db"
```

| 步骤 | 查看输出的 `stats` | 含义 |
| --- | --- | --- |
| 对照 | `reused = 0` | 预置库没有给出所需的 7∶3 系数比 |
| 首次学习 | `learned = 1`，返回 `lemma_ref` | 在第一题中发现平方项，保存来源证明 |
| 重启并复用 | `reused = 1`，`lemma_source_refs` 指向上一步的 `lemma_ref` | 在四次式中重新构造并证明平方项 |

这是为检查数据流构造的例子。两种设置均能证明四次式，不能据此推断盲测成功率提高。重复运行同一道题会保留每次搜索记录，重复贡献不会再次学习。同一结构可以有多个不同的来源，来源证明数量与结构种类分开统计。

## 查看本机积累

不带路径运行 `python3 -m descent.lemmas --stats` 可查看个人库。只查看统计不会创建数据库。

| 字段 | 解释 |
| --- | --- |
| `lemmas.frozen`、`lemmas.local` | 预置与本机的有效来源证明份数 |
| `lemmas.signatures` | 当前库内可供搜索的不同结构数 |
| `searches.by_status` | 按最终结果统计的运行次数。计算已证比例时以 `proved` 除以全部运行次数，保留未解题 |
| `searches.reused`、`source_refs` | 实际引用总次数和各来源被引用的次数。一道题可以引用多次 |
| `searches.elapsed_s` | 累计搜索耗时，未含启动、加载和落盘 |

可以按需查看最近一次搜索。显式调用以下接口会读取默认本机库。

```python
from descent.local_bank import LocalLemmaBank

recent = LocalLemmaBank().search_history(limit=1)
if recent:
    print(recent[0]['status'], recent[0]['source_refs'])
```

## 数据边界

- 默认库位于 `~/.local/share/descent/lemmas.sqlite3`。题目、条件、搜索耗时、来源和候选轨迹会留在本机。轨迹随运行次数增加，批量实验可用独立路径。
- 仅正式来源参与检索。得到反例、未解或候选未被组合选中，都不能让相关猜想成为定理。辅助搜索未找到组合时，统一搜索器仍可用其他方法完成证明。最终状态以该次搜索的核验结果为准。
- 变量名相同且相差正比例的目标不计作跨题来源。变量重命名等重复题仍需在划分训练集与盲测集时排除。盲测指定固定的 `--bank`，或者使用 `--frozen`。对照组可用 `--empty`。这些模式和旧版 `--save-bank` 都不读写日常库。
- 库损坏或证书重验失败时保留原文件。可用 `--frozen` 继续解题，或用 `--local-db` 指向新路径重新积累。恢复旧记录需使用完好的备份。
- 网页和 `python3 -m descent prove` 使用[原定理库](../descent/library.py)。直接调用 `prove_unified` 仍由调用方显式传入引理库，不隐式读取本机历史。

## 怎样读搜索轨迹

`prove_unified` 的调用方可以显式传入 `lemma_bank` 和一个空列表 `lemma_trace`。每次调用使用独立列表，编号从零起。记录范围限于辅助引理搜索。

| 事件 | 记录内容 | 用于学习时的限制 |
| --- | --- | --- |
| `candidate` | 入池序号、多项式、证明、发现或复用阶段、来源下标 | 同一候选在后续轮次继续留在池中 |
| `combination` | 该轮候选池大小、结果、非零贡献的候选编号与精确有理系数 | 未被选中只表示此次组合没有使用它 |
| `finished` | 组合形成、失败、超时或未尝试 | `combined` 仍须结合最终核验结果才能作为正例 |

现场发现的候选没有来源下标。持久化时，记录器会把候选的来源下标转换为带 `frozen:` 或 `local:` 前缀的内容标识。跨次运行要用来源证明标识关联记录，库内下标只在当次搜索有效。最终证明引用的结构可追溯到先前的来源证明，但换题后会重新验证，不会把旧结论当作公理。

## 猜想单独保存

[猜想引擎](../descent/conjecture.py)从样本拟合的规律仍标为 `CONJECTURED`。实验代码显式调用存档接口，默认文件为 `~/.local/share/descent/conjectures.sqlite3`。正式库不会从中加载引理。以下示例在临时目录完成保存、重载和新样本检验。

```python
from pathlib import Path
from tempfile import TemporaryDirectory
from descent.conjecture import discover_sequence, challenge_sequence
from descent.conjecture_log import ConjectureLog

values = [1, 1]
while len(values) < 40:
    values.append(values[-1] + values[-2])
with TemporaryDirectory() as folder:
    path = Path(folder) / 'hypotheses.sqlite3'
    found = discover_sequence(values[:24])
    ConjectureLog(path).record_many('数列实验', found['candidates'])
    candidate = ConjectureLog(path).candidates('数列实验')[0]
    assert challenge_sequence(candidate, values)[0]
    assert candidate['status'] == 'CONJECTURED'
```

通过新样本检验仍然只是有限证据。存档不会自动把猜想提升为已证引理。

## 首次验收

- 上述四次式在冻结库下尝试 61 个候选，使用临时库时尝试 30 个。两份证书都通过独立重放。混合使用本地和预置来源时，引用顺序与证书一致。只做现场发现时，即使库里有相同签名，也不记作复用。
- 对第一题依次乘以 1 至 10，以五个并发槽写入同一新库。三轮独立试验每轮都保留 10 条搜索记录和 1 份正式来源。另将正式记录的证明规则改为无效值并重算内容标识，加载仍被核验器拒绝，文件保持不变。
- 在隔离的个人目录放置损坏的日常库后，阶段 14 首测、阶段 15 首测、公开集和回归集四份存档均通过重放。这里验证的是历史结果与隔离性，未做新一轮盲测。
- 合计 231 项定向测试通过。单独复查本轮新增能力可运行下面的命令。

```sh
python3 -m unittest tests.test_lemma_trace tests.test_local_bank tests.test_conjecture_log
```
