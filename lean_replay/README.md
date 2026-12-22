# Lean 4 证书重放实验

原型独立于主搜索器。仅在 Python 返回完整候选后运行，结果不会改变 Python 的证明状态。工具链为 Lean 4.22.0，Mathlib 固定在 `79e94a093aff4a60fb1b1f92d9681e407124c2ca`。

## 11.8 双核验入口

在工作树根目录运行 `python3 -m lean_replay.check request.json --out /tmp/candidate.lean`。输出路径可省略，指定时必须尚不存在。原题必须来自调用者，禁止从待验证的证书复制题面。输入 JSON 有两种格式。

- 文本题包含 `goal`、`given`、`domain`、`certificate`。无前提用空字符串，证书保持搜索器返回的 JSON 格式。可从下方示例生成待核验文件。
- 数论题包含 `target`、`givens`、`domains`、`certificate`。单字母整数变量，线性等式、同余、正整数常数整除及矛盾。按每步所引前提生成 Lean 引理并用 `omega` 独立证明。有限枚举由 `ntcheck` 精确重放。两者构成混合核验。

```sh
python3 - <<'PYTHON'
import json
from descent.unified import prove_unified
q = dict(goal='6|n^3-n', given='', domain='integer')
r = prove_unified(**q)
with open('/tmp/lean-request.json', 'x') as f:
    json.dump(dict(q, certificate=r['certificate']), f)
PYTHON
python3 -m lean_replay.check /tmp/lean-request.json
```

整数、自然数和正整数都用 ℤ 运算，后两者分别添加非负、正数假设。支持无前提剩余类整除、零与符号分类、平移和无乘子的系数非负证明。实数与整数消元只接受一条等式，须恒等于代换关系的非零常数倍，子证明限恒等式或平方和。整数平方项、权重和代换含分数时暂不翻译。

仅 `verified` 表示 Python 重放、Lean 编译及公理检查均通过。`rejected`、`unsupported`、`timeout`、`environment_error` 分别表示候选核验失败、未覆盖、超时和运行环境错误。反例由 Python 精确重放。部分证明树不能直接输入。详见[验收报告](../reports/phase118-13.md)。

## 11.7 实数入口

`emit(goal, certificate, name, domain="real", given="")` 接受无前提实数多项式，要求单字母变量、整数系数、显式乘号、非负整数次幂、等号或 `>=`。原题、变量域与前提由调用者独立传入。解析器直接从原题构造 Lean 陈述，保留括号和一元负号优先级。证书只能提供证明数据。

- `identity` 证书只有规则名。Lean 用 `ring` 独立验证等式，没有可逐步重放的 Python 展开记录。
- `sos` 是混合证明。生成器逐项读取 JSON 中的正有理权重和平方多项式，Lean 核对左减右等于这份平方和，再用平方非负、乘法及加法保序。只支持无乘子、零余项的分解。即便原命题为真，改变权重也会使分解等式编译失败。
- 此实数入口遇到整数、自然数、正整数、有前提、除法、不支持的运算或规则返回 `Unsupported`。这样不会把自然数截断减法解释成实数减法，也无需擅自约分或决定不等号方向。证书与题面错配或字段非法返回 `Rejected`。非零余项的平方和会在 Lean 等式核对时失败，不能据此宣称原题为假。

## 复现

从工作树根目录运行。使用已有 Lean 4.22.0 与对应 Mathlib 的环境时，可直接运行后两条命令。输出目录须尚不存在。

```sh
python3 -m unittest lean_replay.test_emit
cd lean_replay
lake update
lake exe cache get Mathlib/Tactic/Ring.lean Mathlib/Data/Real/Basic.lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lean --print-prefix)/bin:$PATH"
cd ..
python3 -m lean_replay.bench --small /tmp/lean-small
python3 -m lean_replay.bench /tmp/lean-batch
```

每次重新从题库搜索、序列化 JSON、生成 Lean 并编译。输出保留证书、完整定理、类型与公理日志，以及逐个变异样例。负例须在预期分解等式处出现未解目标。超时、依赖缺失、其他编译错误都会中止验收。

## 11.7 原型实测

在 Apple Silicon 上单进程运行 Lean，使用预编译 Mathlib，未清除操作系统文件缓存。双题首轮 2.060 秒，重复启动 0.948 秒。20 题批量编译 3.314 秒，约每秒 6 题。批量测试期间 Lean 子进程峰值 RSS 为 1015 MiB。该数据不含 Python 搜索，未对 9 核 10 GB 环境做限额模拟。

- 20 个正例通过，含 11 个恒等式和 9 个平方和，来自 `tests/phase5_data.py` 和 `tests/test_prover.py`。
- 11 个命题错配在翻译前被拒，9 个保持原题但增加首项权重的变异在 Lean 中被拒。4 项翻译边界测试通过。
- 逐题核对 `#check` 的完整类型。正例 `#print axioms` 均仅列出 `propext`、`Classical.choice`、`Quot.sound`。初等性另按多项式恒等变形、平方非负与有理数运算审查。公理清单本身不能判定初等性。
