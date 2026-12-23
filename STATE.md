# 研究状态（第三轮最终交付）

原始开发基线：`main@05eb3fe03234dcae9624783ffca613bd5765a88a`，开发分支
`pluto/feat/fourrefute`。
代码冻结于 [refute_sha256.txt](results/four/refute_sha256.txt)（108 项
`descent/*.py`；复现 `sha256sum -c results/four/refute_sha256.txt`），
内核版本 `nt-kernel/qrep-graph-1.6`。相对链接均以仓库根目录为基准。

## 当前交付摘要

- 第 10 题原式已独立验收 `PROVED`，主证书与第一轮逐字一致
  （[kernel-api.json](results/four/kernel-api.json)，解读见
  [four-squares.md](reports/four-squares.md)）。可复制的完整 CLI 核验：

  ```bash
  python3 -B -m descent verify 'exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n' results/four/kernel-api.json --domain natural
  ```

- 第三轮量化反例已交付：多层 `∃` 证书在 legacy `env` 之外携带反证
  子树（模穷尽 `residue_clash` + 单项平方符号 `atom` 两类），搜索
  生成范围与门禁、独立重放口径见
  [quantified-refutations.md](reports/quantified-refutations.md)。
- 第 9 题完整命题仍 `UNKNOWN`：对每个正整数 `m`，`D=m²+1`、
  `m(m+1)`、`m²+2` 三族的正整数解已核验且 `D` 非平方
  （[witness-invariants.md](reports/witness-invariants.md) 三族表）；
  尚缺任意非平方 `D` 的初始解（如 `D=7` 不在三族内）。
- 贡献区分：LLM 提出通用路线（表示事实图、通用实例化、反例树
  骨架等设想）；程序搜索具体恒等式、参数与组合（候选见证、模数、
  组合系数）；独立 Python 精确核验（`qcheck` 等以整数/分数精确
  算术重放，不信任搜索器）。这是 Python 精确核验，**非 Lean
  形式化**，亦非新定理（第三轮仅复用已有内核规则）。

## 三批隔离盲测（按真实时序分列，不得合并为一次盲测）

后批设计受前批经验影响，只能在批内读基线→最终；合并计数不作
盲测通过率。各批题面与答案键在解封后归档原样保留，不改写。

| 批次 | 题数 | 基线 → 最终 | 说明与证据 |
|---|---:|---|---|
| 第 1 批 | 8 | 2 → 2 | 无新路径覆盖（2 PROVED / 6 UNKNOWN，0 误判；两证由既有路线给出）。[four-holdout.md](reports/four-holdout.md) · [评分](results/four/transfer/scoring.json) · [题面](benchmarks/four_holdout.json) |
| 第 2 批 | 9 | 3 → 5 | 新增 rep-02、rep-09 两证（类外真 2、假 2 全 UNKNOWN）。[form-specialize.md](reports/form-specialize.md) · [结构评分](results/four/structural/scoring.json) · [题面](benchmarks/representation_holdout.json) · [答案键](results/four/representation_key.json) |
| 第 3 批 | 8 | 3 → 7 | 3 真全证；5 假中 4 反例（r01/r03/r05/r07，均模穷尽，模数 4/4/4/2，参数 n=0/2/-2/-2）、r08 UNKNOWN，0 误判。[量化反例报告](reports/quantified-refutations.md) · [评分](results/four/refutation/scoring.json) · [题面](benchmarks/refutation_holdout.json) · [答案键](results/four/refutation_key.json) |

第三批归档时已在交付树用独立 CLI 进程复验第 10 题、rep-02、
rep-09 与第三批全部 7 张 final 证书（原题 1 张、代换证书 2 张、
第三批 7 张，共 10 张，10/10 通过），并在交付树重新搜索第三批
8 题：7 项判定正确（4 反例、3 证明）、1 项未决（r08）。

历史摘要勘误（归档不改）：旧摘要与
[kernel-summary.json](results/four/kernel-summary.json) 中的
`pending` 状态值是对应历史轮次的快照，已被后续独立验收覆盖，
不作当前结论；当前计数以上表及下方回测为准。结构摘要的
`preregistration.sealed_input_sha256` 残留字段同理保留原样，
真实输入以其 `input.file_sha256` 与独立散列为准
（见 [form-specialize.md](reports/form-specialize.md)）；最新回测
摘要 [retest-old9/summary.json](results/four/retest-old9/summary.json)
的同一字段已与 `input.file_sha256` 及题面文件散列一致
（`7016fbda…`），残留值仅存于旧 structural 历史摘要。

## 已知题回测（非盲测，解封后以最终树重跑）

| 回测 | 题数 | 结果 | 证据 |
|---|---:|---|---|
| 最近已知题回归 | 18 | 13 证 / 5 未知 | [summary.json](results/four/regression-refute/summary.json) · [COMPARE.md](results/four/regression-refute/COMPARE.md)（含第 9 题 UNKNOWN 与第 10 题 API/CLI 双证书） |
| 旧第 1 批回测 | 8 | 3 证 / 2 否 / 3 未知 | [summary.json](results/four/retest-old8/summary.json) |
| 旧第 2 批回测 | 9 | 5 证 / 2 否 / 2 未知 | [summary.json](results/four/retest-old9/summary.json) |

旧成绩细节留在对应报告：第一轮
[four-squares.md](reports/four-squares.md) 与
[form-kernel.md](reports/form-kernel.md)、第二轮
[form-specialize.md](reports/form-specialize.md)、第三轮
[quantified-refutations.md](reports/quantified-refutations.md)。

## 研究边界

- 正式结论只认允许的初等推理规则与独立精确重放；搜索失败恒为
  `UNKNOWN`，不作否定或存在性结论；有限实验不冒充一般证明。
- 第三轮搜索生成范围：≤1 个全称参数、至少两层 `∃`、体为
  Atom/Predicate 合取、无量词 given；单层/双参/`Or` 体等情形
  维持旧口径（核验器仍按绑定规则接受合规树证书）。
- 过时区间测试已隔离：关 `invariants` 保留原 UNKNOWN 精确断言，
  默认入口另断言 `interval_induction` 证明与独立核验
  （`tests/test_kernel_guards.py` 与
  `tests/test_arithmetic_integration.py` 对应案例，见量化反例报告
  基线核查节）。

## 剩余问题与下一项

1. **下一项（未开始）**：多条件合取时跨前提联立矛盾，如 r08
   （`x+y=n ∧ xy>n²`）——单原子模/符号矛盾不足，需要由合取各
   条件的联立导出矛盾。泛化测试另行封存新批，不改原盲测。
2. 第 9 题：覆盖其余非平方 `D` 且带严格递降量的参数变换。

## 证据与复现

```bash
python3 -B -m descent verify 'exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n' results/four/kernel-api.json --domain natural
sha256sum -c results/four/refute_sha256.txt
python3 -B -m unittest tests.test_qrefute tests.test_kernel_guards tests.test_quantified tests.test_frozen tests.test_whitelist tests.test_qrep tests.test_qrep_kernel tests.test_qspecialize tests.test_qspecialize_kernel tests.test_four_transfer tests.test_guard_feedback
git diff --check
```

冻结清单分轮：第一轮 [descent_sha256.txt](results/four/descent_sha256.txt)
（106 项）、第二轮 [specialize_sha256.txt](results/four/specialize_sha256.txt)
（108 项）均为历史快照；当前契约以
[refute_sha256.txt](results/four/refute_sha256.txt)（108 项）与内核
版本 1.6 为准。
