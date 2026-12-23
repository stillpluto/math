# 研究状态（默认搜索与表示法实验分离）

本轮基线 `main@55fe1c3a507343f60a6f8185e41f2376107f95c0`。
当前内核 `nt-kernel/quantified-1.7`，
[代码散列](results/default-search/descent_sha256.txt)覆盖 111 个 `descent/*.py` 文件。

## 当前交付摘要

- **第 10 题尚未自主证出。** 原串在默认 API、统一入口和 CLI 均为
  `UNKNOWN`，见证候选从 96 增至 384 后仍然耗尽。没有生成默认搜索证书。
  见[复测报告](reports/default-search.md)与[逐次记录](results/default-search/retry.json)。
- **预设表示法实验仍可证出第 10 题。** `qrep=True` 或 `--experimental-qrep`
  显式启动。实验生成的 CLI 证书与[历史证书](results/four/kernel-api.json)
  逐字节一致，二者都通过独立核验。语言模型提出了素数、递降和乘法闭合的方向，
  开发时将其写进了规划器。程序负责搜索局部恒等式、参数及嵌入。
- 一元多项式非负证明可独立使用，普通全称引理的显式代换须重新核验证书。
  旧格式的表示法代换不能再自行启动规划器。详见[接口说明](README.md#默认搜索与表示法实验)。
- [已知题回测](results/default-search/regression.json)共 25 题，8 证、8 否、9 未决。
  `fh-05`、`rep-02`、`rep-09` 从已证明变为未决，三题都依赖预设路线的代换。
  单独开启实验后三题均重新证出并通过核验。其余 22 题结果不变。
  本轮 351 项相关测试通过。
- 第三轮量化反例已交付：多层 `∃` 证书在 legacy `env` 之外携带反证
  子树（模穷尽 `residue_clash` + 单项平方符号 `atom` 两类），搜索
  生成范围与门禁、独立重放口径见
  [quantified-refutations.md](reports/quantified-refutations.md)。
- 第 9 题完整命题仍 `UNKNOWN`：对每个正整数 `m`，`D=m²+1`、
  `m(m+1)`、`m²+2` 三族的正整数解已核验且 `D` 非平方
  （[witness-invariants.md](reports/witness-invariants.md) 三族表）；
  尚缺任意非平方 `D` 的初始解（如 `D=7` 不在三族内）。

核验采用 Python 精确算术。证明有效性和自主发现能力分别评估。

## 历史三批隔离盲测（当时启用了表示法路线）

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
当前默认搜索成绩见本页顶部。结构摘要的
`preregistration.sealed_input_sha256` 残留字段同理保留原样，
真实输入以其 `input.file_sha256` 与独立散列为准
（见 [form-specialize.md](reports/form-specialize.md)）。第三轮回测
摘要 [retest-old9/summary.json](results/four/retest-old9/summary.json)
的同一字段已与 `input.file_sha256` 及题面文件散列一致
（`7016fbda…`），残留值仅存于旧 structural 历史摘要。

## 第三轮历史回测（保留当时启用表示法的成绩）

| 回测 | 题数 | 结果 | 证据 |
|---|---:|---|---|
| 第三轮已知题回归 | 18 | 13 证 / 5 未知 | [summary.json](results/four/regression-refute/summary.json) · [COMPARE.md](results/four/regression-refute/COMPARE.md)（含第 9 题 UNKNOWN 与第 10 题 API/CLI 双证书） |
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

1. 第 10 题需要通用的中间目标生成与引理组合能力。后续以未参与开发的
   不同命题验证迁移，保持默认搜索与预设路线隔离。
2. 多条件合取时跨前提联立矛盾，如 r08
   （`x+y=n ∧ xy>n²`）——单原子模/符号矛盾不足，需要由合取各
   条件的联立导出矛盾。泛化测试另行封存新批，不改原盲测。
3. 第 9 题：覆盖其余非平方 `D` 且带严格递降量的参数变换。

## 证据与复现

[复测报告](reports/default-search.md)列出原题、预算、全部测试命令和核验条件。

```bash
python3 -B -m descent verify 'exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n' results/four/kernel-api.json --domain natural
sha256sum -c results/default-search/descent_sha256.txt
python3 -B -m unittest tests.test_default_search tests.test_frozen tests.test_whitelist
git diff --check
```

前三轮[第一份](results/four/descent_sha256.txt)、
[第二份](results/four/specialize_sha256.txt)和
[第三份](results/four/refute_sha256.txt)冻结清单均保留为历史快照。
