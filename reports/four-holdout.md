# 四平方和迁移题（holdout）封存说明

- 基准：本地 `main` = `05eb3fe03234dcae9624783ffca613bd5765a88a`
- 工作树/分支：`/Users/pluto/math-fourblind` / `pluto/test/fourblind`（未提交、未暂存）
- 题面文件：`benchmarks/four_holdout.json`（8 题，列表，每题仅 `case_id`/`suite`/`domain`/`given`/`goal`）
- 答案文件：`results/four/holdout_key.json`（逐题真值、结构标签与初等构造/反例推理；仅供测试后评分）

## 冻结散列（文件字节，`shasum -a 256`）

| 文件 | SHA256 |
|---|---|
| `benchmarks/four_holdout.json` | `611b7cf427ce7762a16ca7affb74d74b791045c54882b64baa176ec7512deab8` |
| `results/four/holdout_key.json` | `d738ce96ac2cbaf5f7a33d09828d2d3c59d579787f9821621122c76f1abe7a2b` |

另：仅以 `case_id/domain/given/goal`（`sort_keys`、紧凑分隔符、UTF-8）的规范 JSON 计算
`canonical_cases_sha256 = f7884dbf4ce477cfed76db9ff1994659b9cf416148d0fbd9e15c3dc42fe03490`。
本说明不自引文件散列（写入散列会改变自身字节）；复现时对三文件运行 `shasum` 对照前两项。

## 结构覆盖（族级，不逐题映射）

可分离整系数对角二次形式（多项式轨道与奇偶分段轨道）、四元乘性恒等式轨道、
同余条件下的不定二次形式、模障碍近邻伪命题、三元三次 Vieta 递推、二元二次 Vieta 递推。
共 8 题、至少两种实质不同结构；不含第 10 题原题，不靠变量改名重复既有题面。

## 本轮只做检查（未运行证明搜索）

1. 输入可解析：8/8 通过现有 `qformula` 路径 `compile_context → parse_formula/parse_given → check_domain → prepare`。
2. 参考真值独立小检查：展开恒等式在有限样本上求值核对、模 $4$/模 $8$ 平方剩余集合核对、
   两条递推的前若干项守恒/递增核对。有限求值仅作健全性检查，不作证明；真值依据是答案键中的
   初等构造展开与模障碍推理。未调用证明搜索、未硬编码证明、未引入高级黑盒定理、
   未按测得分数调题（本轮未测分）。

复现（在专用工作树根目录执行）：

```sh
shasum -a 256 benchmarks/four_holdout.json results/four/holdout_key.json reports/four-holdout.md
PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 python3 -B - <<'PY'
import json, sys
sys.path.insert(0, ".")
from descent.qformula import compile_context, parse_formula, parse_given, check_domain, prepare
for c in json.load(open("benchmarks/four_holdout.json", encoding="utf-8")):
    eg, ev, _ = compile_context(c["goal"], "\n".join(c["given"]))
    gf = parse_formula(eg)
    gfs = parse_given(ev) if ev.strip() else []
    check_domain(c["domain"], gf, *gfs)
    prepare(gf, gfs)
    print(c["case_id"], "PARSE_OK")
print("8/8 PARSE_OK")
PY
```

## 预注册测量方式（独立测试须遵守）

- 相同预算：8 题一律使用同一预算（建议沿用既有基准的默认 `prove` 入口不传预算参数、
  子进程超时 90 秒）；禁止逐题调预算、看结果后改题或挑选入口中的最高分合并报告。
  API 与 CLI 入口若并行测须分别报告。
- 输入隔离：搜索只接收每题的 `goal`/`given`/`domain`；测试开始前及搜索中禁止读取
  `results/four/holdout_key.json` 或本说明中的结构提示，答案键仅在全部运行结束后用于评分。
- 分开报告三类结果，不得互相折算：
  1. **局部可核验变换（LOCAL_ONLY）**：搜索产出的、经独立重放核验的单步/局部变换或引理，
     但没有独立证书重放出原题整题结论时只记此项，**不记 PROVED**；
  2. **完整证明（PROVED）**：仅当独立核验进程重放整题证书通过（既有 `verify` 路由）；
  3. **完整反例（DISPROVED）**：仅当独立核验进程对整题反例证书通过。
- 其余状态 `UNKNOWN/REJECTED/ERROR/TIMEOUT/VERIFY_FAILED` 如实分开报告；有限样本通过、
  局部变换成功或搜索失败都不得记作整题证明/反证，也不得解释为不存在证明。
- 冻结后禁止静默改题面或答案：若独立审查发现键误，须标记该题 `INVALID` 并注明理由、
  从分母剔除另报，不得看结果后替换题目；任何更正须新散列并报告。
- 难度不随测得分数调整；本轮不运行搜索器，独立测试待后续新指派。
