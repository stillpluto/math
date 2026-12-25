# Lean 4 正式重放

[check.py](check.py) 接收独立原题与 JSON 证书，生成 Lean 定理，要求编译成功并检查 `#check` 与 `#print axioms`。只允许 `propext`、`Classical.choice` 和 `Quot.sound`，拒绝 `sorry`。只有 `status=verified` 才会给出 `verdict` 并允许导出源码。

## 核验范围

| 证书类型 | Lean 核对的内容 |
| --- | --- |
| 恒等式、消元、平方和、乘积和系数非负 | 核对原始等式、代换、平方与剩余项。乘子为零时单独证明原目标 |
| 顺序、符号与余数分类 | 用全序插入或带余除法覆盖分支，逐支代入原目标 |
| 加权 AM-GM | 权重通分，补齐到二次幂项数，用两项配方与乘法保序逐层合并 |
| 自然演绎 | 引入和消去量词与连接词。对中间引理、蕴含前件、见证的取值范围分别生成证明义务 |
| [多项式因式与序关系](polyfactor.py)（`poly_factor_order`） | 分别证明因子、乘积和余项的符号，用 `ring` 核对分解恒等式，再推出原目标 |
| [有限计数](deduction.py#L11)（`finite_collision`） | 重证 `0 < K ≤ U`，用 [FiniteCount.lean](FiniteCount.lean) 在自然数区间 [0, U] 中取两个不同原像，用同一对见证核对上界、不同性和原题整除式 |
| 反例 | 构造全称命题的否定。检查具体赋值满足前提和域条件，并在需要时重放反证树 |
| 递归见证、差分与区间 | 按自然数强归纳核验基例和递推步，按剩余类或最小上界核验覆盖 |
| 齐次缩放、韦达跳跃 | 分别按首坐标或两变量之和强归纳，核对解的保持和度量严格下降 |
| 构造递降 | 用右端底数强归纳。核对指数映射、公因子约分、奇偶对称、半和差与乘积开方、代换、新解和严格下降链 |
| 整除、最大公约数、素数条件、幂见证 | 按绝对值递降构造欧几里得系数。用互素性和最大公约数的幂等式重建正整数根 |
| 互素两平方和的正因子 | 对乘积或偏移证书重证因式恒等式、互素性、正性和模 4 余数。用整数递降排除模 4 余 3 的正因子 |
| 结构化数论请求 | 对部分线性等式、同余、常数整除与矛盾规则用 `omega` 按所引前提逐步证明 |

### 信任边界

- 题面、变量域和前提由调用者独立给出。普通题的直接翻译保留原有白名单解析。量化题共享 [qformula](../descent/qformula.py) 的分词和量词作用域，[formula.py](formula.py) 另行转写原始比较两侧，保留被代数展开抵消的变量。多字符变量会编码为单字母。自然数与正整数使用 ℤ 和显式范围条件。
- 对扩展证书，Python 的 `qcheck`、`proofcheck` 或 `ntcheck` 先检查结构、引用、算术和题面绑定。预检只会阻止接收。Lean 从原题独立证明每个生成的定理，无法使用 Python 的布尔结论。部分叶子由 Lean 的 `ring`、`omega`、`linarith` 等策略重建，未逐字复刻 Python 的搜索过程。
- [Elementary.lean](Elementary.lean)、[Roots.lean](Roots.lean)、[Descent.lean](Descent.lean)、[SquareDivisor.lean](SquareDivisor.lean) 与 [FiniteCount.lean](FiniteCount.lean) 中的辅助证明随需要写入导出文件。公理检查不能单独判定初等性，审查时仍应核对定理类型、规则和条件。
- 普通 `descent` 与量化 `kernel_descent` 共用[构造树重放](constructive.py)。底层 Python 调用显式传 `descent_rules=CONSTRUCTIVE_RULES`。仅处理以右端底数下降、同次左项可缩放、奇偶镜像和相应 `ROOTS` 证据可重建的树。旧递降特例、预置 `PY` / `SQ` 以及任意度量不在正式范围。`Descent.lean` 是与前两份源码合并编译的片段，独立重放使用 `--lean` 导出的完整文件。
- `SquareDivisor.lean` 复用 `Elementary.lean` 的欧几里得系数。给定互素的 u、v，由 us+vt=1 推出 (u²+v²)(s²+t²)=1+(ut−vs)²。若模 4 余 3 的正数 a 整除右侧，选 t′=±(ut−vs) 在模 a 下的偶数代表 r，满足 0≤r<a。则 (1+r²)/a 是严格小于 a 且仍模 4 余 3 的正整数，与良序矛盾。该辅助引理由模型编写并由 Lean 证明，搜索器负责发现原题到整除条件的代数构造。
- 预设表示法 `qrep` / `qspec` 永久留在候选层。其余数论规则按真实命题的阻塞情况补充。暂不支持部分数论障碍、一般分式与求和。已列类型也存在组合限制，例如区间轨道当前要求幂基系数为整数。显式展开预算为剩余类 256 支、差分轨道每组 128 支、AM-GM 补齐后 64 项。超出翻译范围或时限均不能给出正式结论。

## 接口

推荐从仓库根目录运行 [主命令](../README.md)。也可使用 `python3 -m lean_replay.check request.json --out proof.lean`。输入为下列两种对象之一。

- 文本题传 `goal`、`given`、`domain` 和 `certificate`。无条件用空列表，单条件可传字符串，多条件按顺序传列表。
- 结构化数论题传 `target`、`givens`、`domains` 和 `certificate`。域表只接受单字母变量与 `int`。

`unsupported` 表示翻译尚未覆盖，`rejected` 表示证书或审计被拒，`timeout` 表示超时，`environment_error` 表示工具链或文件错误。默认 Lean 进程时限为 30 秒。

## 环境与重放

工具链和 Mathlib 版本见 [lean-toolchain](lean-toolchain) 和 [lakefile.toml](lakefile.toml)。按[根目录说明](../README.md)准备依赖。未设置 `LEAN_PATH` 时，主命令在本目录运行 `lake env lean --stdin`。已配置独立环境时，直接运行该环境中的 `lean --stdin`。

以下命令从仓库根目录启动，独立编译导出的文件，再运行批量验收。批量验收和测试通过 `PATH`、`LEAN_PATH` 查找 Lean 与 Mathlib。若已配置独立环境，可省略括号内切换目录和设置环境变量的四行。找不到 `lean` 时，部分测试会跳过真实编译，验收时请检查 `skipped`。

```sh
out="$(mktemp -d)"
python3 -m descent prove 'x^2>=0' --proof "$out/square.json" --lean "$out/square.lean"
(
  cd lean_replay
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lean --print-prefix)/bin:$PATH"
  cd ..
  lean "$out/square.lean"
  python3 -m unittest tests.test_mathactions_combined
  python3 -m unittest discover -s lean_replay -t .
  python3 -m lean_replay.bench "$out/batch"
)
```

基准包含 20 个正例、11 个错配目标和 9 个错误平方和。批量程序保存原始证书、Lean 文件及日志。错误分解必须在对应恒等式处被拒绝。
