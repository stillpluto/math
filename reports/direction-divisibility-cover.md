# 整除覆盖叶 divisibility_cover（隔离审查版，round 1 #4）

结论先行：已在核验器内引入最小叶子规则 `divisibility_cover`（E1 登记，
`nt-kernel/quantified-1.9`）：仅对恰为 `Or(A, Not(A))` 的合法常量整除
原子给出覆盖，不判定哪侧真，不接搜索。旧证保留、旧核拒绝新叶均有测试。
这是可信规则扩展，不是算法进步；未获最终采用，仅备隔离审查。

## 数学依据与边界

整数除以正整数 `d` 的余数要么为 0 要么不为 0，故对整系数多项式在
整数值处的常量整除原子 `A = (d | P)`，析取 `A∨¬A` 恒成立。本叶与
`order_cover` 同型：证书仅 `{rule}`，核验端从目标重算结构，分支仍由
`or_elim` 等既有规则逐一证明。严格边界（见 `qcheck._r_divisibility_cover`）：

- 目标恰为 `Or(A, Not(A))`，方向与结构逐项一致（`right.sub == A` 结构
  相等）；交换、变系数、错模数、变号均拒绝；
- `A = Atom('|')`，模数 `type is int` 且 `>=1`（拒绝 bool，如 JSON/手造）；
- 多项式整系数规范形：逐项类型须为 `Fraction`、与规范形（排序/去零项）
  全等、分母为 1（拒绝 1/2 系数、浮点系数、重复项非规范形）；
  本条拒绝结论限定于公开入口 `qcheck.verify`（含 JSON 公式解析）与
  `_Verifier.verify_node` 目标重放：`qformula.check_domain` 作为公开域
  检查入口本身不查 Atom 系数整性（JSON 公式可载分母），故叶内自查、
  不依赖调用方先行过滤；
- 变量须在当前 `params` 内；域只限 `integer/natural/positive`；
- 不扩展到任意排中、量词/谓词/`divides` 变量除数、实域；不做额外
  数论运算/枚举，不调用搜索器。

假设与放行说明：模 1、零多项式、常量多项式同样满足 `A∨¬A` 恒真，
予以放行（测试锁定）；但其必有一侧恒假。后续若接入搜索，须排除这类
无用拆分——本轮不接搜索，该条件只记录在案。

## 变更与新散列（SHA256）

仅改授权三文件并同步登记，未动搜索/默认/交付口径：

- `descent/qcheck.py` 新增 `_r_divisibility_cover`：
  `5f4811779aea9b9588a90e55b59425bbc32ad8ddb2018c4265f1174e8133211d`
- `descent/whitelist.py` 新增 E1 条目（紧邻 `order_cover`）：
  `6a49e2805d5d71541827f69b0967a3c6d976219eac93d9900225e661cea5d6c2`
- `descent/frozen.py`：解冻段落、`KERNEL_VERSION` 1.8→1.9、同步上两哈希：
  `0b4e32c346274b9e89f5a2bc02d180efd33bdc4d435ec31faefdad6ff54c40f1`
- 新增 `tests/test_divisibility_cover.py`：
  `26172cb5e7078fce9799f9cfaca9fd4a6043b4525b608b55d3dc2269bdf4b261`

范围说明（待审查确认）：`tests/test_order_cover.py` 的
`InstalledKernelTests` 同时钉住三文件 SHA 与版本（原第 34–44 行），
仅改版本行会使该方法因 SHA 钉过期而失败，故同方法内的版本行（44）
与三处 SHA 期望值同步更新为新精确值。本树复算该测试文件 SHA 为
`d844fd88…1fbf48`，尾码即 `bf48`（此前写作 `…9326` 系串中段截断、
非尾码，此处订正）；同步范围限定于该 `InstalledKernelTests` 方法的版本行与
三处 SHA 期望值，断言强度与其它行未削弱、未改动。此同步是 frozen
「修改必须同步哈希」纪律的直接后果，超出字面一行之处在此明示。

## 拒绝与兼容证据

新增测试覆盖：三整数域正例；交换/错极性/错系数/错模/变号；分数与
浮点系数（含 JSON 公式载 1/2 的全证书路径）；重复项非规范形与 bool
模数；变量除数谓词；复合/嵌套子式；额外字段；缺支与非析取目标；
作用域外变量；实域；伪规则名。用叶 + `or_elim/and_intro/assumption`
构成两支全证书：规范例 `(2|x)∨¬(2|x)`（即 #1 中被拒的伪造覆盖的
真实对应物）与非直接位置复合例
`((2|x)∧(x>=0))∨(¬(2|x)∧(x>=0))`（given `x>=0`），均经
`qcheck.verify(qrep=False)` 原题重放。旧核拒绝：除本树以同分派路径
模拟 1.8 版 `_Verifier`（无该方法 → 未知规则拒绝）对照 1.9 放行外，
独立审查已在真实 1.8 内核副本上复验（临时证据
`/private/tmp/leaf.9UeuTtOQ/out`：1.8 下 integer/positive/natural 均为
「未知规则 divisibility_cover」、real 为整除域拒绝，legacy 保留；
1.9 同条件放行），结论与本树模拟一致。本树并断言注册表版本/哈希与
现文件一致、旧 `order_cover` 手造全证书在 1.9 仍重放。原
pilot.py/pilot.json 哈希未变（`10a164f8…`/`f86a68d9…`）。

## 真实命令

```
git worktree list; git status --short --branch   # pluto/feat/diratoms @8e7ebda + #1 还原
python3 -B -m unittest tests.test_divisibility_cover tests.test_order_cover tests.test_frozen -v
# Ran 34 tests in 0.095s  OK
python3 -B -c "from descent import frozen; print(frozen.verify_frozen('.'))"   # []
```

未重跑整仓（按要求）；`test_qspecialize_kernel` 对 frozen 仅断言
`verify_frozen==[]`，已由上覆盖等价面。风险：E1 分级与「模 1/零/常量
放行」属本轮记录的登记判断，最终采用与否由 lead/独立审查决定；
`divisibility_cover` 在 descent 内仅出现于 qcheck/whitelist/frozen
三文件，搜索层未引用，无默认行为变化。未提交 Git。
