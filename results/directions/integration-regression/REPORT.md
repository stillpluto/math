# 集成回归复现记录（#101，冻结版）

以本目录 `summary.json` 为机器记录、`bench_regression.py` 为复现
脚本（相对路径、无逐题逻辑）。早期测量（#61/#75/#91 快照）已在
`reports/direction-integration.md` 中标注为历史，本记录以当前
冻结版本为准。

## 冻结源码（SHA-256，测量首尾复核一致）

| 文件 | SHA-256 |
|---|---|
| `descent/__main__.py` | `e4d23d280325ee31df9da51d90928633a05279c045782411181d8648dccbd169` |
| `descent/qsearch.py` | `e5838680f52b71fc928dd776919c37baecf5a6eb64ddad689d649c9e44af19af` |
| `descent/qcheck.py` | `e46373a81e74fc69245c7215ed80147b292c40d9561dc983dfafdce41fcaffb8` |
| `descent/whitelist.py` | `a43253040ef7acbead0a28476a883facbc8747bfa0688dc5181a6e9ab35cb447` |
| `descent/frozen.py` | `271cb16c85045001847fd255a897645b60b6d94534c0319ec739d0e7c0fd8e48` |
| `descent/qcombine.py` | `be0b86f562303b4fae700e87c4f3e2ea0abb54bb2c9a4abe57d5edf79deb75a1` |
| `descent/qdirection.py` | `a9ec93bbae637584f6ee628401b602c41ad359bf54780f56918fa3a2aae870b7` |
| `descent/qbranch.py` | `407180986b9957221e056096ab7967df0847f3216ddecb31dd5da3c43b123fc3` |

## 复现命令

```bash
python3 -B results/directions/integration-regression/bench_regression.py
# 口径: benchmarks/dir_{development,sealed_c,sealed_e,sealed_g,
# sealed_g_variant}.json (106条), time_budget=5, qrep=False,
# given=换行连接, 非未知以原题 qcheck.verify(...,qrep=False) 重放
```

## 结果（证/否/未知；拒收 0；坏核验 0）

| 集合 | off | ablation | on |
|---|---|---|---|
| 开发集 (22) | 13/5/4 | 15/5/2 | 16/5/1 |
| C (20) | 4/0/16 | 4/0/16 | 4/0/16 |
| E (24) | 3/2/19 | 4/2/18 | 6/2/16 |
| G (20) | 9/4/7 | 9/4/7 | 14/4/2 |
| G_variant (20) | 9/4/7 | 9/4/7 | 14/4/2 |
| 合计 (106) | 38/15/53 | 41/15/50 | 54/15/37 |
| 总耗时(s) | 13.0 | 9.1 | 9.0 |

探索计数：ablation 原子行动 32、局部新增 61、门控 6、错误 0；
on 原子行动 34、分类行动 56、回调 54、局部新增 59、门控 8、
错误 0（终局直接证据 2、组合证据 16）。

与 #91 逐条状态差为 0（三臂）；与 #75 仅 on 臂新增一例真分类
证明（E 集，分类行动终局使用，4 次回调）。on 相对 off 无已证
丢失、无已否丢失（反例保留 15/15）；G 与 G_variant 可证集全等、
组合终局证据各 5 例。

## CLI 复验（#93 失败项）

```bash
python3 -B -m descent prove 'exists y. y>0 and y*y=m*m' --given 'm!=0' \
  --discover --proof <临时cert.json>
# 输出: 已证明并核验。/ m>0 时取 m / m=0 时与前提矛盾 / m<0 时取 -m
python3 -B -m descent verify 'exists y. y>0 and y*y=m*m' <cert.json> \
  --given 'm!=0' --discover
# 输出: 核验通过。命题成立。(exit 0)
```

矛盾零支不再显示任一见证值，与更新后的测试期望一致。

## 影响面测试

```bash
python3 -B -m unittest tests.test_qdiscovery tests.test_order_cover \
  tests.test_qbranch tests.test_qcombine tests.test_direction_fallback \
  tests.test_frozen tests.test_whitelist tests.test_quantified \
  tests.test_qrefute tests.test_default_search tests.test_qrep \
  tests.test_qrep_kernel tests.test_prover tests.test_qroots \
  tests.test_qjoint tests.test_discovery_cli tests.test_entry \
  tests.test_discovery
# Ran 356 tests OK (26.6s)
```

无待诊断失败。耗时存在运行间方差（同机三臂总时约 9–14s），
状态计数稳定。
