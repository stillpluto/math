# 方向分裂实验：自主提出、排序与使用序分类条件

基线 `bb901e245fb03c52ed1dd4b73ad8a2d57221bfae`（`pluto/feat/dircases`）。
可信规则 `order_cover` 已由前一阶段独立审查通过（E1，
`nt-kernel/quantified-1.8`）；本轮仅修搜索侧四个复现问题，
不改内核/白名单/冻结。先行结论不变：既有 `or_elim` 只能消费
已证覆盖，分支内可解不等于原题可证；全部结论以原题证书经
`qcheck.verify(..., qrep=False)` 重放为准。

## 1. 可信规则回顾（未改动）

`order_cover` 证书仅含 `rule`；核验端从目标 `Or` 的 2 或 3 个
Atom 叶重算：各叶须为同一非零多项式 `P` 的非零有理倍（方向按
倍数翻转符号集）、关系只取 `=`/`>=`/`>` 且无模数、变量在作用域
内，符号并集恰覆盖正/零/负（严格互补二分、标准三分及重叠叶
均可，只证覆盖不宣称互斥）。拒绝非比例、漏符号、零多项式、
整除叶、`!=` 叶、域外变量、四叶/错结构与额外字段。
`order_cover` 带来的增益：off→on 中至少一种模式 proved 的题
（P1–P12），即覆盖叶子使原本无法合成的分类可重放；
**引导独有增益**：guided 与 unguided 同池同上限下仅 guided
proved、或 guided 尝试数更少（P2/P3/P9 由 unknown 变 proved，
P6/P8/P13 attempts 1–2 对 2–3 且无引导需嵌套第二层）。

## 2. 本轮四项修复（仅 `descent/qsplit.py`、`descent/qsearch.py`）

计数口径统一定义：一次“尝试”= 某搜索节点上对一个候选的评估
（含二分第一、失败再三分两模式），`records[].layer` 是该节点
祖先路径上的已嵌套分裂层数，与同一路径内更深层的独立尝试
相区分；`branch_trials` 只数真实叶（Atom 支）搜索次数，
嵌套 `Or` 中间节点不计；上限 24 在每次叶搜索前严格检查，
递归三分中途达顶即中止该模式，绝不越界（单测以 23 起始验证）。

1. **见证池不泄漏**：此前 `order_splits=True` 在根层把所有 gamma
   序原子（含普通 given 前提，如 `1-x>=0`）扩进见证池，导致无
   分类直证与 off 分叉。现仅登记 `_proof_for_cover` 实际引入的
   当前分支叶原子对象（`id` 同一性），增补只认此集，分支退出
   即摘除；根层/普通前提永不登记，主流程无分类部分与关闭时
   候选池完全一致。回归：P12 off unknown，on 经真实分类
   （`final` 非空）proved，不再无分类直证。
2. **常数残余统一过滤**：原子残余、域残余、析取支残余与通用池
   一律滤去无变量（常数）多项式，先规范化去重并滤掉祖先层已用
   分裂子等不可用候选，再取每节点上限 3，常数不再争抢名额。
3. **叶试错严格计数**：如上口径，`branch_trials` 仅真实叶、
   逐叶前置检查、递归不越界；假命题 C2 在新口径下 att13/tr24
   触顶后由既有反例路径判 disproved，不冒充 proved。
4. **`_failed_atoms` 空 ≠ trivial**：未被恒真/gamma 满足的分量
   中，蕴含/否定/量词/谓词等未识别联结词记哨兵，永不判平凡；
   见证成立另须域义务已证（自然/正域经 `domain_proof_for` 回调，
   其余域显然性）。新增域残余候选（`residual_domain`）：自然域
   见证 `x-1` 本身的非负义务即分裂子来源（与 `1-x` 互补对由
   二分/三分覆盖，不以有限取值代替覆盖），P13 据此在主搜索以
   单层二分 proved（off 的 proved 来自主流程外的既有递归见证
   补救，两者来源明确区分；含 `y>=0` 体的自然域变体 off 未知、
   guided proved）。

搜索入口不变：`prove(..., order_splits=False, split_guidance=True)`
仅关键字、默认关闭；guided/unguided 同候选池、同上限（3 候选/
24 叶试错/2 层）、同节点与见证预算，仅排序不同（残余降序 vs
生成序）；`stats.splits` 记录来源、残余分、layer、尝试/试错/
失败与最终证书提取的 `final`。

## 3. 实测消融（5s/题，`qrep=False`）

P13 off 的 proved 为既有补救路径、非分裂（`final` 空）；
其余 proved 均已独立重放。全部用时远低于 5s。

| 题 | off | guided | unguided |
|---|---|---|---|
| P1-real-abs | unknown(0.006s,att0,tr0,-) | proved(0.003s,att1,tr2,a/dich) | proved(0.001s,att1,tr2,a/dich) |
| P2-real-max | unknown(0.009s,att0,tr0,-) | proved(0.015s,att1,tr2,a-c/dich) | unknown(0.018s,att3,tr6,-) |
| P3-real-min | unknown(0.009s,att0,tr0,-) | proved(0.006s,att1,tr2,a-c/dich) | unknown(0.022s,att3,tr6,-) |
| P4-real-binor | unknown(0.009s,att0,tr0,-) | proved(0.005s,att1,tr2,a-c/dich) | proved(0.005s,att1,tr2,a-c/dich) |
| P5-real-trinor | unknown(0.001s,att0,tr0,-) | proved(0.002s,att1,tr4,a/tric) | proved(0.002s,att1,tr4,a/tric) |
| P6-real-shiftabs | unknown(0.001s,att0,tr0,-) | proved(0.001s,att1,tr2,1-a/dich) | proved(0.004s,att3,tr6,a/dich,1-a/dich) |
| P7-int-abs | unknown(0.001s,att0,tr0,-) | proved(0.001s,att1,tr2,a/dich) | proved(0.001s,att1,tr2,a/dich) |
| P8-nat-max | unknown(0.007s,att0,tr0,-) | proved(0.022s,att1,tr2,a-c/dich) | proved(0.048s,att3,tr6,c/dich,a-c/dich) |
| P9-renamed-scaled | unknown(0.011s,att0,tr0,-) | proved(0.006s,att1,tr2,a-b/dich) | unknown(0.019s,att3,tr6,-) |
| P10-zero-boundary | unknown(0.002s,att0,tr0,-) | proved(0.005s,att2,tr6,1-a/tric) | proved(0.004s,att2,tr6,1-a/tric) |
| P11-flipped-or | unknown(0.001s,att0,tr0,-) | proved(0.001s,att1,tr4,a/tric) | proved(0.001s,att1,tr4,a/tric) |
| C1-product-atom | unknown(0.016s,att0,tr0,-) | unknown(0.015s,att0,tr0,-) | unknown(0.015s,att0,tr0,-) |
| C2-false-or | disproved(0.003s,att0,tr0,-) | disproved(0.106s,att13,tr24,-) | disproved(0.105s,att13,tr24,-) |
| C3-sos-control | proved(0.002s,att0,tr0,-) | proved(0.002s,att0,tr0,-) | proved(0.002s,att0,tr0,-) |
| P12-root-given | unknown(0.002s,att0,tr0,-) | proved(0.002s,att1,tr2,1-x/dich) | proved(0.001s,att1,tr2,1-x/dich) |
| P13-nat-domain | proved(0.005s,att0,tr0,-) | proved(0.003s,att1,tr2,1-a/dich) | proved(0.008s,att2,tr4,a/dich,1-a/dich) |

无增益：C1 单原子乘积目标三模式皆 UNKNOWN（符号分类不足，
正确不强行）；C3 对照确认无分裂路径不变。P2/P3/P9 无引导
失败是共享见证预算被错误候选枚举耗尽，属排序成本而非覆盖
规则问题。P10 计数 att2 含其普通引入子目标上的一次失败尝试
（layer 区分见 records），最终以主节点三分闭合。

## 4. 可重跑探针（脱离临时目录）

```bash
python3 -B -m unittest tests.test_qsplit tests.test_frozen \
  tests.test_quantified tests.test_default_search
python3 -B - <<'PY'
from descent import qsearch, qcheck
goal = 'exists y. y>=0 and y*y=(x-1)*(x-1)'
for kw in (dict(order_splits=False),
           dict(order_splits=True, split_guidance=True),
           dict(order_splits=True, split_guidance=False)):
    r = qsearch.prove(goal, '1-x>=0', 'real', 5.0, qrep=False, **kw)
    ok = None
    if r['certificate']:
        ok = qcheck.verify(goal, r['certificate'], given='1-x>=0',
                           domain='real', qrep=False)
    print(kw, r['status'], ok, r['stats']['splits']['final'])
PY
```

`tests/test_qsplit.py` 共 26 例：覆盖规则正反例（含篡改、缺支、
额外字段、域外变量、整除/`!=` 叶、禁 qrep 重放）、off/无引导/
引导、real/integer/natural 域、改名缩放、零边界、翻向、根层
不泄漏、常数过滤、自然域残余、未识别联结词不平凡、叶上限
严格性（23 起始恰达 24 中止）、`witness_budget=1` 硬顶与参数
校验、历史无分裂证书兼容、whitelist E1 与 frozen 1.8 一致。

## 5. 结论边界

`order_cover` 的增益是“分支可解 → 原题可证”的覆盖合成；
引导的独有增益是多变量序问题上的排序与试错节省（P2/P3/P9
由败变胜、P6/P8/P13 尝试数减半）。未证：候选完备性、单原子
目标与乘积推理的缺口（C1）、两层以上嵌套的充分性、更大问题
上域证明回调的开销。等待独立冻结实测（集成由他任务执行）。
