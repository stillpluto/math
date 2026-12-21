# 初等性审计（项目长期约束）

约束：搜索算法不限，但最终证明的每一步必须能由初等推理规则验证；
不把高级定理当可信黑盒直接引入；证明可以很长、分支很多。
规则等级与依赖见 `descent/whitelist.py`（E0 算术展开/代入/求值 <
E1 有序环基本事实 < E2 整数算术与良序 < E3 命名定理形式进入）。

## 模块审计

| 模块 | 角色 | 证明依赖 |
|---|---|---|
| `descent/statement.py` | 搜索与核验共用的精确算术底座 | E0：有理数多项式展开、代入、求值 |
| `descent/proofengine.py` | 第五阶段搜索器 | 搜索启发式不进入证明；产物规则见下表 |
| `descent/proofcheck.py` | 第五阶段独立核验器 | coeff/sos/circuit = E1；identity/eliminate = E0；整数分类/shift/scaling = E2；wamgm = E3（见下） |
| `descent/conjecture.py` | 第四阶段猜想引擎 | 不产生证明，只产生猜想；其输出不进入任何证书 |
| `descent/discovery.py` + `discocheck.py` | 代数结构发现与核验 | 多项式恒等式 E0/E1；覆盖证书用凸性（顶点最大值原理，E1 级几何事实，核验器逐格复算） |
| `descent/euclid.py` | 欧几里得分类搜索 | 只负责找证书；证书由 discocheck 复核 |
| `descent/gdescent.py` + `gdcheck.py` | 通用递降 | MIN = 良序（E2）；PY 依赖 SQ（E3，唯一分解），gdcheck 对 PY 做构造性复核；GCD/PARITY/MOD = E2；SCALE/CANCEL = E2 |
| `descent/logic.py`（旧通用证明器） | 搜索与核验 | COMBINE/COEFF/SQUARE/OVERLAY = E1；RESIDUE/SCALE_DOWN = E2；INDUCTION = E2（归纳原理）；REUSE 内嵌子证明重放，等级随子证明 |
| `descent/check.py` + `binary.py` + `forms.py` | 旧递降（对照组） | NORM/ORIENT/DISTRIBUTE/ABS/FACTOR = E3：整数对环的分解定理，实例由 `_check_norm` 复核，定理本身的人类证明在 `results/flt3.md` 附录；CONJ = E0 恒等式 |
| `descent/familycheck.py` | 第三阶段参数恒等式核验 | E0：参数多项式恒等式一次验证 |
| `descent/search.py`、`strategies.py`、`case_search.py`、`scaling.py`、`factorproof.py`、`library.py`（候选生成部分） | 仅搜索启发式 | 不进入证明依赖；启发式写得再特化也不影响证书的初等性，证书由对应核验器重放 |

## 需要显式标注的 E3 依赖

1. **加权 AM-GM（`wamgm`）**：核验器把它作为明示的命名规则
   （权重为正有理数、和为 1、指数凸组合精确匹配）。
   它在数学上可由普通 AM-GM 经重复展开得到，普通 AM-GM 又可由
   平方非负与开方存在性归纳得到——但当前证书**没有展开这条路**，
   所以凡是用了 `wamgm` 的证书（例如 Motzkin 题）应报告为
   “依赖加权 AM-GM 定理”，而不是纯展开证明。
2. **唯一分解（`SQ`/`POWER`）**：gdcheck 的 PY 与 SQ 都依赖它；
   没有展开到素因子层面，属 E3。
3. **整数对分解（`NORM` 等）**：只在旧递降对照组中使用，
   第六阶段统一调度不走这条路（白名单之外的规则一律拒绝）。
4. **几何规则（`ALTITUDE`/`SIMILAR`）**：依赖平面几何基本事实，
   属 E3，仅旧通用引擎使用。

## 与第六阶段的衔接

统一调度的证书规则全部取自 `whitelist.RULES`；`descent` 节点
把内层 gdcheck 动作展开计数，审计时按内层最高等级算。
基准报告应逐题标注：所用规则集合、最高等级、是否含 E3。
含 E3 的证书仍然可独立重放，但报告中不得表述为“全程初等展开”。
