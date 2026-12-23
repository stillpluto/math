# 调度版回归记录（schedule-regression，#134）

由 #130 实测数据精简转录（未重跑）；本记录是已公开样本上的
回归测量，**不是新的独立盲测**。更早期快照（#61/#75/#91/#101）
结果见 `reports/direction-integration.md` 的历史段，不再作为
当前结论。

## 复现入口

```bash
PYTHONHASHSEED=0 python3 -B results/directions/schedule-regression/bench_schedule.py \
    --out results/directions/schedule-regression/rerun-<unique>.json
# 只核对候选树冻结 SHA（自建临时副本需数秒，不跑回归）：
python3 -B results/directions/schedule-regression/bench_schedule.py --check-only
# 轻量自检（覆盖拒绝/补丁SHA/摘要一致性）：
python3 -B results/directions/schedule-regression/bench_schedule.py --self-test
```

脚本从命令行接收候选树（ `--candidate-root`）或自建（基提交
`8e7ebda5…` + `results/directions/repro/discovery-v1.patch`
（`1302128a…`）+ `schedule-v1.patch`（`ff9a4d72…`）在系统临时
目录应用）、公开输入根（默认由脚本位置推定的仓库根，含
`benchmarks/dir_development.json`、
`dir_sealed_{c,e,g,g_variant,i,k}.json`）与全新输出路径（已存
在即拒绝覆盖）。运行前逐文件核对 `schedule-v1.json` 登记的
冻结 SHA（含 `descent/qproject.py` 与 `tests/test_qproject.py`），
不符即停。口径：time_budget=5、qrep=False、given 多行以换行
连接、原计数、串行、PYTHONHASHSEED=0；非未知证书以原题
`qcheck.verify(..., qrep=False)` 重放，坏证即停。机器记录为
同目录 `summary.json`（逐条状态与计数摘要；无参数化逐题逻辑）。

## 结果（#130 实测，冻结版 schedule-v1）

| 集合 | off* | ablation | on |
|---|---|---|---|
| 开发集 (22) | 13/5/4 | — | 16/5/1 |
| C (20) | 4/0/16 | — | 4/0/16 |
| E (24) | 3/2/19 | — | 7/2/15 |
| G (20) | 9/4/7 | — | 14/4/2 |
| G_variant (20) | 9/4/7 | — | 14/4/2 |
| I (40) | — | — | 19/8/13 |
| K (32) | — | 19/1/12 | 19/1/12 |
| 合计 | — | — | 93/24/61（178 条） |

表内 off 为 #101 冻结记录（106 条口径），ablation 仅 K 组
实测。on 臂拒收 0、坏核验 0。

消耗（on，178 条合计）：节点 6170、候选 2099、Exists 节点
156；原子行动 88、分类行动 69、回调 60、局部新增 189
（终局实际使用仅 3 例，见下）、门控 18、错误 0。project
调度：started 342（每启动计 1 节点）、rejected 277、passed 65、
skipped_shape 0；拒绝原因 ground_const_false 236、
ground_bounds 23、ground_eq_inconsistent 18。G/G_variant 两侧
project started=0（未触及，均为原子目标路径）。

## 与冻结旧记录的逐条差（见 summary.json comparisons）

- 106 条 vs #101 冻结 on：仅 1 例状态变化（E 集一例由未知转
  证明）；无已证或已否丢失。
- I 40 条 vs trials/i/on：逐条状态全等（19 证集合相同），
  project 在 I 上 started 7 且全 pass、未拒绝任一候选。
- K 32 条：vs 主干 default 无丢失、多 5 例证明；vs discovery-v1
  无丢失、多 5 例证明；vs local/on（独立合成原型）各多 5 例、
  仅少 1 例（见下）。K 的 ablation 与 on 逐条状态相同，
  说明 K 上 compose 组件（联合/分类）未改变任何结论。

## 调度诊断（旧公开样本上，94/116/121 系列证据汇合）

- 旧证恢复：discovery-v1 因内层候选试用耗尽共享见证预算而丢
  两例主干旧证；schedule 版以 project 必要条件在已计费候选
  上先行排除无望外层候选（K 上各 started 5、拒绝 4），两例
  均在第 6 个候选处恢复证明。106 上同机制使一例晚位自然
  证明在第 14 个候选可达（project 拒绝 12/13）。这是同一
  预算口径内的路径差异，非额度放大。
- 内层增益保留：K 上两例局部见证增益在 schedule 版终局仍
  实际使用（local_used 各 1，ablation 亦然）；106 上局部
  终局使用 1 例。计数以实际终局节点为准，不以探索过计。
- 新增证明：106 一例（上）、I 无新增（与旧 on 全等）、K
  相对主干多 5 例，其中 2 例在出现于候选上限附近时由
  project 拒绝无望候选后于上限内闭合（一例恰在第 96 候选）。
- 仍未解一例：K 的一例在 trials local/on 中由独立合成原型
  证明，schedule 版本次窗口内三臂均未解（候选 38 耗尽、
  project started 3 全 pass、未拒绝）。仅表明本次窗口内
  未解；另一独立诊断（#121 探针记录）指出主干路径是在
  量词子树节点额处被剪枝、仅放宽该额即可到达同一见证，
  故本记录不作“必须联合合成”之类未经证实的断言。
- 失效面：无已证/已否丢失；G 与 G_variant 可证集与可否集
  在 on 臂完全一致。耗时存在运行间方差，总量级同量级。

## 限制

- 仅覆盖上述公开集合与冻结补丁重建树；未在其他题组、未见
  输入或新开发源码上验证，不作泛化结论。
- project 拒绝仅基于已确认可行赋值上的必要条件（有限样本
  只排除候选，健全性由最终独立重放保证）；其拒绝原因计数
  为搜索侧统计，不构成命题层结论。
