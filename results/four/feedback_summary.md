# 四平方和缺口反馈（任务 A）结果摘要

结论：原题（第10题）仍 UNKNOWN。本轮只新增逐分支 guarded_lift
候选与有限诊断，不构成整题证书，不主张模覆盖或递归闭合。

## 做了什么（默认全部保持旧行为，扩展须显式开启）

- 小平移：`translation_bound`（默认 1，上限 3）。核验器同步只接受
  |平移|≤3 的严格整数，并核对 F 与基变换的一致性（旧 ±1 证书是子集）。
- 同倍率多基：`bases_per_k`（默认 1）。>1 时每倍率保留至多该数目的
  规范化互异已核验基变换（abs 分量符号定向 + 分量排序去重，
  仅搜索截断启发式）。四平方和实测 K=2 有 3 个配对类、K=4 仅 1 类
  （原始枚举 1536 个 r=0 基变换去重后 4 类）。
- 缺口反馈：`feedback=[{"k","r","condition"}]`（须调用方先独立核验）。
  由倍率素因子幂导出旧模数，枚举旧等式余数解得到每 (K,r) 已支持的
  旧参数余数，补集为排序信号；同组候选按新支持缺口数降序先做例子
  搜索，零分后排不剪除，截止未处理记 `feedback_deferred`。

## 主实验数字（results/four/feedback_lifts.json，guarded-lifts/2）

每模式总时限 120s、平移硬限 8192；扩展 translation_bound=2、bases_per_k=3。

| 模式 | 分支 | 平移评估 | 状态 | 耗时 |
|---|---:|---:|---|---:|
| 基线（归档复用） | 64 | 320 | complete | 11.97s（原运行记录） |
| 扩展无反馈 | 1072 | 3744 | complete | 91.64s |
| 扩展有反馈 | 1072 | 3744 | complete | 88.61s |
| 合并（原+增量） | 1072 | — | — | 增量 1008，去重键 (K,r,G) |

注：合并条目的 `stats`/`elapsed_s` 字段原样保留自基线条目
（translation_evaluated=320、11.97s 为基线原运行记录），已在归档
合并条目中以 `stats_provenance` 与对比区 `stats_source` 明确标注
为基线来源，不得当作合并统计；合并搜索统计见扩展有反馈行。

- 模覆盖须分模看，不能只看最小缺口：四模式最小缺口同为 4
  （不可达 {0}，8 时 {0,4}），那是守卫分支 r>0 结构性缺口。
  高模对比（guarded_obstructions 口径，同一归档重算）：模 64
  基线可达 47/不可达 17（奇数不可达 0 类），合并 48/16（奇数 0）；
  模 128 基线 93/35（奇数不可达仅 113 类，其余 34 为偶数类），
  合并 96/32（奇数不可达 0 类，32 均为偶数类）。扩展在模 128
  消除唯一的奇数缺口类 113，这个真实变化被模 4 缺口掩盖、
  不能用“四模式相同”概括。
- 偶数与 r=0 基：守卫表不含 r=0，其偶数类缺口不计入守卫缺口。
  模层面 K=2 的 r=0 基覆盖全部偶数余数类（N=2n），K=4 覆盖
  4|N 类；基线守卫表+r0 在模 128 仅剩奇数 113 缺口，合并表+r0
  在模 128 无缺口。实际一步到达偶数仍依赖前驱表示存在（递归
  闭合问题），本轮不证、也不把模覆盖当实际覆盖。
- 实际单步（有限诊断，奇数 1..500）：基线 245/250，未覆盖
  [113,241,369,449,497]；扩展两模式与合并均为 250/250。
- 449：基线在前驱 (K=2,r=1,n=224，仅 1 个无序旧表示) 与
  (K=4,r=1,n=112，3 个表示) 下无一分支命中；扩展后两前驱分别有
  168 / 60 条分支给出有序旧解满足其 G，故 449 的有限单步缺口
  由候选缺失（±1 与单基不足）解释。但模 8（449≡1，两表均可达）
  与模 128（449≡65，两表均可达）都不能检出 449 类障碍，只能
  说低模未检出，不代表更高模数无障碍：另一组已用模 512 证实
  基线守卫表对 449+512j 类确实有障碍。本轮模计算上限为 128，
  未对扩展表作 512 结论；有限单步命中也不证明递归闭合。
- 反馈效果：完整枚举下两扩展模式集合完全相同（排序不改变集合，
  feedback_scored=3692、deferred=0）。14s 截断探针中反馈缓冲
  枚举使原始产量下降（一次运行 118 vs 166）但有限覆盖同为
  250/250（墙钟截止有运行间波动）；反馈当前定位为排序信号，
  未证得提速。截断一律记 truncated/deferred，不作排除结论。

## 复现

    PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_feedback \
      --spec <spec4.json> --baseline-archive results/invariants/guarded_lifts.json \
      --out results/four/feedback_lifts.json --focus-target 449 \
      --time-budget-s 120 --translation-limit 8192 \
      --translation-bound 2 --bases-per-k 3 --step-max 500
    PYTHONHASHSEED=0 python3 -B -m benchmarks.guarded_feedback \
      --verify results/four/feedback_lifts.json
    PYTHONHASHSEED=0 python3 -B -m unittest tests.test_guard_feedback tests.test_guarded_lifts tests.test_guarded_obstructions

## 未解决风险

- 扩展表 1072 分支含大量同族条件；递归任务仍须按 (K,r,G) 与实际
  前驱过滤，不能把有限 250/250 当全称覆盖。
- 同倍率多基的规范化去重是搜索启发式（分量置换归一类），类外基
  在 bases_per_k 封顶下是截断不是不存在（stats 有计数）。
- translation_bound 上限 3 已与核验器一致；再扩大须同步改核验界。
