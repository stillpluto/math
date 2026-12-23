# 第三轮多量词否证结构盲测（封存）

- 基准：本地 main `05eb3fe03234dcae9624783ffca613bd5765a88a`
- 题数：8
- 题目文件：`benchmarks/refutation_holdout.json`
  SHA-256：`e16806fd561e3f060f8fdc84ca0252b188c31df79028d56ba8eec90c07ee7268`
- 参考键（独立封存，不随题目分发）：`results/four/refutation_key.json`
  SHA-256：`a5ef67b75e982e872305d6535e701e883d5c96e62e6598ab79cf8425928f05b9`

本报告只报散列与题数，不含逐题结论；参考键逐题给出可独立复核的初等证据（真例为参数化见证恒等式，反例为满足给定前提的单个参数值及完备的存在性排除论证），不以有限抽样外推。

## 预注册评测协议（冻结）

- 两冻结版本共用同一主 API 与默认预算，不另行调参，不增删题。
- 每题在独立进程中运行与核验，单题上限 90 秒；超时按 UNKNOWN 计。
- 每版本逐题记录结果，分别统计 PROVED、DISPROVED、UNKNOWN 三类计数；误判指与参考键期望相反的 PROVED/DISPROVED 断言，UNKNOWN 单列、不计误判。
- 同一题集在两个冻结版本上逐题比较，只报计数与变化汇总。
