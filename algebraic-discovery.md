# 代数结构元搜索报告（索引）

本报告已拆分为两篇，原完整版内容全部保留在分篇中：

- [第一阶段：发现范数可乘结构](algebraic-discovery-phase1.md)
  —— 等价关系定义与更正、系数范围 $[-3,3]$ 的 784 个结构、
  96 个格点环、59/66 类等价分类、搜索规模与失败来源。
- [第二阶段：范数欧几里得分类](algebraic-discovery-phase2.md)
  —— 覆盖与否定证书、Voronoi 精确值、96 个格点环分类
  （92 PROVED、4 DISPROVED、0 UNKNOWN）、判别式与 $M(Q)$ 的归纳分析。

代码：`descent/discovery.py`、`descent/discocheck.py`、`descent/euclid.py`。
数据：`results/discovery-phase1.json`、`results/discovery-phase1-expanded.json`、
`results/euclid-classification.json`。

一句话结论：搜索器从模板出发自主发现了全部结构（无任何预置公式），
判别式 $-3,-4,-7,-8,-11$ 的环被逐个证书化为范数欧几里得，
判别式 $-12$ 的非极大阶在边界 $M=1$ 处被否定。
