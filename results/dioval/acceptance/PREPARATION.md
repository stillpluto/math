# dioval acceptance 准备（集成冻结前，未运行）

- 来源：`results/projcost/acceptance/run.py` 的验收逻辑原样复制到本目录 `run.py`。
- 与原稿的差异仅限文件头说明、`EXPECTED_SOURCE_SHA256` 与 `EXPERIMENTAL_NOT_KERNEL`：
  1. `descent/qsearch.py` 散列为当前引擎（main@518dd25）实测值
     `9156e5b8c485082c6e199f8b832355e40710030b379bb10a7ae4aff25e7f3f90`
     （projcost 调度改动已在该树，准备时复算确认不变）；
  2. 新增 `descent/qwitness_poly.py` 散列（准备时自 diowitness 候选树快照
     `f8bd2d5d4580cab577915a36e85cf5af5e1ce339e1ce5c5d4c3d8de8f561f561`），
     并列入 `EXPERIMENTAL_NOT_KERNEL`。
- 其余源码散列、I/K/N 输入散列（`EXPECTED_INPUT_SHA256`）、
  `--out` 拒覆盖及全部运行/比较逻辑与原稿一致，未改动。
- 冻结后、运行测量前必做：复算统一树中 `descent/qsearch.py` 与
  `descent/qwitness_poly.py` 的 sha256 并更新上述两项；其余列示源码若在统一树
  被改动则一并更新并记录（候选树准备时仅改 qsearch 并新增 qwitness_poly）。
- 将来运行：只在统一树跑公开 I/K/N 共 102 题，禁止读取 L/P 封存题。
  本轮未运行本脚本（仅编译与散列复核）。
