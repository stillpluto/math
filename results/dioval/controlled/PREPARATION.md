# dioval controlled 公开对照准备（集成冻结前，未跑测量）

- 输入：`problems.json` 为已公开的
  `/Users/pluto/math-qmemory/results/qcontrolled/problems.json` 中
  `split == "test"` 的 10 题（qc-te-T1..T6、qc-nc1..nc4），
  逐题仅投影 `id`/`domain`/`goal` 三字段；未读取该树任何答案键，
  脚本也只使用这三个字段（`given` 固定为空串，因为输入无 given）。
  这是公开开发对照，不冒充盲测。
- 脚本：`run_controlled.py`。每题每版本一次 fresh 子进程
  `descent.qsearch.prove(goal, "", domain, discovery=True, qrep=False, time_budget=4.0)`，
  非 UNKNOWN 结论再以 fresh 子进程 `descent.qcheck.verify(..., qrep=False)` 主干核验；
  直接见证成功 = PROVED/DISPROVED 且核验通过；串行；`--out` 非空拒绝覆盖；
  证书落盘到 `<out>/certs/<label>/`，汇总含两版仓库 HEAD 与 qsearch 散列。
- 状态：本轮仅准备并以 `--dry-run` 校验输入/仓库/散列（不调用 prove/verify），
  未跑测量。集成冻结通知后，方可运行：
  `python3 run_controlled.py --main-repo <MAIN> --integrated-repo <UNIFIED> --out <NEW_OUT>`
