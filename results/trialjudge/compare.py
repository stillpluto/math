"""trialjudge 比较器：local 相对各对照的独有/丢解与采纳标准判定。

无键模式输出逐题状态矩阵与 pre-key 独有/丢解表。
带键模式（--key，仅在全部臂落盘并冻结之后使用）：先复核 freeze.json
全部文件散列，通过后才读取键文件。冻结键 schema（amendment-13）：
列表 [{id, truth, rationale}]，truth 为布尔（true->PROVED,
false->DISPROVED），rationale 只忽略不使用；另兼容旧
{id: PROVED|DISPROVED} 映射与 [{id, expected}] 列表，其余格式中止不猜测。
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
COMPARATORS = ["construct_off", "construct_ablation", "eq_projection",
               "main_discovery"]
ALL_ARMS = ["main_default", "main_discovery", "construct_off",
            "construct_ablation", "construct_local", "eq_projection"]
LOCAL = "construct_local"
SOLVED = ("PROVED", "DISPROVED")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_freeze(run_dir: Path) -> list[str]:
    freeze_path = run_dir / "freeze.json"
    if not freeze_path.is_file():
        return ["freeze_missing:%s" % freeze_path]
    freeze = json.loads(freeze_path.read_text(encoding="utf-8"))
    problems = []
    for rel, want in (freeze.get("files") or {}).items():
        p = run_dir / rel
        if not p.is_file():
            problems.append("freeze_file_missing:%s" % rel)
        elif sha256_file(p) != want:
            problems.append("freeze_sha_mismatch:%s" % rel)
    return problems


def load_key(path: Path) -> dict[str, str]:
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    out: dict[str, str] = {}
    if isinstance(data, dict) and data and all(
            isinstance(v, str) for v in data.values()):
        items = data.items()
        for cid, val in items:
            if val not in SOLVED:
                raise ValueError("key_value_bad:%r" % val)
            out[str(cid)] = val
        return out
    if isinstance(data, list):
        for row in data:
            if not isinstance(row, dict) or "id" not in row:
                raise ValueError("key_row_bad:%r" % (row,))
            if isinstance(row.get("truth"), bool):
                # 冻结 schema: truth 布尔, true->PROVED, false->DISPROVED;
                # rationale 字段忽略, 不进入比较或搜索。
                out[str(row["id"])] = "PROVED" if row["truth"] else "DISPROVED"
            elif row.get("expected") in SOLVED:
                out[str(row["id"])] = row["expected"]
            else:
                raise ValueError("key_row_bad:%r" % (row,))
        return out
    raise ValueError("key_schema_unsupported")


def status_matrix(run_dir: Path, arms: list[str]) -> dict[str, dict[str, str]]:
    matrix: dict[str, dict[str, str]] = {}
    for arm in arms:
        summary = run_dir / arm / "summary.json"
        if not summary.is_file():
            continue
        data = json.loads(summary.read_text(encoding="utf-8"))
        for mode, records in (data.get("runs") or {}).items():
            for rec in records:
                matrix.setdefault(str(rec["case_id"]), {})[arm] = \
                    rec.get("status")
    return matrix


def compare(matrix: dict, key: dict | None) -> dict:
    def solved(st):
        return st in SOLVED

    def correct(cid, arm, st):
        return key is not None and solved(st) and key.get(cid) == st

    def misjudged(cid, arm, st):
        return key is not None and solved(st) and key.get(cid) not in (None, st)

    per = {}
    for comp in COMPARATORS + ["main_default"]:
        rows = {"unique_solved": [], "lost": [], "both_solved_same": [],
                "both_solved_diff_status": [], "neither": []}
        post = {"unique_correct": [], "lost_correct": [],
                "local_misjudged": [], "comparator_misjudged": []}
        for cid in sorted(matrix):
            st_l = matrix[cid].get(LOCAL)
            st_c = matrix[cid].get(comp)
            if solved(st_l) and not solved(st_c):
                rows["unique_solved"].append(cid)
                if correct(cid, LOCAL, st_l):
                    post["unique_correct"].append(cid)
            elif solved(st_c) and not solved(st_l):
                rows["lost"].append(cid)
                if correct(cid, comp, st_c):
                    post["lost_correct"].append(cid)
            elif solved(st_l) and solved(st_c):
                (rows["both_solved_same"] if st_l == st_c
                 else rows["both_solved_diff_status"]).append(cid)
            else:
                rows["neither"].append(cid)
            if misjudged(cid, LOCAL, st_l):
                post["local_misjudged"].append(cid)
            if misjudged(cid, comp, st_c):
                post["comparator_misjudged"].append(cid)
        per[comp] = {"pre_key": rows, "post_key": post if key else None}
    return per


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--run-dir", required=True)
    ap.add_argument("--key", default=None,
                    help="仅冻结后使用；先复核 freeze.json 再读键")
    ap.add_argument("--out", default=None, help="结果 JSON（缺省打到 stdout）")
    ap.add_argument("--arms", default=",".join(ALL_ARMS),
                    help="臂子集（烟测用 main_default）")
    args = ap.parse_args(argv)
    run_dir = Path(args.run_dir).resolve()
    arms = [a for a in args.arms.split(",") if a]

    key = None
    if args.key:
        problems = verify_freeze(run_dir)
        if problems:
            print("KEY_NOT_OPENED freeze 复核失败: %s" % problems,
                  file=sys.stderr)
            return 2
        try:
            key = load_key(Path(args.key))
        except Exception as exc:
            print("KEY_NOT_OPENED 键格式不符: %s" % exc, file=sys.stderr)
            return 2

    matrix = status_matrix(run_dir, arms)
    replay_path = run_dir / "replay_main.json"
    replay = json.loads(replay_path.read_text(encoding="utf-8")) \
        if replay_path.is_file() else None
    replay_all_pass = bool(replay) and replay.get("n_certs", 0) >= 0 and \
        replay.get("n_verified") == replay.get("n_certs") and \
        replay.get("n_certs", 0) > 0

    result = {"schema": "trialjudge-compare/1", "arms": arms,
              "n_cases": len(matrix), "matrix": matrix,
              "key_loaded": key is not None,
              "replay_main_all_pass": replay_all_pass,
              "comparisons": compare(matrix, key) if LOCAL in arms else {}}
    if key is not None and LOCAL in arms:
        conds = {
            "zero_misjudgement_local": all(
                not v["post_key"]["local_misjudged"]
                for v in result["comparisons"].values()),
            "replay_all_pass": replay_all_pass,
            "unique_vs_each_comparator": all(
                len(result["comparisons"][c]["post_key"]["unique_correct"]) >= 1
                for c in COMPARATORS),
            "no_loss_vs_each_comparator": all(
                not result["comparisons"][c]["post_key"]["lost_correct"]
                for c in COMPARATORS),
        }
        result["adoption"] = conds
        result["lossless_gain_claim_allowed"] = all(conds.values())
        result["verdict"] = ("无损提升" if result["lossless_gain_claim_allowed"]
                             else "未通过采纳标准（不得宣称无损提升）")
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.out:
        out = Path(args.out)
        if out.exists():
            print("ERROR: --out 已存在，不覆盖: %s" % out, file=sys.stderr)
            return 2
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
