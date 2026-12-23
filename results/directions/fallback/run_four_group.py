"""四组复现实验（诊断）：在同一密封样本上比较
G0 基线 / G1 仅预算恢复 / G2 仅多前缀 / G3 两者。

副本生成：`git archive <BASE_SHA> descent` 解到临时目录，
G1/G2/G3 再覆盖已冻结 qsearch.py（sha256 断言），其中
G1 在副本中禁用多前缀扩展、G2 禁用扩展回退；所有副本不依赖
当前树中其它尚在变动的模块。逐题断言 goal/domain/given 良构
且 prove 不返回拒绝（reason 以“拒绝”开头计为 rejected 并使
脚本失败退出），有证书的题目另起独立子进程按原题精确重放。
输入 given 归一与正式测量器一致：字符串列表以换行连接。
只输出聚合与按序号的状态记录，不输出题面或答案信息。
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from collections import Counter
from io import BytesIO
from pathlib import Path

BASE_SHA = "bb901e245fb03c52ed1dd4b73ad8a2d57221bfae"
FROZEN_QSEARCH_SHA256 = (
    "535e6674f5cdaec07494e21b2f63f5761d00618b5728c5e22ce6a6fba4e2ce35")
SEALED = {
    "E": "/Users/pluto/math-dirunseen/benchmarks/dir_sealed_e.json",
    "F": "/Users/pluto/math-dirmix/benchmarks/dir_sealed_f.json",
}
DOMAINS = {"integer", "natural", "positive", "real"}
GROUPS = ("G0-baseline", "G1-budget-only", "G2-prefix-only", "G3-both")

WORKER = r"""
import json, sys
from descent import qsearch
case = json.load(sys.stdin)
r = qsearch.prove(case["goal"], given=case["given"], domain=case["domain"],
                  time_budget=float(sys.argv[1]), qrep=False)
stats = r.get("stats") or {}
print(json.dumps({"status": r.get("status"), "cert": r.get("certificate"),
                  "cert_kind": (stats.get("refute") or {}).get("cert_kind"),
                  "reason": stats.get("reason") or ""}))
"""
VERIFY = r"""
import json, sys
from descent import qcheck
case = json.load(sys.stdin)
try:
    ok = qcheck.verify(case["goal"], case["cert"], given=case["given"],
                       domain=case["domain"], qrep=False)
    print(json.dumps({"verify": ok is True}))
except Exception:
    print(json.dumps({"verify": False}))
"""


def normalize_given(raw, where):
    """正式测量器口径：字符串原样；字符串列表以换行连接。"""
    if raw is None:
        return ""
    if isinstance(raw, str):
        return raw
    if isinstance(raw, (list, tuple)) and all(isinstance(x, str) for x in raw):
        return "\n".join(raw)
    raise AssertionError("given 良构断言失败: %s" % where)


def load_cases():
    files = {}
    for label, path in SEALED.items():
        with open(path, encoding="utf-8") as fh:
            data = json.load(fh)
        cases = []
        for i, c in enumerate(data):
            where = "%s[%d]" % (label, i)
            assert isinstance(c.get("goal"), str) and c["goal"], where
            assert c.get("domain") in DOMAINS, where
            cases.append({"goal": c["goal"],
                          "given": normalize_given(c.get("given"), where),
                          "domain": c["domain"]})
        files[label] = cases
    return files


def build_roots(repo, frozen_qsearch, work):
    roots = {}
    archive = subprocess.run(
        ["git", "-C", str(repo), "archive", BASE_SHA, "descent"],
        capture_output=True, check=True).stdout
    for group in GROUPS:
        root = Path(work) / group
        root.mkdir(parents=True)
        with tarfile.open(fileobj=BytesIO(archive), mode="r:") as tf:
            tf.extractall(root)
        target = root / "descent" / "qsearch.py"
        if group != "G0-baseline":
            target.write_bytes(frozen_qsearch)
        if group == "G1-budget-only":  # 禁用多前缀扩展（仅副本）
            text = target.read_text(encoding="utf-8")
            old = "        if prefix and len(set(prefix)) == len(prefix) \\"
            assert text.count(old) == 1
            target.write_text(text.replace(
                old, "        if False and prefix and len(set(prefix)) == len(prefix) \\"),
                encoding="utf-8")
        if group == "G2-prefix-only":  # 禁用扩展回退（仅副本）
            text = target.read_text(encoding="utf-8")
            old = "    if not legacy_info['attempted']:\n        if _explicit_small:"
            assert text.count(old) == 1
            target.write_text(text.replace(
                old, "    if False and not legacy_info['attempted']:\n        if _explicit_small:"),
                encoding="utf-8")
        for cache in root.rglob("__pycache__"):
            shutil.rmtree(cache, ignore_errors=True)
        roots[group] = str(root)
    return roots


def run_one(root, case, time_budget):
    env = dict(os.environ)
    env["PYTHONPATH"] = root
    p = subprocess.run([sys.executable, "-B", "-c", WORKER, str(time_budget)],
                       input=json.dumps(case), capture_output=True, text=True,
                       timeout=120, env=env, cwd=root)
    assert p.returncode == 0, "worker 子进程失败(状态计数见记录)"
    res = json.loads(p.stdout.strip().splitlines()[-1])
    verify = None
    if res.get("cert") is not None:
        q = subprocess.run([sys.executable, "-B", "-c", VERIFY],
                           input=json.dumps({**case, "cert": res["cert"]}),
                           capture_output=True, text=True, timeout=120,
                           env=env, cwd=root)
        assert q.returncode == 0, "verify 子进程失败"
        verify = json.loads(q.stdout.strip().splitlines()[-1]).get("verify")
        assert verify is True, "证书独立重放断言失败"
    rejected = str(res.get("reason") or "").startswith("拒绝")
    if res["status"] == "proved":
        bucket = "proved_verified" if verify else "proved_UNVERIFIED"
    elif res["status"] == "disproved":
        bucket = ("disproved_%s_verified" % (res.get("cert_kind") or "other")
                  if verify else "disproved_UNVERIFIED")
    else:
        bucket = res["status"] or "no_status"
    return {"bucket": bucket, "cert_kind": res.get("cert_kind"),
            "verified": verify, "rejected": rejected}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    here = Path(__file__).resolve()
    ap.add_argument("--repo", default=str(here.parents[3]),
                    help="当前交付树（读取冻结 qsearch 并以 git archive 取基线）")
    ap.add_argument("--out", default=str(here.parent / "record.json"))
    ap.add_argument("--time-budget", type=float, default=5.0)
    args = ap.parse_args()

    repo = Path(args.repo)
    frozen = (repo / "descent" / "qsearch.py").read_bytes()
    digest = hashlib.sha256(frozen).hexdigest()
    assert digest == FROZEN_QSEARCH_SHA256, "qsearch 非冻结版本: " + digest
    files = load_cases()
    record = {"base_sha": BASE_SHA, "frozen_qsearch_sha256": digest,
              "time_budget_s": args.time_budget, "groups": {}}
    total_rejected = 0
    with tempfile.TemporaryDirectory(prefix="fallback-four-group-") as work:
        roots = build_roots(repo, frozen, work)
        for group in GROUPS:
            record["groups"][group] = {}
            for label, cases in files.items():
                counts = Counter()
                rows = []
                start = time.monotonic()
                for i, case in enumerate(cases):
                    res = run_one(roots[group], case, args.time_budget)
                    total_rejected += int(res["rejected"])
                    counts[res["bucket"]] += 1
                    rows.append({"i": i, "bucket": res["bucket"],
                                 "cert_kind": res["cert_kind"],
                                 "verified": res["verified"],
                                 "rejected": res["rejected"]})
                record["groups"][group][label] = {
                    "n": len(cases), "counts": dict(counts),
                    "wall_s": round(time.monotonic() - start, 3),
                    "cases": rows}
    record["total_rejected"] = total_rejected
    Path(args.out).write_text(
        json.dumps(record, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    assert total_rejected == 0, "存在输入拒绝条目，记录见 --out"
    print("OK rejected=0 -> %s" % args.out)


if __name__ == "__main__":
    main()
