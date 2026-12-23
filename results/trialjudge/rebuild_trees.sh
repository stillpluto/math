#!/bin/sh
# trialjudge 正式运行目标树重建（冻结口径，见 amendment-13.json）。
#
# 用法: rebuild_trees.sh <out-root>
#   out-root 下生成 construct/ 与 projection/ 两棵树（须不存在或为空，
#   脚本以 mkdir 失败即中止，不覆盖既有目录）。
# 基底: git archive bb901e245fb03c52ed1dd4b73ad8a2d57221bfae
#   construct   = 基底 + results/directions/repro/construct-v1.patch (原版)
#                      + constructfix-v1.patch (修订, 帧隔离/本原规范化)
#   projection  = 基底 + construct-v1.patch (原版)
#                      + constructfix-v1.patch (修订, 与 construct 树同版)
#                      + eqcontrol-v1.patch (等式投影, 仅 descent/qsearch.py)
#   （assignment #17: 投影与 local 同版构造基底，保证对照只差提议来源。）
# 路径可由环境变量覆盖: CONSTRUCTFIX_PATCH / EQCONTROL_PATCH / TRIALJUDGE_ROOT
# 各补丁以 patch -p1 叠加到对应重建树。
set -eu

BB901E2="bb901e245fb03c52ed1dd4b73ad8a2d57221bfae"
SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROOT=${TRIALJUDGE_ROOT:-$(CDPATH= cd -- "$SCRIPT_DIR/../.." && pwd)}
CONSTRUCT_V1="$ROOT/results/directions/repro/construct-v1.patch"
CONSTRUCTFIX_PATCH=${CONSTRUCTFIX_PATCH:-/Users/pluto/math-constructfix/results/constructfix/constructfix-v1.patch}
EQCONTROL_PATCH=${EQCONTROL_PATCH:-/Users/pluto/math-eqcontrol/results/eqcontrol/eqcontrol-v1.patch}

if [ $# -ne 1 ]; then
  echo "usage: $0 <out-root>" >&2
  exit 2
fi
OUT=$(mkdir -p "$1" && CDPATH= cd -- "$1" && pwd)

for f in "$CONSTRUCT_V1" "$CONSTRUCTFIX_PATCH" "$EQCONTROL_PATCH"; do
  if [ ! -f "$f" ]; then
    echo "missing patch file: $f" >&2
    exit 2
  fi
done

build_one() {
  dest="$OUT/$1"
  mkdir "$dest"
  git -C "$ROOT" archive "$BB901E2" | tar -x -C "$dest"
}

build_one construct
patch -p1 -d "$OUT/construct" < "$CONSTRUCT_V1"
patch -p1 -d "$OUT/construct" < "$CONSTRUCTFIX_PATCH"

build_one projection
patch -p1 -d "$OUT/projection" < "$CONSTRUCT_V1"
patch -p1 -d "$OUT/projection" < "$CONSTRUCTFIX_PATCH"
patch -p1 -d "$OUT/projection" < "$EQCONTROL_PATCH"

echo "rebuilt: $OUT/construct $OUT/projection"
echo "construct-v1 sha256: $(shasum -a 256 "$CONSTRUCT_V1" | cut -d' ' -f1)"
echo "constructfix sha256: $(shasum -a 256 "$CONSTRUCTFIX_PATCH" | cut -d' ' -f1)"
echo "eqcontrol sha256:    $(shasum -a 256 "$EQCONTROL_PATCH" | cut -d' ' -f1)"
for t in construct projection; do
  echo "$t descent/qsearch.py sha256: $(shasum -a 256 "$OUT/$t/descent/qsearch.py" | cut -d' ' -f1)"
  echo "$t descent/qcheck.py sha256:  $(shasum -a 256 "$OUT/$t/descent/qcheck.py" | cut -d' ' -f1)"
done
