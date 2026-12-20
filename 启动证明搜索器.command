#!/bin/zsh
set -eu
cd "${0:A:h}"
for py in python3 /opt/homebrew/bin/python3 /usr/local/bin/python3 /opt/homebrew/opt/python@*/libexec/bin/python3(N); do
  if "$py" -c 'import sys; sys.exit(sys.version_info < (3, 10))' 2>/dev/null; then
    echo "保持这个窗口开启即可使用搜索器。按 Control+C 停止。"
    exec "$py" -m descent serve --open
  fi
done
echo "需要 Python 3.10 或更高版本。"
exit 1
