"""新进程独立重放：读取主脚本输出（默认 run2/results.json）内全部证书，
按原题 goal/domain 以 qcheck.verify(qrep=False) 逐张复验。须以独立
python 进程单独运行：

    python3 results/autocut/replay_check.py [results.json] [out.json]

默认输出 results/autocut/run2/replay_check.json（新目录，
不覆盖历史 replay_check.json / replay_out/）。与主脚本无共享状态。
"""
import copy
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))

from descent import qcheck  # noqa: E402


def main():
    results_path = (Path(sys.argv[1]) if len(sys.argv) > 1
                    else HERE / 'run2' / 'results.json')
    out_path = (Path(sys.argv[2]) if len(sys.argv) > 2
                else HERE / 'run2' / 'replay_check.json')
    doc = json.loads(results_path.read_text(encoding='utf-8'))
    items = []
    for p in doc['problems']:
        lemma_goal = p['extraction'].get('lemma_goal')
        for arm, goal, dom, cert in [
                ('baseline', p['goal'], p['domain'],
                 p['certificates'].get('baseline')),
                ('empty', p['goal'], p['domain'],
                 p['certificates'].get('empty')),
                ('reuse', p['goal'], p['domain'],
                 p['certificates'].get('reuse')),
                ('lemma_empty', lemma_goal, p['domain'],
                 p['certificates'].get('lemma_proved_in_empty'))]:
            if cert is None:
                continue
            t0 = time.monotonic()
            try:
                ok = qcheck.verify(goal, copy.deepcopy(cert), given='',
                                   domain=dom, qrep=False) is True
                err = ''
            except Exception as e:
                ok, err = False, f'{type(e).__name__}: {e}'[:300]
            items.append({'id': p['id'], 'arm': arm, 'goal': goal,
                          'domain': dom, 'ok': ok, 'error': err,
                          'wall': round(time.monotonic() - t0, 4)})
    bad = [o for o in items if not o['ok']]
    out = {'note': '新进程独立重放 replay_check.py：逐张全证书复验',
           'checked': len(items), 'all_ok': not bad, 'failures': bad,
           'items': items}
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, ensure_ascii=False, indent=1),
                        encoding='utf-8')
    print(f'checked={len(items)} all_ok={not bad} wrote={out_path}')
    return 0 if not bad else 1


if __name__ == '__main__':
    raise SystemExit(main())
