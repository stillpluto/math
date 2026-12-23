"""agenda 开发对照运行器（非盲）：自创冻结题 + D/F 旧题在同预算下的五组比较。

组：off（旧 qsearch 原路径）/ purefixed（agenda 固定池·无 wamgm）/
local（agenda 反馈·无 wamgm）/ ablation（agenda 固定池·有 wamgm）/
on（agenda 反馈·有 wamgm）。固定与反馈同候选生成器与硬顶（600/8/64），
仅差失败驱动的选择与展平重试。每题 5s，proved 证书由运行器再经
qcheck.verify(qrep=False) 独立重放。输出 *-final.jsonl；旧
self/sealed_results.jsonl 为 #6 轮过期证据（已改名 *_stale_pre12.jsonl）。
用法: python3 -B run_agenda_dev.py [self|sealed|all]
"""
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(REPO))
from descent.qcheck import verify as qverify  # noqa: E402
from descent.qsearch import prove  # noqa: E402

ARMS = {
    'off': {},
    'purefixed': {'agenda': True, 'agenda_feedback': False, 'agenda_wamgm': False},
    'local': {'agenda': True, 'agenda_feedback': True, 'agenda_wamgm': False},
    'ablation': {'agenda': True, 'agenda_feedback': False, 'agenda_wamgm': True},
    'on': {'agenda': True, 'agenda_feedback': True, 'agenda_wamgm': True},
}
SEALED_ARMS = tuple(ARMS)


def run_one(out, pid, goal, given, domain, arm):
    kw = ARMS[arm]
    t0 = time.monotonic()
    try:
        r = prove(goal, given, domain, 5.0, **kw)
        status, cert, stats = r['status'], r.get('certificate'), r.get('stats', {})
    except Exception as e:  # 运行器只记录, 不中断整批
        status, cert, stats = 'error', None, {'error': f'{type(e).__name__}:{e}'}
    verified = None
    if status == 'proved' and cert is not None:
        try:
            verified = qverify(goal, cert, given, domain, qrep=False) is True
        except Exception as e:
            verified = f'FAIL:{type(e).__name__}:{str(e)[:120]}'
    ag = stats.get('agenda', {}) if isinstance(stats, dict) else {}
    rec = {'id': pid, 'arm': arm, 'status': status, 'verified': verified,
           'elapsed_s': round(time.monotonic() - t0, 2),
           'agenda_proved': ag.get('proved'), 'agenda_reason': ag.get('reason', ''),
           'entered': ag.get('entered', {}),
           'entered_by_source': ag.get('entered_by_source', {}),
           'win_stage': ag.get('win_stage', ''),
           'proof_kind': ag.get('proof_kind', ''), 'direct': ag.get('direct', False),
           'skipped_wamgm': ag.get('skipped_wamgm', 0),
           'combines': ag.get('combines'), 'candidates': ag.get('candidates'),
           'flatten_fail': ag.get('flatten_fail', ''),
           'decisions': [s.get('decision', '') for s in ag.get('stages', [])
                         if s.get('decision')]}
    out.write(json.dumps(rec, ensure_ascii=False) + '\n')
    out.flush()
    print(json.dumps(rec, ensure_ascii=False)[:220], flush=True)


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if mode in ('self', 'all'):
        with open(HERE / 'self_results_final.jsonl', 'w', encoding='utf-8') as out:
            for p in json.load(open(HERE / 'problems_self.json', encoding='utf-8')):
                for arm in ARMS:
                    run_one(out, p['id'], p['goal'], p['given'], p['domain'], arm)
    if mode in ('sealed', 'all'):
        sealed = []
        for path in ('/Users/pluto/math-dirdiscrete/benchmarks/dir_sealed_d.json',
                     '/Users/pluto/math-dirmix/benchmarks/dir_sealed_f.json'):
            sealed += json.load(open(path, encoding='utf-8'))
        with open(HERE / 'sealed_results_final.jsonl', 'w', encoding='utf-8') as out:
            for item in sealed:
                for arm in SEALED_ARMS:
                    run_one(out, item['case_id'], item['goal'],
                            item.get('given') or '', item['domain'], arm)
    print('DONE', flush=True)


if __name__ == '__main__':
    main()
