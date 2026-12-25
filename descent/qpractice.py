"""顺序练习。搜索当前题时只用先前的经验，先核验，再更新下一题的参数。"""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

from . import qsearch
from .gdcheck import CONSTRUCTIVE_RULES
from .qexperience import Trainer


def _write(path, data):
    with path.open('x', encoding='utf-8') as fp:
        json.dump(data, fp, ensure_ascii=False, indent=2)
        fp.write('\n')


def practice(records, folder, *, history=()):
    from lean_replay.check import check

    trainer = Trainer()
    folder.mkdir(parents=True, exist_ok=False)
    counts = Counter()
    with (folder/'records.jsonl').open('x', encoding='utf-8') as training:
        # 新目录必须能够独立接续，不能在第三轮丢失首轮的计数。
        for previous in history:
            trainer.observe(previous)
            print(json.dumps(previous, ensure_ascii=False), file=training)
        for index, row in enumerate(records, 1):
            if not isinstance(row, dict) or not isinstance(row.get('goal'), str):
                raise ValueError(f'第 {index} 题缺少 goal')
            given = row.get('given', [])
            if isinstance(given, list) and all(isinstance(h, str) for h in given):
                given = '\n'.join(given)
            if not isinstance(given, str) or not isinstance(row.get('domain'), str):
                raise ValueError(f'第 {index} 题的 domain 或 given 无效')
            # 即使输入含参考答案，也只取题面。
            query = dict(goal=row['goal'], given=given, domain=row['domain'])
            trial = folder/f'{index:06d}'
            trial.mkdir()
            model = trainer.profile()
            _write(trial/'before.json', model.export())
            result = qsearch.prove(**query, discovery=True, qrep=False, poly_factor=True,
                                   poly_order=True, finite_count=True, lemma_discovery=True,
                                   experience=model, descent_rules=CONSTRUCTIVE_RULES)
            _write(trial/'search.json', result)
            verdict = 'UNKNOWN'
            if result.get('certificate'):
                request = dict(query, certificate=result['certificate'])
                audit = check(request, out=trial/'theorem.lean')
                _write(trial/'audit.json', audit)
                if audit['status'] != 'verified':
                    raise RuntimeError(f'第 {index} 题未通过 Lean 核验，见 {trial}/audit.json')
                verdict = audit['verdict']
                query = request
            elif result['stats']['reason'].startswith('拒绝'):
                raise ValueError(f"第 {index} 题输入无效，{result['stats']['reason']}")
            counts[verdict] += 1
            trainer.observe(query)
            print(json.dumps(query, ensure_ascii=False), file=training, flush=True)
            print(index, verdict, flush=True)
    _write(folder/'experience.json', trainer.profile().export())
    summary = dict(results=dict(counts), training=trainer.summary())
    _write(folder/'summary.json', summary)
    return summary


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('questions', type=Path, help='每行一个 JSON 题目')
    cli.add_argument('--history', type=Path, help='之前积累的训练记录')
    cli.add_argument('--out', required=True, type=Path, help='新建目录保存轨迹和经验')
    args = cli.parse_args()

    def read(path):
        if path:
            with path.open(encoding='utf-8') as fp:
                for line in fp:
                    if line.strip():
                        yield json.loads(line)
    practice(read(args.questions), args.out, history=read(args.history))


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, RuntimeError) as exc:
        sys.exit(f'错误：{exc}')
