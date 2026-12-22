"""在统一搜索器中使用跨题引理，输出可脱离引理库核验的 JSON。"""
import argparse
import json
import math
from pathlib import Path

from .lemma_bank import LemmaBank
from .proofcheck import verify
from .statement import DOMAINS
from .unified import prove_unified


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('goal', help='原始命题')
    parser.add_argument('--given', default='', help='条件用逗号分隔')
    parser.add_argument('--domain', default='real', choices=DOMAINS)
    parser.add_argument('--seconds', default=5., type=float, help='搜索软预算')
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--bank', type=Path, default=Path(__file__).resolve().parents[1]
                        / 'results/phase15-bank.json', help='已核验证书集合，默认使用阶段 15 训练库')
    source.add_argument('--empty', action='store_true', help='从空库开始')
    parser.add_argument('--save-bank', type=Path, help='将学习后的库写到新文件，禁止覆盖')
    args = parser.parse_args()
    if not math.isfinite(args.seconds) or args.seconds <= 0:
        parser.error('时间预算必须为有限正数')
    query = dict(goal=args.goal, given=args.given, domain=args.domain)
    try:
        bank = LemmaBank() if args.empty else LemmaBank(json.loads(args.bank.read_text()))
        result = prove_unified(**query, time_budget=args.seconds, lemma_bank=bank)
        if result['status'] in ('proved', 'disproved'):
            verify(**query, certificate=result['certificate'])
        if args.save_bank:
            if result['status'] == 'proved' and result['stats'].get('tactic') == 'auxiliary':
                result['stats']['learned'] = bank.learn(**query, certificate=result['certificate'])
            with args.save_bank.open('x') as dest:
                json.dump(bank.records(), dest, ensure_ascii=False)
                dest.write('\n')
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.error(str(exc))
    print(json.dumps(dict(query=query, **result), ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
