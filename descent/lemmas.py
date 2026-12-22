"""在统一搜索器中使用跨题引理，输出可脱离引理库核验的 JSON。

默认（本地模式）：预加载不可变阶段 15 训练库，再叠加本地 SQLite 增量
（默认 ``~/.local/share/descent/lemmas.sqlite3``，可用 --local-db 改路径），
每次搜索经 LocalLemmaBank.record_search 核验后记录原题、状态、耗时、复用
统计、实际依赖来源与候选轨迹，并原子存入新贡献引理。--empty / --bank /
--save-bank 维持旧契约且完全不读写本地库；--frozen 只读训练库；
--stats 只看本地统计、不搜索。
"""
import argparse
import json
import math
import time
from pathlib import Path

from .lemma_bank import LemmaBank
from .local_bank import LocalLemmaBank, default_frozen_bank_path
from .proofcheck import verify
from .statement import DOMAINS
from .unified import prove_unified


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('goal', nargs='?', help='原始命题（--stats 时省略）')
    parser.add_argument('--given', default='', help='条件用逗号分隔')
    parser.add_argument('--domain', default='real', choices=DOMAINS)
    parser.add_argument('--seconds', default=5., type=float, help='搜索软预算')
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--bank', type=Path, default=None,
                        help='已核验证书集合文件（旧契约，隔离本地库）')
    source.add_argument('--empty', action='store_true', help='从空库开始（旧契约）')
    source.add_argument('--frozen', action='store_true',
                        help='只读阶段 15 训练库，不读写本地库')
    parser.add_argument('--save-bank', type=Path,
                        help='将学习后的库写到新文件，禁止覆盖（旧契约，隔离本地库）')
    parser.add_argument('--local-db', type=Path, default=None,
                        help='本地 SQLite 库路径，默认 ~/.local/share/descent/lemmas.sqlite3；'
                             '旧契约模式下忽略且不读写')
    parser.add_argument('--stats', action='store_true',
                        help='查看本地库统计并退出，不搜索、不写库')
    parser.add_argument('--residual', action='store_true',
                        help='残差发现优先（批次 24）')
    parser.add_argument('--reduce', action='store_true',
                        help='在等式消元后寻找新引理（批次 24）')
    parser.add_argument('--match', action='store_true',
                        help='优先匹配引理库中的多项平方（批次 24）')
    parser.add_argument('--neural', action='store_true',
                        help='神经排序（批次 24，模型 results/phase17-net.json）')
    args = parser.parse_args()
    if not math.isfinite(args.seconds) or args.seconds <= 0:
        parser.error('时间预算必须为有限正数')
    batched = args.residual or args.neural or args.reduce or args.match
    if args.stats:
        if args.goal is not None or args.empty or args.bank is not None \
                or args.frozen or args.save_bank is not None \
                or batched:
            parser.error('--stats 不能与搜索参数组合')
        try:
            print(json.dumps(LocalLemmaBank(db_path=args.local_db).stats(),
                             ensure_ascii=False, indent=2))
        except (OSError, ValueError, KeyError, TypeError) as exc:
            parser.error(str(exc))
        return
    if args.goal is None:
        parser.error('缺少原始命题（或使用 --stats 查看本地统计）')

    query = dict(goal=args.goal, given=args.given, domain=args.domain)
    # --save-bank 维持旧契约：以冻结库为源、显式另存新文件，隔离本地库。
    isolated = bool(args.empty or args.bank is not None or args.frozen
                    or args.save_bank is not None)
    local_mode = not isolated
    try:
        local = None
        if local_mode:
            local = LocalLemmaBank(db_path=args.local_db)
            bank = local.bank
        elif args.empty:
            bank = LemmaBank()
        elif args.bank is not None:
            bank = LemmaBank(json.loads(args.bank.read_text()))
        else:  # --frozen 或 --save-bank 的旧默认源
            bank = LemmaBank(json.loads(default_frozen_bank_path().read_text()))

        ranker = None
        if args.neural:
            try:
                import importlib as _importlib
                _net = _importlib.import_module('.lemma_net', __package__)
            except ImportError as exc:
                parser.error(f'神经排序模块不可用: {exc}')
            ranker = _net.load_model(
                Path(__file__).resolve().parents[1] / 'results' / 'phase17-net.json')

        options = dict(time_budget=args.seconds, lemma_bank=bank)
        trace = []
        if local_mode:
            options['lemma_trace'] = trace
        if batched:
            options['lemma_batch'] = 24
            if args.reduce:
                options['lemma_reduce'] = True
            if args.match:
                options['lemma_match'] = True
            if args.residual:
                options['lemma_residual'] = True
            if args.neural:
                options['lemma_ranker'] = ranker
        started = time.monotonic()
        result = prove_unified(**query, **options)
        elapsed = time.monotonic() - started
        if not isinstance(result, dict) or 'status' not in result:
            raise ValueError('搜索返回结构不符')
        if isolated and result['status'] in ('proved', 'disproved'):
            verify(**query, certificate=result['certificate'])

        if local_mode:
            recorded = local.record_search(elapsed_s=elapsed, result=result,
                                           trace=trace, **query)
            stats = result['stats']
            if recorded['candidates_tried'] is not None:
                stats['lemma_candidates_tried'] = recorded['candidates_tried']
            stats['lemma_source_refs'] = recorded['lemma_source_refs']
            stats['learned'] = recorded['learned']
            if recorded['lemma_ref'] is not None:
                stats['lemma_ref'] = recorded['lemma_ref']
            if recorded['learn_error']:
                stats['learn_error'] = recorded['learn_error']
            stats['local_search_id'] = recorded['search_id']
        elif args.save_bank:
            if result['status'] == 'proved' \
                    and result.get('stats', {}).get('tactic') == 'auxiliary':
                result['stats']['learned'] = bank.learn(
                    **query, certificate=result['certificate'])
            with args.save_bank.open('x') as dest:
                json.dump(bank.records(), dest, ensure_ascii=False)
                dest.write('\n')
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.error(str(exc))
    print(json.dumps(dict(query=query, **result), ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
