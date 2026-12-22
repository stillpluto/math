"""本地增量引理库：冻结训练库（只读、内容引用）+ SQLite 本地增量。

只有显式构造本类的入口（当前 ``descent.lemmas`` 本地模式）读写本地库；
``LemmaBank`` / ``prove_unified`` / 基准均无隐式读写。每次加载只读正式
lemmas 表并逐条重新核验（不读搜索历史）；统计只用 searches 的聚合列与
来源引用列，不反序列化 trace；完整历史仅在 search_history 按需读。

写入只有一个入口 :meth:`LocalLemmaBank.record_search`：它不信任调用者
给出的状态/贡献，写入前用查询重新核验 result 的证书、以搜索现场
lemma_sources 为实际来源并按证书签名交叉核实、独立提取签名，并在
BEGIN IMMEDIATE 事务内按

  来源射线（正比例归一）+ 已覆盖签名

原子去重。伪造或不一致的结果在打开写连接前（证书/状态问题）或事务内
（去重问题）被拒绝，正式库不会收到无法重验的记录。损坏的正式记录在
加载时按内容哈希、来源与签名列三方比对后明确报错且不改动原库。
"""
import hashlib
import json
import math
import sqlite3
import threading
from collections import Counter
from contextlib import closing, contextmanager
from copy import deepcopy
from datetime import datetime, timezone
from pathlib import Path

from .lemma_bank import LemmaBank, extracted_keys, ray, signature
from .proofcheck import verify
from .statement import DOMAINS, parse_problem

_SCHEMA_VERSION = 2
_TABLES = {
    'lemmas': ['id', 'content_hash', 'source_key', 'sigs_json', 'goal', 'given',
               'domain', 'record_json', 'learned', 'search_id', 'created_at'],
    'searches': ['id', 'goal', 'given', 'domain', 'status', 'tactic', 'elapsed_s',
                 'learned', 'reused', 'lemmas_proved', 'candidates_tried',
                 'source_refs_json', 'stats_json', 'trace_json', 'created_at'],
}
_SCHEMA_SQL = (
    "CREATE TABLE IF NOT EXISTS lemmas ("
    " id INTEGER PRIMARY KEY, content_hash TEXT NOT NULL UNIQUE,"
    " source_key TEXT NOT NULL, sigs_json TEXT NOT NULL,"
    " goal TEXT NOT NULL, given TEXT NOT NULL, domain TEXT NOT NULL,"
    " record_json TEXT NOT NULL, learned INTEGER NOT NULL,"
    " search_id INTEGER, created_at TEXT NOT NULL)",
    "CREATE INDEX IF NOT EXISTS idx_lemmas_source ON lemmas(source_key)",
    "CREATE TABLE IF NOT EXISTS searches ("
    " id INTEGER PRIMARY KEY, goal TEXT NOT NULL, given TEXT NOT NULL,"
    " domain TEXT NOT NULL, status TEXT NOT NULL, tactic TEXT,"
    " elapsed_s REAL NOT NULL, learned INTEGER NOT NULL,"
    " reused INTEGER, lemmas_proved INTEGER, candidates_tried INTEGER,"
    " source_refs_json TEXT NOT NULL, stats_json TEXT NOT NULL,"
    " trace_json TEXT NOT NULL, created_at TEXT NOT NULL)",
)
_RECORD_KEYS = {'goal', 'given', 'domain', 'certificate'}
_BUSY_MS = 5000


class LocalBankError(ValueError):
    """本地库结构不符、记录损坏、结果伪造/不一致或无法重验。"""


def default_local_db_path():
    return Path.home() / '.local' / 'share' / 'descent' / 'lemmas.sqlite3'


def default_frozen_bank_path():
    return Path(__file__).resolve().parents[1] / 'results' / 'phase15-bank.json'


def record_hash(record):
    """记录内容的稳定标识：规范 JSON 的 sha256（引用即内容，别名防重排）。"""
    canonical = json.dumps(record, ensure_ascii=False, sort_keys=True,
                           separators=(',', ':'))
    return hashlib.sha256(canonical.encode('utf-8')).hexdigest()


def _now():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')


def _sig_strs(keys):
    out = []
    for kind, value in keys:
        if isinstance(value, (list, tuple)):
            out.append(kind + '|' + ','.join(str(v) for v in value))
        else:
            out.append(kind + '|' + str(value))
    return sorted(out)


def _source_key(source_ray):
    return json.dumps([[mono, str(coeff)] for mono, coeff in source_ray],
                      ensure_ascii=False, separators=(',', ':'))


def _check_record(record, ctx):
    if not isinstance(record, dict) or set(record) != _RECORD_KEYS \
            or not all(isinstance(record[k], str) for k in ('goal', 'given', 'domain')) \
            or record['domain'] not in DOMAINS \
            or not isinstance(record['certificate'], dict):
        raise LocalBankError(f'{ctx}记录结构不符')


def _header_ok(path):
    if path.stat().st_size == 0:
        return True
    with path.open('rb') as handle:
        return handle.read(16) == b'SQLite format 3\x00'


def _validate_schema(conn, ctx):
    """只查表/列/版本（不做全库完整性扫描，避免每次加载重复付费）。"""
    try:
        version = conn.execute('PRAGMA user_version').fetchone()[0]
        tables = {r[0] for r in conn.execute(
            "SELECT name FROM sqlite_master WHERE type='table'"
            " AND name NOT LIKE 'sqlite_%'")}
    except (sqlite3.Error, OSError) as exc:
        raise LocalBankError(f'{ctx}无法读取: {exc}') from exc
    if not tables:
        if version != 0:
            raise LocalBankError(f'{ctx}结构不符（无表但版本号非 0）')
        return False
    if tables != set(_TABLES) or version != _SCHEMA_VERSION:
        raise LocalBankError(
            f'{ctx}结构不符（表={sorted(tables)}, user_version={version}），拒绝读写')
    for table, columns in _TABLES.items():
        actual = [r[1] for r in conn.execute(f'PRAGMA table_info({table})')]
        if actual != columns:
            raise LocalBankError(f'{ctx}表 {table} 列不符: {actual}')
    return True


@contextmanager
def _connect_ro(path):
    """只读连接上下文（closing + with conn）：先 BEGIN 再校验 schema。

    不存在/未初始化 yield None；校验或读取失败关闭连接后明确报错、不写原库。
    同一快照内校验与读数，避免多进程首次建库时读到不同版本。
    """
    ctx = f'本地库 {path}'
    if not path.exists():
        yield None
        return
    if not path.is_file():
        raise LocalBankError(f'{ctx}路径不是文件')
    try:
        if not _header_ok(path):
            raise LocalBankError(f'{ctx}文件头无效，不是 SQLite 库；原文件未修改')
    except LocalBankError:
        raise
    except OSError as exc:
        raise LocalBankError(f'{ctx}无法读取: {exc}') from exc
    try:
        with closing(sqlite3.connect(
                path.resolve().as_uri() + '?mode=ro', uri=True,
                timeout=_BUSY_MS / 1000, isolation_level=None)) as conn, conn:
            conn.row_factory = sqlite3.Row
            conn.execute('BEGIN')
            if not _validate_schema(conn, ctx):
                conn.execute('ROLLBACK')
                yield None
                return
            yield conn
            conn.execute('ROLLBACK')
    except LocalBankError:
        raise
    except (sqlite3.Error, OSError) as exc:
        raise LocalBankError(f'{ctx}损坏或无法读取: {exc}；原文件未修改') from exc


class LocalLemmaBank:
    """冻结前缀（内容引用）+ 本地正式记录的内存视图与唯一写入口。"""

    def __init__(self, db_path=None, frozen_path=None, *, include_frozen=True):
        self.db_path = Path(db_path).expanduser() if db_path is not None \
            else default_local_db_path()
        self.frozen_path = Path(frozen_path).expanduser() if frozen_path is not None \
            else default_frozen_bank_path()
        self._bank = LemmaBank()
        self._refs = []       # 库内下标 -> 内容引用（冻结在前、本地随后追加）
        self._covered = {}    # source_key -> 已加载签名集合（快照覆盖）
        self._frozen_count = 0
        self._local_count = 0
        self._lock = threading.Lock()
        if include_frozen:
            self._load_frozen()
        self._load_local()

    @property
    def bank(self):
        return self._bank

    def _register(self, record, ref, ctx, stored=None):
        try:
            learned, keys, source = self._bank.learn_detailed(**record)
        except Exception as exc:
            raise LocalBankError(f'{ctx}无法重新核验: {exc}') from exc
        sigs, skey = _sig_strs(keys), _source_key(source)
        if stored is not None:
            content_hash, stored_skey, stored_sigs = stored
            if content_hash != record_hash(record) or stored_skey != skey \
                    or stored_sigs != sigs:
                raise LocalBankError(
                    f'{ctx}存储的内容哈希/来源/签名与记录不符；原文件未修改')
        self._covered.setdefault(skey, set()).update(sigs)
        if learned:
            self._refs.append(ref)
        return learned

    def _load_frozen(self):
        path, ctx = self.frozen_path, f'冻结训练库 {self.frozen_path}'
        try:
            data = json.loads(path.read_text(encoding='utf-8'))
        except OSError as exc:
            raise LocalBankError(f'{ctx}无法读取: {exc}') from exc
        except json.JSONDecodeError as exc:
            raise LocalBankError(f'{ctx} JSON 损坏: {exc}') from exc
        if not isinstance(data, list):
            raise LocalBankError(f'{ctx}须为 JSON 数组')
        for index, record in enumerate(data):
            _check_record(record, f'{ctx}#{index} ')
            if self._register(record, 'frozen:' + record_hash(record),
                              f'{ctx}#{index} '):
                self._frozen_count += 1

    def _load_local(self):
        """热路径：只读 lemmas 一次语句快照，逐条重新核验；不读 searches。"""
        ctx = f'本地库 {self.db_path}'
        with _connect_ro(self.db_path) as conn:
            if conn is None:
                return
            rows = conn.execute(
                'SELECT content_hash, source_key, sigs_json, goal, given, domain,'
                ' record_json FROM lemmas ORDER BY id').fetchall()
        for row in rows:
            row_ctx = f'{ctx} lemmas#{row["content_hash"][:8]} '
            try:
                record = json.loads(row['record_json'])
                stored_sigs = json.loads(row['sigs_json'])
            except (TypeError, json.JSONDecodeError) as exc:
                raise LocalBankError(f'{row_ctx}JSON 损坏: {exc}') from exc
            _check_record(record, row_ctx)
            if not isinstance(stored_sigs, list) \
                    or not all(isinstance(s, str) for s in stored_sigs) \
                    or (row['goal'], row['given'], row['domain']) != \
                    (record['goal'], record['given'], record['domain']):
                raise LocalBankError(f'{row_ctx}列与记录不符；原文件未修改')
            stored = (row['content_hash'], row['source_key'], sorted(stored_sigs))
            if self._register(record, 'local:' + row['content_hash'], row_ctx, stored):
                self._local_count += 1

    def _derived_refs(self, goal_poly, proof, snapshot, sources):
        """按搜索 stats.lemma_sources 原序映射快照引用（现场 None 保持）。

        仅在证书最终核验通过后调用；非空来源再按证书签名交叉核实：
        与 sources 对齐的 >= 引理 proof 其签名必须确由声称下标的记录提供，
        只核对声明过的来源，不能由签名推断现场发现的候选来自库中。
        """
        if sources is None:
            return []
        if not isinstance(sources, (list, tuple)):
            raise LocalBankError('搜索 lemma_sources 结构不符')
        refs = []
        for index in sources:
            if index is None:
                refs.append(None)
            elif type(index) is int and 0 <= index < len(snapshot):
                refs.append(snapshot[index])
            else:
                raise LocalBankError(f'lemma_sources 下标越界或类型不符: {index!r}')
        if all(index is None for index in sources):
            return refs
        cert_proofs, node = [], proof
        while isinstance(node, dict) and node.get('rule') == 'lemma':
            if node.get('lemma_op') == '>=':
                cert_proofs.append(node.get('lemma_proof'))
            node = node.get('child')
        # 证书外层->内层即组合 used 原序（与 lemma_sources 对齐），不再反转。
        if len(cert_proofs) != len(sources):
            raise LocalBankError('lemma_sources 与证书引理数不符，拒绝写入')
        with self._lock:
            providers = self._bank.lookup(goal_poly)
        for index, lemma_proof in zip(sources, cert_proofs):
            if index is None:
                continue
            sig = signature(lemma_proof)
            if sig is None or providers.get(sig) != index:
                raise LocalBankError('lemma_sources 与证书签名不符，拒绝写入')
        return refs

    @staticmethod
    def _stored_trace(trace, snapshot):
        """存档前把 candidate 的 bank_record_index 翻为内容引用（None 保留）。"""
        stored = deepcopy(trace)
        for event in stored:
            if not isinstance(event, dict) or 'bank_record_index' not in event:
                continue
            index = event['bank_record_index']
            if index is None or isinstance(index, str):
                continue
            if type(index) is not int or not 0 <= index < len(snapshot):
                raise LocalBankError(
                    f'trace 的 bank_record_index 越界: {index!r}（快照共 {len(snapshot)} 条）')
            event['bank_record_index'] = snapshot[index]
        return stored

    def record_search(self, *, goal, given, domain, elapsed_s, result, trace):
        """唯一写入口：核验结果、派生状态/依赖/贡献并原子落盘。

        ``result`` 为 prove_unified 的返回 dict。状态只接受与证书一致的
        proved/disproved/unknown；proved/disproved 的证书以 ``goal`` 重新
        核验，unknown 不得携带证书。正式引理仅来自核验后独立提取的签名，
        且在事务内按来源射线与已覆盖签名去重。返回 dict(search_id,
        learned, lemma_ref, lemma_source_refs, learn_error, candidates_tried)。
        """
        ctx = f'本地库 {self.db_path}'
        if not all(isinstance(v, str) for v in (goal, given, domain)) \
                or domain not in DOMAINS:
            raise LocalBankError('原题字段不合法')
        if isinstance(elapsed_s, bool) or not isinstance(elapsed_s, (int, float)) \
                or not math.isfinite(elapsed_s) or elapsed_s < 0:
            raise LocalBankError('耗时须为有限非负数')
        if not isinstance(result, dict) or not isinstance(trace, list):
            raise LocalBankError('搜索结果或轨迹结构不符')
        stats = result.get('stats') or {}
        if not isinstance(stats, dict):
            raise LocalBankError('搜索统计结构不符')
        try:
            json.dumps(result, ensure_ascii=False)
            json.dumps(trace, ensure_ascii=False)
        except (TypeError, ValueError) as exc:
            raise LocalBankError(f'搜索记录不可序列化为 JSON: {exc}') from exc
        status, cert = result.get('status'), result.get('certificate')
        with self._lock:
            snapshot = list(self._refs)

        refs, learn_error = [], None
        candidate = None  # (record, content_hash, source_key, sigs)
        if status == 'unknown':
            if cert is not None:
                raise LocalBankError('unknown 结果不得携带证书')
        elif status in ('proved', 'disproved'):
            if not isinstance(cert, dict):
                raise LocalBankError(f'{status} 结果缺少证书')
            try:
                verify(goal, cert, given, domain)
            except Exception as exc:
                raise LocalBankError(f'证书核验失败，拒绝写入: {exc}') from exc
            # verify 同时接受证明与反例：status 必须与证书类型双向一致。
            is_counterexample = isinstance(cert.get('proof'), dict) \
                and cert['proof'].get('rule') == 'counterexample'
            if is_counterexample != (status == 'disproved'):
                raise LocalBankError(f'{status} 与证书类型矛盾，拒绝写入')
            if status == 'proved':
                try:
                    problem = parse_problem(goal, given, domain)
                except Exception as exc:
                    raise LocalBankError(f'原题无法解析，拒绝写入: {exc}') from exc
                # 最终核验通过后才算复用：来源只取搜索现场 lemma_sources 原序。
                refs = self._derived_refs(problem.goal.fact.p, cert['proof'], snapshot,
                                          stats.get('lemma_sources'))
                proof = cert.get('proof') if isinstance(cert.get('proof'), dict) else {}
                if problem.goal.fact.op == '>=':
                    keys = set()
                    try:
                        keys = extracted_keys(problem, proof)
                    except (ValueError, TypeError, KeyError) as exc:
                        learn_error = str(exc)
                    if keys:
                        record = dict(goal=goal, given=given, domain=domain,
                                      certificate=deepcopy(cert))
                        skey = _source_key(ray(problem.goal.fact.p))
                        sigs = _sig_strs(keys)
                        with self._lock:
                            covered = set(self._covered.get(skey, ()))
                        if set(sigs) - covered:
                            candidate = (record, record_hash(record), skey, sigs)
        else:
            raise LocalBankError(f'不允许的搜索状态: {status!r}')
        stored_trace = self._stored_trace(trace, snapshot)

        def _int_or_none(key):
            value = stats.get(key)
            return value if type(value) is int and value >= 0 else None

        # 统一回退会重建 stats（候选数回到 0）：存储按实际 trace 计数；
        # 未传轨迹（无候选事件）时保留既有 stats 口径。批次模式下组合事件
        # 带 candidate_ids（实际送入求解器的原始编号），按不同编号去重计数，
        # 不按生成的候选事件数；旧轨迹无此字段，保持按候选事件计数。
        trace_candidates = sum(1 for event in trace
                               if isinstance(event, dict)
                               and event.get('event') == 'candidate')
        sent_ids = set()
        batch_traced = False
        has_combination = False
        for event in trace:
            if not isinstance(event, dict) or event.get('event') != 'combination':
                continue
            has_combination = True
            if 'candidate_ids' not in event:
                continue
            ids = event['candidate_ids']
            if not isinstance(ids, (list, tuple)) \
                    or any(type(cid) is not int or cid < 0 for cid in ids):
                raise LocalBankError('trace 的 combination.candidate_ids 不合法')
            batch_traced = True
            sent_ids.update(ids)
        # 批次统计以 residual_used/ranked (及 residual_positions) 为标志: 在打分/
        # 生成阶段耗尽期限、尚未提交任何组合时, 即使已有 candidate 事件、尚无
        # combination 事件, 实际送入数为 0, 以批次 stats 的 0 为准; 无批次标志
        # 的旧回退仍按候选事件计数 (其 stats 亦为重建的 0, 不得误用)。
        batch_stats = ('residual_used' in stats or 'ranked' in stats
                       or 'residual_positions' in stats)
        if batch_traced:
            candidates_tried = len(sent_ids)
        elif batch_stats and not has_combination \
                and _int_or_none('lemma_candidates_tried') == 0:
            candidates_tried = 0
        else:
            candidates_tried = trace_candidates or _int_or_none('lemma_candidates_tried')
        # 有现场 lemma_sources 时 reused 按其非空来源实计；否则保留 stats 口径。
        reused = sum(r is not None for r in refs) \
            if status == 'proved' and 'lemma_sources' in stats \
            else _int_or_none('reused')

        path = self.db_path
        if path.exists() and not path.is_file():
            raise LocalBankError(f'{ctx}路径不是文件，拒绝写入')
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            raise LocalBankError(f'{ctx}无法创建目录: {exc}') from exc

        actual, lemma_ref, search_id = 0, None, None
        try:
            with closing(sqlite3.connect(
                    path, timeout=_BUSY_MS / 1000,
                    isolation_level=None)) as conn, conn:
                conn.execute(f'PRAGMA busy_timeout={_BUSY_MS}')
                if path.stat().st_size and not _header_ok(path):
                    raise LocalBankError(f'{ctx}文件头无效，不是 SQLite 库；原文件未修改')
                conn.execute('BEGIN IMMEDIATE')
                try:
                    initialized = _validate_schema(conn, ctx)
                    if not initialized:
                        for sql in _SCHEMA_SQL:
                            conn.execute(sql)
                        conn.execute(f'PRAGMA user_version={_SCHEMA_VERSION}')
                    if candidate is not None:
                        record, content_hash, skey, sigs = candidate
                        with self._lock:
                            covered = set(self._covered.get(skey, ()))
                        covering_hash = None
                        for existing_hash, sigs_json in conn.execute(
                                'SELECT content_hash, sigs_json FROM lemmas'
                                ' WHERE source_key=?', (skey,)):
                            try:
                                existing = json.loads(sigs_json)
                            except (TypeError, json.JSONDecodeError) as exc:
                                raise LocalBankError(
                                    f'{ctx} lemmas 签名列损坏: {exc}') from exc
                            if not isinstance(existing, list) \
                                    or not all(isinstance(s, str) for s in existing):
                                raise LocalBankError(f'{ctx} lemmas 签名列结构不符')
                            existing_set = set(existing)
                            covered.update(existing_set)
                            if covering_hash is None and set(sigs) <= existing_set:
                                covering_hash = existing_hash
                        remaining = set(sigs) - covered
                        if remaining:
                            conn.execute(
                                'INSERT INTO lemmas(content_hash, source_key, sigs_json,'
                                ' goal, given, domain, record_json, learned, search_id,'
                                ' created_at) VALUES(?,?,?,?,?,?,?,?,NULL,?)',
                                (content_hash, skey, json.dumps(sigs), record['goal'],
                                 record['given'], record['domain'],
                                 json.dumps(record, ensure_ascii=False, sort_keys=True,
                                            separators=(',', ':')),
                                 len(remaining), _now()))
                            actual, lemma_ref = len(remaining), 'local:' + content_hash
                        elif covering_hash is not None:
                            lemma_ref = 'local:' + covering_hash
                    stored_stats = deepcopy(stats)
                    stored_stats['learned'] = actual
                    stored_stats['lemma_source_refs'] = refs
                    if candidates_tried is not None:
                        stored_stats['lemma_candidates_tried'] = candidates_tried
                    if status == 'proved' and 'lemma_sources' in stats:
                        stored_stats['reused'] = reused
                    if lemma_ref is not None:
                        stored_stats['lemma_ref'] = lemma_ref
                    if learn_error:
                        stored_stats['learn_error'] = learn_error
                    cursor = conn.execute(
                        'INSERT INTO searches(goal, given, domain, status, tactic,'
                        ' elapsed_s, learned, reused, lemmas_proved, candidates_tried,'
                        ' source_refs_json, stats_json, trace_json, created_at)'
                        ' VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?)',
                        (goal, given, domain, status,
                         stats.get('tactic') if isinstance(stats.get('tactic'), str) else None,
                         float(elapsed_s), actual, reused,
                         _int_or_none('lemmas_proved'), candidates_tried,
                         json.dumps(refs, ensure_ascii=False), json.dumps(
                             stored_stats, ensure_ascii=False, sort_keys=True),
                         json.dumps(stored_trace, ensure_ascii=False), _now()))
                    search_id = cursor.lastrowid
                    if candidate is not None and actual:
                        conn.execute('UPDATE lemmas SET search_id=? WHERE content_hash=?',
                                     (search_id, candidate[1]))
                    conn.execute('COMMIT')
                except BaseException:
                    conn.execute('ROLLBACK')
                    raise
        except LocalBankError:
            raise
        except (sqlite3.Error, OSError) as exc:
            raise LocalBankError(f'{ctx}无法写入: {exc}') from exc

        if candidate is not None:
            record, content_hash, skey, sigs = candidate
            with self._lock:
                self._covered.setdefault(skey, set()).update(sigs)
                if actual:
                    try:
                        learned_now = self._bank.learn_detailed(**record)[0]
                    except Exception as exc:
                        # 库内记录已核验落盘，内存视图下次加载追平；错误经 learn_error 返回，不静默吞。
                        learned_now = 0
                        learn_error = learn_error or str(exc)
                    if learned_now:
                        self._refs.append('local:' + content_hash)
                        self._local_count += 1
        return dict(search_id=search_id, learned=actual, lemma_ref=lemma_ref,
                    lemma_source_refs=refs, learn_error=learn_error,
                    candidates_tried=candidates_tried)

    def search_history(self, limit=None):
        """按需读取历史（只解析返回行）；limit<=0 返回 []，None 返回全部。"""
        if limit is not None and type(limit) is not int:
            raise LocalBankError('limit 须为整数或 None')
        if limit is not None and limit <= 0:
            return []
        ctx = f'本地库 {self.db_path}'
        columns = ('id, goal, given, domain, status, tactic, elapsed_s, learned,'
                   ' reused, lemmas_proved, candidates_tried, source_refs_json,'
                   ' stats_json, trace_json, created_at')
        with _connect_ro(self.db_path) as conn:
            if conn is None:
                return []
            if limit is None:
                rows = conn.execute(
                    f'SELECT {columns} FROM searches ORDER BY id').fetchall()
            else:
                rows = conn.execute(
                    f'SELECT {columns} FROM searches ORDER BY id DESC LIMIT ?',
                    (limit,)).fetchall()
                rows.reverse()
        history = []
        for row in rows:
            row_ctx = f'{ctx} searches#{row["id"]}'
            try:
                stats = json.loads(row['stats_json'])
                trace = json.loads(row['trace_json'])
                refs = json.loads(row['source_refs_json'])
            except (TypeError, json.JSONDecodeError) as exc:
                raise LocalBankError(f'{row_ctx} JSON 损坏: {exc}') from exc
            if not isinstance(stats, dict) or not isinstance(trace, list) \
                    or not isinstance(refs, list) \
                    or not all(isinstance(r, str) or r is None for r in refs) \
                    or not all(isinstance(row[k], str)
                               for k in ('goal', 'given', 'domain', 'status')) \
                    or row['domain'] not in DOMAINS:
                raise LocalBankError(f'{row_ctx} 记录结构不符')
            history.append(dict(
                id=row['id'], goal=row['goal'], given=row['given'],
                domain=row['domain'], status=row['status'], tactic=row['tactic'],
                elapsed_s=float(row['elapsed_s']), learned=row['learned'],
                reused=row['reused'], lemmas_proved=row['lemmas_proved'],
                candidates_tried=row['candidates_tried'], stats=stats,
                trace=trace, source_refs=refs, created_at=row['created_at']))
        return history

    def stats(self):
        """统计只读聚合列与来源引用列；不解析 stats_json/trace_json。"""
        searches = dict(total=0, by_status={}, learned=0, reused=0,
                        candidates_tried=None, elapsed_s=0.0)
        ref_counts = Counter()
        ctx = f'本地库 {self.db_path}'
        fetched = None
        with _connect_ro(self.db_path) as conn:
            if conn is not None:
                learned, reused, candidates, recorded, elapsed = conn.execute(
                    'SELECT COALESCE(SUM(learned),0), COALESCE(SUM(reused),0),'
                    ' SUM(candidates_tried), COUNT(candidates_tried),'
                    ' COALESCE(SUM(elapsed_s),0.0) FROM searches').fetchone()
                by_status = {status: count for status, count in conn.execute(
                    'SELECT status, COUNT(*) FROM searches GROUP BY status')}
                refs_rows = conn.execute(
                    'SELECT source_refs_json FROM searches').fetchall()
                fetched = (learned, reused, candidates, recorded, elapsed,
                           by_status, refs_rows)
        if fetched is not None:
            learned, reused, candidates, recorded, elapsed, by_status, refs_rows = fetched
            for refs_json, in refs_rows:
                try:
                    refs = json.loads(refs_json)
                except (TypeError, json.JSONDecodeError) as exc:
                    raise LocalBankError(f'{ctx} searches 来源引用损坏: {exc}') from exc
                if not isinstance(refs, list) \
                        or not all(isinstance(r, str) or r is None for r in refs):
                    raise LocalBankError(f'{ctx} searches 来源引用结构不符')
                ref_counts.update(r for r in refs if r is not None)
            searches = dict(
                total=sum(by_status.values()), by_status=dict(sorted(by_status.items())),
                learned=int(learned), reused=int(reused),
                candidates_tried=int(candidates) if recorded else None,
                elapsed_s=round(float(elapsed), 6))
        return {
            'db_path': str(self.db_path),
            'lemmas': {
                'frozen': self._frozen_count,
                'local': self._local_count,
                'total': self._bank.record_count(),
                'signatures': len(self._bank.lookup({})),
            },
            'searches': searches,
            'source_refs': {k: ref_counts[k] for k in sorted(ref_counts)},
        }
