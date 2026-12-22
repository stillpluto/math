"""未证猜想的隔离存档：只保存 CONJECTURED，不晋升、不供正式库读取。

默认写入 ~/.local/share/descent/conjectures.sqlite3，也可指定路径（拒写
lemmas.sqlite3）。写入在 BEGIN IMMEDIATE 事务内先认库：只有空库或带本
应用标记且仅有 conjectures 表的库可写，其他数据库（如 --local-db 的
正式库）拒收回滚、原文件不变。载荷为带类型标记的纯 JSON 数据。
"""
import hashlib
import inspect
import json
import sqlite3
from contextlib import closing
from fractions import Fraction
from pathlib import Path

from .conjecture import _canonical_key, _feature_defs

DEFAULT_DB_PATH = Path.home() / ".local" / "share" / "descent" / "conjectures.sqlite3"
_ALLOWED = {"poly", "rational", "piecewise", "implicit",
            "recurrence", "piecewise_recurrence", "featured"}
_MARKER = "__feature__"
_APP_ID = 0x434F4E4A  # "CONJ"
_VERSION = 1
_COLUMNS = ["id", "source", "candidate_key", "payload"]
_SCHEMA = ("CREATE TABLE conjectures (id INTEGER PRIMARY KEY,"
           " source TEXT NOT NULL, candidate_key TEXT NOT NULL,"
           " payload TEXT NOT NULL, UNIQUE (source, candidate_key))")


def _validate(candidate):
    # 只查顶层；嵌套结构由 _key 的规范键计算与 _feature_index 兜底校验。
    if not isinstance(candidate, dict):
        raise TypeError("候选必须是 dict")
    if candidate.get("status") != "CONJECTURED":
        raise ValueError("只保存状态为 CONJECTURED 的候选")
    if candidate.get("kind") not in _ALLOWED:
        raise ValueError(f"不支持的候选类型: {candidate.get('kind')!r}")


def _feature_key(entry):
    """(名称, 成本, 默认参数坐标)：引擎特征函数的默认参数即其坐标。"""
    name, func, cost = entry
    if type(cost) is not int:
        raise ValueError("特征成本必须是整数")
    try:
        params = inspect.signature(func).parameters.values()
    except (TypeError, ValueError) as exc:
        raise ValueError("特征函数无法检视默认参数") from exc
    defaults = tuple(p.default for p in params
                     if p.default is not inspect.Parameter.empty)
    return name, cost, defaults


def _feature_index(entry, sources):
    """在 _feature_defs(dim) 中按 _feature_key 唯一定位，不对函数采样求值；
    同名同坐标仍无法判别（如 ratio111 双向项）时安全拒绝。"""
    matches = [i for i, source in enumerate(sources) if source == _feature_key(entry)]
    if len(matches) != 1:
        raise ValueError(f"特征无法由引擎特征源精确判别: {entry[0]!r}")
    return matches[0]


_ENCODERS = {
    type(None): ("none", lambda v: []),
    bool: ("bool", lambda v: [v]),
    int: ("int", lambda v: [v]),
    str: ("str", lambda v: [v]),
    Fraction: ("frac", lambda v: [v.numerator, v.denominator]),
    list: ("list", lambda v: [[_encode(x) for x in v]]),
    tuple: ("tuple", lambda v: [[_encode(x) for x in v]]),
}


def _encode(value):
    if isinstance(value, dict):
        featured = value.get("kind") == "featured"
        dim = sources = None
        if featured:
            # 真实 discover 的 base 含全部增广坐标，故原始维数可直接算出。
            dim = next((len(h["coords"]) - len(value.get("features") or ())
                        for h in (value.get("base"), value)
                        if isinstance(h, dict)
                        and isinstance(h.get("coords"), (list, tuple))), None)
            if not dim or dim < 1:
                raise ValueError("featured 候选无法由 coords 确定原始维数")
            sources = [_feature_key(e) for e in _feature_defs(dim)]
        entries = []
        for key, item in value.items():
            if featured and key == "features":
                item = ["list", [_encode((_MARKER, dim, _feature_index(e, sources)))
                                 for e in item]]
            else:
                item = _encode(item)
            entries.append([_encode(key), item])
        return ["dict", entries]
    spec = _ENCODERS.get(type(value))
    if spec is None:
        raise TypeError(f"不支持的候选数据类型: {type(value).__name__}")
    return [spec[0], *spec[1](value)]


_SCALARS = {"int": int, "str": str, "bool": bool}


def _decode(node):
    if not isinstance(node, list) or not node or type(node[0]) is not str:
        raise ValueError("候选载荷编码无效")
    tag, args = node[0], node[1:]
    if tag == "none" and not args:
        return None
    if tag in _SCALARS and len(args) == 1 and type(args[0]) is _SCALARS[tag]:
        return args[0]
    if tag == "frac" and len(args) == 2 and all(type(a) is int for a in args) and args[1]:
        return Fraction(args[0], args[1])
    if tag in ("list", "tuple") and len(args) == 1 and isinstance(args[0], list):
        items = [_decode(x) for x in args[0]]
        return items if tag == "list" else tuple(items)
    if tag == "dict" and len(args) == 1 and isinstance(args[0], list):
        out = {}
        for pair in args[0]:
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValueError("候选载荷编码无效")
            try:
                out[_decode(pair[0])] = _decode(pair[1])
            except TypeError as exc:
                raise ValueError("候选载荷的字典键不可哈希") from exc
        if out.get("kind") == "featured":
            raw = out.get("features")
            if not isinstance(raw, list):
                raise ValueError("featured 特征载荷无效")
            by_dim, restored = {}, []
            for entry in raw:
                if (not isinstance(entry, tuple) or len(entry) != 3
                        or entry[0] != _MARKER or type(entry[1]) is not int
                        or type(entry[2]) is not int or entry[1] < 1 or entry[2] < 0):
                    raise ValueError("featured 特征载荷无效")
                defs = by_dim.setdefault(entry[1], _feature_defs(entry[1]))
                if entry[2] >= len(defs):
                    raise ValueError("featured 特征下标越界")
                restored.append(defs[entry[2]])
            out["features"] = restored
        return out
    raise ValueError("候选载荷编码无效")


def _key(candidate):
    try:
        canonical = _canonical_key(candidate)
    except (KeyError, IndexError, TypeError, AttributeError) as exc:
        raise ValueError("候选结构不完整或不受支持") from exc
    text = json.dumps(_encode(canonical), ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def _open(path, read_only=False):
    if path.exists() and not path.is_file():
        raise ValueError("存档路径不是文件")
    if read_only:
        return sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True,
                               timeout=30, isolation_level=None)
    path.parent.mkdir(parents=True, exist_ok=True)
    return sqlite3.connect(path, timeout=30, isolation_level=None)


def _initialized(conn):
    """True=本应用猜想库，False=空库；其余结构一律拒收（只读检查）。"""
    tables = {r[0] for r in conn.execute(
        "SELECT name FROM sqlite_master WHERE type='table'"
        " AND name NOT LIKE 'sqlite_%'")}
    marks = (conn.execute("PRAGMA application_id").fetchone()[0],
             conn.execute("PRAGMA user_version").fetchone()[0])
    if not tables and marks == (0, 0):
        return False
    columns = [r[1] for r in conn.execute("PRAGMA table_info(conjectures)")]
    if tables == {"conjectures"} and columns == _COLUMNS \
            and marks == (_APP_ID, _VERSION):
        return True
    raise ValueError("目标数据库不是本应用的猜想库，拒绝读写"
                     f"（表={sorted(tables)}，标记={marks}）")


def _check_source(source):
    if not isinstance(source, str):
        raise TypeError("source 必须是字符串")
    if not source.strip():
        raise ValueError("source 不能为空")
    return source


class ConjectureLog:
    """CONJECTURED 候选的独立 sqlite 存档；首次成功写入时才建库。"""

    def __init__(self, path=None):
        self.path = DEFAULT_DB_PATH if path is None else Path(path).expanduser()
        if self.path.name.lower() == "lemmas.sqlite3" \
                or self.path.resolve().name.lower() == "lemmas.sqlite3":
            raise ValueError("猜想存档不能写进正式引理库 lemmas.sqlite3")

    def _save(self, source, candidates):
        source = _check_source(source)
        if isinstance(candidates, (str, bytes, dict)):
            raise TypeError("candidates 必须是候选可迭代对象")
        prepared = []
        for candidate in candidates:
            _validate(candidate)
            prepared.append((_key(candidate),
                             json.dumps(_encode(candidate), ensure_ascii=False,
                                        separators=(",", ":"))))
        if not prepared:
            return []
        with closing(_open(self.path)) as conn, conn:
            conn.execute("BEGIN IMMEDIATE")
            if not _initialized(conn):
                conn.execute(_SCHEMA)
                conn.execute(f"PRAGMA application_id={_APP_ID}")
                conn.execute(f"PRAGMA user_version={_VERSION}")
            ids = []
            for key, payload in prepared:
                conn.execute("INSERT OR IGNORE INTO conjectures"
                             " (source, candidate_key, payload) VALUES (?, ?, ?)",
                             (source, key, payload))
                row = conn.execute("SELECT id FROM conjectures"
                                   " WHERE source=? AND candidate_key=?",
                                   (source, key)).fetchone()
                ids.append(int(row[0]))
            conn.execute("COMMIT")
            return ids

    def record(self, source, candidate):
        """保存一个 CONJECTURED 候选（同来源重复返回原 id）。"""
        return self._save(source, [candidate])[0]

    def record_many(self, source, candidates):
        """批量保存（可直接传 discover(...)['candidates']），返回 id 列表。"""
        return self._save(source, candidates)

    def records(self, source=None):
        """按插入顺序读回 [{'id', 'source', 'candidate'}]，可按来源过滤。"""
        if source is not None:
            source = _check_source(source)
        if not self.path.exists():
            return []
        with closing(_open(self.path, read_only=True)) as conn:
            if not _initialized(conn):
                return []
            rows = conn.execute(
                "SELECT id, source, payload FROM conjectures"
                " WHERE (? IS NULL OR source=?) ORDER BY id",
                (source, source)).fetchall()
        out = []
        for record_id, row_source, payload in rows:
            try:
                candidate = _decode(json.loads(payload))
                if not isinstance(candidate, dict) \
                        or candidate.get("status") != "CONJECTURED":
                    raise ValueError("存档中的候选不是 CONJECTURED")
            except (ValueError, TypeError) as exc:
                raise ValueError(f"猜想记录 {record_id} 的载荷无效: {exc}") from exc
            out.append({"id": int(record_id), "source": row_source,
                        "candidate": candidate})
        return out

    def candidates(self, source=None):
        """只读回候选对象本身，供后续实验直接使用。"""
        return [row["candidate"] for row in self.records(source)]
