"""证明方向公平对照测量器（轻量通用；只测量，不求解）。

复用 ``benchmarks/four_transfer`` 的题单归一/哈希与分类辅助（主进程
按路径加载），差别仅在对照变量（接口已定）：``--component directions``
（默认）下 ``default`` 不传 ``directions``、``on/off`` 传
``directions=True/False``、``ablation`` 另传
``directions_compose=False``；``--component splits`` 下三者映射为
``order_splits``/``split_guidance``；``--component abstractions`` 下
``default`` 不传、``off/on`` 传 ``abstractions=False/True``、
``ablation`` 另传 ``abstraction_guidance=False``；
``--component choice`` 复用 ``order_splits`` 映射并附加
``local``（``order_splits=True, split_compose=False``）；
``--component synthesis`` 下 ``default`` 不传、``off`` 传
``abstractions=False``、``local`` 传
``abstractions=True, synthesis=False``、``on`` 传
``abstractions=True, synthesis=True``、``ablation`` 另传
``abstraction_guidance=False``；``--component agenda`` 下
``default`` 不传、``off`` 传 ``agenda=False``、``purefixed`` 传
``agenda=True, agenda_feedback=False, agenda_wamgm=False``、
``local`` 传 ``agenda=True, agenda_feedback=True,
agenda_wamgm=False``、``ablation`` 传 ``agenda=True,
agenda_feedback=False, agenda_wamgm=True``、``on`` 传
``agenda=True, agenda_feedback=True, agenda_wamgm=True``；
``--component separation`` 仅 ``default/off/ablation/on``（依次不传、
``separation=False``、``separation=True, separation_feedback=False``、
``separation=True, separation_feedback=True``）；
``--component discovery`` 同仅四模式（依次不传、``discovery=False``、
``discovery=True, discovery_compose=False``、
``discovery=True, discovery_compose=True``）；
``--component constructive`` 仅 ``default/off/ablation/local/on/eqproj``，
其中 eqproj（trialjudge 专用副本新增）传
``constructive=True, constructive_joint=True,
constructive_products=False, constructive_eqproj=True``（三组上限由目标树
prove 默认值 ``constructive_eqproj_max_tuples=3`` 提供）：
``default`` 不传、``off`` 传 ``constructive=False``、``ablation`` 传
``constructive=True, constructive_joint=False,
constructive_products=True``、``local`` 传 ``constructive=True,
constructive_joint=True, constructive_products=False``、``on`` 三项全 True；
``--component conflict`` 同五模式：依次不传、``conflict=False``、
``conflict=True, conflict_joint=False, conflict_squares=True``、
``conflict=True, conflict_joint=True, conflict_squares=False``、三项全 True，
另 ``purefixed`` 传 ``conflict=True, conflict_joint=False,
conflict_squares=False``；``--component logic`` 仅
``default/off/ablation/local/on``：``default`` 不传任何策略项、
``off`` 传 ``discovery=True, logic=False``、``local`` 传
``discovery=True, logic=True, logic_cases=False``、``ablation`` 传
``discovery=True, logic=True, logic_cases=True, logic_feedback=False``、
``on`` 传 ``discovery=True, logic=True, logic_cases=True,
logic_feedback=True``；``--component vanish`` 仅
``default/off/ablation/local/basis/on``：``default`` 不传、``off`` 传
``vanish=False``、``ablation`` 传 ``vanish=True,
vanish_constraints=False, vanish_prune=False``、``local`` 传
``vanish=True, vanish_constraints=False, vanish_prune=True``、
``basis`` 传 ``vanish=True, vanish_constraints=True, vanish_prune=False``、
``on`` 传 ``vanish=True, vanish_constraints=True, vanish_prune=True``；
``--component portfolio`` 仅 ``default/off/ablation/on`` 及五个负消融
``no_project/no_conflict/no_logic/no_conflict_joint/no_conflict_squares``
（与 ``on`` 相同参数外加 ``discovery_omit`` 为去掉 ``no_`` 前缀的
精确字符串，与原 discovery 共享 ``stats.discovery`` 记录）
（``local`` 仅 choice/synthesis/agenda/constructive/conflict/logic/vanish 支持、
``purefixed`` 仅 agenda/conflict
支持，其余分量拒绝；仅 ``component_param_of`` 单一映射表，供
``prove_kwargs`` 与汇总记录复用，禁止自由透传）。目标树若无对应
参数子进程异常记 ERROR。所有组禁止
qrep（搜索与复核均传 ``qrep=False``，且不得载入 qrep_experiment）；
入搜索的唯一数学输入是 ``goal/given/domain`` 加公共预算（时间预算
+ 可选整数预算，未指定不传）。子进程严格使用指定目标树（自备
env：PYTHONPATH 仅目标树、清父变量与旧目标变量、`PYTHONHASHSEED=0`、
不用 `-I`），并核验全部已加载 `descent`/`descent.*` 源自该树；
独立 verify 不载入搜索模块。

每题新搜索子进程（``PYTHONHASHSEED=0``），导入的 ``descent`` 须位于
``--worktree`` 目标树内（自检+主进程复核）。声称解出时证书落盘，由
独立新子进程以目标树 ``qcheck.verify(..., qrep=False)`` 重放并核对
声称/kind 配对与原题绑定；通过才记 PROVED/DISPROVED，其余
UNKNOWN/REJECTED/ERROR/TIMEOUT/VERIFY_FAILED/INVALID_CASE 单列。
散列不符（INPUT_SHA_MISMATCH）或代码漂移（CODE_DRIFT，目标树全部
`descent/**/*.py` 与本测量器/four_transfer 散列在每题前复核）时
中止后续搜索、退出 2。

cut 口径（勿混）：证书中 cut 节点只记为“出现”
（``cut_appearances``，含精确路径）。仅在原证书独立重放成功后，对
少量真实 cut 逐个在其精确路径替换（见 ``probe_cuts``）：拒绝只标
“对此替换敏感”，通过只说明“非必要步骤”；不以此等同新发现或
数学必要性，净新增归因另须禁组合消融存活、非平凡、归一化与独立
人工检查，且只算原始 UNKNOWN→经重验成功。

用法（仓库根目录）：
  python3 -B -m benchmarks.direction_benchmark --cases <题单.json> \
      --expect-input-sha256 <冻结hash> --worktree <绝对路径> \
      --out <新建或空目录> --time-budget 5 --mode default \
      [--node-budget N] [--witness-budget N] ...

退出码正常 0；ERROR/TIMEOUT/VERIFY_FAILED/REJECTED/INVALID_CASE/
INPUT_SHA_MISMATCH/CODE_DRIFT 为 2，UNKNOWN 不以失败论。
``--search-worker``/``--verify-worker`` 为内部子进程（stdin/stdout
各一行 JSON）。
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import math
import os
import subprocess
import sys
import time
from pathlib import Path

SCHEMA = "direction-benchmark/10"
THIS_FILE = Path(__file__).resolve()
REPO = THIS_FILE.parent.parent
DEFAULT_TIME_BUDGET_S = 5.0
PROCESS_GRACE_S = 15.0
VERIFY_TIMEOUT_S = 30.0
SOLVER_OVERHEAD_S = 2.0  # wall 超 time_budget+此值判超限；进程宽限只防挂起，不作求解时间
TARGET_ENV = "DIRECTION_BENCHMARK_TARGET_ROOT"
MODES = ("default", "on", "off", "ablation", "local", "purefixed", "basis",
         "no_project", "no_conflict", "no_logic", "no_conflict_joint",
         "no_conflict_squares", "eqproj")
BAD_STATUSES = ("ERROR", "TIMEOUT", "VERIFY_FAILED", "REJECTED", "INVALID_CASE")
_INTEGER_BUDGET_KEYS = ("node_budget", "witness_budget", "exists_budget",
                        "quantifier_budget")
MAX_PROBED_CUTS = 5
TAUTOLOGY_FORMULA = {"kind": "atom", "poly": {}, "op": "=", "modulus": 0}
IDENTITY_PROOF = {"rule": "atom", "evidence": {"method": "identity"}}

_four_transfer_mod = None


def _four_transfer():
    """主进程按路径复用同目录 four_transfer 的题单归一/哈希实现。
    工作线程不走此路径（子进程只需标准库与目标树 descent）。"""
    global _four_transfer_mod
    if _four_transfer_mod is None:
        path = THIS_FILE.parent / "four_transfer.py"
        spec = importlib.util.spec_from_file_location(
            "_direction_reused_four_transfer", path)
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
        _four_transfer_mod = mod
    return _four_transfer_mod


def normalise_case(raw, index):
    return _four_transfer().normalise_case(raw, index)


def load_cases(path):
    return _four_transfer().load_cases(path)


def problems_sha256(entries):
    return _four_transfer().problems_sha256(entries)


def search_payload(problem, control):
    """工作线程载荷：唯一数学输入 goal/given/domain + 公共控制预算。
    不含 case_id、expected 或任何单题元数据。"""
    return {"goal": problem["goal"], "given": list(problem["given"]),
            "domain": problem["domain"], "control": dict(control)}


# 子进程隔离自备 env（不复用 four_transfer.env_for：后者透传父 PYTHONPATH）：
# 只放指定目标树、清旧目标变量，PYTHONHASHSEED=0（不用 -I）。
def env_for(worktree):
    env = dict(os.environ)
    env.pop("PYTHONPATH", None)
    env.pop(TARGET_ENV, None)
    env.pop("FOUR_TRANSFER_TARGET_ROOT", None)
    env["PYTHONHASHSEED"] = "0"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    target = str(Path(worktree).resolve())
    env["PYTHONPATH"] = target
    env[TARGET_ENV] = target
    return env


def run_process(cmd, *, cwd, worktree, input_text=None, timeout_s):
    start = time.monotonic()
    try:
        r = subprocess.run(cmd, cwd=str(cwd), env=env_for(worktree), timeout=timeout_s,
                           input=input_text, capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
        return {"cmd": [str(c) for c in cmd], "elapsed_s": round(time.monotonic() - start, 3),
                "exit_code": r.returncode, "stdout": r.stdout or "",
                "stderr": r.stderr or "", "timed_out": False}
    except subprocess.TimeoutExpired as e:
        def _t(v):
            return v.decode("utf-8", "replace") if isinstance(v, bytes) else (v or "")
        return {"cmd": [str(c) for c in cmd], "elapsed_s": round(time.monotonic() - start, 3),
                "exit_code": None, "stdout": _t(e.stdout), "stderr": _t(e.stderr),
                "timed_out": True}


def compact(res, with_stdout=True):
    return _four_transfer().compact(res, with_stdout=with_stdout)


def _last_json_line(stdout):
    return _four_transfer()._last_json_line(stdout)


def _target_imports():
    """工作线程：严格使用 env 注入的指定目标树（唯一），剔除一切
    测量树/父路径条目后仅置该树首位。"""
    target = os.environ.get(TARGET_ENV)
    if not target:
        raise ValueError("missing_target_root_env")
    target_root = str(Path(target).resolve())
    own = {REPO, THIS_FILE.parent}
    kept = []
    for p in sys.path:
        if not p:
            continue
        try:
            resolved = Path(p).resolve()
        except OSError:
            continue
        if resolved in own or resolved == target_root:
            continue
        kept.append(p)
    sys.path = [target_root] + kept
    return target_root


def _loaded_descent_origins():
    """已加载的 descent 与 descent.* 模块来源（文件或包路径）。"""
    origins = {}
    for name, mod in sorted(sys.modules.items()):
        if name != "descent" and not name.startswith("descent."):
            continue
        if mod is None:
            continue
        loc = getattr(mod, "__file__", None)
        if loc:
            origins[name] = str(Path(loc).resolve())
            continue
        paths = getattr(mod, "__path__", None)
        if paths:
            origins[name] = str(Path(list(paths)[0]).resolve())
    return origins


def _check_loaded_descent(target_root):
    """任一已加载 descent 模块源自指定树外、或载入 qrep_experiment，
    抛错。返回全部来源供主进程复核。"""
    origins = _loaded_descent_origins()
    bad = {k: v for k, v in origins.items() if not _origin_ok(v, target_root)}
    if bad:
        raise ValueError("loaded_descent_outside_target: %r" % (bad,))
    banned = [k for k in origins if k.endswith("qrep_experiment")]
    if banned:
        raise ValueError("qrep_experiment_loaded: %r" % (banned,))
    return origins


def _module_origin(module):
    location = getattr(module, "__file__", None)
    return str(Path(location).resolve()) if location else None


def _origin_ok(origin, target_root):
    if origin is None or target_root is None:
        return False
    try:
        Path(origin).resolve().relative_to(Path(target_root).resolve())
        return True
    except ValueError:
        return False


def _imports_ok(imports, worktree):
    if not isinstance(imports, dict) or not imports:
        return False
    return all(_origin_ok(p, str(Path(worktree).resolve())) for p in imports.values())


# ---------------- 统计精简（保留 stats 深字段，见 _DEEP_STATS_KEYS） ----------------

def _compact_value(value, depth=0):
    if isinstance(value, dict):
        if depth >= 3:
            return {}
        return {str(k): _compact_value(v, depth + 1) for k, v in list(value.items())[:24]}
    if isinstance(value, (list, tuple)):
        return [_compact_value(v, depth + 1) for v in list(value)[:20]
                if isinstance(v, (str, int, float, bool, dict, list, tuple)) or v is None]
    if isinstance(value, str):
        return value[:500]
    if isinstance(value, (int, float, bool)) or value is None:
        return value
    return str(value)[:200]


def _compact_directions_value(value, depth=0):
    """各分量深字段专用深精简：通用
    _compact_value 在 depth=3 清空字典，会丢 used_in_final.fact.poly、
    abstractions.used_list/U/F 等关键信息；此 walker 加深至 8 层，
    截断上限与 directions 既有口径一致。"""
    if isinstance(value, dict):
        if depth >= 8:
            return {}
        return {str(k): _compact_directions_value(v, depth + 1)
                for k, v in list(value.items())[:32]}
    if isinstance(value, (list, tuple)):
        return [_compact_directions_value(v, depth + 1) for v in list(value)[:20]
                if isinstance(v, (str, int, float, bool, dict, list, tuple)) or v is None]
    if isinstance(value, str):
        return value[:500]
    if isinstance(value, (int, float, bool)) or value is None:
        return value
    return str(value)[:200]


_compact_deep_value = _compact_directions_value
_DEEP_STATS_KEYS = ("directions", "abstractions", "splits", "synthesis",
                    "agenda", "separation", "discovery", "constructive",
                    "conflict", "logic", "vanish")


def _compact_stats(stats):
    if not isinstance(stats, dict):
        return {"reason": str(stats)[:500]} if stats is not None else {}
    out = {str(k): _compact_value(v) for k, v in list(stats.items())[:32]}
    for key in _DEEP_STATS_KEYS:
        if key in stats:
            out[key] = [] if stats.get(key) is None \
                else _compact_deep_value(stats.get(key))
    return out


def _extract_directions(stats):
    return _compact_stats(stats).get("directions", []) if isinstance(stats, dict) else []


def _extract_abstractions(stats):
    return _compact_stats(stats).get("abstractions", []) if isinstance(stats, dict) else []


def _extract_splits(stats):
    return _compact_stats(stats).get("splits", []) if isinstance(stats, dict) else []


def _extract_synthesis(stats):
    return _compact_stats(stats).get("synthesis", []) if isinstance(stats, dict) else []


def _extract_agenda(stats):
    return _compact_stats(stats).get("agenda", []) if isinstance(stats, dict) else []


def _extract_deep_stats(stats, key):
    """通用深字段提取（新分量复用，不逐组件新增专用函数）。"""
    return _compact_stats(stats).get(key, []) if isinstance(stats, dict) else []


COMPONENTS = ("directions", "splits", "abstractions", "choice", "synthesis",
              "agenda", "separation", "discovery", "constructive", "conflict",
              "logic", "vanish", "portfolio")
_LOCAL_COMPONENTS = ("choice", "synthesis", "agenda", "constructive",
                     "conflict", "logic", "vanish")
_PUREFIXED_COMPONENTS = ("agenda", "conflict")
_BASIS_COMPONENTS = ("vanish",)
_OMIT_MODES = ("no_project", "no_conflict", "no_logic", "no_conflict_joint",
              "no_conflict_squares")

# 唯一实验参数映射表（prove_kwargs 与汇总记录共用，避免分歧）。
# shapes 与既有口径一致：directions/abstractions 的 on/off 布尔简写，
# 其余为字典；default 在查表前统一返回 "not_passed"，不传任何参数。
_COMPONENT_PARAMS = {
    "directions": {
        "on": True,
        "off": False,
        "ablation": {"directions": True, "directions_compose": False},
    },
    "splits": {
        "on": {"order_splits": True},
        "off": {"order_splits": False},
        "ablation": {"order_splits": True, "split_guidance": False},
    },
    "abstractions": {
        "on": True,
        "off": False,
        "ablation": {"abstractions": True, "abstraction_guidance": False},
    },
    "choice": {
        "on": {"order_splits": True},
        "off": {"order_splits": False},
        "local": {"order_splits": True, "split_compose": False},
        "ablation": {"order_splits": True, "split_guidance": False},
    },
    "synthesis": {
        "on": {"abstractions": True, "synthesis": True},
        "off": {"abstractions": False},
        "local": {"abstractions": True, "synthesis": False},
        "ablation": {"abstractions": True, "synthesis": True,
                     "abstraction_guidance": False},
    },
    "agenda": {
        "on": {"agenda": True, "agenda_feedback": True, "agenda_wamgm": True},
        "off": {"agenda": False},
        "purefixed": {"agenda": True, "agenda_feedback": False,
                      "agenda_wamgm": False},
        "local": {"agenda": True, "agenda_feedback": True,
                  "agenda_wamgm": False},
        "ablation": {"agenda": True, "agenda_feedback": False,
                     "agenda_wamgm": True},
    },
    "separation": {
        "on": {"separation": True, "separation_feedback": True},
        "off": {"separation": False},
        "ablation": {"separation": True, "separation_feedback": False},
    },
    "discovery": {
        "on": {"discovery": True, "discovery_compose": True},
        "off": {"discovery": False},
        "ablation": {"discovery": True, "discovery_compose": False},
    },
    "constructive": {
        "on": {"constructive": True, "constructive_joint": True,
               "constructive_products": True},
        "off": {"constructive": False},
        "ablation": {"constructive": True, "constructive_joint": False,
                     "constructive_products": True},
        "local": {"constructive": True, "constructive_joint": True,
                  "constructive_products": False},
        "eqproj": {"constructive": True, "constructive_joint": True,
                   "constructive_products": False,
                   "constructive_eqproj": True},
    },
    "conflict": {
        "on": {"conflict": True, "conflict_joint": True,
               "conflict_squares": True},
        "off": {"conflict": False},
        "purefixed": {"conflict": True, "conflict_joint": False,
                      "conflict_squares": False},
        "ablation": {"conflict": True, "conflict_joint": False,
                     "conflict_squares": True},
        "local": {"conflict": True, "conflict_joint": True,
                  "conflict_squares": False},
    },
    "logic": {
        "on": {"discovery": True, "logic": True, "logic_cases": True,
               "logic_feedback": True},
        "off": {"discovery": True, "logic": False},
        "ablation": {"discovery": True, "logic": True, "logic_cases": True,
                     "logic_feedback": False},
        "local": {"discovery": True, "logic": True, "logic_cases": False},
    },
    "vanish": {
        "on": {"vanish": True, "vanish_constraints": True,
               "vanish_prune": True},
        "off": {"vanish": False},
        "ablation": {"vanish": True, "vanish_constraints": False,
                     "vanish_prune": False},
        "local": {"vanish": True, "vanish_constraints": False,
                  "vanish_prune": True},
        "basis": {"vanish": True, "vanish_constraints": True,
                  "vanish_prune": False},
    },
    "portfolio": {
        "on": {"discovery": True, "discovery_compose": True},
        "off": {"discovery": False},
        "ablation": {"discovery": True, "discovery_compose": False},
        "no_project": {"discovery": True, "discovery_compose": True,
                       "discovery_omit": "project"},
        "no_conflict": {"discovery": True, "discovery_compose": True,
                        "discovery_omit": "conflict"},
        "no_logic": {"discovery": True, "discovery_compose": True,
                     "discovery_omit": "logic"},
        "no_conflict_joint": {"discovery": True, "discovery_compose": True,
                              "discovery_omit": "conflict_joint"},
        "no_conflict_squares": {"discovery": True, "discovery_compose": True,
                                "discovery_omit": "conflict_squares"},
    },
}


def component_param_of(mode, component="directions"):
    """查唯一映射表返回实验参数（字典返回副本）。

    mode=local 仅 choice/synthesis/agenda/constructive/conflict/logic/vanish
    支持、mode=purefixed 仅 agenda/conflict 支持、mode=basis 仅 vanish
    支持、no_* 负消融仅 portfolio 支持，其余分量拒绝；未知
    mode/component（非 default）拒绝，不作自由透传。"""
    if mode == "default":
        return "not_passed"
    if mode == "local" and component not in _LOCAL_COMPONENTS:
        raise ValueError("mode_component_incompatible:local:%s" % (component,))
    if mode == "purefixed" and component not in _PUREFIXED_COMPONENTS:
        raise ValueError("mode_component_incompatible:purefixed:%s" % (component,))
    if mode == "basis" and component not in _BASIS_COMPONENTS:
        raise ValueError("mode_component_incompatible:basis:%s" % (component,))
    if mode in _OMIT_MODES and component != "portfolio":
        raise ValueError("mode_component_incompatible:%s:%s" % (mode, component))
    try:
        param = _COMPONENT_PARAMS[component][mode]
    except (KeyError, TypeError):
        raise ValueError("mode_component_bad:%s:%s" % (mode, component))
    return dict(param) if isinstance(param, dict) else param


def directions_param_of(mode, component="directions"):
    return component_param_of(mode, component)


def prove_kwargs(control):
    """唯一参数映射接缝，禁止自由透传：实验参数全部由
    component_param_of(mode, component) 查同一映射表派生（布尔简写
    以分量名为参数名，字典原样并入）。mode=default 不传实验参数；
    mode=local 仅 choice/synthesis/agenda/constructive/conflict/logic/vanish、
    mode=purefixed 仅 agenda/conflict、mode=basis 仅 vanish、
    no_* 仅 portfolio，
    其余分量经映射表拒绝；均 qrep=False，公共整数预算仅在
    control 给出时转发。"""
    kwargs = {"time_budget": float(control["time_budget_s"]), "qrep": False}
    for key in _INTEGER_BUDGET_KEYS:
        if control.get(key) is not None:
            kwargs[key] = control[key]
    mode = control["mode"]
    if mode == "default":
        return kwargs
    component = control.get("component", "directions")
    if component not in COMPONENTS:
        raise ValueError("component_bad")
    param = component_param_of(mode, component)
    if isinstance(param, dict):
        kwargs.update(param)
    elif isinstance(param, bool):
        kwargs[component] = param
    return kwargs


# ---------------- 工作线程（子进程内部接口） ----------------

def _validate_control(control):
    if not isinstance(control, dict):
        raise ValueError("control_not_object")
    allowed = {"mode", "component", "time_budget_s"} | set(_INTEGER_BUDGET_KEYS)
    if not set(control) <= allowed or "mode" not in control or "time_budget_s" not in control:
        raise ValueError("control_keys_bad")
    if control["mode"] not in MODES:
        raise ValueError("mode_bad")
    if control.get("component", "directions") not in COMPONENTS:
        raise ValueError("component_bad")
    if control["mode"] == "local" \
            and control.get("component", "directions") not in _LOCAL_COMPONENTS:
        raise ValueError("mode_component_incompatible:local:%s"
                         % (control.get("component", "directions"),))
    if control["mode"] == "purefixed" \
            and control.get("component", "directions") not in _PUREFIXED_COMPONENTS:
        raise ValueError("mode_component_incompatible:purefixed:%s"
                         % (control.get("component", "directions"),))
    if control["mode"] == "basis" \
            and control.get("component", "directions") not in _BASIS_COMPONENTS:
        raise ValueError("mode_component_incompatible:basis:%s"
                         % (control.get("component", "directions"),))
    if control["mode"] in _OMIT_MODES \
            and control.get("component", "directions") != "portfolio":
        raise ValueError("mode_component_incompatible:%s:%s"
                         % (control["mode"],
                            control.get("component", "directions")))
    tb = control["time_budget_s"]
    if isinstance(tb, bool) or not isinstance(tb, (int, float)) \
            or not math.isfinite(float(tb)) or float(tb) <= 0:
        raise ValueError("time_budget_bad")
    for key in _INTEGER_BUDGET_KEYS:
        if key in control and control[key] is not None:
            if isinstance(control[key], bool) or not isinstance(control[key], int) \
                    or control[key] < 1:
                raise ValueError("integer_budget_bad:%s" % key)


def search_worker():
    """stdin 一行 {goal,given,domain,control} -> stdout 一行结果 JSON。
    mode=default 时完全不传实验参数；on/off/ablation 按
    component_param_of 传固定映射；所有模式显式 qrep=False；
    整数预算仅在 control 给出时才传。"""
    try:
        target_root = _target_imports()
        req = json.loads(sys.stdin.readline())
        if not isinstance(req, dict) or set(req) != {"goal", "given", "domain", "control"}:
            raise ValueError("worker_payload_must_be_exactly_goal_given_domain_control")
        if not isinstance(req["goal"], str) or not isinstance(req["domain"], str) \
                or not isinstance(req["given"], list) \
                or not all(isinstance(g, str) for g in req["given"]):
            raise ValueError("worker_payload_bad_types")
        control = req["control"]
        _validate_control(control)
        import descent.qsearch as _entry_module
        _check_loaded_descent(target_root)
        kwargs = prove_kwargs(control)
        result = _entry_module.prove(req["goal"], "\n".join(req["given"]),
                                     req["domain"], **kwargs)
        origins = _check_loaded_descent(target_root)
        if not isinstance(result, dict) or result.get("status") not in (
                "proved", "disproved", "unknown"):
            raise ValueError("worker_bad_result_status")
        stats = result.get("stats")
        compacted = _compact_stats(stats)
        print(json.dumps({"status": result.get("status"),
                          "certificate": result.get("certificate"),
                          "stats": compacted,
                          "directions": compacted.get("directions", []),
                          "abstractions": compacted.get("abstractions", []),
                          "splits": compacted.get("splits", []),
                          "synthesis": compacted.get("synthesis", []),
                          "agenda": compacted.get("agenda", []),
                          "separation": compacted.get("separation", []),
                          "discovery": compacted.get("discovery", []),
                          "constructive": compacted.get("constructive", []),
                          "conflict": compacted.get("conflict", []),
                          "logic": compacted.get("logic", []),
                          "vanish": compacted.get("vanish", []),
                          "candidates": stats.get("candidates") if isinstance(stats, dict) else None,
                          "imports": origins, "target_root": target_root},
                         ensure_ascii=False))
    except Exception as exc:
        print(json.dumps({"status": "error",
                          "error": ("%s: %s" % (type(exc).__name__, exc))[:500]},
                         ensure_ascii=False))
    return 0


def verify_worker():
    """stdin 一行 {goal,given,domain,cert,claimed} -> stdout 一行 JSON。
    独立进程用目标树 qcheck.verify(..., qrep=False) 重放；claimed/kind
    配对已由主进程核对，此处只作密码学式绑定无关的纯重放核验。"""
    try:
        target_root = _target_imports()
        req = json.loads(sys.stdin.readline())
        if not isinstance(req, dict) or set(req) != {"goal", "given", "domain", "cert", "claimed"}:
            raise ValueError("verify_payload_bad_keys")
        if req["claimed"] not in ("proved", "disproved") \
                or not isinstance(req["given"], list) \
                or not all(isinstance(g, str) for g in req["given"]):
            raise ValueError("verify_payload_bad_types")
        import descent.qcheck as _check_module
        origins = _check_loaded_descent(target_root)
        if "descent.qsearch" in sys.modules:
            raise ValueError("verify_worker_loaded_search_module")
        search_loaded = False
        try:
            ok = _check_module.verify(req["goal"], req["cert"],
                                      "\n".join(req["given"]), req["domain"],
                                      qrep=False)
        except Exception as exc:
            print(json.dumps({"status": "rejected",
                              "reason": ("%s: %s" % (type(exc).__name__, exc))[:500],
                              "imports": origins, "search_loaded": search_loaded,
                              "target_root": target_root}, ensure_ascii=False))
            return 0
        if ok is not True:
            print(json.dumps({"status": "rejected", "reason": "verify_not_true",
                              "imports": origins, "search_loaded": search_loaded,
                              "target_root": target_root}, ensure_ascii=False))
            return 0
        print(json.dumps({"status": "verified", "imports": origins,
                          "search_loaded": search_loaded,
                          "target_root": target_root}, ensure_ascii=False))
    except Exception as exc:
        print(json.dumps({"status": "error",
                          "error": ("%s: %s" % (type(exc).__name__, exc))[:500]},
                         ensure_ascii=False))
    return 0


# ---------------- 证书绑定与独立重放 ----------------

def cert_kind(cert):
    return _four_transfer().cert_kind(cert)


def binding_error(problem, cert, claimed):
    return _four_transfer().binding_error(problem, cert, claimed)


def find_cuts(cert):
    """原始 cut 的“出现”列表（仅枚举）：每项精确路径（自 cert 根的
    键/下标序列）与公式。出现不代表被后续使用，不得写成依赖。"""
    out = []

    def walk(node, path):
        if isinstance(node, dict):
            if node.get("rule") == "cut" and "formula" in node:
                out.append({"path": list(path), "formula": node["formula"]})
            for key, value in node.items():
                walk(value, path + (key,))
        elif isinstance(node, list):
            for i, value in enumerate(node):
                walk(value, path + (i,))

    if isinstance(cert, dict):
        walk(cert, ())
    return out


cut_appearances = find_cuts


def _node_at(root, path):
    cur = root
    for key in path:
        cur = cur[key]
    return cur


def replaced_cut_cert(cert, path):
    """深拷贝后仅在精确路径替换该 cut 的 formula 与左证（proof）为
    封闭恒真 0=0 及 identity 证明；then 与其余结构不动（gamma 长度
    由替换保持）。节点字段不合规抛 ValueError。"""
    import copy
    node = _node_at(cert, path)
    if not isinstance(node, dict) or set(node) != {"rule", "formula", "proof", "then"}:
        raise ValueError("cut_node_fields_bad")
    modified = copy.deepcopy(cert)
    target = _node_at(modified, path)
    target["formula"] = dict(TAUTOLOGY_FORMULA)
    target["proof"] = json.loads(json.dumps(IDENTITY_PROOF))
    return modified


def sensitive_cuts(record):
    """记录中经干预标为“对替换敏感”的 cut（路径+原公式）；
    仅正式解出且已探针的记录有此项。敏感 != 数学必要/新发现。"""
    if not record or record.get("status") not in ("PROVED", "DISPROVED"):
        return []
    probe = record.get("cut_probe") or {}
    return [{"path": r["path"], "formula": r.get("formula")}
            for r in (probe.get("results") or []) if r.get("sensitive") is True]


def diff_records(baseline_records, final_records):
    """两组逐题对比。两组 case_id 集合须完全一致（重复/缺失/多余
    直接拒绝）；两边均有 problem 记录且题面变更亦拒绝。
    ``net_new`` 只在基线 UNKNOWN 且最终组经独立重验解出时为真；
    基线错误→解出记 ``recovered_from_bad_baseline``。cut 截断与
    敏感性单列，不直接作发现归因。"""
    def solved(s):
        return s in ("PROVED", "DISPROVED")

    def index(records, label):
        ids = [r["case_id"] for r in records]
        if len(ids) != len(set(ids)):
            raise ValueError("duplicate_case_id:%s" % label)
        return {r["case_id"]: r for r in records}

    base_by_id = index(baseline_records, "baseline")
    final_by_id = index(final_records, "final")
    if set(base_by_id) != set(final_by_id):
        raise ValueError("case_id_set_mismatch baseline-only=%r final-only=%r" % (
            sorted(set(base_by_id) - set(final_by_id)),
            sorted(set(final_by_id) - set(base_by_id))))
    for cid, base in base_by_id.items():
        bp, fp = base.get("problem"), final_by_id[cid].get("problem")
        if bp is not None and fp is not None and bp != fp:
            raise ValueError("problem_changed:%s" % cid)
    rows = []
    for base in baseline_records:
        fin = final_by_id[base["case_id"]]
        b, f = base.get("status"), fin.get("status")
        if b == "UNKNOWN" and solved(f):
            change = "net_new"
        elif solved(b) and solved(f) and b == f:
            change = "unchanged_solved"
        elif solved(b) and solved(f):
            change = "changed_solved_status"
        elif solved(b):
            change = "lost"
        elif solved(f):
            change = "recovered_from_bad_baseline"
        elif b == f:
            change = "unchanged_unsolved"
        else:
            change = "changed_unsolved"
        rows.append({
            "case_id": base["case_id"], "baseline_status": b, "final_status": f,
            "change": change, "net_new": change == "net_new",
            "baseline_elapsed_s": base.get("elapsed_s"),
            "final_elapsed_s": fin.get("elapsed_s") if fin else None,
            "baseline_cut_truncated": bool((base.get("cut_probe") or {}).get("truncated")),
            "final_cut_truncated": bool((fin.get("cut_probe") or {}).get("truncated")),
            "final_cut_appearances": (fin.get("cut_appearances") or []),
            "final_cut_sensitive": sensitive_cuts(fin),
            "final_directions": (fin.get("directions") or []),
            "final_synthesis": (fin.get("synthesis") or []),
            "final_agenda": (fin.get("agenda") or []),
            "final_separation": (fin.get("separation") or []),
            "final_discovery": (fin.get("discovery") or []),
            "final_constructive": (fin.get("constructive") or []),
            "final_conflict": (fin.get("conflict") or []),
            "final_logic": (fin.get("logic") or []),
            "final_vanish": (fin.get("vanish") or []),
            "final_abstractions": (fin.get("abstractions") or []),
            "final_splits": (fin.get("splits") or []),
        })
    return rows


def _run_verify_worker(problem, cert, claimed, worktree, timeout_s=VERIFY_TIMEOUT_S):
    """独立新子进程重放（不落盘）。返回 (outcome, result_or_None, seg)，
    outcome ∈ verified/rejected/timeout/error/bad_output/worker_exit<N>/
    import_outside。"""
    worktree = Path(worktree).resolve()
    seg = {"target_root": str(worktree)}
    payload = {"goal": problem["goal"], "given": list(problem["given"]),
               "domain": problem["domain"], "cert": cert, "claimed": claimed}
    cmd = [sys.executable, "-B", str(THIS_FILE), "--verify-worker"]
    res = run_process(cmd, cwd=worktree, worktree=worktree,
                      input_text=json.dumps(payload, ensure_ascii=False) + "\n",
                      timeout_s=timeout_s)
    seg["verify"] = compact(res, with_stdout=False)
    if res["timed_out"]:
        return ("timeout", None, seg)
    if res["exit_code"] != 0:
        return ("worker_exit_%s" % res["exit_code"], None, seg)
    result = _last_json_line(res["stdout"])
    if not isinstance(result, dict):
        return ("bad_output", None, seg)
    seg["verify_imports"] = result.get("imports")
    if result.get("status") == "error":
        return ("error", result, seg)
    if not _imports_ok(result.get("imports"), worktree):
        return ("import_outside", result, seg)
    if result.get("search_loaded") is not False:
        return ("search_loaded", result, seg)
    if result.get("status") != "verified":
        return ("rejected", result, seg)
    return ("verified", result, seg)


def verify_certificate(problem, cert, claimed, worktree, cert_path,
                       timeout_s=VERIFY_TIMEOUT_S):
    """新子进程以目标树 qcheck.verify(qrep=False) 重放。绑定不符在纯
    检查阶段即记 VERIFY_FAILED（证书仍落盘留痕），不进入重放子进程。"""
    worktree = Path(worktree).resolve()
    seg = {"target_root": str(worktree)}
    cert_path = Path(cert_path)
    cert_path.parent.mkdir(parents=True, exist_ok=True)
    cert_path.write_text(json.dumps(cert, ensure_ascii=False, indent=2) + "\n",
                         encoding="utf-8")
    seg["certificate"] = {"path": str(cert_path), "kind": cert_kind(cert),
                          "sha256": hashlib.sha256(cert_path.read_bytes()).hexdigest()}
    err = binding_error(problem, cert, claimed) if isinstance(cert, dict) \
        else "certificate_not_object"
    if err is not None:
        return ("VERIFY_FAILED", err, seg)
    outcome, result, vseg = _run_verify_worker(problem, cert, claimed, worktree, timeout_s)
    seg.update(vseg)
    if outcome == "verified":
        pair = ("PROVED", "prove+qcheck_verify_qrepFalse") if claimed == "proved" \
            else ("DISPROVED", "prove+qcheck_verify_qrepFalse_counterexample")
        return (pair[0], pair[1], seg)
    if outcome == "rejected":
        return ("VERIFY_FAILED", "qcheck_rejected:%s" % str(result.get("reason", ""))[:300], seg)
    if outcome == "timeout":
        return ("VERIFY_FAILED", "verify_timeout", seg)
    if outcome == "bad_output":
        return ("VERIFY_FAILED", "verify_worker_bad_output", seg)
    if outcome == "import_outside":
        return ("VERIFY_FAILED", "verify_import_origin_outside_target", seg)
    if outcome == "search_loaded":
        return ("VERIFY_FAILED", "verify_worker_loaded_search_module", seg)
    if outcome == "error":
        return ("VERIFY_FAILED", "verify_worker_error:%s" % str(result.get("error", ""))[:200], seg)
    return ("VERIFY_FAILED", "verify_%s" % outcome, seg)


def probe_cuts(problem, cert, claimed, worktree, original_status,
               timeout_s=VERIFY_TIMEOUT_S, limit=MAX_PROBED_CUTS):
    """证书干预探针：仅 original_status 已独立重放成功才运行。对前
    ``limit`` 个真实 cut 逐个在精确路径换成 0=0+identity（then 不动），
    以独立子进程 qcheck.verify(qrep=False) 重验改造证书：
    仍通过 -> ``still_verified_not_necessary``（非必要步骤）；
    被拒 -> ``rejected_sensitive_to_replacement``（仅标敏感，不作
    数学必要性/新发现结论）；超时/错误/坏输出/坏输入单列。"""
    appearances = find_cuts(cert)
    probe = {"method": "replace cut formula+proof with 0=0 identity at exact path; "
                       "then unchanged; re-verify qcheck qrep=False in subprocess",
             "appearance_count": len(appearances),
             "truncated": len(appearances) > limit, "limit": limit, "results": []}
    if original_status not in ("PROVED", "DISPROVED"):
        probe.update(status="not_run_original_not_verified")
        return probe
    probe["status"] = "probed" if appearances else "no_cut"
    for item in appearances[:limit]:
        entry = {"path": item["path"], "formula": item["formula"], "sensitive": None}
        try:
            modified = replaced_cut_cert(cert, item["path"])
        except Exception as exc:
            entry.update(outcome="bad_input", reason=("%s: %s" % (type(exc).__name__, exc))[:300])
            probe["results"].append(entry)
            continue
        outcome, result, _seg = _run_verify_worker(
            problem, modified, claimed, worktree, timeout_s)
        if outcome == "verified":
            entry.update(outcome="still_verified_not_necessary", sensitive=False)
        elif outcome == "rejected":
            entry.update(outcome="rejected_sensitive_to_replacement", sensitive=True,
                         reason=str(result.get("reason", ""))[:300])
        elif outcome == "timeout":
            entry.update(outcome="timeout")
        elif outcome == "bad_output":
            entry.update(outcome="bad_output")
        elif outcome == "import_outside":
            entry.update(outcome="error", reason="verify_import_origin_outside_target")
        elif outcome == "error":
            entry.update(outcome="error", reason=str(result.get("error", ""))[:300])
        else:
            entry.update(outcome="error", reason=outcome)
        probe["results"].append(entry)
    probe["probed_count"] = len(probe["results"])
    return probe


_ENTRY_REJECTION_PREFIX = "拒绝："


def _entry_rejection_reason(stats):
    """stats.reason 明确以 '拒绝：' 开头时返回该 reason，否则 None。

    仅精确前缀（全角冒号）触发；缺失、非字符串或普通未解原因不触发。"""
    if not isinstance(stats, dict):
        return None
    reason = stats.get("reason")
    if isinstance(reason, str) and reason.startswith(_ENTRY_REJECTION_PREFIX):
        return reason
    return None


def classify_worker_result(result):
    """既有分类的唯一接缝 + 测量质量守卫：合法搜索返回 unknown 且
    stats.reason 明确以 '拒绝：' 开头（如入口参数类型错误）时单列为
    ERROR/entry_rejected，使本批在 problems 中呈现并退出 2，
    而非普通 UNKNOWN（底层对广义 '拒绝*' 的 REJECTED 与其余结果
    语义不变；历史正常 unknown 不受影响）。"""
    status, substatus, cert = _four_transfer().classify_worker_result(result)
    if status in ("UNKNOWN", "REJECTED") and isinstance(result, dict):
        reason = _entry_rejection_reason(result.get("stats"))
        if reason is not None:
            return ("ERROR", "entry_rejected:%s" % reason[:300], cert)
    return (status, substatus, cert)


# ---------------- 逐题测量 ----------------

def _safe_name(case_id):
    return "".join(c if c.isalnum() or c in "-_" else "_" for c in str(case_id))[:80] or "case"


def make_control(mode="default", time_budget_s=DEFAULT_TIME_BUDGET_S, budgets=None,
                 component="directions"):
    control = {"mode": mode, "component": component,
               "time_budget_s": float(time_budget_s)}
    for key, value in (budgets or {}).items():
        if value is not None:
            control[key] = value
    return control


def measure_search(problem, worktree, certs_dir, *, mode="default",
                   time_budget_s=DEFAULT_TIME_BUDGET_S, budgets=None,
                   process_timeout_s=None, component="directions"):
    """新子进程搜索 +（若有证书）独立子进程 qcheck 重放。导入越界、
    超时、协议矛盾单列不解出。求解时限为 time_budget_s：墙钟超
    time_budget+SOLVER_OVERHEAD_S，或引擎自报 stats.time 超限
    （容差 0.25s），记 TIMEOUT/overtime，证书不计解出——进程宽
    限（PROCESS_GRACE_S）只用于回收挂起子进程，不产生求解收益。"""
    worktree = Path(worktree).resolve()
    control = make_control(mode, time_budget_s, budgets, component=component)
    timeout_s = process_timeout_s if process_timeout_s is not None \
        else float(time_budget_s) + PROCESS_GRACE_S
    payload = search_payload(problem, control)
    cmd = [sys.executable, "-B", str(THIS_FILE), "--search-worker"]
    res = run_process(cmd, cwd=worktree, worktree=worktree,
                      input_text=json.dumps(payload, ensure_ascii=False) + "\n",
                      timeout_s=timeout_s)
    seg = {"run": compact(res, with_stdout=False), "elapsed_s": res["elapsed_s"],
           "wall_s": res["elapsed_s"], "stats_time_s": None,
           "mode": mode, "component": component,
           "time_budget_s": float(time_budget_s)}
    if res["timed_out"]:
        seg.update(status="TIMEOUT",
                   substatus="search_worker_timeout wall_s=%.3f>time_budget_s=%.3f"
                             % (res["elapsed_s"], float(time_budget_s)))
        return seg
    if res["exit_code"] != 0:
        seg.update(status="ERROR", substatus="search_worker_exit_%s" % res["exit_code"])
        return seg
    result = _last_json_line(res["stdout"])
    status, substatus, cert = classify_worker_result(result)
    seg["stats"] = (result or {}).get("stats") or {}
    seg["directions"] = (result or {}).get("directions", _extract_directions(seg["stats"]))
    seg["abstractions"] = (result or {}).get(
        "abstractions", _extract_abstractions(seg["stats"]))
    seg["splits"] = (result or {}).get("splits", _extract_splits(seg["stats"]))
    seg["synthesis"] = (result or {}).get(
        "synthesis", _extract_synthesis(seg["stats"]))
    seg["agenda"] = (result or {}).get(
        "agenda", _extract_agenda(seg["stats"]))
    seg["separation"] = (result or {}).get(
        "separation", _extract_deep_stats(seg["stats"], "separation"))
    seg["discovery"] = (result or {}).get(
        "discovery", _extract_deep_stats(seg["stats"], "discovery"))
    seg["constructive"] = (result or {}).get(
        "constructive", _extract_deep_stats(seg["stats"], "constructive"))
    seg["conflict"] = (result or {}).get(
        "conflict", _extract_deep_stats(seg["stats"], "conflict"))
    seg["logic"] = (result or {}).get(
        "logic", _extract_deep_stats(seg["stats"], "logic"))
    seg["vanish"] = (result or {}).get(
        "vanish", _extract_deep_stats(seg["stats"], "vanish"))
    seg["candidates"] = (result or {}).get("candidates")
    if seg["candidates"] is None and isinstance(seg["stats"], dict):
        seg["candidates"] = seg["stats"].get("candidates")
    seg["imports"] = (result or {}).get("imports")
    seg["target_root"] = (result or {}).get("target_root")
    _st = seg["stats"].get("time") if isinstance(seg["stats"], dict) else None
    seg["stats_time_s"] = float(_st) if isinstance(_st, (int, float)) \
        and not isinstance(_st, bool) else None
    _tb = float(time_budget_s)
    if res["elapsed_s"] > _tb + SOLVER_OVERHEAD_S or (
            seg["stats_time_s"] is not None and seg["stats_time_s"] > _tb + 0.25):
        seg.update(status="TIMEOUT",
                   substatus="overtime wall_s=%.3f stats_time_s=%s>time_budget_s=%.3f "
                             "(process grace is not solve time)"
                             % (res["elapsed_s"], seg["stats_time_s"], _tb))
        return seg
    if status != "CLAIMED" and not _imports_ok(seg["imports"], worktree) \
            and isinstance(result, dict) and result.get("status") != "error":
        seg.update(status="ERROR", substatus="import_origin_outside_target")
        return seg
    if status != "CLAIMED":
        seg.update(status=status, substatus=substatus)
        return seg
    if not _imports_ok(seg["imports"], worktree):
        seg.update(status="ERROR", substatus="import_origin_outside_target")
        return seg
    vstatus, vsub, vseg = verify_certificate(
        problem, cert, substatus, worktree,
        Path(certs_dir) / (_safe_name(problem["case_id"]) + ".proof.json"))
    seg.update(vseg)
    cert_info = seg.get("certificate") or {}
    if cert_info.get("path"):
        p = Path(cert_info["path"])
        cert_info["path"] = str(p.relative_to(Path(certs_dir).parent.parent)) \
            if Path(certs_dir).parent.name == "certs" else p.name
    # cut 只在原证书独立重放成功后探针；出现与敏感性不得写成依赖/新发现
    seg["cut_probe"] = probe_cuts(problem, cert, substatus, worktree, vstatus)
    if vstatus in ("PROVED", "DISPROVED"):
        seg["cut_appearances"] = find_cuts(cert)
    seg.update(status=vstatus, substatus=vsub, claimed=substatus)
    return seg


def measure_entry(entry, worktree, certs_dir, **kwargs):
    record = {"case_id": entry["case_id"], "elapsed_s": None}
    if entry["problem"] is None:
        record.update(status="INVALID_CASE",
                      substatus=entry["invalid_reason"] or "invalid", problem=None)
        return record
    problem = entry["problem"]
    record["problem"] = {"goal": problem["goal"], "given": list(problem["given"]),
                         "domain": problem["domain"]}
    seg = measure_search(problem, worktree, certs_dir, **kwargs)
    record.update(seg)
    record["elapsed_s"] = seg.get("elapsed_s")
    return record


# ---------------- 汇总辅助 ----------------

def _git_head(worktree):
    try:
        r = subprocess.run(["git", "-C", str(worktree), "rev-parse", "HEAD"],
                           capture_output=True, text=True, timeout=10)
        return r.stdout.strip() if r.returncode == 0 else None
    except Exception:
        return None


def _file_sha256(path):
    p = Path(path)
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None


def descent_snapshot(worktree):
    """目标树全部 descent/**/*.py（含未跟踪新文件）的逐文件散列与
    合并散列。相对路径以目标树根为基准，可移植核对。"""
    root = Path(worktree).resolve()
    base = root / "descent"
    entries = [{"path": p.relative_to(root).as_posix(), "sha256": _file_sha256(p)}
               for p in sorted(base.rglob("*.py")) if base.is_dir() and p.is_file()]
    combined = hashlib.sha256(json.dumps(
        entries, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    return {"combined_sha256": combined, "descent_py": entries}


def code_snapshot():
    return {"benchmark_sha256": _file_sha256(THIS_FILE),
            "four_transfer_sha256": _file_sha256(THIS_FILE.parent / "four_transfer.py")}


def _status_counts(records):
    counts = {}
    for r in records:
        counts[r.get("status")] = counts.get(r.get("status"), 0) + 1
    return counts


# ---------------- 主入口 ----------------

def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cases", default=None, help="题单 JSON/JSONL 路径（测量模式必填）")
    ap.add_argument("--expect-input-sha256", default=None,
                    help="期望题单文件 sha256（冻结值；不符则不跑搜索、退出 2）")
    ap.add_argument("--worktree", default=None,
                    help="目标工作树（须为绝对路径；默认测量器所在树）")
    ap.add_argument("--out", default=None, help="新建或空的输出目录（临时空目录）")
    ap.add_argument("--time-budget", type=float, default=DEFAULT_TIME_BUDGET_S,
                    help="每题公共时间预算（秒，默认 %.1f）" % DEFAULT_TIME_BUDGET_S)
    ap.add_argument("--mode", choices=MODES, default="default",
                    help="default=不传实验参数；on/off/ablation 按 --component 映射；"
                         "local 仅 choice/synthesis/agenda/constructive/conflict/logic/vanish 支持，"
                         "purefixed 仅 agenda/conflict 支持，basis 仅 vanish 支持，"
                         "no_* 仅 portfolio 支持")
    ap.add_argument("--component", choices=COMPONENTS, default="directions",
                    help="实验分量：directions（默认）、splits、abstractions、"
                         "choice、synthesis、agenda、separation、discovery、"
                         "constructive、conflict、logic、vanish 或 portfolio")
    ap.add_argument("--node-budget", type=int, default=None, help="通用整数预算：节点预算（未指定不传）")
    ap.add_argument("--witness-budget", type=int, default=None, help="通用整数预算：见证候选预算（未指定不传）")
    ap.add_argument("--exists-budget", type=int, default=None, help="通用整数预算：单个 Exists 候选上限（未指定不传）")
    ap.add_argument("--quantifier-budget", type=int, default=None, help="通用整数预算：量词子树节点上限（未指定不传）")
    ap.add_argument("--search-worker", action="store_true", help=argparse.SUPPRESS)
    ap.add_argument("--verify-worker", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args(argv)
    if args.search_worker:
        return search_worker()
    if args.verify_worker:
        return verify_worker()

    if args.mode == "local" and args.component not in _LOCAL_COMPONENTS:
        ap.error("--mode local 仅支持 --component "
                 "choice|synthesis|agenda|constructive|conflict|logic|vanish")
    if args.mode == "purefixed" and args.component not in _PUREFIXED_COMPONENTS:
        ap.error("--mode purefixed 仅支持 --component agenda|conflict")
    if args.mode == "basis" and args.component not in _BASIS_COMPONENTS:
        ap.error("--mode basis 仅支持 --component vanish")
    if args.mode in _OMIT_MODES and args.component != "portfolio":
        ap.error("--mode %s 仅支持 --component portfolio" % args.mode)
    if not args.cases:
        ap.error("--cases 必填")
    if args.expect_input_sha256 is not None and not args.expect_input_sha256.strip():
        ap.error("--expect-input-sha256 不得为空串")
    if not args.out:
        ap.error("--out 必填（新建或空目录）")
    if args.worktree is not None and not Path(args.worktree).is_absolute():
        ap.error("--worktree 须为绝对路径")
    if not math.isfinite(args.time_budget) or args.time_budget <= 0:
        ap.error("--time-budget 须为正数")
    budgets = {"node_budget": args.node_budget, "witness_budget": args.witness_budget,
               "exists_budget": args.exists_budget,
               "quantifier_budget": args.quantifier_budget}
    if any(v is not None and v < 1 for v in budgets.values()):
        ap.error("通用整数预算须为正整数")
    worktree = Path(args.worktree).resolve() if args.worktree else REPO
    try:
        entries, file_sha = load_cases(args.cases)
    except Exception as exc:
        print("ERROR: 题单读取失败: %s" % exc, file=sys.stderr)
        return 2
    out = Path(args.out).expanduser().resolve()
    if out.exists():
        if not out.is_dir() or any(out.iterdir()):
            print("ERROR: --out 必须是新建或空目录: %s" % out, file=sys.stderr)
            return 2
    else:
        out.mkdir(parents=True)
    prob_sha = problems_sha256(entries)
    summary = {
        "schema": SCHEMA,
        "argv": [str(a) for a in (sys.argv[1:] if argv is None else argv)],
        "preregistration": {
            "mode": args.mode,
            "component": args.component,
            "component_param": component_param_of(args.mode, args.component),
            "directions_param": (component_param_of(args.mode, args.component)
                                 if args.component == "directions" else None),
            "abstractions_param": (component_param_of(args.mode, args.component)
                                   if args.component == "abstractions" else None),
            "choice_param": (component_param_of(args.mode, args.component)
                             if args.component == "choice" else None),
            "synthesis_param": (component_param_of(args.mode, args.component)
                                if args.component == "synthesis" else None),
            "agenda_param": (component_param_of(args.mode, args.component)
                             if args.component == "agenda" else None),
            "separation_param": (component_param_of(args.mode, args.component)
                                 if args.component == "separation" else None),
            "discovery_param": (component_param_of(args.mode, args.component)
                                if args.component == "discovery" else None),
            "constructive_param": (component_param_of(args.mode, args.component)
                                   if args.component == "constructive" else None),
            "conflict_param": (component_param_of(args.mode, args.component)
                               if args.component == "conflict" else None),
            "logic_param": (component_param_of(args.mode, args.component)
                            if args.component == "logic" else None),
            "vanish_param": (component_param_of(args.mode, args.component)
                             if args.component == "vanish" else None),
            "portfolio_param": (component_param_of(args.mode, args.component)
                                if args.component == "portfolio" else None),
            "entry": "descent.qsearch.prove(goal, given, domain, time_budget=<public>, "
                     "qrep=False[, integer budgets][, component param via prove_kwargs]) "
                     "in a fresh subprocess in the target worktree",
            "verify_entry": "descent.qcheck.verify(goal, cert, given, domain, "
                            "qrep=False) in an independent subprocess in the target worktree",
            "time_budget_s": float(args.time_budget),
            "integer_budgets": budgets,
            "process_grace_s": PROCESS_GRACE_S,
            "selection": "single run per case; no best-of; no answer metadata passed",
            "sealed_input_sha256": args.expect_input_sha256,
            "input_file_sha256": file_sha,
            "problems_sha256": prob_sha,
        },
        "input": {"path": str(args.cases),
                  "file_sha256": file_sha, "problems_sha256": prob_sha,
                  "n_entries": len(entries),
                  "n_valid": sum(1 for e in entries if e["problem"] is not None)},
        "code": code_snapshot(),
        "target": {"path": str(worktree), "head": _git_head(worktree),
                   "descent_snapshot": descent_snapshot(worktree)},
        "runs": {args.mode: []},
        "counts": {},
        "problems": [],
        "total_elapsed_s": None,
    }

    def flush():
        bad = []
        for r in summary["runs"].get(args.mode, []):
            if r.get("status") in BAD_STATUSES:
                bad.append({"case_id": r["case_id"], "status": r["status"],
                            "substatus": r.get("substatus", "")})
        input_bad = [p for p in summary["problems"]
                     if p.get("status") in ("INPUT_SHA_MISMATCH", "CODE_DRIFT")]
        summary["problems"] = input_bad + bad
        summary["counts"] = {args.mode: _status_counts(summary["runs"].get(args.mode, []))}
        (out / "summary.json").write_text(
            json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        return bad + input_bad

    if args.expect_input_sha256 and args.expect_input_sha256 != file_sha:
        summary["problems"].append({
            "case_id": None, "status": "INPUT_SHA_MISMATCH",
            "substatus": "expected %s got %s" % (args.expect_input_sha256, file_sha),
            "searched": False})
        flush()
        print(json.dumps({"input_file_sha256": file_sha, "mode": args.mode,
                          "status": "INPUT_SHA_MISMATCH", "problems": summary["problems"]},
                         ensure_ascii=False))
        return 2

    started = time.monotonic()
    certs_dir = out / "certs" / args.mode
    certs_dir.mkdir(parents=True, exist_ok=True)
    initial_target = summary["target"]["descent_snapshot"]["combined_sha256"]
    initial_code = dict(summary["code"])

    def drift_problem(case_id):
        now_target = descent_snapshot(worktree)["combined_sha256"]
        now_code = code_snapshot()
        if now_target == initial_target and now_code == initial_code:
            return None
        return {"case_id": case_id, "status": "CODE_DRIFT",
                "substatus": "target %s->%s code %s->%s" % (
                    initial_target[:12], now_target[:12],
                    str(initial_code)[:80], str(now_code)[:80]),
                "searched": False}

    for entry in entries:
        drift = drift_problem(entry["case_id"])
        if drift is not None:
            summary["problems"].append(drift)
            flush()
            break
        print("[%s] %s start" % (args.mode, entry["case_id"]), file=sys.stderr, flush=True)
        record = measure_entry(entry, worktree, certs_dir, mode=args.mode,
                               component=args.component,
                               time_budget_s=float(args.time_budget), budgets=budgets)
        summary["runs"][args.mode].append(record)
        print("[%s] %s -> %s (%.3fs)" % (args.mode, entry["case_id"], record["status"],
                                        record.get("elapsed_s") or 0.0),
              file=sys.stderr, flush=True)
        flush()
    # 最后一题完成（或循环前）终检：此前无 CODE_DRIFT 才再查一次
    if not any(p.get("status") == "CODE_DRIFT" for p in summary["problems"]):
        drift = drift_problem(None)
        if drift is not None:
            summary["problems"].append(drift)
    summary["total_elapsed_s"] = round(time.monotonic() - started, 3)
    bad = flush()
    print(json.dumps({"input_file_sha256": file_sha, "mode": args.mode,
                      "counts": summary["counts"], "problems": bad}, ensure_ascii=False))
    return 2 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
