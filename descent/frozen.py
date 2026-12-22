"""冻结版本记录（第十一阶段补充实验完成时首次冻结，11.5、11.6、11.7、19 重新冻结）。

阶段 19 重新冻结原因：整数见证域与作用域收紧，递降子证明执行调用方白名单，
新增量词、幂见证和素指数证明核验。只冻结核验依赖，不把候选枚举加入可信边界。
依据与复现见 reports/phase19.md。规划器和会话接口版本不变。
11.7 重新冻结原因（保留变更理由）：独立复现两组通用健全性问题及
11.7 replay 变异修复——statement 仿射登记严格结构（x^2+x 非仿射）
与原始定义域保留（约分/嵌套/前提分式分母非零条件、有限和嵌套分式
拒绝）、proofcheck residue_divide 绑定原题除数并核实际剩余类、
case_split 按 (split,pattern) 精确重建新变量域、eliminate 收紧为
原始等式非零常数倍 (var-expr) 的唯一标量恒等判据、order_cases
间隙新鲜性、乘子空变量/指数类型、circuit 因子 m 非负、wamgm
权重计数、lemma 类型限制；proofengine residue_divide 变量域补
posint 并剔除非整数域、circuit 搜索按相同条件过滤并合并公共因子。
平移和分类共用单变量新鲜性检查。gdcheck 要求同一最小解的所有
递降叶共用度量，对称交换必须保持该度量。
11.6 重新冻结原因（保留变更理由）：独立审查 8 项测试修复——
通分分母符号不变性（statement）、descent 正整数域门禁与零整体
因子拒绝（proofcheck）、case_false 空划分拒绝（ntcheck）、
case_split 分支域来源限制（proofcheck）、和度量全部分量链
核查（gdcheck）、verify_tree 上下文新增事实合法引入绑定。
gdcheck.py 自本次起纳入冻结范围。
11.5 重新冻结原因：数学核验器健全性专项修复——域交集语义、
反例域检查、NT 子证书绑定、verify_tree 重构、最小性规则
正整数域、白名单 F1-F17 审计修复、跨策略缓存隔离、会话
累计预算单调。接口版本 1.0 -> 1.1（累计预算与硬截止语义）。
任何后续修改都必须同步更新此处哈希并在报告中记录理由（即解冻）；
tests/test_frozen.py 核对当前文件与此处记录一致。
"""
import hashlib
import os

INTERFACE_VERSION = 'planner-session/1.1'
KERNEL_VERSION = 'nt-kernel/phase19-1.0'
PLANNER_VERSION = 'proofplan/phase11.6-1.0'
KERNEL_FILES = [
    'descent/ntkernel.py',
    'descent/ntcheck.py',
    'descent/bidir.py',
    'descent/whitelist.py',
    'descent/proofcheck.py',
    'descent/proofengine.py',
    'descent/statement.py',
    'descent/gdcheck.py',
    'descent/qformula.py',
    'descent/qcheck.py',
    'descent/qroots.py',
    'descent/power_check.py',
    'descent/valuation_proof.py',
]
PLANNER_FILES = ['descent/proofplan.py', 'descent/planner_interface.py']
KERNEL_HASHES = {
    'descent/ntkernel.py': '59ac97a0eaa512421ae931ed457638c66afabdac2e0a606437a5798344b12859',
    'descent/ntcheck.py': 'e7fa432e2765164a734ca563f3a3c66c3dabcff2088ead8a89bd723cfc9e27b5',
    'descent/bidir.py': '1a16a5d3d55d10529012f678834ce903c85de0008682c9030bbf6564e30b80f0',
    'descent/whitelist.py': 'b027bc3eb2b380972f94611ebbb72f980bed8b61876146f39550a6950c58b139',
    'descent/proofcheck.py': '9f596482672ec99f4ff93c5ee5c6e84ba518560425732dd4cc80c82ad53acc11',
    'descent/proofengine.py': '85cd9203ecbc9b2895d44e8902daa519cb07e6aa0a427411ce12d8f1f7000478',
    'descent/statement.py': '640f556e6f84c7ea724c0155b27ab4db30fe984176f1810c353804b0cad2cb43',
    'descent/gdcheck.py': 'b4b69f6cc2bc2649a5d5bfd90d68a488fb72aac171a55fe78e85a83fa7960542',
    'descent/qformula.py': 'd73683b36d7cda705dd80342df5a78b0dfdbc8d98a3104297f9e1e4a4853b7c8',
    'descent/qcheck.py': '2634a5778e8ae112e42d35d9a2481465a14a9a1ae6bfa39bd170cd2469370799',
    'descent/qroots.py': '19828445f7390fc738fdcc055db32902048ed40dc635e2a40e061a5e3e791da4',
    'descent/power_check.py': '7cf2764592c19ec5b2087a26f094e5c4d32d6e6b164e703f901055ffb2a031cd',
    'descent/valuation_proof.py': 'ad578a93febc0deba6c4c7917e7b6dfb50afb894f684b06061370a4da21fa04d',
}
PLANNER_HASHES = {
    'descent/proofplan.py': '9b8c49841e0b2e436334fd159be54445c905c3e8879f7ead63a96ea4d22564f4',
    'descent/planner_interface.py': 'de1e0b7e659de8ef37fc358f2757ca2d8037a4c66290859a708d411cfb0026cc',
}

def verify_frozen(root="."):
    """返回与冻结哈希不一致的文件列表（空 = 一致）。"""
    bad = []
    for rel, expected in {**KERNEL_HASHES, **PLANNER_HASHES}.items():
        path = os.path.join(root, rel)
        with open(path, "rb") as source:
            actual = hashlib.sha256(source.read()).hexdigest()
        if actual != expected:
            bad.append(rel)
    return bad
