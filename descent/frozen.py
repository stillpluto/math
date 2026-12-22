"""冻结版本记录（第十一阶段补充实验完成时首次冻结，11.5、11.6、11.7、19、20 重新冻结）。

阶段 20 更新数论谓词、余数、乘积序、参数序、平方和障碍及良序核验。
规划器向最小性核验传递共同缩放等式。接口不变，依据见 reports/phase20.md。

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
KERNEL_VERSION = 'nt-kernel/phase20-1.0'
PLANNER_VERSION = 'proofplan/phase20-1.0'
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
    'descent/qresidue.py',
    'descent/qorder.py',
    'descent/qshift.py',
    'descent/qdescent.py',
    'descent/power_check.py',
    'descent/valuation_proof.py',
]
PLANNER_FILES = ['descent/proofplan.py', 'descent/planner_interface.py']
KERNEL_HASHES = {
    'descent/qresidue.py': 'bd09d38411dbe162a46fe2fd350d90cdac0a565d3f48e8c99550285d6675b08a',
    'descent/qorder.py': 'd536e09629e68d9495757917a8d082b6d0cb9939090ce4fd8f35dec783338efb',
    'descent/qshift.py': '387ffeec53b8131d1689c2176bb024b2780cb5a49692e06bfdbe3e51faed944e',
    'descent/qdescent.py': 'beea369bd0b52978aebca85466c133aab6ea4ffd33137720fab0cedd66a85e03',
    'descent/ntkernel.py': '59ac97a0eaa512421ae931ed457638c66afabdac2e0a606437a5798344b12859',
    'descent/ntcheck.py': 'bfbb2c67d2ab03112cf779010e22d9846ef81a60bf2d4eee90723654b30e08aa',
    'descent/bidir.py': '1a16a5d3d55d10529012f678834ce903c85de0008682c9030bbf6564e30b80f0',
    'descent/whitelist.py': '873d4c8e50375c8db9dda8bbe0834888ed05233d1d70abab244b0042b4176edf',
    'descent/proofcheck.py': '73e1868d1d47e838c72891adec57f0638a46ba76fd0b684f75d3c8c74717e438',
    'descent/proofengine.py': '85cd9203ecbc9b2895d44e8902daa519cb07e6aa0a427411ce12d8f1f7000478',
    'descent/statement.py': '640f556e6f84c7ea724c0155b27ab4db30fe984176f1810c353804b0cad2cb43',
    'descent/gdcheck.py': 'b4b69f6cc2bc2649a5d5bfd90d68a488fb72aac171a55fe78e85a83fa7960542',
    'descent/qformula.py': '303169191549ddad5dd1d131d84d70121869de4bd07560d22f4273ec4c8e4cd4',
    'descent/qcheck.py': '2945c33893026ffeffd85ee065d4ec8f92a56958b5b6ac12df00d357f1375b9d',
    'descent/qroots.py': 'd11a5551d63b464875de0d6671f175f1d3f05414d90957a7fbbab7d338182e32',
    'descent/power_check.py': '7cf2764592c19ec5b2087a26f094e5c4d32d6e6b164e703f901055ffb2a031cd',
    'descent/valuation_proof.py': 'ad578a93febc0deba6c4c7917e7b6dfb50afb894f684b06061370a4da21fa04d',
}
PLANNER_HASHES = {
    'descent/proofplan.py': 'e60234bf82f518568d066fa62e532d70321dcc13116edfb57b1759d4b8f38678',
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
