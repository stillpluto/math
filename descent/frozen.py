"""冻结版本记录（第十一阶段补充实验完成时首次冻结，11.5、11.6、11.7 重新冻结）。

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
KERNEL_VERSION = 'nt-kernel/phase11.7-1.0'
PLANNER_VERSION = 'proofplan/phase11.6-1.0'
KERNEL_FILES = ['descent/ntkernel.py', 'descent/ntcheck.py', 'descent/bidir.py', 'descent/whitelist.py', 'descent/proofcheck.py', 'descent/proofengine.py', 'descent/statement.py', 'descent/gdcheck.py']
PLANNER_FILES = ['descent/proofplan.py', 'descent/planner_interface.py']
KERNEL_HASHES = {
    'descent/ntkernel.py': 'e91a46d2a77db583ff15fa68c172b16e34879f27967453057946276e2dc8b159',
    'descent/ntcheck.py': '62169766ae1299c99b806266e0473cd62b7aec660357c0c6c2c412a557109292',
    'descent/bidir.py': '1a16a5d3d55d10529012f678834ce903c85de0008682c9030bbf6564e30b80f0',
    'descent/whitelist.py': 'f70e46f289b0613e934e015e3e2788d34fbd0744b126ce4258eaa56d34fbd6fa',
    'descent/proofcheck.py': '917c62f9974cf0cabe66d5820051c21cf3ff5685d7f69f564e3d3553ee2da5bb',
    'descent/proofengine.py': '85cd9203ecbc9b2895d44e8902daa519cb07e6aa0a427411ce12d8f1f7000478',
    'descent/statement.py': '53c0f565f7748950c82ff9d1f515f23a0cf3ea7ab4831342e67cd073f9e1ebad',
    'descent/gdcheck.py': '9d0a212185b863b5a13e62e971f561134d049f7de57b622796b59733b606372c',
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
        actual = hashlib.sha256(open(path, "rb").read()).hexdigest()
        if actual != expected:
            bad.append(rel)
    return bad
