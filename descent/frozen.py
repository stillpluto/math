"""冻结版本记录（第十一阶段补充实验完成时首次冻结，11.5 重新冻结）。

11.5 重新冻结原因（保留变更理由）：数学核验器健全性专项修复——
域交集语义、反例域检查、NT 子证书绑定、verify_tree 重构、
最小性规则正整数域、白名单 F1-F17 审计修复、跨策略缓存隔离、
会话累计预算单调。接口版本 1.0 -> 1.1（累计预算与硬截止语义）。
任何后续修改都必须同步更新此处哈希并在报告中记录理由（即解冻）；
tests/test_frozen.py 核对当前文件与此处记录一致。
"""
import hashlib
import os

INTERFACE_VERSION = 'planner-session/1.1'
KERNEL_VERSION = 'nt-kernel/phase11.5-1.0'
PLANNER_VERSION = 'proofplan/phase11.5-1.0'
KERNEL_FILES = ['descent/ntkernel.py', 'descent/ntcheck.py', 'descent/bidir.py', 'descent/whitelist.py', 'descent/proofcheck.py', 'descent/proofengine.py', 'descent/statement.py']
PLANNER_FILES = ['descent/proofplan.py', 'descent/planner_interface.py']
KERNEL_HASHES = {
    'descent/ntkernel.py': 'e91a46d2a77db583ff15fa68c172b16e34879f27967453057946276e2dc8b159',
    'descent/ntcheck.py': '88fcd1cbc6830bd6182d07fa900f30954bab6a3c13c386f0cc886ad1179456d5',
    'descent/bidir.py': '1a16a5d3d55d10529012f678834ce903c85de0008682c9030bbf6564e30b80f0',
    'descent/whitelist.py': 'f70e46f289b0613e934e015e3e2788d34fbd0744b126ce4258eaa56d34fbd6fa',
    'descent/proofcheck.py': '831e958aa4ea4bbc1c7e1c41f4f09ae224a2f1bf377b488aae293ccfab5e8674',
    'descent/proofengine.py': '272180fc5161b60cae946f71cc4f13b0becc2ed22b47f4ddc8e5cc7117a81e99',
    'descent/statement.py': '445353230a4c6843c4a22a57cc60e470adc963409cf4eb7016bf1e863237b252',
}
PLANNER_HASHES = {
    'descent/proofplan.py': '283ed77fa0f2b152f9cc97698d980fcf615b7f3d9156cf524dedcf6f0e0fa91d',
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
