"""冻结版本记录（第十一阶段补充项 6）。

接口版本与数学内核/规划器文件在第十一阶段补充实验完成时冻结。
任何后续修改都必须同步更新此处哈希并在报告中记录理由（即解冻）；
tests/test_frozen.py 核对当前文件与此处记录一致。
"""
import hashlib
import os

INTERFACE_VERSION = 'planner-session/1.0'
KERNEL_VERSION = 'nt-kernel/phase11-supplement-1.0'
PLANNER_VERSION = 'proofplan/phase11-supplement-1.0'
KERNEL_FILES = ['descent/ntkernel.py', 'descent/ntcheck.py', 'descent/bidir.py', 'descent/whitelist.py', 'descent/proofcheck.py', 'descent/proofengine.py', 'descent/statement.py']
PLANNER_FILES = ['descent/proofplan.py', 'descent/planner_interface.py']
KERNEL_HASHES = {
    'descent/ntkernel.py': '32e1ffbdf8164412fc35eca4dcf9fefbf80c262e0673635d1c2f3e96b9113efe',
    'descent/ntcheck.py': 'bdf162643134aa9396c68d962868907e58076336ccddb4889caf2c0606301723',
    'descent/bidir.py': '189eb6bf6111d8e510d1fcd308ce63a52da3886cffb0a13c9c13c539c82ee737',
    'descent/whitelist.py': 'f70e46f289b0613e934e015e3e2788d34fbd0744b126ce4258eaa56d34fbd6fa',
    'descent/proofcheck.py': '8269a95e1682a44092c0e599eb352e25f2255b48bbae8069738952418ecca12f',
    'descent/proofengine.py': 'd95ddb0ad101e6b6b8ae9037548392dada8cdc24d6ae664fea609dae4b35b74d',
    'descent/statement.py': '445353230a4c6843c4a22a57cc60e470adc963409cf4eb7016bf1e863237b252',
}
PLANNER_HASHES = {
    'descent/proofplan.py': '7ce7926cc3c2cfc30855a0474bc47b604a5487f62622095e2b1b22519d294186',
    'descent/planner_interface.py': 'd2b565c4d1db69a461f23680c07c3e83c10da3f45a5674b32d454496a5609fbf',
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
