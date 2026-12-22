"""冻结版本记录（第十一阶段补充实验完成时首次冻结，11.5、11.6、11.7、19、20 重新冻结）。

阶段 21 纳入跨核分支证据、范数与分配、半和差、规划器作用域核验。见 reports/phase21.md。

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
KERNEL_VERSION = 'nt-kernel/phase21-1.0'
PLANNER_VERSION = 'proofplan/phase21-1.0'
KERNEL_FILES = [
    'descent/qshift_bridge.py',
    'descent/branches.py',
    'descent/rules.py',
    'descent/qhalf.py',
    'descent/ntresidue.py',
    'descent/normring.py',
    'descent/logic.py',
    'descent/kernel_route.py',
    'descent/forms.py',
    'descent/facts.py',
    'descent/distribution.py',
    'descent/check.py',
    'descent/binary.py',
    'descent/algebra.py',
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
    'descent/qshift_bridge.py': '131f496af0226f9b33caddafa9fdbc6656d5ba039a3986ffc0eedaff6e604e2a',
    'descent/branches.py': '23ff03e6d5e1ce36857aa353f39ed9ad857fa01a0a01d7cc73a5af9253c129b1',
    'descent/rules.py': '17cb7a11ebe656922317050e2ab7d38f3adc3fefaa355628dafe761a5c3a0da9',
    'descent/qhalf.py': 'b9397f6cb759c2200a8d4d8dc5f35f702b86265bb88aa6b698c322b84f7abc9e',
    'descent/ntresidue.py': '9fb4527d7805e2c60c7ae36c11ab69fce7c9ae4b2390a1d1023c8b1daee86a80',
    'descent/normring.py': '15c28446d8d70aae278eed0a470893311c29aa3facd5e973b342ea6fb4edef10',
    'descent/logic.py': '69cd9b2f3d17ec2ae08798b2be62b330fbae3406e07a3bc0ba8670772542153f',
    'descent/kernel_route.py': 'dc4058c0d45a80b6b01e727b832432c90444b889d249757e34dead4c5c116ed1',
    'descent/forms.py': 'b15b5772bd82fa4375eecf0903ba399421012c72203680eccf7369fcb57b7d6f',
    'descent/facts.py': '7ed867e337628c4a57246d8d12e0ca3b2bcbf72e043407a2addf91aa600462a0',
    'descent/distribution.py': '9d9b9a80d1e0831a6e69b475504a6ed5c11a457c5b1920511cbc9e1c28f9c222',
    'descent/check.py': '053c1bf957fe941fe28cd69e6b9d34e0e19af1fa2941489709d3546fc5732fa7',
    'descent/binary.py': '3960865db648942b7e2464f015cc502b0abad8e00d9a823bf01dd636e8e4d95a',
    'descent/algebra.py': '040813800d414477a56acf9bf71c4f9812f56a36583c6eb88eeedc9f3279b8d6',
    'descent/qresidue.py': 'de285d5988c24f72cc55c8b8b57cd7c1a45610efb3c11aa7e5918e4b92de12dd',
    'descent/qorder.py': 'd3ca515d568b5e2d46858281cb36937cd3ffa08230d4b9d6e701f70bbf0fcd44',
    'descent/qshift.py': 'c232f20b8f36f8bdb92d46300634a7b5e238683f1645b2bcfd236c63f81edaa3',
    'descent/qdescent.py': 'bc07e778e787b36f9564d438be1852671881e8bc28b1ad3b57406a084eba6410',
    'descent/ntkernel.py': '6e4131545602d45faa42b326bdf27a8157e428fd7c7fbb58202e5d07546d5ebf',
    'descent/ntcheck.py': 'a670483cb3872dcd335f6008fb740a64c9daad4ddfd047a20a4148cc3b9f4d68',
    'descent/bidir.py': '1a16a5d3d55d10529012f678834ce903c85de0008682c9030bbf6564e30b80f0',
    'descent/whitelist.py': '155d122d2ca1a3b8d396e98527d03122c1f35feeb1a15dc431f9ec7de3c72008',
    'descent/proofcheck.py': 'b662903a86d3f1cbb3ad516a73bf359d5341e465c63f72feee94f2bea3e52bf9',
    'descent/proofengine.py': '85cd9203ecbc9b2895d44e8902daa519cb07e6aa0a427411ce12d8f1f7000478',
    'descent/statement.py': '640f556e6f84c7ea724c0155b27ab4db30fe984176f1810c353804b0cad2cb43',
    'descent/gdcheck.py': '6592c800f4b2e91a1755db8b33431f5f960ac46977238bd32f96d7068889cba3',
    'descent/qformula.py': 'a719b343ce827ac44dfe7ce0e1c9c4e7c1539d8addaffd6d55f7df8ae3d2ec7d',
    'descent/qcheck.py': 'de69e6a9860250fe57a5f67f2b5e91540b8535f8980f8e60181d222e140a172d',
    'descent/qroots.py': '9b94d6c839a1bb6691aeb5f076679dcdbbcfb7d1eba711465190783a3901b43a',
    'descent/power_check.py': '7cf2764592c19ec5b2087a26f094e5c4d32d6e6b164e703f901055ffb2a031cd',
    'descent/valuation_proof.py': 'ad578a93febc0deba6c4c7917e7b6dfb50afb894f684b06061370a4da21fa04d',
}
PLANNER_HASHES = {
    'descent/proofplan.py': '9ef4f79419ceb53dc403d29d93c3d9886cbda7dcc7f6092a87c8b1b81ef22cba',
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
