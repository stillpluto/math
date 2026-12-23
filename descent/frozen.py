"""Lean 重放、Python 候选预检与规划器的冻结清单。历史变更理由保存在 pre-lean4-cleanup-20261224。

移除 logic.py，statement.py 清理旧版题头和网页显示接口，变量域表移至包入口。规则未变。
其余 Python 内核文件与 1.8.1 一致。正式重放入口与工具链单列。
"""
import hashlib
import os

INTERFACE_VERSION = 'planner-session/1.1'
KERNEL_VERSION = 'nt-kernel/quantified-1.8.2'
PLANNER_VERSION = 'proofplan/poly-euclid-1.0'
KERNEL_FILES = [
    'descent/qshift_bridge.py',
    'descent/branches.py',
    'descent/rules.py',
    'descent/qhalf.py',
    'descent/ntresidue.py',
    'descent/normring.py',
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
    'descent/qeuclid.py',
    'descent/qlinear.py',
    'descent/qrecurrence.py',
    'descent/qinvariant.py',
    'descent/qinterval_check.py',
    'descent/qroots.py',
    'descent/qresidue.py',
    'descent/qorder.py',
    'descent/qshift.py',
    'descent/qdescent.py',
    'descent/power_check.py',
    'descent/valuation_proof.py',
    'descent/qcompose_check.py',
    'descent/qcollision_check.py',
    'descent/qbalance_check.py',
    'descent/qrep_check.py',
    'descent/qspec_check.py',
    'descent/qnonneg.py',
]
PLANNER_FILES = ['descent/proofplan.py', 'descent/planner_interface.py']
KERNEL_HASHES = {
    'descent/qshift_bridge.py': '131f496af0226f9b33caddafa9fdbc6656d5ba039a3986ffc0eedaff6e604e2a',
    'descent/branches.py': '23ff03e6d5e1ce36857aa353f39ed9ad857fa01a0a01d7cc73a5af9253c129b1',
    'descent/rules.py': '17cb7a11ebe656922317050e2ab7d38f3adc3fefaa355628dafe761a5c3a0da9',
    'descent/qhalf.py': 'b9397f6cb759c2200a8d4d8dc5f35f702b86265bb88aa6b698c322b84f7abc9e',
    'descent/ntresidue.py': '9fb4527d7805e2c60c7ae36c11ab69fce7c9ae4b2390a1d1023c8b1daee86a80',
    'descent/normring.py': '15c28446d8d70aae278eed0a470893311c29aa3facd5e973b342ea6fb4edef10',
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
    'descent/ntkernel.py': '04ed95e09e954e0904fb2c917ff56c64f6619324510abcd8e1563e0477cd8366',
    'descent/ntcheck.py': '149fc7219af6d477d1516aeab14cef2b2b19ee016644a8bc8ae42fe6c913d90e',
    'descent/bidir.py': '77489b8fd9e1ca96ecdd454582ae79617ef48ddb3eba646948474b1ca969ade2',
    'descent/whitelist.py': 'a43253040ef7acbead0a28476a883facbc8747bfa0688dc5181a6e9ab35cb447',
    'descent/proofcheck.py': 'b662903a86d3f1cbb3ad516a73bf359d5341e465c63f72feee94f2bea3e52bf9',
    'descent/proofengine.py': '1053d8227101a7b52ff21f9df064570cb6816dd19868dd3516b07c53178e2234',
    'descent/statement.py': 'a7c091a437373587639cca28bf494e8f0669efddd6530d66154245b8025a8922',
    'descent/gdcheck.py': '6592c800f4b2e91a1755db8b33431f5f960ac46977238bd32f96d7068889cba3',
    'descent/qformula.py': 'a719b343ce827ac44dfe7ce0e1c9c4e7c1539d8addaffd6d55f7df8ae3d2ec7d',
    'descent/qcheck.py': 'e46373a81e74fc69245c7215ed80147b292c40d9561dc983dfafdce41fcaffb8',
    'descent/qeuclid.py': 'd20885a57612ef48fe5e0bd8256c54eda67f980b07915db52d08b5e18fced9c4',
    'descent/qlinear.py': 'eb1a99eaedf9e7bc8027ec608e7ecc74734ca4f8d3ee03a4d5fa1d6e3fc2125c',
    'descent/qrecurrence.py': 'a8b1b340be3d2b0d5fb061186d28c9a2fc5dff46127231c96cc7bfe176c55dd3',
    'descent/qinvariant.py': 'f9edc36f0469f3ad2ccb03d3eb111f5d1c64194a00e1bab6a0ee3dac94fbb1c5',
    'descent/qinterval_check.py': 'c65a3781bf8501e381634a32a9658e5c90406954f7354ffbf1260cbcda8bf5b5',
    'descent/qroots.py': '9b94d6c839a1bb6691aeb5f076679dcdbbcfb7d1eba711465190783a3901b43a',
    'descent/power_check.py': '7cf2764592c19ec5b2087a26f094e5c4d32d6e6b164e703f901055ffb2a031cd',
    'descent/valuation_proof.py': 'ad578a93febc0deba6c4c7917e7b6dfb50afb894f684b06061370a4da21fa04d',
    'descent/qcompose_check.py': '36913f2bc1158ba7451b4801a0ddf0e92fcd3c151e07e3ac661bcddba16853d2',
    'descent/qcollision_check.py': 'fa00d7f82de4c20983f028b51ac19d6fa576b7bcd6d3cdc90864046b06b0ef15',
    'descent/qbalance_check.py': '1ea516259a5ea488672c28a4352676759c50d899b1fb57f07ac27f2977580552',
    'descent/qrep_check.py': '3374a2c25a53e2575b5e136c63fd6e851a2ca3ba2752664986643f2c15c031fb',
    'descent/qspec_check.py': '82e6e36335dec1f2ed43db8da4f1f49a17f0dc24db60b56b74c9a2bc671425b9',
    'descent/qnonneg.py': 'b0c5c09af68b83bd161967c49fd0e71562d20ab6f3401c3d80637d1b41bab0f2',
}
PLANNER_HASHES = {
    'descent/proofplan.py': '84b2d8fd375071f9b137f4f37772de165fb4338aa28dea73a688999a11ecac7b',
    'descent/planner_interface.py': 'de1e0b7e659de8ef37fc358f2757ca2d8037a4c66290859a708d411cfb0026cc',
}

REPLAY_HASHES = {
    'descent/__init__.py': '49bf5e514e59864ffbadeba7942a54a869c3f028f1807568ab9178d5775e4f48',
    'descent/__main__.py': '730138815b69dc4bfe4650d065ca3893a7005b3c0b6bff87fe2ee17a2b8754e9',
    'lean_replay/__init__.py': 'e9db265f6a57846216bbb705259d5aa6674927645f2bc801b35c92f3d4c61577',
    'lean_replay/check.py': '6e0a38cd578c140fec5880eca8018ee5b64506e6ed649c4b1632bb4502c7a678',
    'lean_replay/congruence.py': '7fec5b378b7659ee4ea3c697ab462b9b27243060723a7434b8ffb94b45baff18',
    'lean_replay/counterexample.py': 'b0e45bdcd8b7a8da3e8fe0f4270f958502c8e1dc1a0da372d48f1228ef5f2056',
    'lean_replay/eliminate.py': 'aa9f56314c8aa05a3cd9d15ecffd1a835f57b2d6a94c04909ea5ae1d6e4b78b4',
    'lean_replay/emit.py': 'bf91dd303e201abb0399ca1013d017f1cd04b2aacda3878df7d150651558fb51',
    'lean_replay/integer.py': 'd40f08818d7e6d833b09135a391ec3a28b72bdd7a74ff708cceb0b22ec4425d2',
    'lean_replay/lakefile.toml': '53fa4271b397e990b735d3193b7afceb27ec44b53dead2fb2a1eee7151543722',
    'lean_replay/lean-toolchain': '8f6680f8389e8adee06cb2bd44372c6d60dce0e8301630b61a99a5642d1bd71b',
}


def verify_frozen(root="."):
    """返回与冻结哈希不一致的文件列表（空 = 一致）。"""
    bad = []
    for rel, expected in {**REPLAY_HASHES, **KERNEL_HASHES, **PLANNER_HASHES}.items():
        path = os.path.join(root, rel)
        with open(path, "rb") as source:
            actual = hashlib.sha256(source.read()).hexdigest()
        if actual != expected:
            bad.append(rel)
    return bad
